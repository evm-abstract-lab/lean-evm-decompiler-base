# 固定契约的独立验收

## 谁决定要证明什么

`DecompilerBase.Contract` 定义：

```lean
def DecompilerBase.Correct (compile : ByteArray → Decompiler.Program) : Prop :=
  ∀ source, Decompiler.SoundFor Decompiler.fullTrace source (compile source)
```

这里固定了 `fullTrace`，保留 `SoundFor` 的源字节绑定、双向行为等价和正常帧内 CFG 覆盖三个字段。没有增加字节码合法性或可达性前提。`CertifiedDecompiler` 将这个契约与具体实现绑定；`CertifiedDecompiler.optimize` 可组合任意已证明保持该契约的优化步骤。

`verification/Acceptance.lean` 由本仓库提供。它要求实现仓库的实际公共函数 `Decompiler.decompile` 对任意字节串、已验证 pass 列表、结构恢复策略、内存上下文预算都满足固定的 `SoundFor fullTrace`。它另外要求默认 `.dispatcher` 配置的无条件 `Correct` 定理。候选实现提供 `Decompiler.decompile_sound` 证明，不能选择观察器或额外的证明前提。

验收定理只允许三项传递公理依赖：`propext`、`Classical.choice`、`Quot.sound`。`sorryAx`、自定义 oracle、原生求值信任公理不在允许列表中。验收文件中的常量和类型使用根命名空间限定，内联检查调用预先编译的 `DecompilerBase.Audit`。

最终检查由**在候选编译之前构建的独立可执行程序** `decompiler-proof-audit` 完成。它把候选 `.olean` 作为声明数据读取，不加载候选环境扩展或运行候选初始化器；自行构造预期定理类型，并遍历实际声明的类型及证明值来审计传递公理。这样，即使候选的命令展开器跳过 `run_cmd`，或候选提供同名辅助函数/错误的 `BEq Name` 实例，也不能使最终检查器接受被削弱的目标。

## 在可信机器上运行

安装仓库指定的 Lean 4 工具链。给验收程序两份本地 Git 仓库和两个完整提交 ID：

```sh
python3 /trusted/base/scripts/verify_candidate.py \
  --base /trusted/base --base-revision BASE_COMMIT_SHA \
  --candidate /work/lean-evm-decompiler --candidate-revision CANDIDATE_COMMIT_SHA \
  --workdir /work/fresh-acceptance

python3 /trusted/base/scripts/check_proof_rejections.py \
  --workspace /work/fresh-acceptance
```

`BASE_COMMIT_SHA` 和 `CANDIDATE_COMMIT_SHA` 必须是完整的 40 位小写提交哈希；工作目录必须尚不存在。base 提交应由审查者或可信发布配置指定。候选提交自身的文件不能决定哪个 base 版本获准。

程序会：

1. 从指定 Git 提交读取真实 blob，禁用 Git replace，忽略工作区修改、候选编译缓存和 Git archive 替换规则。拒绝符号链接、子模块、非规范路径及验证工作区的保留目录。
2. 核对候选的工具链、直接依赖与传递依赖清单。要求 base 和 EVM 模型使用批准的精确提交。
3. 拒绝遮蔽 `DecompilerBase`、`EvmSemantics`、Lean 标准库等模块的候选源码。旧的语义模块如果保留，只能是指向 base 的单行兼容导入。
4. 检查迁移清单中的 base 文件内容哈希，并对候选源码中的 `implemented_by`、`extern`、`unsafe`、`native_decide` 采用保守的原始 token 拒绝策略。注释和字符串中的同名 token 也会触发审查；不依赖不完整的自制 Lean 词法器来排除这些内容。需要这些机制或说明文字的改动应单独审查策略。
5. 创建新工作区，只导入候选 Lean 源文件；由 base 生成 Lake 配置、工具链文件和固定验收模块。候选的构建脚本、CI 配置及预编译 `.olean` 不参与验收。
6. 重新解析批准的依赖，先构建可信的 `decompiler-proof-audit` 并记录其哈希，然后编译候选和验收定理。
7. 运行 `lake env leanchecker --fresh DecompilerBaseAcceptance`，检查独立审计程序未改变，再让它核对两个定理的实际类型、证明值及传递公理。
8. 再次核对依赖和源文件完整性，最后才生成 `result.json`，绑定 base 提交、候选提交、工具链、审计程序哈希及确切验收目标。

`--preflight-only` 只检查版本、模块和源码策略，不接受任何 Lean 证明；它不会生成成功验收报告。

正常实现的源码、证明及性能可以变化。新增外部依赖、不同的运行时替换机制或新的 base 版本需要单独批准，不能顺便扩大本策略。

## 负向检查

```sh
python3 -m unittest discover -s scripts -p 'test_*.py' -v
```

策略测试覆盖：修改语义兼容模块、遮蔽 base/标准库、改变 Lean 或依赖版本、插入新依赖、运行时替换、字符字面量遮蔽、修改 base 迁移内容、Git 工作区与已验收提交混淆、Git replace，以及注入验证工作区保留目录。

`check_proof_rejections.py` 在真实 Lean 环境中先验证正常的证明可以通过，然后验证增加 `False` 前提、换成不观察任何状态的观察器、自定义 oracle 公理、命名空间辅助函数遮蔽及候选 `BEq Name` 实例均不能绕过检查。它另外构建能够成功展开的假目标和跳过 `run_cmd` 的命令扩展，要求独立审计程序仍然拒绝。每个案例使用独立临时源文件，复用已成功验收工作区的依赖。

## GitHub 中运行

本仓库的 **Verify decompiler candidate** 工作流由 `workflow_dispatch` 启动，只接受实现仓库的精确提交 ID。运行使用本次 base 工作流的提交作为批准版本；因此候选 Lake 依赖必须指向该版本。

工作流的权限为只读，checkout 不保留凭据，不向候选提供跨仓库写入 token。结果记录在该工作流的运行摘要中。

**该工作流没有替实现仓库配置必需状态检查、分支保护或可信状态发布服务。** 仓库管理员仍需限制 base 的写入/管理权限，并在合并规则中要求由可信验收服务产生的状态。实现仓库自行运行的绿色 CI 不能代替这一来源要求。base 工作流本身的变更也属于规范验收基础设施变更。

## 保证范围和仍然依赖的条件

本验收覆盖 Lean 逻辑中的 `Decompiler.decompile` 和固定语义契约。它不自动证明 CLI 参数解析、文本/JSON 打印、外部服务、C/原生代码或最终发布二进制等价于该函数。发布流程仍需绑定实际入口与验收提交。

`leanchecker` 是新的内核复查，不是独立实现的证明内核，也不是宿主机沙箱。这个 Python 程序没有将任意 Lean 元代码隔离成敌对执行环境；源码中的 token 策略也不是完备的 Lean 安全分析。不能给候选构建提供管理员权限、发布凭据或可修改生产资源的能力。对未审查的提交，应在一次性、无特权的环境运行；若要防御主动攻击验证宿主的元程序，还需要额外的隔离和可信侧命题/依赖比较。这些额外部署并未由本次仓库拆分自动完成。

Lean 内核、固定工具链、批准的标准公理、EVM 参考模型以及运行该验收程序的可信环境，仍是明确的信任前提。

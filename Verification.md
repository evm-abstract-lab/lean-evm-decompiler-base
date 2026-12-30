# 固定契约的独立验收

## 固定的目标

本仓库固定 EVM 与高级 IR 的对应要求。高级 IR 的语法和参考语义来自精确版本的 `lean_evm_ir`。EVM 模型来自组织内的 `evm-semantics` fork。升级到 Lean 4.37.1 时，审查者需一并确认 [Lake 清单](lake-manifest.json) 中的模型、IR、高级语言和 Batteries 提交。

```lean
def DecompilerBase.Correct (compile : ByteArray → Decompiler.HIR.Program) : Prop :=
  ∀ source, Decompiler.HIR.SoundFor Decompiler.fullTrace source (compile source)
```

`fullTrace`、源字节绑定和准入、双向有限完整状态轨迹、正常同帧实际后继的 CFG 覆盖都保留。没有增加字节码合法性或可达性前提。

独立验收要求以下六个固定目标全部成立。

1. `all_modes`：实际 `Decompiler.decompile` 返回对象的 `toHIR` 字段，对任意字节串、实现 pass 列表、结构恢复策略和内存上下文预算都满足固定的 `HIR.SoundFor fullTrace`。
2. `default_entry`：默认 `.dispatcher` 配置的无条件 `Correct` 定理。
3. `actual_execution`：实际 `prepare` 接受实际输出并返回同一个 `machine`，它的源字节等于输入；这个机器的实际初始化、`Activation.step`、`Activation.done`、`Activation.observe` 产生的初始观察和所有有限轨迹，等于固定 HIR 参考执行。
4. `formal_text` 将实际生成器绑定到相同的 HIR 和经过完整解析、检查与证明的高级语言文档。成功时必须对所有调用输入满足 `Structured.FinalTextCorrect`。
5. `formal_wire` 将 Lean JSON 值中的源、状态、正式全文、可读正文和失败诊断绑定到生成结果。失败时不得携带高级语言正文。
6. `high_command` 要求命令行逻辑的两个输出都投影自同一文档，资源检查点只在阅读时折叠。

第三条使用 base 定义的 `ExecutionTrace`，不会把候选自行定义的 `Allows` 当作正确性标准；也不会因为候选把所有 `prepare` 都改成失败而空泛成立。优化表示可以变化，必须证明它实现固定的语言含义。

验收覆盖 Lean 逻辑中的文本、命令输出和 JSON 字段。原生编译、进程读写、JSON 字符串序列化、辅助来源关联和网页渲染需要另行验证。

## 独立检查器

`verification/Acceptance.lean` 来自本仓库，候选不能选择其结论。内联公理检查使用事先编译的 `DecompilerBase.Audit`。

最终审计程序 `decompiler-proof-audit` 在候选源码编译之前构建。它读取候选 `.olean` 的声明数据，不加载候选环境扩展，自行构造六个预期定理类型，然后在内核中检查定理类型和证明值，并遍历实际声明检查传递公理。允许的公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。

审计还直接检查 `Program.toHIR` 的原始定义项，要求它确实投影出实际输出结构的第一个固定 HIR 字段。将该函数改成计算另一个程序，或改成挑选另一个旁路字段，也会被拒绝；这里不信任候选提供的投影元数据。

因此，候选用同名辅助函数、错误的名称比较实例或命令展开器跳过 `run_cmd`，不能代替最终审计。完整依赖还要通过 `leanchecker --fresh` 重新检查。

## 运行

安装固定 Lean 工具链，在可信机器上运行：

```sh
python3 /trusted/base/scripts/verify_candidate.py \
  --base /trusted/base --base-revision BASE_COMMIT_SHA \
  --candidate /work/lean-evm-decompiler --candidate-revision CANDIDATE_COMMIT_SHA \
  --workdir /work/fresh-acceptance

python3 /trusted/base/scripts/check_proof_rejections.py \
  --workspace /work/fresh-acceptance
```

两个提交 ID 必须是完整的 40 位小写提交哈希；工作目录必须尚不存在。base 的批准版本由审查者或可信发布配置指定，不能由候选提交决定。

程序会：

1. 从指定 Git 提交读取真实 blob，禁用 Git replace，忽略工作区修改、候选缓存和 Git archive 替换；拒绝符号链接、子模块和保留路径注入。
2. 核对完整依赖组合，包括 HIR、高级语言、组织内 EVM fork、base、Lean 和传递依赖；候选不能换 HIR 解释器而保留契约文本来绕过检查。
3. 拒绝遮蔽 `EvmIR`、`DecompilerBase`、`EvmSemantics` 和标准库的候选模块。整体迁移的语义旧路径仍必须是指定的单行导入；恢复到实现层的分析和优化模块可以正常修改。
4. 检查 base 受保护源文件哈希。保守拒绝候选源码中的 `implemented_by`、`extern`、`unsafe` 和 `native_decide` token；注释或字符串也不例外。采用这些机制需要单独审查策略。
5. 创建新工作区，只复制候选 Lean 源文件；Lake 配置、工具链和验收模块由 base 生成。候选 CI、构建脚本和预编译产物不参与验收。
6. 重新解析固定依赖，先构建并记录独立审计程序，再编译候选与验收目标，执行 fresh kernel replay 和独立精确类型/证明/公理检查。
7. 重新核对源文件、依赖和审计程序未改变，最后输出 `result.json`，记录 base、候选、全部语义依赖、工具链、审计程序哈希和六个确切验收目标。

`--preflight-only` 只检查源码与依赖策略，不接受 Lean 证明，也不输出成功验收报告。

## 负向检查

```sh
python3 -m unittest discover -s scripts -p 'test_*.py' -v
```

策略测试包含原有边界回归，新增 HIR 模块遮蔽、HIR 提交/仓库替换、EVM fork 替换，以及允许实现层分析算法正常改动的检查。

`check_proof_rejections.py` 在真实 Lean 环境中检查：正常证明通过；额外 `False` 前提、弱观察器、自定义 oracle、公理检查辅助函数遮蔽、名称比较实例替换都被拒绝。独立审计还要拒绝能成功展开的假目标、仅 IR 正确而实际执行定理为 `True` 的目标、计算旁路 IR 的函数、错误的输出字段投影，以及跳过内联检查的命令扩展。每例使用独立临时源文件。

## GitHub 与信任边界

本仓库的 `Verify decompiler candidate` 工作流由 `workflow_dispatch` 启动，只接受实现仓库的精确提交。工作流运行的 base 提交就是该次批准版本，候选依赖必须与之匹配。工作流只读、不保留 checkout 凭据，不向候选提供跨仓库写入 token。

该工作流没有自动配置实现仓库的必需状态检查、分支保护或可信状态发布服务。管理员仍需控制 EVM/HIR/base 的升级权限和最终验收来源。实现自己的绿色 CI 不能代替独立批准。

`leanchecker` 是新的内核复查，不是另一套独立证明内核，也不是宿主机沙箱。本程序不隔离任意敌对 Lean 元程序；token 策略也不是完整的安全分析。未审查候选应在一次性、无特权且没有生产凭据的环境运行。

Lean 内核和固定工具链、批准的标准公理、EVM 参考模型、固定 HIR 含义及可信验收环境，仍然是明确的假设。分仓的作用是让这些依赖与普通实现变更分开审查，不是凭仓库数量消除信任假设。

> Historical record: this documents the preceding call-window compatibility proposal.
> The current four-repository migration supersedes its whole-closure package boundary;
> see [FourRepositoryBoundary.md](FourRepositoryBoundary.md).

# call-memory-windows 兼容迁移

## 来源与升级原因

原始提取基于上游 `7a1d9233a129e3e1e245044999bb71656a123145`，此前验收固定的
base 提交为 `7981f0fc8b22dae8444665e783d025f0c547679b`；其合并提交
`e61dca86ab4c8fc5a052817b32b2b9575b56e117` 的源码树与该固定提交相同。
本次将提取基线推进到上游
[`80c9adde9302d768e3d2cb47caa1c344a5362c1b`](https://github.com/evm-abstract-lab/lean-evm-decompiler/commit/80c9adde9302d768e3d2cb47caa1c344a5362c1b)，
该提交合入了 [call-memory-windows #15](https://github.com/evm-abstract-lab/lean-evm-decompiler/pull/15)。

上游改变了已受 base 保护的 IR 内部状态、调用内存证书和执行证明。因此需要单独的
base 升级与精确依赖提交，不能在实现仓库的兼容导入文件中恢复第二份语义定义，
也不能把普通实现 PR 的合并冲突直接解释为升级规范的授权。

此次迁移保留上游源码正文，仅把 `import Decompiler.` 改成
`import DecompilerBase.`。完整本地导入闭包由 47 个模块增加到 48 个；没有移出模块。
`provenance.json` 与 `scripts/check_extraction.py` 同时记录新的基线和模块数量。
其中 `semantic_body_changes: []` 表示相对于本次新的上游基线未修改源码正文，
并不表示相对于旧 base 没有改变 IR 实现。
包版本号保持 `0.1.0`；实现和验收环境仍按完整 Git 提交固定版本。

## 精确文件范围

以下路径均相对于 `DecompilerBase/`：

| 文件 | 上游变化 |
| --- | --- |
| `IR/Activation.lean` | 保存调用者内存绑定及有效性证据，在立即返回和子调用恢复时保留可证明未覆盖的内存单元。 |
| `IR/Evaluate.lean` | 从 `Activation` 搬入原有 `Instruction.message`，使调用内存证明能够复用它。 |
| `IR/ValueShape.lean` | 增加输入/输出窗口、窗口不相交判定，以及调用窗口的证书字段。 |
| `IR/ValueTransfer.lean` | 调用之后只保留输出窗口之外的已知内存单元，并生成调用窗口规则。 |
| `Memory/ValueFlow.lean` | 合并和核对窗口事实，让内存活跃性分析区分调用的输入窗口与输出窗口。 |
| `Proof/ValueCells.lean` | 增加返回片段写入后，窗口外内存单元仍有效的证明。 |
| `Proof/ValueStack.lean` | 调用结果证据接收已验证的内存单元集合，而不固定使用空集合。 |
| `Proof/CallMemory.lean`（新增） | 证明立即返回、输出窗口索引及恢复内存时使用的单元证据与实际调用语义一致。 |

其余 40 个原有闭包模块以及两个搬移的 `Pass` 声明保持原样。
迁移没有额外重构、重写上游证明或增加公理。

## 保持不变的契约与验收边界

本次不修改以下文件或其定义：

- `DecompilerBase/Contract.lean` 中的 `Correct`、`CertifiedDecompiler` 和优化组合接口。
- `DecompilerBase/Semantics.lean` 中的 `SoundFor`、`Behaves` 的调用关系、`Allows` 及三个原有保证字段。
- `DecompilerBase/Observation.lean` 中的 `Behaves`、`fullTrace` 和有限轨迹定义。
- `DecompilerBase/Osaka.lean` 与 `DecompilerBase/Invocation.lean` 中的参考适配层及入口状态。
- `DecompilerBase/Pass.lean` 的保持性接口与组合证明。
- Lean `4.33.0`、EVM 模型与 Batteries 的精确依赖提交，以及 `lakefile.toml` 和依赖清单。
- 固定的 `verification/Acceptance.lean`、独立 `VerificationAudit.lean`、公理允许列表和候选验收政策。

最终仍要求实际反编译函数对任意字节串满足 `SoundFor fullTrace`：源字节码绑定和
准入、约定入口状态下全部有限状态轨迹的双向等价，以及原定义覆盖的正常帧内后继。
调用窗口不会缩减观察范围或增加字节码合法性前提。

这些顶层定义的文字不变，并不单独构成“新旧所有 IR 内部表示都等价”的跨版本定理。
本次更新确实改变了它们所依赖的部分 IR 实现和证书类型。升级后的实际反编译器
必须重新完成相对于固定 Osaka 参考模型的证明与独立验收；旧 base 提交仍保持冻结。
旧版和新版的正确性证明以同一固定 EVM 行为为参照，因此可以组合推出对应反编译
结果的观测等价。这是两份正确性保证的组合推论，并非已内核检查的任意 IR 跨版本映射。

## 验证

在本仓库运行：

```sh
python3 scripts/check_extraction.py
python3 scripts/check_extraction.py --upstream /path/to/upstream-at-80c9adde
lake build
lake env leanchecker --fresh DecompilerBase
python3 -m unittest discover -s scripts -p 'test_*.py' -v
```

实现仓库随后固定本次批准的 base 提交，保留新增模块的兼容导入，并重新运行其
构建、调用窗口回归和完整 soundness 验收。这里不放宽 GitHub 权限、可信状态来源
或发布产物与被证明函数绑定的要求。

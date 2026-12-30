# Structured message contract

This is the base side of [the structured language](https://github.com/evm-abstract-lab/lean-evm-lang).

The pinned codec uses `if` and optional `else` in canonical files.
Only a unit-valued false arm is implicit. A file using the retired
inverse guard must be regenerated or checked with the original revision.
The syntax change preserves the branch constructor, its evaluation order
and the observations required by this base.

The language and HIR have independent interpreters. This package fixes the
relation to the pinned Osaka semantics. No particular recovery algorithm
or decompiler checkout is required.

## Check the proofs

Use the repository toolchain and exact Lake pins.

```sh
lake build DecompilerBase decompiler-proof-audit
lake test
lake env leanchecker --fresh StructuredAudit
python3 scripts/check_extraction.py
python3 scripts/test_verification_policy.py
```

The test target imports only trusted modules. It audits the transitive
axioms of 42 fixed proof targets, including the examples and negative tests.
It fails on anything outside `propext`, `Classical.choice` and `Quot.sound`.
Fresh replay rechecks imported and local constants. The separate candidate gate checks six
fixed statements. In addition to the three HIR and executor targets, it checks
`formal_text` for production, `formal_wire` for JSON and `high_command` for
both exact CLI projections. These refer to the same document.

## What a successful delivery proves

All names here are in `DecompilerBase.Structured`. The public contract
quantifies over the exact source bytes, the complete actual file and every
`Decompiler.Invocation`. The invocation supplies an account map, accrued
substate, full message environment and arbitrary natural entry gas. At the
top level, the language interpreter supplies only the document's explicit
code data to code introspection. It never interprets top-level source bytes.
External calls can execute external or reentrant bytecode under the pinned
model. The contract concerns a message and its nested interactions, without
any transaction settlement theorem.

| Result | Meaning |
| --- | --- |
| `check_sound` | Checking an exact source, output and proof-carrying evidence establishes `Correct`. |
| `decompile_sound` | For any producer, a successful checked delivery establishes `FinalTextCorrect src out.text`, exact projections and a matching accepted candidate. |
| `actual_output_sound` | A different public entry must prove its actual returned object agrees with the checked entry. |
| `deliver_sound` | The existing certified HIR survives every branch of high-level delivery, including a diagnostic. |
| `hir_text_sound` | Every visible event prefix and complete outcome agrees in both directions with the projection of the admitted HIR's full traces. |
| `FinalTextCorrect.specialize` | Restricting the general result requires an explicit, inhabited precondition. |

The kernel checks `Certificate` before the binding check can be used
in a proof. Its local obligations are a relation between EVM and language
states, a related start for every invocation, and an alignment at each
related pair. Either both states terminate, or both advance by positive,
finite numbers of transitions, emit identical ordered events and reach
another related pair. A relation that never relates the two entries or
keeps matching zero steps cannot meet these obligations.

`Aligned.cofinal` proves that both sides reach a common cut beyond any
finite requested step count unless both have finished. Determinism and
prefix comparison then give `Aligned.equivalent`. This yields progress,
equality of every event prefix and complete trace, infinite execution
equivalence, the exact finite histories after which silent divergence is
possible, and equality of all infinite event streams. It excludes an
extra loop or a reachable operation with an unmet precondition, even if
successful return values would agree. No bounded test run is used as a
proof of any of these properties.

The observation function lives in the pinned language's `Events.lean`.
It records repeated and failed storage accesses, gas reads, logs, destruction,
attempts to call or create, child entry, resume, refunds and raw frame
outcomes. The before/after worlds carry account state and accrued substate.
The high result is exact for these observations. Intermediate PC and stack
are retained separately by the HIR full-state guarantee.
`reference_step`, `source_path` and `recover_path` connect the deterministic
projection to the original relational semantics. `nested_reference` checks
the nested evaluator against the Osaka adapter including final PUSH padding.

## Concrete kernel-checked examples

The following pair has the same default reading.

```rust
return evm.keccak256(bytes.zeros(32))
```

| Source | Formal fee attribute | Theorem |
| --- | --- | --- |
| `60205f205f5260205ff3` | `@gas(3, 2, 39, 2, 3, 3, 2, 0)` | `Witness.hashCorrect` |
| `5f5060205f205f5260205ff3` | `@gas(2, 2, 3, 2, 39, 2, 3, 3, 2, 0)` | `Witness.chargedHashCorrect` |

The examples use a fixed 39-gas checkpoint for a known 32-byte hash over
fresh memory. The language guide also exercises the dynamic memory rule.
Both certificates apply below, at and above the ordinary 54/58 gas
thresholds and include precompile dispatch. `Witness.sameReading` proves
the equality of the visible calculations, and `Witness.rejectsTampering`
rejects a changed charge schedule, changed argument or changed input
using the original evidence. The proof treats Keccak as the same opaque
function on both sides. It assumes no collision property and does not verify
the compiled implementation of that function.

For `5f5400`, the separate `StorageWitness.correct` establishes the
contract for this complete text (without a trailing LF).

```text
evm-lang osaka message evm64
@gas(2) evm.sload(0);
stop
```

The example covers gas exhaustion before the access, failure during
the attempted read, cold or warm success, arbitrary world state and
precompile dispatch. A discarded value still produces a storage event.

## Separate evidence and limitations

Formal and reading spans are bound to one parsed document.
`Navigation.Physical` checks actual instruction boundaries, HIR templates
and byte ranges. `Navigation.reachable_site` proves the coverage obligation
for a supplied conservative main-region certificate. A structural link
alone does not establish a data dependence, minimal slice or precise
per-expression resource origin. Recovery, finer origin witnesses and
serialized transport/UI integration belong to the later implementation.

An arbitrary well-typed text can still fail a strict byte precondition,
diverge or disagree with a source. To get a verified output, a producer
must supply the local proof for that exact pair. There is no general
automatic equivalence decision procedure here. Kernel results are relative
to the pinned model, toolchain and permitted axioms. They do not prove the
native compiler, host file I/O, or a website correct.

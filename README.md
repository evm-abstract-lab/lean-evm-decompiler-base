# Lean EVM Decompiler Base

The independently versioned correctness contract for
[`lean-evm-decompiler`](https://github.com/evm-abstract-lab/lean-evm-decompiler).
The intermediate representation is maintained in
[`lean-evm-ir`](https://github.com/evm-abstract-lab/lean-evm-ir). The reference EVM
model is pinned to the organization fork
[`evm-semantics`](https://github.com/evm-abstract-lab/evm-semantics), retaining
upstream commit `2f8714d6ba960a3de67720019b54513f5bc1a2e3` from
[`powdr-labs/evm-semantics`](https://github.com/powdr-labs/evm-semantics).

This package defines what a correct decompiler must establish. It does not
contain the decompiler's abstract interpreter, memory plans, worklists, reports,
or optimized memory executor. No additional Core IR language is introduced.

## Structured message language

See [the structured soundness contract](STRUCTURED.md) for the proofs,
scope, independent checks and runnable examples of version 3. Gas rules
are attached to expression occurrences. The default reading and formal
file come from the same checked document. This upgrade preserves the earlier
HIR and closed-text contracts.

## Repository boundaries

| Repository | Responsibility |
| --- | --- |
| `evm-semantics` | Pinned external EVM reference model. |
| `lean-evm-lang` | Independent high-level syntax, type checking, parsing, printing and execution. |
| `lean-evm-ir` | Existing structured IR syntax, source admission, and reference execution. |
| `lean-evm-decompiler-base` | Source-to-IR correctness, fixed observations, and independent acceptance. |
| `lean-evm-decompiler` | Recovery, analysis, optimization, optimized execution, and proofs. |

The IR library may reuse EVM types. The base depends on the IR and EVM model.
Neither the IR nor base imports the concrete decompiler implementation.
Ordinary improvements to analysis precision change the implementation and its
proofs. Changing the language's meaning or the correctness requirement is an
explicit, separately reviewed semantic version change.

## Fixed contract

[Contract.lean](DecompilerBase/Contract.lean) defines:

```lean
def Correct (compile : ByteArray → Decompiler.HIR.Program) : Prop :=
  ∀ source, Decompiler.HIR.SoundFor Decompiler.fullTrace source (compile source)
```

[Semantics.lean](DecompilerBase/Semantics.lean) retains all three original
`SoundFor` obligations:

1. **Admission and source identity:** the fixed HIR `prepare` accepts the output,
   whose runtime bytes are exactly the input bytes.
2. **Behavior:** every modeled `Invocation` has exactly the same finite complete
   EVM-state traces in both directions, including finite prefixes.
3. **Control flow:** every reachable normal in-frame transition satisfying the
   original running-state and call-depth conditions has its successor in the
   active IR body's successor set.

There is no bytecode-validity premise, implementation-selected observer, or
additional precondition on the public default entry. The Osaka reference
adapter, invocation scope, and final-PUSH handling are preserved.

`Decompiler.HIR.Pass` is the reference-language pass interface. An implementation
may use its own enriched output and optimizer representation, but the actual
returned `.toHIR` field must establish this fixed contract. Its original
optimized `Decompiler.Pass` remains in the implementation package.

## Actual optimized execution is checked too

The implementation can extend the fixed HIR program with analysis reports and
optimized memory data. Those fields do not redefine the language semantics.

[Execution.lean](DecompilerBase/Execution.lean) fixes finite execution traces
from a supplied transition function, halt test, and full-state observation.
[The acceptance template](verification/Acceptance.lean) explicitly binds them to
the actual implementation's `Activation.step`, `Activation.done`,
`Activation.observe`, and the machine started from its actual decompilation.
The auditor also checks the raw declaration of `Program.toHIR`: it must be the
stored first HIR field, not a computed alternate program or a sidecar field.

The three required targets are:

- `all_modes`: actual output HIR correctness for every bytecode, verified
  implementation pass sequence, recovery strategy, and memory-context budget;
- `default_entry`: unconditional correctness of the concrete default entry;
- `actual_execution`: the actual `prepare` succeeds with that same machine,
  its runtime bytes equal the source, and its initial observation and every
  finite execution trace equal the fixed HIR reference execution.

The last target does not trust an editable implementation-side `Allows`
definition and cannot become vacuous by rejecting every program.

## Reviewed migration

The previous base extracted the whole 48-module semantic dependency closure.
That also froze analysis and optimized execution details. This version separates
those responsibilities while preserving the source-to-output guarantee.

See [FourRepositoryBoundary.md](FourRepositoryBoundary.md) for the changed type
boundary, the explicit old/new contract equivalence proof, and ownership.
The original extraction record is archived under `migration/`.
`provenance.json` records protected base files and exact semantic compatibility
shims. The IR package separately records the provenance of its language modules.

```sh
python3 scripts/check_extraction.py
python3 -m unittest discover -s scripts -p 'test_*.py' -v
lake build DecompilerBase decompiler-proof-audit
lake env leanchecker --fresh DecompilerBase
```

The source checker verifies ownership, protected source hashes, and that source
observations and the Osaka adapter remain unchanged apart from imports. It is
not a substitute for the Lean migration proof or independent acceptance.

## Pins and independent verification

The toolchain remains `leanprover/lean4:v4.33.0`; the external EVM commit remains
`2f8714d6ba960a3de67720019b54513f5bc1a2e3`; batteries remains
`4488d40d070b9700d4d5a6aa342f0d40c31b2a2d`. The approved exact HIR revision and the
complete dependency closure are recorded in the committed Lake manifest.

Run the verifier from an independently selected base commit. It reconstructs
fresh sources, checks all dependency pins and semantic module ownership, builds
a trusted auditor before candidate imports, replays the kernel, and checks the
exact three statements and their transitive axioms. See
[Verification.md](Verification.md) for commands and rejection tests.

The approved unit is the combination of **EVM model + HIR semantics + base
contract**, with its toolchain and dependencies. Keeping the contract's text
unchanged is insufficient if a referenced interpreter changes. Candidate CI
cannot decide which combination is approved.

## Scope

The proof covers logical Lean definitions, the fixed HIR field of the actual
output, and the named optimized executor's full-state traces. It does not by
itself prove native compilation, CLI parsing, printing, serialization, or a
released binary correct. Those artifact bindings are separate obligations.

Repository separation is not access control or hostile-process isolation.
Maintainers must independently control semantic upgrades and authoritative
acceptance. Lean's kernel and toolchain, the approved foundational axioms,
reference EVM model, and trusted verification environment remain assumptions.

The upstream decompiler baseline had no repository license file. This migration
adds no new license grant; source provenance remains recorded.

## Certified final text

The additional contract in `DecompilerBase.Formal.Contract` checks the complete canonical document for an Osaka message invocation. It preserves the existing HIR and optimized-execution acceptance obligations. The separately pinned [language](https://github.com/evm-abstract-lab/lean-evm-lang) interprets its own text with only entry gas, calldata, address and precompile configuration.

On successful recovery, `check_sound` relates the actual input bytes to the printed text at every gas checkpoint for every invocation. `ExactRun.complete_iff`, `prefix_iff` and `no_infinite` establish complete and partial trace equality and termination. The local steps preserve accounts, accrued effects, environment and suspended callers. The opcode check also excludes unobserved state accesses or external calls. Configured protocol precompiles at entry retain their separate frame semantics.

Version 1 accepts closed, straight-line calculations ending in an explicit
STOP, RETURN or REVERT. The checker derives each result by following the pinned
Osaka instruction semantics. It folds the bytes of constant returns and
reversions while retaining the separate gas checks of the original instructions.

| Operations | Certificate obligations |
| --- | --- |
| PUSH0–PUSH32, POP, DUP1–DUP16, SWAP1–SWAP16, PC, JUMPDEST | Complete physical instructions, valid stack access, the 1024-item capacity check and linear instruction boundaries. |
| Arithmetic from ADD through SIGNEXTEND, including SDIV, SMOD, ADDMOD, MULMOD and EXP | Exact 256-bit operations from the reference model and EXP's dynamic exponent-byte charge. |
| Comparisons and bitwise operations from LT through CLZ | Signed and unsigned cases, shift order, zero and out-of-range behavior from the pinned model. |
| MLOAD, MSTORE, MSTORE8, MSIZE | Zero-padded reads, big-endian values, and the active-memory high-water mark including read expansion. |
| KECCAK256, MCOPY | Expansion plus per-word charging. MCOPY reads the entire source snapshot before writing, including for overlapping ranges. |

Analysis rejects programs exceeding 4,096 instructions, constant nonempty
writes ending after byte 4,096, or hashes and returned slices over 4,096
bytes. Zero-size copies do not expand memory, even at a maximal offset.
Reads use the reference model's clamped physical start and zero-padding, so
large read offsets require no allocation up to the offset. The compiler
bounds do not restrict semantic gas or offset domains. Empty input, an
incomplete PUSH, trailing bytes, control transfers, storage, external calls
and other unsupported effects retain a diagnosed high-level failure and the
independently certified HIR in the public delivery.

The direct instruction-to-checkpoint mapping has its own theorem.
`check_located` ties the certificate to the supplied byte image and the
program obtained by parsing the actual text. `Located` witnesses the decoded
operation, evaluated cost, and successor for each syntax row. Its
`coverage` theorem gives one row per static program step and gap-free,
non-overlapping coverage from byte zero to the end of the image.
`Covers.physical` checks each row's opcode byte, complete immediate width,
and exclusive end bound. Static coverage does not mean every opcode executes
on a failed gas prefix or a precompile entry. Auxiliary value dependencies
and browser selections require separate validation.

The verifier additionally checks the candidate's public `Decompiler.Formal.generate` against the actual default full-trace HIR and the fixed producer. A separate kernel-audited theorem binds the source, exact text and certified/fallback status of the actual exported JSON to that entry. The previous base continues to define the old three-theorem acceptance process for candidates pinned to it.

### Expression documents and the additional acceptance target

`DecompilerBase.Formal.Expression` binds a second, optional document to
the same source. `checkExpression` parses the entire version 2 text and
normalizes its closed expression in the independent language. It compares
the result with the source-certified version 1 program, including each gas
checkpoint. `checkExpression_sound` proves that every accepted document
has an executable interpretation for every entry and satisfies `ExactRun`
for every invocation. No input HIR, lookup table or replay of bytecode is
available to the language interpreter.

For example, an expression returning `pack_bytes<uint8>((3 + 2))` can
normalize to one returning `0x05`. Dropping a charge, returning a different
byte, or switching from return to revert is rejected. This checks the
computed behavior, not the uniqueness or historical origin of an expression.

The sixth acceptance target, `expression_wire`, fixes the actual optional
field of the JSON value and the production renderer. Absence of an
expression is distinct from a failed HIR proof. The existing HIR, executor,
typed-output and version 1 wire obligations still apply. Native I/O, UI
rendering and auxiliary provenance remain integration boundaries.

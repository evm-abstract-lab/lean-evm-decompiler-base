# Lean EVM Decompiler Base

The independently versioned correctness contract for
[`lean-evm-decompiler`](https://github.com/evm-abstract-lab/lean-evm-decompiler).
The intermediate representation is maintained in
[`lean-evm-ir`](https://github.com/evm-abstract-lab/lean-evm-ir). The reference EVM
model is pinned to the organization fork
[`evm-semantics`](https://github.com/evm-abstract-lab/evm-semantics). Its Lean
4.37.1 port is based on commit `2f8714d6ba960a3de67720019b54513f5bc1a2e3` from
[`powdr-labs/evm-semantics`](https://github.com/powdr-labs/evm-semantics).

This package defines what a correct decompiler must establish. It does not
contain the decompiler's abstract interpreter, memory plans, worklists, reports,
or optimized memory executor. No additional Core IR language is introduced.

## Structured message language

See [the structured soundness contract](STRUCTURED.md) for the proofs,
scope, independent checks and runnable examples. Gas rules
are attached to expression occurrences. The default reading and formal
file come from the same checked document. The full HIR and executor contracts remain in force.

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

Three targets cover HIR and the optimized executor.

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

The toolchain is `leanprover/lean4:v4.37.1`. The [Lake manifest](lake-manifest.json)
records the exact EVM, HIR, message language and Batteries revisions. Review this
port as a base upgrade. The six acceptance statements, full-state observations
and allowed axioms (`propext`, `Classical.choice`, `Quot.sound`) remain unchanged.

Run the verifier from an independently selected base commit. It reconstructs
fresh sources, checks all dependency pins and semantic module ownership, builds
a trusted auditor before candidate imports, replays the kernel, and checks the
six exact statements and their transitive axioms. See
[Verification.md](Verification.md) for commands and rejection tests.

The approved unit is the combination of **EVM model + HIR semantics + message language + base
contract**, with its toolchain and dependencies. Keeping the contract's text
unchanged is insufficient if a referenced interpreter changes. Candidate CI
cannot decide which combination is approved.

## Scope

The proof covers logical Lean definitions, the fixed HIR field of the actual
output, the optimized executor's full-state traces and the three text targets
listed in [STRUCTURED.md](STRUCTURED.md). Native compilation, argument parsing,
file I/O, JSON serialization and browser rendering remain separate obligations.

Repository separation is not access control or hostile-process isolation.
Maintainers must independently control semantic upgrades and authoritative
acceptance. Lean's kernel and toolchain, the approved foundational axioms,
reference EVM model, and trusted verification environment remain assumptions.

The upstream decompiler baseline had no repository license file. This migration
adds no new license grant; source provenance remains recorded.

## Certified final text

The [publication contract](DecompilerBase/Formal/Contract.lean) binds the
actual generator to its full-trace HIR and checked message document. The
independent verifier checks the actual command projection and JSON fields,
including the human reading. Every successful output has one interpretation
for all message contexts. See [STRUCTURED.md](STRUCTURED.md).

The closed-path analyser constructs internal charge and exit witnesses.
They have no grammar. A recovered expression can replace a literal only
with a proof about its steps in the very same structured machine.

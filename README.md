# Lean EVM Decompiler Base

The versioned semantic contract for
[`lean-evm-decompiler`](https://github.com/evm-abstract-lab/lean-evm-decompiler).
Decompiler implementations depend on an exact commit of this package and prove
that their public entry point satisfies `DecompilerBase.Correct`.

Review entry points: [fixed contract](DecompilerBase/Contract.lean),
[semantic obligations](DecompilerBase/Semantics.lean),
[observations](DecompilerBase/Observation.lean),
[invocation states](DecompilerBase/Invocation.lean), and
[independent acceptance](Verification.md).

## What the contract requires

`DecompilerBase.Correct compile` fixes the observation function to
`Decompiler.fullTrace` and requires, for **every** input `ByteArray`:

```lean
Decompiler.SoundFor Decompiler.fullTrace source (compile source)
```

The extracted `SoundFor` has the same three fields as the source version:

1. **Admission and source identity:** `prepare` accepts the produced `Program`,
   whose runtime bytes are exactly the input bytes.
2. **Behavior:** for every `Invocation` and observation, source behavior and the
   actual IR interpreter's behavior are equivalent in both directions. With
   `fullTrace`, this covers all finite state traces, including finite prefixes.
3. **Control flow:** every reachable step satisfying the original running-state
   and call-depth conditions has its actual successor in the active IR body's
   successor set. The precise scope remains the one in `Semantics.lean`.

The reference execution is the existing Osaka model and its project adapter,
including invocation initialization and final-PUSH handling. These definitions
are part of this package. This extraction does not extend the contract to other
EVM forks or alter which invocation states it quantifies over.

`DecompilerBase/Pass.lean` contains the existing `Decompiler.Pass` interface and
`Decompiler.Pass.fold_sound` composition theorem. Implementations may provide new
passes while proving that each pass preserves this fixed contract.

## Extraction and compatibility

The current extraction baseline is upstream commit
[`80c9adde9302d768e3d2cb47caa1c344a5362c1b`](https://github.com/evm-abstract-lab/lean-evm-decompiler/tree/80c9adde9302d768e3d2cb47caa1c344a5362c1b),
which includes the call-memory-windows change. The initial extraction used
`7a1d9233a129e3e1e245044999bb71656a123145`; the separate compatibility update
changes seven extracted modules and adds `Proof.CallMemory`. See
[call-memory compatibility](CallMemoryCompatibility.md) for its scope and
the unchanged contract and verification policy.

This package contains the complete **48-module local import closure of
`Decompiler.Semantics`**. For these modules, only imports beginning with
`import Decompiler.` are rewritten to `import DecompilerBase.`; the remaining
source bytes are unchanged. The `Pass` interface and composition proof are also
moved verbatim. `provenance.json` records the original commit, paths, SHA-256
hashes, and moved declarations.

Run `python3 scripts/check_extraction.py` to verify the import-normalized source
hashes and dependency closure without network access. Add `--upstream PATH` to
also compare against a local checkout of the exact source commit.

Module paths use `DecompilerBase.*`, while existing declarations keep their
`Decompiler.*` namespaces. This lets the implementation retain import-only
compatibility modules at its former paths, without defining a second copy of
the semantic objects. Compiler-generated private declaration names naturally
reflect their new module paths.

This is a conservative file-level extraction, **not a claim that every included
line belongs to a minimal trusted computing base**. Some existing modules mix
semantic or certificate definitions with reusable analysis code:

| Included module | Reason it is retained intact in this version |
| --- | --- |
| `Word` | Concrete EVM word operations used by jump quotation share a file with abstract word-domain operations. |
| `Memory.ValueFlow` | `Certified`, its validator, `Plan`, and report types share a file with a worklist analysis and plan construction. |
| `Memory.ValueSpan`, `Memory.ValueSummary` | The imported certificate and span machinery currently shares dependencies with analysis summaries. |

Keeping these files intact avoids changing the meaning of the contract during
extraction. New implementations can use different analyses and produce the same
IR and certified `Plan` types; they need not use the bundled plan generator.
Separating the bundled generators from certificate definitions is a future,
separately reviewed base change.

Recovery, graph analysis, `Memory.Analysis`, structure recovery, concrete
optimization pipelines, the actual `decompile` function and its soundness proof,
rendering, CLI/web applications, and implementation regression suites remain in
the implementation repository. This package does not depend on that repository.

## Pinned dependencies and build

The extraction retains these versions:

| Dependency | Version |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.33.0` |
| `powdr-labs/evm-semantics` | `2f8714d6ba960a3de67720019b54513f5bc1a2e3` |
| Transitive `batteries` dependency | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` |

With `elan` installed, build using the committed toolchain and manifest:

```sh
lake build
```

An implementation should depend on a full approved Git commit of this package,
not a moving branch. The trusted acceptance process must independently choose
that commit and the permitted dependency versions.

## Trust and review boundary

An implementation's correctness proof remains in the implementation repository.
The acceptance target comes from this package and refers to the implementation's
actual public function. The contract itself does not trust the implementation's
description of what its theorem proves.

Repository separation does not itself enforce read-only access. Base changes,
toolchain updates, axiom policy changes, and changes to the trusted acceptance
process require separate review. A candidate must not be able to replace these
inputs or publish its own authoritative acceptance result.

The formal statement is about the Lean definitions and the executable `Program`
they produce. A release also needs to bind the tested source and public entry
point to the delivered artifact. Unverified runtime substitutions, external code,
and printing or serialization paths are not made correct merely by importing
this package. The Lean implementation, accepted foundational axioms, reference
EVM model, and the controlled checking/build environment remain explicit trust
assumptions.

The upstream baseline contains no repository license file. This extraction adds
no new license grant; provenance is recorded above and in `provenance.json`.

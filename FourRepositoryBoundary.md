# Four-repository semantic boundary

## Why this changes the first extraction

The first base release copied the existing semantic dependency closure. Its
`Program.memoryMode` and actual `Activation` semantics pulled memory-analysis
plans, certificates, abstract domains, and the worklist into the semantic base.
Upstream call-memory improvements consequently required a base compatibility
upgrade even though they did not change the EVM meaning of CALL.

This migration separates the existing language from its optimizer representation.
It deliberately changes package ownership and the contract's program type; it
is not an import-only extraction and does not claim that unchanged theorem text
alone establishes equivalence.

## Language and implementation objects

The IR package fixes `Decompiler.HIR.Program` with the existing four semantic
fields:

- `executable : IR.Body`;
- `layout : Region`;
- `sourceSSA : Array SSA.Line`;
- `layoutRecovered : Bool`.

Its reference machine executes the existing editable IR statements through
`IR.Runtime`. The source image supports EVM code introspection and source
admission; it does not replace the editable executable's operations. This
reuses the existing structured IR and runtime, without introducing a new Core
IR language or another lowering layer.

The implementation's `Decompiler.Program` extends that object through `toHIR`
and adds `memoryMode`, hints and reports. Its optimized `Activation`, cells,
call-window certificates, and analysis generators live in the implementation.
Mixed modules are split: concrete word operations stay with the language while
the abstract word domain stays with analysis; failure-ranking worklists also
remain outside the IR library.

## Relation to the previous contract

The new base's `Decompiler.HIR.SoundFor` has the same three obligations as the
previous optimized `Decompiler.SoundFor`: admitted exact source, bidirectional
finite observations, and reachable normal in-frame CFG coverage.

The companion implementation proves, for every enriched program, source and
observer:

```lean
Decompiler.SoundFor observe source program ↔
  Decompiler.HIR.SoundFor observe source program.toHIR
```

The proof is `Decompiler.Proof.LanguageBoundary.soundFor_iff` in the companion
implementation. It uses the existing one-step erasure theorem and trace and
reachability correspondence; it transfers the CFG obligation in both
directions. This is a formal migration proof, not an assumption that analysis
metadata can be ignored.

The independent acceptance additionally checks actual executor admission,
source identity, initial observation and full traces against the fixed HIR
meaning, with its start/step/halt/observation constants named explicitly. The
candidate's editable old `SoundFor` or `Allows` definitions are not used as the
fixed acceptance target.

## Ownership and source provenance

- Language files move to `EvmIR.*` in the independent HIR repository.
- Only source observations, the Osaka adapter, HIR correctness/pass contracts,
  runtime trace acceptance, and proof-audit support remain in the base.
- Optimized execution and analysis modules return to implementation ownership.
- Legacy paths for whole moved language modules and source observation/adapters
  remain single-line imports. Paths containing implementation declarations,
  such as the enriched Program and abstract word analysis, are editable again.

`provenance.json` is schema 2 and explicitly records this ownership change. The
schema-1 whole-closure record remains at `migration/legacy-extraction.json`.
The base checker still confirms unchanged source observations and Osaka
adapter bodies against upstream `80c9adde9302d768e3d2cb47caa1c344a5362c1b`.
The language repository has its own extraction and behavior checks.

## Version and review policy

The original repository split used the organization fork of
`powdr-labs/evm-semantics` at `2f8714d6ba960a3de67720019b54513f5bc1a2e3`
with Lean 4.33.0. The later Lean 4.37.1 port requires independent review of
the toolchain and the full dependency set in [lake-manifest.json](lake-manifest.json).

Review the HIR change first, then the base dependency/contract migration, then
the implementation integration. Exact commit pins make the proposed combination
reviewable before merging any default branch.

After this migration ordinary analysis, call-window precision, budgets, and
cache changes should affect implementation/proofs only. A genuinely new IR
construct or changed meaning requires HIR review; changed observation or
correctness requirements require base review. The complete semantic dependency
combination must remain independently approved.

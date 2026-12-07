# Semantic base maintenance

This repository owns the versioned soundness contract used to accept decompiler
implementations. The fixed high-level IR syntax and reference semantics belong
to `evm-abstract-lab/lean-evm-ir`. Analysis, optimized execution, and their proofs
belong in `evm-abstract-lab/lean-evm-decompiler`.

- Preserve `SoundFor` admission/source identity, exact finite full-state trace
  equivalence, and its existing reachable normal in-frame successor coverage.
- Do not weaken observations, input quantifiers, reference execution, IR
  execution, or axiom checks to make a candidate implementation pass.
- Treat semantic definitions, dependency/toolchain pins, and verification policy
  changes as explicit base upgrades, with the changed guarantee explained in
  the PR. A normal algorithm improvement is not a base upgrade.
- The fixed contract is `Decompiler.HIR.SoundFor`; `DecompilerBase.Correct`
  quantifies over the fixed `Decompiler.HIR.Program`. Never import the
  implementation package or its optimized executor into this base.
- Keep the actual output projection and actual executor admission/start/step/
  halt/observation constants explicitly bound in the independent acceptance
  template and prebuilt auditor. Do not substitute candidate-selected predicates.
- Pin HIR, the organization EVM fork, transitive dependencies, and the toolchain
  together. Run `scripts/check_extraction.py` before proposing changes; it now
  checks the reviewed four-repository ownership boundary. The historical whole
  dependency extraction is archived under `migration/`.
- Run the base build and the relevant proof/policy checks. State which results
  were actually executed, and never describe repository separation as proof of
  GitHub permission enforcement or hostile-process isolation.

These instructions document the maintenance policy. Access control and the
selection of the approved base revision must be enforced by the maintainer's
independent verification environment.

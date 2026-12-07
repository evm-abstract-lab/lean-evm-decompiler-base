# Semantic base maintenance

This repository owns the versioned soundness contract used to accept decompiler
implementations. Analysis and optimizer work normally belongs in
`evm-abstract-lab/lean-evm-decompiler`.

- Preserve `SoundFor` admission/source identity, exact finite full-state trace
  equivalence, and its existing reachable normal in-frame successor coverage.
- Do not weaken observations, input quantifiers, reference execution, IR
  execution, or axiom checks to make a candidate implementation pass.
- Treat semantic definitions, dependency/toolchain pins, and verification policy
  changes as explicit base upgrades, with the changed guarantee explained in
  the PR. A normal algorithm improvement is not a base upgrade.
- Declaration namespaces remain `Decompiler.*`; module paths are
  `DecompilerBase.*`. Never import the implementation package into this base.
- For the initial extraction, keep moved bodies unchanged apart from the
  recorded import-prefix transformation. Run `scripts/check_extraction.py`
  before proposing changes and explain any intentional provenance migration.
- Run the base build and the relevant proof/policy checks. State which results
  were actually executed, and never describe repository separation as proof of
  GitHub permission enforcement or hostile-process isolation.

These instructions document the maintenance policy. Access control and the
selection of the approved base revision must be enforced by the maintainer's
independent verification environment.

import DecompilerBase
import EvmLang.Tools
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Standalone audit of the trusted structured contract and the literal
certificates. No implementation module is loaded. Production functions are checked
separately by the independent acceptance template.
-/
open DecompilerBase.Structured EvmLang.High
open Lean Elab Command

private def auditStructured (name : Name) : CommandElabM Unit := do
  let _ ← getConstInfo name
  let axioms ← collectAxioms name
  unless axioms.all (fun n => [`propext, `Classical.choice, `Quot.sound].contains n) do
    throwError "Unapproved dependencies of {name}: {axioms}"
  logInfo m!"{name}   {axioms}"

run_cmd do
  for target in [
      ``roundtrip, ``exact_replay, ``Document.preview_exact, ``charge_world,
      ``pure_signature, ``pureValues_typed, ``PackedLayout.expansion,
      ``Abi.decode_exact, ``withField_expansion, ``dispatchPrecompile_eq,
      ``reference_step, ``source_path, ``recover_path, ``nested_reference,
      ``Aligned.cofinal, ``Aligned.equivalent, ``Certificate.correct,
      ``generator_sound, ``check_sound, ``check_replay, ``publish_sound,
      ``DecompilerBase.Structured.decompile_sound,
      ``actual_output_sound, ``deliver_sound, ``hir_text_sound,
      ``FinalTextCorrect.specialize,
      ``Navigation.reachable_site, ``Navigation.reverse_iff,
      ``Witness.lift_finite, ``Witness.computation_finite, ``Witness.accepts_sound,
      ``Witness.stop, ``Witness.chargedStop, ``Witness.distinguish,
      ``Witness.hashCorrect, ``Witness.chargedHashCorrect, ``Witness.sameReading,
      ``Witness.acceptsHash, ``Witness.publishesHash, ``Witness.rejectsTampering,
      ``StorageWitness.finite, ``StorageWitness.correct] do
    auditStructured target

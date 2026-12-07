import EvmIR.Semantics
import DecompilerBase.Observation

namespace Decompiler.HIR

open EvmSemantics EVM

/-- The fixed source-to-IR contract. The IR language and reference execution
    belong to `lean_evm_ir`; this package determines how they must correspond
    to the pinned source model. All three original obligations are retained. -/
structure SoundFor {α : Type} (observe : List State → Option α)
    (source : ByteArray) (program : Program) : Prop where
  installed : ∃ m, prepare program = some m ∧ m.runtime = source
  behavior : ∀ entry out, Behaves source entry observe out ↔ Allows program entry observe out
  controlFlow : ∀ m, prepare program = some m → ∀ entry r, (m.start entry).Reaches r →
    r.halt = .Running → r.step.halt = .Running → r.callers.length = r.step.callers.length →
    r.step.pc.toNat ∈ r.active.successors r.pc

end Decompiler.HIR

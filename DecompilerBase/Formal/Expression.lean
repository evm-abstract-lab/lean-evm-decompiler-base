import DecompilerBase.Formal.Contract
import EvmLang.ExpressionText

namespace DecompilerBase.Formal
open Decompiler

/-- The submitted text itself must parse and have independent semantics.
    No source bytecode, mapping or HIR is an input to the document interpreter. -/
def ExpressionTextCorrect (source : ByteArray) (text : String) : Prop :=
  ∃ d p, EvmLang.Pure.parseWhole text = some d ∧ d.lower = some p ∧
    (∀ entry, d.run entry = some (p.run entry)) ∧
    ∀ inv : Invocation, ExactRun (inv.start source) (p.run (entryOf inv))

/-- Accept different presentations of a computation only when the ENTIRE
    normalized program agrees, including every charge and the exit kind. -/
def checkExpression (source : ByteArray) (text : String) : Bool :=
  match produce source, EvmLang.Pure.normalize text with
  | .ok out, some normalized => decide (normalized = out.text)
  | _, _ => false

theorem checkExpression_sound {source : ByteArray} {text : String}
    (ok : checkExpression source text = true) : ExpressionTextCorrect source text := by
  unfold checkExpression at ok
  split at ok
  · rename_i out normalized produced normalizedOk
    have same := of_decide_eq_true ok
    subst normalized
    obtain ⟨d, p, parsed, lowered, reparse, runs⟩ :=
      EvmLang.Pure.normalize_sound normalizedOk
    obtain ⟨q, original, exactRun⟩ := check_sound (produced_checked produced)
    have eq := Option.some.inj (reparse.symm.trans original)
    subst q
    exact ⟨d, p, parsed, lowered, runs, exactRun⟩
  · contradiction

/-- The production field is optional. Absence is explicit; whenever present
    it is exactly the checked document, not a second unverified rendering. -/
def ExpressionWireCorrect (render : ByteArray → Option String)
    (emit : ByteArray → Lean.Json) : Prop :=
  ∀ src, (emit src).getObjValD "expressionText" = Lean.toJson (render src) ∧
    ∀ text, render src = some text → checkExpression src text = true ∧
      ExpressionTextCorrect src text

end DecompilerBase.Formal

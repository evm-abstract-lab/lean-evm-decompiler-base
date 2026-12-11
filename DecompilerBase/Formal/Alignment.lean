import DecompilerBase.Observation
import EvmLang.Machine

/-!
Local evidence for structured message programs. A witness can match many
physical operations to one computation or split one operation into many
administrative transitions. Neither side may idle forever while the other
side progresses. The two systems, entry states and event alphabet are fixed
here, not selected by a generator.
-/
namespace DecompilerBase.Structured
open Decompiler EvmSemantics EVM EvmLang.High

structure System (α : Type) where
  done : α → Bool
  step : α → Option (α × List Event)
  final : ∀ {x}, done x = true → step x = none

variable {α β : Type}

inductive Steps (s : System α) : Nat → α → List Event → α → Prop where
  | nil (x) : Steps s 0 x [] x
  | cons {n x y z a b} (step : s.step x = some (y,a)) (tail : Steps s n y b z) :
      Steps s (n+1) x (a ++ b) z

theorem Steps.one {s : System α} {x y es} (h : s.step x = some (y,es)) :
    Steps s 1 x es y := by simpa using Steps.cons h (.nil y)

def reference : System State where
  done := State.isDone
  step s := if s.isDone then none else some (Osaka.next s, observe s (Osaka.next s))
  final h := by simp [h]

def language (d : Document) : System Machine where
  done := Machine.done
  step := d.step
  final := Document.halted

def input (inv : Invocation) : Input :=
  ⟨inv.environment,inv.accounts,inv.substate,inv.gas⟩

def Segment (s : System α) (x : α) (es : List Event) (y : α) : Prop :=
  ∃ n, Steps s (n+1) x es y

/-- At each cut the proof supplies a finite nonempty chunk on each side
    with the very same ordered events, or two final states. -/
def Aligned (s : System α) (t : System β) (rel : α → β → Prop) : Prop :=
  ∀ x y, rel x y →
    (s.done x = true ∧ t.done y = true) ∨
    ∃ es x' y', Segment s x es x' ∧ Segment t y es y' ∧ rel x' y'

structure Certificate (source : ByteArray) (d : Document) where
  rel : State → Machine → Prop
  starts : ∀ inv : Invocation, rel (inv.start source) (d.start (input inv))
  aligned : Aligned reference (language d) rel

/-- Useful for finite straight-line summaries. The general interface also
    allows cyclic alignments with infinitely many cuts. -/
def FiniteProof (source : ByteArray) (d : Document) : Prop :=
  ∀ inv : Invocation, ∃ es x y,
    Segment reference (inv.start source) es x ∧ Segment (language d) (d.start (input inv)) es y ∧
    x.isDone = true ∧ y.done = true

def ofFinite {source d} (proof : FiniteProof source d) : Certificate source d where
  rel x y := (x.isDone = true ∧ y.done = true) ∨
    ∃ inv : Invocation, x = inv.start source ∧ y = d.start (input inv)
  starts inv := .inr ⟨inv,rfl,rfl⟩
  aligned := by
    rintro x y (halted | ⟨inv,rfl,rfl⟩)
    · exact .inl halted
    obtain ⟨es,u,v,a,b,h⟩ := proof inv
    exact .inr ⟨es,u,v,a,b,.inl h⟩

end DecompilerBase.Structured

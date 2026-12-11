import DecompilerBase.Observation
import EvmSemantics.EVM.StepDeterminism
import EvmLang

namespace DecompilerBase.Formal

open Decompiler EvmSemantics EVM

def entryOf (inv : Invocation) : EvmLang.Entry :=
  ⟨inv.environment.precompileConfig, inv.environment.codeAddr, inv.environment.calldata, inv.gas⟩

def mark (s : State) : EvmLang.Mark := ⟨s.gasAvailable,s.halt,s.hReturn⟩

/-- This first language fragment has no storage, logs, calls or other world
    events. Check the attempted opcode too: an idempotent write or a failed
    access cannot disappear merely because the before/after worlds agree. -/
def localOp : Operation → Bool
  | .Push _ | .Dup _ | .Swap _ | .StopArith _ | .CompBit _ | .Keccak .KECCAK256
  | .StackMemFlow .POP | .StackMemFlow .MLOAD | .StackMemFlow .MSTORE
  | .StackMemFlow .MSTORE8 | .StackMemFlow .MSIZE | .StackMemFlow .MCOPY
  | .StackMemFlow .PC | .StackMemFlow .JUMPDEST | .System .RETURN | .System .REVERT => true
  | _ => false

def noInteraction (s : State) : Bool :=
  Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig s.fork s.executionEnv.codeAddr ||
  s.decodedOp.any localOp

structure SameWorld (before after : State) : Prop where
  accounts : after.accountMap = before.accountMap
  accrued : after.substate = before.substate
  environment : after.executionEnv = before.executionEnv
  callers : after.callStack = before.callStack

/-- Match each actual checkpoint, including the whole failure prefix, to
    the high interpreter's ordered observations. The final state must halt. -/
inductive ExactRun : State → List EvmLang.Mark → Prop where
  | done {s} (halted : s.isDone = true) : ExactRun s []
  | next {s tail} (live : s.isDone = false) (quiet : noInteraction s = true)
      (world : SameWorld s (Osaka.next s)) (rest : ExactRun (Osaka.next s) tail) :
      ExactRun s (mark (Osaka.next s)::tail)

theorem ExactRun.cons {s t : State} {tail : List EvmLang.Mark} {m : EvmLang.Mark}
    (live : s.isDone = false) (quiet : noInteraction s = true) (step : Osaka.next s = t)
    (world : SameWorld s t) (observed : mark t = m) (rest : ExactRun t tail) : ExactRun s (m::tail) := by
  subst t; subst m
  exact .next live quiet world rest

private theorem next_eq_of_step {s t : State} (h : Osaka.Step s t) : Osaka.next s = t := by
  obtain ⟨u,step,rfl⟩ := h
  exact congrArg (Osaka.padFinalPush s) (EVM.step_complete step)

private theorem step_of_live {s : State} (h : s.isDone = false) : Osaka.Step s (Osaka.next s) :=
  ⟨_, EVM.stepF_sound s (by simp [h]), rfl⟩

inductive Complete : State → List EvmLang.Mark → Prop where
  | done {s} (halted : s.isDone = true) : Complete s []
  | next {s t tail} (live : s.isDone = false) (step : Osaka.Step s t) (rest : Complete t tail) :
    Complete s (mark t::tail)

theorem ExactRun.complete_iff {s trace} (h : ExactRun s trace) (out : List EvmLang.Mark) :
    Complete s out ↔ out = trace := by
  induction h generalizing out with
  | done halted =>
    constructor
    · intro run
      cases run with
      | done => rfl
      | next live _ _ => simp_all
    · rintro rfl; exact .done halted
  | next live _ _ _ ih =>
    constructor
    · intro run
      cases run with
      | done ended => simp_all
      | next _ step rest =>
        rw [← next_eq_of_step step] at rest ⊢
        rw [(ih _).mp rest]
    · rintro rfl
      exact .next live (step_of_live live) ((ih _).mpr rfl)

/-- All finite relational prefixes, including the empty prefix at entry. -/
inductive Prefix : State → List EvmLang.Mark → Prop where
  | nil {s} : Prefix s []
  | next {s t tail} (live : s.isDone = false) (step : Osaka.Step s t) (rest : Prefix t tail) :
      Prefix s (mark t::tail)

theorem ExactRun.prefix_iff {s trace} (h : ExactRun s trace) (out : List EvmLang.Mark) :
    Prefix s out ↔ ∃ rest, out ++ rest = trace := by
  induction h generalizing out with
  | done halted =>
    constructor
    · intro path
      cases path with
      | nil => exact ⟨[],rfl⟩
      | next live _ _ => simp_all
    · rintro ⟨rest,eq⟩
      obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp eq
      exact .nil
  | next live _ _ _ ih =>
    constructor
    · intro path
      cases path with
      | nil => exact ⟨_,rfl⟩
      | next _ step rest =>
        rw [← next_eq_of_step step] at rest ⊢
        obtain ⟨more,eq⟩ := (ih _).mp rest
        exact ⟨more,congrArg (_ :: ·) eq⟩
    · rintro ⟨more,eq⟩
      cases out with
      | nil => exact .nil
      | cons a rest =>
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        exact .next live (step_of_live live) ((ih _).mpr ⟨more,tail⟩)

/-- A certified run excludes an infinite internal computation even when it
    charges zero. Every nonterminal point on it admits a reference step. -/
theorem ExactRun.no_infinite {s trace} (h : ExactRun s trace) (states : Nat → State)
    (start : states 0 = s)
    (always : ∀ i, (states i).isDone = false ∧ Osaka.Step (states i) (states (i+1))) : False := by
  induction h generalizing states with
  | done halted =>
    have first := (always 0).1
    simp_all
  | next _ _ _ _ ih =>
    apply ih (fun i => states (i+1))
    · simpa [start] using (next_eq_of_step (always 0).2).symm
    · intro i; exact always (i+1)

def FinalTextCorrect (source : ByteArray) (text : String) : Prop :=
  ∃ program, EvmLang.parseWhole text = some program ∧
    ∀ inv : Invocation, ExactRun (inv.start source) (program.run (entryOf inv))

end DecompilerBase.Formal

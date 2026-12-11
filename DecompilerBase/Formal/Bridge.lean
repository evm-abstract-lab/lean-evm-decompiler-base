import DecompilerBase.Formal.Structured

/-!
Connect the prefix semantics of the structured language to the original
relational bytecode specification AND to the existing HIR contract. Replaying
a high program itself needs neither a bytecode interpreter for the top frame
nor HIR. They appear only on the verification side of this bridge.
-/
namespace DecompilerBase.Structured
open EvmSemantics EVM EvmLang.High Decompiler

def eventsFrom : State → List State → List Event
  | _, [] => []
  | x, y::ys => observe x y ++ eventsFrom y ys

def lastState : State → List State → State
  | x, [] => x
  | _, y::ys => lastState y ys

theorem source_live {x y : State} (edge : Osaka.Step x y) : x.isDone = false := by
  obtain ⟨z,step,_⟩ := edge
  cases ht : x.halt with
  | Running => simp [State.isDone,State.isHalted,State.isRunning,ht]
  | _ =>
    cases hs : x.callStack with
    | cons => simp [State.isDone,hs]
    | nil => exact (step.not_from_done (by simp [ht]) hs).elim

theorem source_path {x : State} {tail} (h : Decompiler.Prefix Osaka.Step x tail) :
    Steps reference tail.length x (eventsFrom x tail) (lastState x tail) := by
  induction h with
  | nil => exact .nil _
  | step edge _ ih =>
    exact .cons (reference_step.mpr ⟨source_live edge,edge,rfl⟩) ih

theorem recover_path {x y n es} (h : Steps reference n x es y) :
    ∃ tail, Decompiler.Prefix Osaka.Step x tail ∧ eventsFrom x tail = es ∧
      lastState x tail = y ∧ tail.length = n := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl,rfl,rfl⟩
  | @cons n x u v a b edge _ ih =>
    obtain ⟨tail,path,rfl,rfl,rfl⟩ := ih
    obtain ⟨_,step,rfl⟩ := reference_step.mp edge
    exact ⟨u::tail,.step step path,rfl,rfl,rfl⟩

def IRTrace (src : ByteArray) (hir : HIR.Program) (inv : Invocation)
    (events : List Event) (endState : State) : Prop :=
  ∃ tail, HIR.Allows hir inv fullTrace (inv.start src :: tail) ∧
    eventsFrom (inv.start src) tail = events ∧ lastState (inv.start src) tail = endState

/-- No instruction, world snapshot or caller frame can be changed by
    introducing this intermediate event projection. -/
theorem ir_iff {src hir} (hirOK : HIR.SoundFor fullTrace src hir)
    (inv : Invocation) (es : List Event) (last : State) :
    IRTrace src hir inv es last ↔ ∃ n, Steps reference n (inv.start src) es last := by
  constructor
  · rintro ⟨tail,allowed,rfl,rfl⟩
    obtain ⟨path,h,eq⟩ := (hirOK.behavior inv _).mpr allowed
    have same : path = tail := (List.cons.inj (Option.some.inj eq)).2
    subst path
    exact ⟨_, source_path h⟩
  · rintro ⟨n,steps⟩
    obtain ⟨tail,path,ev,endEq,_⟩ := recover_path steps
    exact ⟨tail,(hirOK.behavior inv _).mp ⟨tail,path,rfl⟩,ev,endEq⟩

/-- One parser output works for every invocation, every prefix and every
    possible terminal trace of the admitted HIR. A prefix may end inside
    an event batch, e.g. between a call attempt and a child frame entry. -/
theorem hir_text_sound {src hir text} (hirOK : HIR.SoundFor fullTrace src hir)
    (ok : FinalTextCorrect src text) :
    ∃ d, parseWhole text = some d ∧ ∀ (inv : Invocation) (es : List Event),
      (Prefix (language d) (d.start (input inv)) es ↔
        ∃ rest last, IRTrace src hir inv (es ++ rest) last) ∧
      (Complete (language d) (d.start (input inv)) es ↔
        ∃ last, IRTrace src hir inv es last ∧ last.isDone = true) := by
  obtain ⟨d,parsed,_,_,equiv⟩ := ok
  refine ⟨d,parsed,fun inv es => ?_⟩
  rw [← (equiv inv).prefixes, ← (equiv inv).outcomes]
  constructor
  · constructor
    · rintro ⟨n,rest,last,p⟩
      exact ⟨rest,last,(ir_iff hirOK inv _ _).mpr ⟨n,p⟩⟩
    · rintro ⟨rest,last,path⟩
      obtain ⟨n,p⟩ := (ir_iff hirOK inv _ _).mp path
      exact ⟨n,rest,last,p⟩
  · constructor
    · rintro ⟨n,last,p,done⟩
      exact ⟨last,(ir_iff hirOK inv _ _).mpr ⟨n,p⟩,done⟩
    · rintro ⟨last,path,done⟩
      obtain ⟨n,p⟩ := (ir_iff hirOK inv _ _).mp path
      exact ⟨n,last,p,done⟩

theorem nested_reference (s : State) : nestedNext s = Osaka.next s := by rfl

end DecompilerBase.Structured

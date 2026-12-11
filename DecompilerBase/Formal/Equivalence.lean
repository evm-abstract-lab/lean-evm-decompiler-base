import DecompilerBase.Formal.Alignment
import EvmSemantics.EVM.StepDeterminism

/-!
Equality of observations and maximal behaviours for deterministic labelled
machines, allowing arbitrary finite stuttering. Determinism is used only for
prefix comparison. No bound on loop iterations or invocation gas is assumed.
-/
namespace DecompilerBase.Structured
open EvmLang.High

variable {α β : Type} {s : System α} {t : System β} {r : α → β → Prop}

theorem Steps.append {n m x y z a b} (left : Steps s n x a y) (right : Steps s m y b z) :
    Steps s (m+n) x (a ++ b) z := by
  induction left with
  | nil => exact right
  | cons head _ ih =>
    rw [List.append_assoc,Nat.add_succ]
    exact .cons head (ih right)

theorem Steps.blocked {n x es z} (p : Steps s n x es z) (h : s.step x = none) :
    n = 0 ∧ es = [] ∧ x = z := by
  cases p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons head _ => simp [h] at head

/-- The comparison also works when the second run is shorter but already
    final. No path can continue from that cut. -/
theorem Steps.strip {n m x y z a b} (p : Steps s n x a y) (q : Steps s m x b z)
    (long : n ≤ m ∨ s.done z = true) :
    ∃ rest k, b = a ++ rest ∧ Steps s k y rest z ∧ m = k+n := by
  induction p generalizing m b with
  | nil => exact ⟨_,_,rfl,q,rfl⟩
  | @cons n x u y a b head _ ih =>
    cases q with
    | nil =>
      have h := s.final (long.resolve_left (by omega))
      simp [h] at head
    | @cons m _ v _ c d first tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (head.symm.trans first))
      obtain ⟨rest,k,eq,path,len⟩ := ih tail (long.imp_left Nat.le_of_succ_le_succ)
      exact ⟨rest,k,by rw [eq,List.append_assoc],path,by omega⟩

theorem Aligned.swap (h : Aligned s t r) : Aligned t s (fun y x => r x y) := by
  intro y x linked
  rcases h x y linked with ⟨a,b⟩ | ⟨es,u,v,a,b,c⟩
  · exact .inl ⟨b,a⟩
  · exact .inr ⟨es,v,u,b,a,c⟩

/-- For any requested number of internal steps we can reach a common
    cut beyond it on BOTH machines, unless they have already terminated.
    Requiring positive chunks on both sides is essential for this lemma. -/
theorem Aligned.cofinal (h : Aligned s t r) (limit : Nat) {x y} (start : r x y) :
    ∃ es u v n m, Steps s n x es u ∧ Steps t m y es v ∧ r u v ∧
      ((limit ≤ n ∧ limit ≤ m) ∨ (s.done u = true ∧ t.done v = true)) := by
  induction limit generalizing x y with
  | zero => exact ⟨[],x,y,0,0,.nil x,.nil y,start,.inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  | succ limit ih =>
    rcases h x y start with done | ⟨es,u,v,⟨a,l⟩,⟨b,k⟩,related⟩
    · exact ⟨[],x,y,0,0,.nil x,.nil y,start,.inr done⟩
    obtain ⟨rest,p,q,i,j,left,right,linked,size⟩ := ih related
    refine ⟨es ++ rest,p,q,_,_,l.append left,k.append right,linked,?_⟩
    exact size.imp_left fun _ => by constructor <;> omega

def Prefix (s : System α) (x : α) (es : List Event) : Prop :=
  ∃ n rest y, Steps s n x (es ++ rest) y

def Complete (s : System α) (x : α) (es : List Event) : Prop :=
  ∃ n y, Steps s n x es y ∧ s.done y = true

def Progress (s : System α) (x : α) : Prop :=
  ∀ ⦃n es y⦄, Steps s n x es y → s.step y = none → s.done y = true

/-- There is a transition at every finite index. Steps.strip gives a
    unique consistent chain of prefixes for these deterministic machines. -/
def Infinite (s : System α) (x : α) : Prop :=
  ∀ n : Nat, ∃ es y, Steps s n x es y

def SilentAfter (s : System α) (x : α) (es : List Event) : Prop :=
  Infinite s x ∧ Prefix s x es ∧ ∀ e, ¬ Prefix s x (es ++ [e])

def Stream (s : System α) (x : α) (events : Nat → Event) : Prop :=
  Infinite s x ∧ ∀ n, Prefix s x (List.ofFn (fun i : Fin n => events i.val))

theorem Aligned.extend (h : Aligned s t r) {x y} (start : r x y)
    {n es z} (p : Steps s n x es z) :
    ∃ rest m v, Steps t m y (es ++ rest) v ∧
      (s.step z = none → rest = [] ∧ s.done z = true ∧ t.done v = true) := by
  obtain ⟨a,u,v,i,j,l,k,c,size⟩ := h.cofinal (n+1) start
  obtain ⟨rest,b,eq,more,len⟩ := p.strip l (size.imp (fun g => by omega) And.left)
  refine ⟨rest,j,v,eq ▸ k,?_⟩
  intro stuck
  obtain ⟨rfl,rfl,rfl⟩ := more.blocked stuck
  exact ⟨rfl,size.resolve_left (by omega)⟩

theorem Aligned.progress (h : Aligned s t r) {x y} (start : r x y) :
    Progress s x := by
  intro n es z path blocked
  obtain ⟨_,_,_,_,last⟩ := h.extend start path
  exact (last blocked).2.1

theorem Aligned.prefix (h : Aligned s t r) {x y} (start : r x y) {es} :
    Prefix s x es → Prefix t y es := by
  rintro ⟨n,rest,z,path⟩
  obtain ⟨more,m,v,p,_⟩ := h.extend start path
  exact ⟨m,rest ++ more,v,by rwa [List.append_assoc] at p⟩

theorem Aligned.complete (h : Aligned s t r) {x y} (start : r x y) {es} :
    Complete s x es → Complete t y es := by
  rintro ⟨n,z,path,done⟩
  obtain ⟨rest,m,v,p,last⟩ := h.extend start path
  obtain ⟨rfl,_,fin⟩ := last (s.final done)
  exact ⟨m,v,by simpa using p,fin⟩

theorem infinite_iff {x} (progress : Progress s x) :
    Infinite s x ↔ ¬ ∃ es, Complete s x es := by
  constructor
  · rintro inf ⟨es,n,z,p,done⟩
    obtain ⟨_,_,q⟩ := inf (n+1)
    obtain ⟨_,_,_,_,bad⟩ := q.strip p (.inr done)
    omega
  · intro no n
    induction n with
    | zero => exact ⟨[],x,.nil _⟩
    | succ n ih =>
      obtain ⟨es,y,path⟩ := ih
      cases h : s.step y with
      | none => exact (no ⟨es,n,y,path,progress path h⟩).elim
      | some pair =>
        rcases pair with ⟨z,a⟩
        exact ⟨es ++ a,z,by simpa [Nat.add_comm] using path.append (Steps.one h)⟩

/-- In particular equal terminal events alone cannot establish this
    contract. It excludes deadlock, added silent loops and lost prefixes. -/
structure Equivalent (s : System α) (x : α) (t : System β) (y : β) : Prop where
  left : Progress s x
  right : Progress t y
  prefixes : ∀ es, Prefix s x es ↔ Prefix t y es
  outcomes : ∀ es, Complete s x es ↔ Complete t y es
  infinite : Infinite s x ↔ Infinite t y
  silent : ∀ es, SilentAfter s x es ↔ SilentAfter t y es
  streams : ∀ f, Stream s x f ↔ Stream t y f

theorem Aligned.equivalent (h : Aligned s t r) {x y} (start : r x y) :
    Equivalent s x t y := by
  have pre : ∀ es, Prefix s x es ↔ Prefix t y es :=
    fun _ => ⟨h.prefix start,h.swap.prefix start⟩
  have fin : ∀ es, Complete s x es ↔ Complete t y es :=
    fun _ => ⟨h.complete start,h.swap.complete start⟩
  have inf : Infinite s x ↔ Infinite t y := by
    rw [infinite_iff (h.progress start), infinite_iff (h.swap.progress start)]
    simp only [fin]
  refine ⟨h.progress start,h.swap.progress start,pre,fin,inf,?_,?_⟩
  · intro es; simp only [SilentAfter,inf,pre]
  · intro f; simp only [Stream,inf,pre]

open EvmSemantics EVM Decompiler

/-- Relate the deterministic reference back to the original relational
    instruction semantics, including the pinned Osaka final-PUSH adapter. -/
theorem reference_step {x y es} :
    reference.step x = some (y,es) ↔ x.isDone = false ∧ Osaka.Step x y ∧ es = observe x y := by
  constructor
  · intro step
    simp only [reference] at step
    split at step
    · contradiction
    · rename_i live
      cases step
      exact ⟨by simp_all,⟨_,EVM.stepF_sound x (by simp_all),rfl⟩,rfl⟩
  · rintro ⟨live,⟨z,step,rfl⟩,rfl⟩
    rw [← EVM.step_complete step]
    simp [reference,live,Osaka.next]

theorem Certificate.correct {source d} (c : Certificate source d) (inv : Invocation) :
    Equivalent reference (inv.start source) (language d) (d.start (input inv)) :=
  c.aligned.equivalent (c.starts inv)

end DecompilerBase.Structured

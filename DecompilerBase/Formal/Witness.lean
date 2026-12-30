import DecompilerBase.Formal.Structured
import DecompilerBase.Formal.Derive

/-!
A family of concrete structured certificates independent of any production
algorithm. Every schedule admitted by the closed checkpoint contract has a
structured presentation, for all inputs and all entry gas. No EVM bytecode,
HIR or side interpreter is embedded in that presentation. Internal source
steps are silent only after checking the original operation and the world.
-/
namespace DecompilerBase.Structured.Witness
open Decompiler EvmSemantics EVM EvmLang.High
open DecompilerBase.Formal (ExactRun SameWorld mark noInteraction localOp entryOf)

def markEvents (w : World) (m : DecompilerBase.Formal.Mark) : List Event :=
  match m.halt with
  | .Running => []
  | _ => [.exit m.halt m.gas m.data w]

private def traceEvents (w : World) (xs : List DecompilerBase.Formal.Mark) : List Event :=
  xs.flatMap (markEvents w)

private theorem quiet {s t : State} (h : localOp (s.decodedOp.getD (.System .INVALID)) = true) :
    (match s.decodedOp with
     | some op => operationEvents op s t
     | none => []) = [] := by
  cases hOp : s.decodedOp with
  | none => rfl
  | some op =>
    rw [hOp] at h
    cases op <;> try rfl
    all_goals
      first
      | contradiction
      | rename_i code; cases code <;> first | rfl | contradiction

private theorem projected {s t : State} (live : s.isDone = false) (top : s.callStack = [])
    (same : SameWorld s t) (silent : noInteraction s = true) :
    observe s t = markEvents (snapshot s) (mark t) := by
  have run : s.isRunning = true := by
    simp [State.isDone, State.isHalted, top] at live
    exact live
  have world : snapshot t = snapshot s := by rw [snapshot,snapshot,same.accounts,same.accrued]
  have term : observeExit t = markEvents (snapshot s) (mark t) := by
    cases h : t.halt <;> simp [observeExit,State.isDone,State.isHalted,State.isRunning,
      markEvents,mark,h,same.callers,top,world]
  simp only [observe, run, ite_true, term]
  cases active : precompileActive s with
  | true => rfl
  | false =>
    change (precompileActive s || s.decodedOp.any localOp) = true at silent
    have h : localOp (s.decodedOp.getD (.System .INVALID)) = true := by
      cases eq : s.decodedOp <;> simp_all
    rw [ite_eq_right (by decide)]
    exact congrArg (· ++ markEvents (snapshot s) (mark t)) (quiet (t := t) h)

private theorem exact {s : State} {xs : List DecompilerBase.Formal.Mark} (h : ExactRun s xs)
    (top : s.callStack = []) :
    ∃ t, Steps reference xs.length s (traceEvents (snapshot s) xs) t ∧ t.isDone = true := by
  induction h with
  | done halted => exact ⟨_,.nil _,halted⟩
  | @next s tail live silent same rest ih =>
    have stack : (Osaka.next s).callStack = [] := same.callers.trans top
    obtain ⟨t,steps,done⟩ := ih stack
    have world : snapshot (Osaka.next s) = snapshot s := by
      rw [snapshot,snapshot,same.accounts,same.accrued]
    rw [world] at steps
    refine ⟨t,Steps.cons (y := Osaka.next s) ?_ steps,done⟩
    simp only [reference, live, Bool.false_eq_true, ite_false, projected live top same silent]

private def fees : DecompilerBase.Formal.Schedule → List Fee
  | .charge c next => .fixed c :: fees next
  | .finish c _ => [.fixed c]

private def terminal : DecompilerBase.Formal.Outcome → Expr
  | .stop => .apply "stop" [] []
  | .returned b => .apply "return" [] [.literal (.bytes b)]
  | .reverted b => .apply "revert" [] [.literal (.bytes b)]

def action : DecompilerBase.Formal.Schedule → DecompilerBase.Formal.Outcome
  | .charge _ next => action next
  | .finish _ out => out

/-- A single high-level expression with hidden per-occurrence checkpoints.
    Even the exit's own fee is kept, including a zero charge. -/
def lift (p : DecompilerBase.Formal.Schedule) : Document :=
  ⟨[], .meter (fees p) (terminal (action p)), [], .evm64⟩

def atExpr (s : State) (e : Expr) : Machine := ⟨s,.eval e,[],[]⟩

private theorem silent {d : Document} {a b z : Machine} {es : List Event}
    (step : d.step a = some (b,[])) (tail : Segment (language d) b es z) :
    Segment (language d) a es z := by
  obtain ⟨n,h⟩ := tail
  exact ⟨n+1,Steps.cons step h⟩

private theorem ends (d : Document) (s : State) (exit : DecompilerBase.Formal.Outcome)
    (live : s.halt = .Running) (top : s.callStack = []) :
    ∃ z, Segment (language d) (atExpr s (terminal exit))
      (markEvents (snapshot s) (exit.mark s.gasAvailable)) z ∧ z.done = true := by
  have step : ∀ c ks, d.step ⟨s,c,[],ks⟩ = transition d ⟨s,c,[],ks⟩ := by
    intro c ks
    simp [Document.step,Machine.done,State.isDone,State.isHalted,State.isRunning,live]
  cases exit with
  | stop =>
    let t := {s with halt := HaltKind.Success, hReturn := ByteArray.empty}
    refine ⟨⟨t,.values [],[],[]⟩,?_,?_⟩
    · apply silent (b := ⟨s,.args (.prim "stop" []) [] [],[],[]⟩)
      · rw [atExpr,step]; rfl
      · refine ⟨0, Steps.one ?_⟩
        change d.step _ = _
        rw [step]
        change some ((⟨t,if t.callStack.isEmpty then .values [] else .child "stop",[],[]⟩ : Machine),observeExit t) = _
        simp [observeExit,t,State.isDone,State.isHalted,State.isRunning,top]
        rfl
    · simp [Machine.done,t,State.isDone,State.isHalted,State.isRunning,top]
  | returned b =>
    let t := {s with halt := HaltKind.Returned, hReturn := ByteArray.mk b.toArray}
    let target := Target.prim "return" []
    let v := EvmLang.Scalar.bytes b
    refine ⟨⟨t,.values [],[],[]⟩,?_,?_⟩
    · apply silent (b := ⟨s,.args target [] [.literal v],[],[]⟩)
      · rw [atExpr,step]; rfl
      apply silent (b := ⟨s,.eval (.literal v),[],[.collect target [] []]⟩)
      · rw [step]; rfl
      apply silent (b := ⟨s,.values [v],[],[.collect target [] []]⟩)
      · rw [step]; rfl
      apply silent (b := ⟨s,.args target [v] [],[],[]⟩)
      · rw [step]; rfl
      refine ⟨0, Steps.one ?_⟩
      change d.step _ = _
      rw [step]
      change some ((⟨t,if t.callStack.isEmpty then .values [] else .child "return",[],[]⟩ : Machine),observeExit t) = _
      simp [observeExit,t,State.isDone,State.isHalted,State.isRunning,top]
      rfl
    · simp [Machine.done,t,State.isDone,State.isHalted,State.isRunning,top]
  | reverted b =>
    let t := {s with halt := HaltKind.Reverted, hReturn := ByteArray.mk b.toArray}
    let target := Target.prim "revert" []
    let v := EvmLang.Scalar.bytes b
    refine ⟨⟨t,.values [],[],[]⟩,?_,?_⟩
    · apply silent (b := ⟨s,.args target [] [.literal v],[],[]⟩)
      · rw [atExpr,step]; rfl
      apply silent (b := ⟨s,.eval (.literal v),[],[.collect target [] []]⟩)
      · rw [step]; rfl
      apply silent (b := ⟨s,.values [v],[],[.collect target [] []]⟩)
      · rw [step]; rfl
      apply silent (b := ⟨s,.args target [v] [],[],[]⟩)
      · rw [step]; rfl
      refine ⟨0, Steps.one ?_⟩
      change d.step _ = _
      rw [step]
      change some ((⟨t,if t.callStack.isEmpty then .values [] else .child "revert",[],[]⟩ : Machine),observeExit t) = _
      simp [observeExit,t,State.isDone,State.isHalted,State.isRunning,top]
      rfl
    · simp [Machine.done,t,State.isDone,State.isHalted,State.isRunning,top]

private theorem pays (d : Document) (s : State) (live : s.halt = .Running)
    (cost : Nat) (fs : List Fee) (e : Expr) (ok : cost ≤ s.gasAvailable) :
    d.step (atExpr s (.meter (.fixed cost :: fs) e)) =
      some (atExpr {s with gasAvailable := s.gasAvailable-cost} (.meter fs e),[]) := by
  have run : (atExpr s (.meter (.fixed cost :: fs) e)).done = false := by
    simp [Machine.done,atExpr, State.isDone, State.isHalted,State.isRunning,live]
  rw [Document.step, ite_eq_right (by simp [run])]
  change some (atExpr (pay s cost s.activeWords.toNat) (.meter fs e),
    observeExit (pay s cost s.activeWords.toNat)) = _
  have words : UInt256.ofNat s.activeWords.toNat = s.activeWords := by
    exact congrArg UInt256.mk (Fin.ext (Nat.mod_eq_of_lt s.activeWords.val.isLt))
  simp only [pay, ite_eq_left ok, words, observeExit, State.isDone, State.isHalted, State.isRunning,live]
  rfl

private theorem fails (d : Document) (s : State) (live : s.halt = .Running)
    (top : s.callStack = []) (empty : s.hReturn = .empty)
    (cost : Nat) (fs : List Fee) (e : Expr) (no : ¬ cost ≤ s.gasAvailable) :
    ∃ z, Segment (language d) (atExpr s (.meter (.fixed cost :: fs) e))
      (traceEvents (snapshot s) [DecompilerBase.Formal.outOfGas s.gasAvailable]) z ∧ z.done = true := by
  let t := {s with halt := HaltKind.Exception .OutOfGas}
  refine ⟨atExpr t (.meter fs e), ⟨0,Steps.one ?_⟩,?_⟩
  · have run : (atExpr s (.meter (.fixed cost :: fs) e)).done = false := by
      simp [Machine.done,atExpr, State.isDone, State.isHalted,State.isRunning,live]
    change d.step _ = _
    rw [Document.step, ite_eq_right (by simp [run])]
    change some (atExpr (pay s cost s.activeWords.toNat) (.meter fs e),
      observeExit (pay s cost s.activeWords.toNat)) = _
    simp only [pay, ite_eq_right no, observeExit, State.isDone, State.isHalted, State.isRunning,top]
    simp [t,top,empty, traceEvents, markEvents, DecompilerBase.Formal.outOfGas, snapshot]
  · simp [atExpr,Machine.done,t,State.isDone,State.isHalted,State.isRunning,top]

/-- The inner expression can use arbitrary value computations. This
    contract requires them to produce the same events on *all* states
    after successful checkpoints. It adds no premise on entry gas. -/
def Computes (body : Expr) (exit : DecompilerBase.Formal.Outcome) : Prop :=
  ∀ (d : Document) (s : State), s.halt = .Running → s.callStack = [] →
    ∃ z, Segment (language d) (atExpr s body)
      (markEvents (snapshot s) (exit.mark s.gasAvailable)) z ∧ z.done = true

def present (p : DecompilerBase.Formal.Schedule) (body : Expr) : Document :=
  ⟨[],.meter (fees p) body,[],.evm64⟩

private theorem ordinary (d : Document) (p : DecompilerBase.Formal.Schedule) (s : State)
    (body : Expr) (computes : Computes body (action p))
    (live : s.halt = .Running) (top : s.callStack = []) (empty : s.hReturn = .empty) :
    ∃ z, Segment (language d) (atExpr s (present p body).body)
      (traceEvents (snapshot s) (p.ordinary s.gasAvailable)) z ∧ z.done = true := by
  induction p generalizing s with
  | charge cost next ih =>
    by_cases ok : cost ≤ s.gasAvailable
    · let t := {s with gasAvailable := s.gasAvailable-cost}
      obtain ⟨z,segment,done⟩ := ih t computes live top empty
      simp only [DecompilerBase.Formal.Schedule.ordinary, ite_eq_left ok]
      exact ⟨z,silent (pays d s live cost (fees next) body ok) segment,done⟩
    · simp only [DecompilerBase.Formal.Schedule.ordinary, ite_eq_right ok]
      exact fails d s live top empty cost _ _ ok
  | finish cost out =>
    by_cases ok : cost ≤ s.gasAvailable
    · let t := {s with gasAvailable := s.gasAvailable-cost}
      obtain ⟨z,segment,done⟩ := computes d t live top
      simp only [DecompilerBase.Formal.Schedule.ordinary, ite_eq_left ok]
      refine ⟨z,silent (pays d s live cost [] body ok) ?_,done⟩
      have drop : d.step (atExpr t (.meter [] body)) =
          some (atExpr t body, []) := by
        have run : (atExpr t (.meter [] body)).done = false := by
          simp [Machine.done,atExpr, State.isDone, State.isHalted,State.isRunning,t,live]
        rw [Document.step, ite_eq_right (by simp [run])]
        rfl
      simp only [traceEvents, List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact silent drop segment
    · simp only [DecompilerBase.Formal.Schedule.ordinary, ite_eq_right ok]
      exact fails d s live top empty cost _ _ ok

private theorem high (inv : Invocation) (p : DecompilerBase.Formal.Schedule) (body : Expr)
    (computes : Computes body (action p)) :
    ∃ z, Segment (language (present p body)) ((present p body).start (input inv))
        (traceEvents ⟨inv.accounts,inv.substate⟩ (p.trace (entryOf inv))) z ∧ z.done = true := by
  let s := (input inv).start []
  let d := present p body
  change ∃ z, Segment (language d) (⟨s,.start d.body,[],[]⟩ : Machine)
    (traceEvents _ (p.trace (entryOf inv))) z ∧ z.done = true
  unfold DecompilerBase.Formal.Schedule.trace
  cases active : precompileActive s with
  | false =>
    have no : ¬Precompile.isPrecompileWithConfig (entryOf inv).config .Osaka
        (entryOf inv).codeAddress = true := Bool.eq_false_iff.mp active
    rw [dite_eq_right no]
    obtain ⟨z,seg,done⟩ := ordinary d p s body computes rfl rfl rfl
    refine ⟨z,silent ?_ seg,done⟩
    change transition d ⟨s,.start d.body,[],[]⟩ = _
    simp only [transition,active,Bool.false_eq_true,ite_false]
    rfl
  | true =>
    have yes : Precompile.isPrecompileWithConfig (entryOf inv).config .Osaka
        (entryOf inv).codeAddress = true := active
    rw [dite_eq_left yes]
    let nativeOutcome := Precompile.runWithConfig (entryOf inv).config .Osaka
      (entryOf inv).codeAddress (entryOf inv).calldata (entryOf inv).gas yes
    let t : State := match nativeOutcome with
      | .success out used =>
        {s with gasAvailable := s.gasAvailable-used, hReturn := out, halt := .Returned}
      | .outOfGas =>
        {s with gasAvailable := 0, hReturn := .empty, halt := .Exception .OutOfGas}
    have st : d.step ⟨s,.start d.body,[],[]⟩ =
        some (⟨t,.values [],[],[]⟩, observeExit t) := by
      change transition d ⟨s,.start d.body,[],[]⟩ = _
      simp only [transition, active, ite_true]
      rw [dispatchPrecompile,dite_eq_left active]
      rfl
    refine ⟨⟨t,.values [],[],[]⟩,⟨0,Steps.one ?_⟩,?_⟩
    · simp only [language,st]
      dsimp only [t,nativeOutcome]
      cases Precompile.runWithConfig (entryOf inv).config .Osaka
        (entryOf inv).codeAddress (entryOf inv).calldata (entryOf inv).gas yes <;> rfl
    · dsimp only [t]
      cases nativeOutcome <;> rfl

/-- All physically charged computations in a closed EVM path can
    discharge the new two-sided, progress-sensitive proof obligations. -/
theorem computation_finite {source : ByteArray} {p : DecompilerBase.Formal.Schedule} {body : Expr}
    (computes : Computes body (action p))
    (ok : ∀ inv : Invocation, ExactRun (inv.start source) (p.trace (entryOf inv))) :
    FiniteProof source (present p body) := by
  intro inv
  have run := ok inv
  obtain ⟨t,steps,done⟩ := exact run rfl
  obtain ⟨z,seg,halted⟩ := high inv p body computes
  refine ⟨_,t,z,?_,seg,done,halted⟩
  generalize p.trace (entryOf inv) = xs at *
  cases xs with
  | nil => cases run with
    | done impossible => contradiction
  | cons a as => exact ⟨as.length,steps⟩

theorem lift_finite {source : ByteArray} {p : DecompilerBase.Formal.Schedule}
    (ok : ∀ inv : Invocation, ExactRun (inv.start source) (p.trace (entryOf inv))) :
    FiniteProof source (lift p) :=
  computation_finite (body := terminal (action p))
    (fun d s => ends d s (action p)) ok

/-- A concrete replay check for a *supplied* closed schedule. It cannot
    accept via a fallback or silently change the resource schedule. -/
def accepts (source : ByteArray) (p : DecompilerBase.Formal.Schedule) : Bool :=
  match DecompilerBase.Formal.analyze source with
  | .ok a => decide (a.schedule = p)
  | .error _ => false

theorem accepts_sound {source : ByteArray} {p : DecompilerBase.Formal.Schedule}
    (ok : accepts source p = true) : FiniteProof source (lift p) := by
  unfold accepts at ok
  split at ok
  · rename_i a _
    have eq : a.schedule = p := of_decide_eq_true ok
    subst p
    exact lift_finite a.correct
  · contradiction

theorem stop : FiniteProof ⟨#[0]⟩ (lift (.finish 0 .stop)) := by
  apply accepts_sound
  decide +kernel

theorem chargedStop : FiniteProof ⟨#[0x5f,0x50,0]⟩
    (lift (.charge 2 (.charge 2 (.finish 0 .stop)))) := by
  apply accepts_sound
  decide +kernel

/-- PUSH0 POP costs two distinct checkpoints. Exchanging the high-level
    documents preserves the reading but fails exact resource replay. -/
theorem distinguish : accepts ⟨#[0x5f,0x50,0]⟩ (.finish 0 .stop) = false ∧
    accepts ⟨#[0]⟩ (.charge 2 (.charge 2 (.finish 0 .stop))) = false := by
  decide +kernel


/-- A real byte sequence computing a symbolic Keccak-256 value. The
    expression does not hard-code the digest. The shared model's opaque
    hash symbol is preserved by the proof, which makes no cryptographic
    assumption and does not certify its native implementation. -/
def hashSource : ByteArray := ⟨#[0x60,0x20,0x5f,0x20,0x5f,0x52,0x60,0x20,0x5f,0xf3]⟩

private def hashExit : DecompilerBase.Formal.Outcome :=
  .returned (be32 (digest (List.replicate 32 0)))

private def hashProgram : DecompilerBase.Formal.Schedule :=
  .charge 3 (.charge 2 (.charge 39 (.charge 2 (.charge 3 (.charge 3 (.charge 2
    (.finish 0 hashExit)))))))

private def hashBody : Expr :=
  .apply "return" [] [.apply "evm.keccak256" [] [.apply "bytes.zeros" [] [.literal (.uint 32)]]]

def hashDocument : Document := present hashProgram hashBody

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem hashComputes : Computes hashBody hashExit := by
  intro d s live top
  have step : ∀ c ks, d.step ⟨s,c,[],ks⟩ = transition d ⟨s,c,[],ks⟩ := by
    intro c ks
    simp [Document.step,Machine.done,State.isDone,State.isHalted,State.isRunning,live]
  let n := EvmLang.Scalar.uint 32
  let zeros := Expr.apply "bytes.zeros" [] [.literal n]
  let hash := Expr.apply "evm.keccak256" [] [zeros]
  let r := Target.prim "return" []
  let k := Target.prim "evm.keccak256" []
  let b := Target.prim "bytes.zeros" []
  let cr := Kont.collect r [] []
  let ck := Kont.collect k [] []
  let cb := Kont.collect b [] []
  let zs := List.replicate 32 (0 : UInt8)
  let result := be32 (digest zs)
  let t := {s with halt := HaltKind.Returned, hReturn := ByteArray.mk result.toArray}
  refine ⟨⟨t,.values [],[],[]⟩,?_,?_⟩
  · apply silent (b := ⟨s,.args r [] [hash],[],[]⟩)
    · rw [atExpr,step]; rfl
    apply silent (b := ⟨s,.eval hash,[],[cr]⟩)
    · rw [step]; rfl
    apply silent (b := ⟨s,.args k [] [zeros],[],[cr]⟩)
    · rw [step]; rfl
    apply silent (b := ⟨s,.eval zeros,[],[ck,cr]⟩)
    · rw [step]; rfl
    apply silent (b := ⟨s,.args b [] [.literal n],[],[ck,cr]⟩)
    · rw [step]; rfl
    apply silent (b := ⟨s,.eval (.literal n),[],[cb,ck,cr]⟩)
    · rw [step]; rfl
    apply silent (b := ⟨s,.values [n],[],[cb,ck,cr]⟩)
    · rw [step]; rfl
    apply silent (b := ⟨s,.args b [n] [],[],[ck,cr]⟩)
    · rw [step]; rfl
    apply silent (b := ⟨s,.values [.bytes zs],[],[ck,cr]⟩)
    · rw [step]; rfl
    apply silent (b := ⟨s,.args k [.bytes zs] [],[],[cr]⟩)
    · rw [step]; rfl
    apply silent (b := ⟨s,.values [.bytes result],[],[cr]⟩)
    · rw [step]; rfl
    apply silent (b := ⟨s,.args r [.bytes result] [],[],[]⟩)
    · rw [step]; rfl
    refine ⟨0, Steps.one ?_⟩
    change d.step _ = _
    rw [step]
    change some ((⟨t,if t.callStack.isEmpty then .values [] else .child "return",[],[]⟩ : Machine),
      observeExit t) = _
    simp [observeExit,t,State.isDone,State.isHalted,State.isRunning,top]
    rfl
  · simp [Machine.done,t,State.isDone,State.isHalted,State.isRunning,top]

private def hashTrace : DecompilerBase.Formal.Checked hashSource {} :=
  (DecompilerBase.Formal.analyze hashSource).toOption.get (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem keccakZeros : FiniteProof hashSource hashDocument := by
  have eq : hashTrace.schedule = hashProgram := by rfl'
  have h := hashTrace.correct
  rw [eq] at h
  exact computation_finite hashComputes h


/-- Same observable computation with an extra PUSH0 POP. Its minimum
    ordinary completion budget rises from 54 to 58 without changing the
    projected calculation. This is why the complete text must be checked. -/
def chargedHashSource : ByteArray :=
  ⟨#[0x5f,0x50,0x60,0x20,0x5f,0x20,0x5f,0x52,0x60,0x20,0x5f,0xf3]⟩

private def chargedHashProgram : DecompilerBase.Formal.Schedule := .charge 2 (.charge 2 hashProgram)

def chargedHashDocument : Document := present chargedHashProgram hashBody

private def chargedHashTrace : DecompilerBase.Formal.Checked chargedHashSource {} :=
  (DecompilerBase.Formal.analyze chargedHashSource).toOption.get (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem chargedKeccakZeros : FiniteProof chargedHashSource chargedHashDocument := by
  have eq : chargedHashTrace.schedule = chargedHashProgram := by rfl'
  have h := chargedHashTrace.correct
  rw [eq] at h
  exact computation_finite hashComputes h

def hashText : String :=
  "evm-lang osaka message evm64\n@gas(3, 2, 39, 2, 3, 3, 2, 0) return evm.keccak256(bytes.zeros(32))"

def chargedHashText : String :=
  "evm-lang osaka message evm64\n@gas(2, 2, 3, 2, 39, 2, 3, 3, 2, 0) return evm.keccak256(bytes.zeros(32))"

theorem checkedPresentation {source : ByteArray} {doc : Document} {text : String}
    (h : FiniteProof source doc) (parsed : parseWhole text = some doc) :
    FinalTextCorrect source text := by
  obtain ⟨raw,checked⟩ := parseWhole_iff.mp parsed
  exact ⟨doc,parsed,checked,canonical raw,(ofFinite h).correct⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem hashCorrect : FinalTextCorrect hashSource hashText := by
  apply checkedPresentation keccakZeros
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem chargedHashCorrect : FinalTextCorrect chargedHashSource chargedHashText := by
  apply checkedPresentation chargedKeccakZeros
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem sameReading :
    hashDocument.reading = "return evm.keccak256(bytes.zeros(32))" ∧
    chargedHashDocument.reading = hashDocument.reading ∧ hashText ≠ chargedHashText := by
  decide +kernel

def hashEvidence : Evidence := ⟨hashSource,hashDocument,ofFinite keccakZeros⟩

-- Exercise the actual output boundary, including the reading and maps.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem acceptsHash : check hashSource (render hashDocument) hashEvidence = true := by
  unfold check
  apply decide_eq_true
  exact ⟨rfl,by change parseWhole hashDocument.pretty = some hashDocument; decide +kernel,rfl⟩

theorem publishesHash :
    publish hashSource hashEvidence = .ok (render hashDocument) := by
  change (if check hashSource (render hashDocument) hashEvidence then
    _ else _) = _
  rw [ite_eq_left acceptsHash]
  rfl

private def alteredInput : Document :=
  present hashProgram
    (.apply "return" [] [.apply "evm.keccak256" [] [.apply "bytes.zeros" [] [.literal (.uint 31)]]])

private theorem rejectsDifferent (other : Document) (h : other.pretty ≠ hashDocument.pretty) :
    check hashSource (render other) hashEvidence = false := by
  apply decide_eq_false
  rintro ⟨_,_,same⟩
  exact h (congrArg Output.text same)

-- Swapping the schedule retains exactly the same reading. Altering the
-- hashed bytes instead retains the same schedule. Neither is authorized
-- by evidence bound to the original document, even with recomputed spans.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem rejectsTampering :
    check hashSource (render chargedHashDocument) hashEvidence = false ∧
    check hashSource (render alteredInput) hashEvidence = false ∧
    check chargedHashSource (render hashDocument) hashEvidence = false := by
  refine ⟨rejectsDifferent _ ?_, rejectsDifferent _ ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · apply decide_eq_false
    rintro ⟨same,_,_⟩
    exact (by decide +kernel : hashSource ≠ chargedHashSource) same

end DecompilerBase.Structured.Witness

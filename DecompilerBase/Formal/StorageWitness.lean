import DecompilerBase.Formal.Structured

/-!
A proof for one fixed pair of externally supplied programs. Even when
the result of SLOAD is discarded, its access, warmth update and failure
prefix remain observable. There is no assumption about entry gas, warm
slots, static mode, account contents or precompile dispatch.
-/
namespace DecompilerBase.Structured.StorageWitness
open Decompiler EvmSemantics EVM EvmLang.High

def source : ByteArray := ⟨#[0x5f, 0x54, 0x00]⟩

private def stop : Expr := .apply "stop" [] []
private def read : Expr := .apply "evm.sload" [] [.literal (.uint 0)]

def doc : Document :=
  ⟨[], .seq (.meter [.fixed 2] read) stop, [], .evm64⟩

def text : String := "evm-lang osaka message evm64\n@gas(2) evm.sload(0);\nstop"

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem parsed : parseWhole text = some doc := by decide +kernel

private def raw (i : Invocation) := i.start source
private def high (i : Invocation) := (input i).start []
private def afterPush (i : Invocation) : State :=
  {raw i with pc := 1, stack := [0], gasAvailable := i.gas - 2}
private def afterFee (i : Invocation) : State :=
  {high i with gasAvailable := i.gas - 2}
private def staged (i : Invocation) : State := {afterFee i with stack := [0]}
private def op : Operation := .StackMemFlow .SLOAD

private def fault (s : State) : State := {s with halt := .Exception .OutOfGas}
private def success (s : State) : State := {s with halt := .Success, hReturn := .empty}

private def loaded (s : State) : State :=
  {s with
    gasAvailable := s.gasAvailable - Gas.sloadTotal s 0
    pc := s.pc + 1
    stack := [(s.accountMap s.executionEnv.address).storage 0]
    substate := s.substate.addAccessedStorageKey (s.executionEnv.address, 0)}

private def finish (s : State) : Except ExecutionException State → State
  | .ok t => t
  | .error e => {s with halt := .Exception e}

set_option maxHeartbeats 1000000 in
private theorem pushStep (i : Invocation) (inactive : precompileActive (raw i) = false) :
    Osaka.next (raw i) = if 2 ≤ i.gas then afterPush i else fault (raw i) := by
  have run : (raw i).halt = .Running := rfl
  change finish (raw i) (EVM.stepFE (raw i)) = _
  unfold EVM.stepFE
  simp only [Id.run, run]
  split
  · rename_i bad
    change precompileActive (raw i) = true at bad
    simp [inactive] at bad
  · change finish (raw i) (if 2 ≤ i.gas then .ok (afterPush i) else .error .OutOfGas) = _
    split <;> rfl

set_option maxHeartbeats 1000000 in
private theorem stopStep (i : Invocation) (inactive : precompileActive (raw i) = false) :
    Osaka.next (loaded (afterPush i)) = success (loaded (afterPush i)) := by
  let s := loaded (afterPush i)
  have run : s.halt = .Running := rfl
  change finish s (EVM.stepFE s) = _
  unfold EVM.stepFE
  simp only [Id.run, run]
  split
  · rename_i bad
    change precompileActive (raw i) = true at bad
    simp [inactive] at bad
  · change finish s (if 0 ≤ s.gasAvailable then .ok (success s) else .error .OutOfGas) = _
    rw [ite_eq_left (Nat.zero_le _)]
    rfl

set_option maxHeartbeats 1000000 in
private theorem readStep (i : Invocation) (inactive : precompileActive (raw i) = false) :
    Osaka.next (afterPush i) = applyOperation op (afterPush i) := by
  let s := afterPush i
  have run : s.halt = .Running := rfl
  change finish s (EVM.stepFE s) = _
  unfold EVM.stepFE
  simp only [Id.run, run]
  split
  · rename_i bad
    change precompileActive (raw i) = true at bad
    simp [inactive] at bad
  · change finish s (if h : Gas.baseCost s.fork op ≤ s.gasAvailable then
        stepF.stackMemFlow s (s.consumeGas _ h) .SLOAD else .error .OutOfGas) = applyOperation op s
    unfold applyOperation
    dsimp only
    split <;> rfl

private theorem readCost (s : State) (stk : s.stack = [0]) :
    applyOperation op s =
    if Gas.sloadTotal s 0 ≤ s.gasAvailable then loaded s else fault s := by
  have base : Gas.baseCost s.fork op ≤ Gas.sloadTotal s 0 := Nat.le_add_right _ _
  unfold applyOperation
  dsimp only
  split
  · by_cases enough : Gas.sloadTotal s 0 ≤ s.gasAvailable
    · simp only [op,stepF.stackMemFlow,stk,dite_eq_left enough,ite_eq_left enough]
      rfl
    · simp only [op,stepF.stackMemFlow,stk,dite_eq_right enough,ite_eq_right enough,fault]
  · rename_i low
    rw [ite_eq_right (fun enough => low (Nat.le_trans base enough))]
    rfl

private def wait (i : Invocation) : Machine :=
  ⟨afterFee i,.args (.prim "evm.sload" []) [.uint 0] [],[],[.next stop]⟩

private theorem silent {a b z : Machine} {es : List Event}
    (step : doc.step a = some (b,[])) (tail : Segment (language doc) b es z) :
    Segment (language doc) a es z := by
  obtain ⟨n,h⟩ := tail
  exact ⟨n+1,Steps.cons step h⟩

private def prepared (i : Invocation) : Machine :=
  ⟨high i,.eval (.meter [.fixed 2] read),[],[.next stop]⟩

private theorem start {i : Invocation} (inactive : precompileActive (raw i) = false)
    {es z} (tail : Segment (language doc) (prepared i) es z) :
    Segment (language doc) (doc.start (input i)) es z := by
  apply silent (b := ⟨high i,.eval doc.body,[],[]⟩)
  · change transition doc ⟨high i,.start doc.body,[],[]⟩ = _
    change precompileActive (high i) = false at inactive
    simp only [transition,inactive,Bool.false_eq_true,ite_false]
    rfl
  exact silent rfl tail

private theorem feeStep (i : Invocation) :
    doc.step (prepared i) =
      if 2 ≤ i.gas then some (⟨afterFee i,.eval (.meter [] read),[],[.next stop]⟩,[])
      else some (⟨fault (high i),.eval (.meter [] read),[],[.next stop]⟩,observeExit (fault (high i))) := by
  let t := pay (high i) 2 0
  change some ((⟨t,.eval (.meter [] read),[],[.next stop]⟩ : Machine),observeExit t) = _
  dsimp only [t,pay]
  have gas : (high i).gasAvailable = i.gas := rfl
  rw [gas]
  split <;> rfl

private theorem toRead {i : Invocation} (enough : 2 ≤ i.gas)
    {es z} (tail : Segment (language doc) (wait i) es z) :
    Segment (language doc) (prepared i) es z := by
  let s := afterFee i
  let ks := [Kont.next stop]
  let t := Target.prim "evm.sload" []
  let v := EvmLang.Scalar.uint 0
  apply silent (b := ⟨s,.eval (.meter [] read),[],ks⟩) ((feeStep i).trans (ite_eq_left enough))
  apply silent (b := ⟨s,.eval read,[],ks⟩) rfl
  apply silent (b := ⟨s,.args t [] [.literal v],[],ks⟩) rfl
  apply silent (b := ⟨s,.eval (.literal v),[],.collect t [] []::ks⟩) rfl
  apply silent (b := ⟨s,.values [v],[],.collect t [] []::ks⟩) rfl
  exact silent rfl tail

private def readEvents (i : Invocation) (s : State) :=
  operationEvents op (afterPush i) s ++ observeExit s

private theorem push {i : Invocation} (inactive : precompileActive (raw i) = false) :
    reference.step (raw i) =
      if 2 ≤ i.gas then some (afterPush i,[])
      else some (fault (raw i),observeExit (fault (raw i))) := by
  change some (Osaka.next (raw i),observe (raw i) (Osaka.next (raw i))) = _
  rw [pushStep i inactive]
  simp only [observe,show (raw i).isRunning = true from rfl,ite_true,inactive,Bool.false_eq_true,ite_false]
  split <;> rfl

private theorem access {i : Invocation} (inactive : precompileActive (raw i) = false) :
    reference.step (afterPush i) =
      if Gas.sloadTotal (afterPush i) 0 ≤ i.gas - 2
      then some (loaded (afterPush i),readEvents i (loaded (afterPush i)))
      else some (fault (afterPush i),readEvents i (fault (afterPush i))) := by
  let s := afterPush i
  have no : precompileActive s = false := inactive
  change some (Osaka.next s,observe s (Osaka.next s)) = _
  rw [readStep i inactive,readCost _ (show (afterPush i).stack = [0] from rfl)]
  have gas : (afterPush i).gasAvailable = i.gas - 2 := rfl
  simp only [gas,observe,show s.isRunning = true from rfl,ite_true,no,Bool.false_eq_true,ite_false]
  split <;> rfl

private theorem stopped {i : Invocation} (inactive : precompileActive (raw i) = false) :
    let s := loaded (afterPush i)
    reference.step s = some (success s,observeExit (success s)) := by
  let s := loaded (afterPush i)
  have no : precompileActive s = false := inactive
  change some (Osaka.next s,observe s (Osaka.next s)) = _
  rw [stopStep i inactive]
  simp only [observe,show s.isRunning = true from rfl,ite_true,no,Bool.false_eq_true,ite_false]
  rfl

private def readOK (i : Invocation) : Machine :=
  let v := (i.accounts i.environment.address).storage 0
  ⟨{loaded (staged i) with stack := []},.values [.uint v],[],[.next stop]⟩

private def readFailed (i : Invocation) : Machine :=
  ⟨fault (staged i),.values [],[],[.next stop]⟩

set_option maxHeartbeats 1000000 in
private theorem highAccess (i : Invocation) :
    doc.step (wait i) =
      if Gas.sloadTotal (afterPush i) 0 ≤ i.gas - 2
      then some (readOK i,readEvents i (loaded (afterPush i)))
      else some (readFailed i,readEvents i (fault (afterPush i))) := by
  have run : (wait i).done = false := rfl
  rw [Document.step, ite_eq_right (by simp [run])]
  unfold transition
  dsimp only [wait,List.reverse_cons,List.reverse_nil,List.nil_append]
  change afterNative (wait i) "evm.sload"
    (native "evm.sload" [.uint 0] (afterFee i)) = _
  rw [native_sload _ _ rfl rfl]
  dsimp only
  change afterNative _ _ (collect op (applyOperation op (staged i))
    (operationEvents op (staged i) (applyOperation op (staged i)) ++
      observeExit (applyOperation op (staged i)))) = _
  rw [readCost _ (show (staged i).stack = [0] from rfl)]
  have gas : (staged i).gasAvailable = i.gas - 2 := rfl
  have cost : Gas.sloadTotal (staged i) 0 = Gas.sloadTotal (afterPush i) 0 := rfl
  rw [cost,gas]
  split <;> rfl


private def Matched (i : Invocation) : Prop :=
  ∃ es x y,
    Segment reference (raw i) es x ∧ Segment (language doc) (doc.start (input i)) es y ∧
    x.isDone = true ∧ y.done = true

/-- In an active precompile context neither PUSH0 nor SLOAD is executed.
    The different code-as-data fields stay private to the two interpreters. -/
private theorem precompiled (i : Invocation) (active : precompileActive (raw i) = true) :
    Matched i := by
  have yes : precompileActive (high i) = true := active
  let outcome := Precompile.runWithConfig i.environment.precompileConfig .Osaka
    i.environment.codeAddr i.environment.calldata i.gas active
  let post := fun s : State => match outcome with
    | .success data used =>
      {s with gasAvailable := i.gas-used, hReturn := data, halt := .Returned}
    | .outOfGas =>
      {s with gasAvailable := 0, hReturn := .empty, halt := .Exception .OutOfGas}
  have eq : (post (raw i),observeExit (post (raw i))) =
      (EVM.stepF (raw i),observe (raw i) (EVM.stepF (raw i))) := by
    apply Option.some.inj
    have dispatch := dispatchPrecompile_eq (raw i) rfl active
    rw [dispatchPrecompile, dite_eq_left active] at dispatch
    exact dispatch
  have same : observeExit (post (raw i)) = observeExit (post (high i)) ∧
      (post (raw i)).isDone = true ∧ (post (high i)).isDone = true := by
    dsimp only [post]
    cases outcome <;> exact ⟨rfl,rfl,rfl⟩
  refine ⟨observeExit (post (high i)),post (raw i),⟨post (high i),.values [],[],[]⟩,
    ⟨0,Steps.one ?_⟩,⟨0,Steps.one ?_⟩,same.2⟩
  · rw [← same.1]
    exact congrArg some eq.symm
  · change transition doc ⟨high i,.start doc.body,[],[]⟩ = _
    simp only [transition,yes,ite_true]
    rw [dispatchPrecompile,dite_eq_left yes]
    rfl

private theorem earlyFailure {i : Invocation} (inactive : precompileActive (raw i) = false)
    (low : ¬2 ≤ i.gas) : Matched i := by
  refine ⟨observeExit (fault (raw i)),fault (raw i),
    ⟨fault (high i),.eval (.meter [] read),[],[.next stop]⟩,
    ⟨0,Steps.one ((push inactive).trans (ite_eq_right low))⟩,start inactive ?_,rfl,rfl⟩
  exact ⟨0,Steps.one ((feeStep i).trans (ite_eq_right low))⟩

private theorem accessFailure {i : Invocation} (inactive : precompileActive (raw i) = false)
    (enough : 2 ≤ i.gas) (low : ¬ Gas.sloadTotal (afterPush i) 0 ≤ i.gas - 2) :
    Matched i := by
  refine ⟨readEvents i (fault (afterPush i)),fault (afterPush i),readFailed i,
    ⟨1,Steps.cons (a := []) ((push inactive).trans (ite_eq_left enough)) ?_⟩,
    start inactive (toRead enough ?_),rfl,rfl⟩
  · exact Steps.one ((access inactive).trans (ite_eq_right low))
  · exact ⟨0,Steps.one ((highAccess i).trans (ite_eq_right low))⟩

private theorem paidRead {i : Invocation} (inactive : precompileActive (raw i) = false)
    (enough : 2 ≤ i.gas) (paid : Gas.sloadTotal (afterPush i) 0 ≤ i.gas - 2) :
    Matched i := by
  let s := (readOK i).evm
  let t := success (loaded (afterPush i))
  refine ⟨readEvents i (loaded (afterPush i)) ++ observeExit t,t,
    ⟨success s,.values [],[],[]⟩,⟨2,Steps.cons (a := []) ((push inactive).trans (ite_eq_left enough))
      (Steps.cons ((access inactive).trans (ite_eq_left paid)) (Steps.one (stopped inactive)))⟩,
    start inactive (toRead enough ?_),rfl,rfl⟩
  have endHigh : Segment (language doc) (readOK i) (observeExit t)
      ⟨success s,.values [],[],[]⟩ := by
    apply silent (b := ⟨s,.eval stop,[],[]⟩) rfl
    apply silent (b := ⟨s,.args (.prim "stop" []) [] [],[],[]⟩) rfl
    exact ⟨0,Steps.one rfl⟩
  obtain ⟨n,h⟩ := endHigh
  exact ⟨n+1,Steps.cons ((highAccess i).trans (ite_eq_left paid)) h⟩

/-- Includes the failed access attempt when PUSH0 succeeds but SLOAD
    cannot pay, as well as the initially warm and cold success cases. -/
theorem finite : FiniteProof source doc := by
  intro i
  cases active : precompileActive (raw i) with
  | true => exact precompiled i active
  | false =>
    by_cases enough : 2 ≤ i.gas
    · by_cases paid : Gas.sloadTotal (afterPush i) 0 ≤ i.gas - 2
      · exact paidRead active enough paid
      · exact accessFailure active enough paid
    · exact earlyFailure active enough

theorem correct : FinalTextCorrect source text := by
  obtain ⟨rawText,valid⟩ := parseWhole_iff.mp parsed
  exact ⟨doc,parsed,valid,canonical rawText,(ofFinite finite).correct⟩

end DecompilerBase.Structured.StorageWitness

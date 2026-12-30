import DecompilerBase.Formal.Step

namespace DecompilerBase.Formal

open Decompiler EvmSemantics EVM

private theorem charge_frame (k : Local) (src : ByteArray) (inv : Invocation)
    (gas base p n : Nat) (paid : base ≤ gas) :
    chargeMem ((k.frame src inv gas).consumeGas base paid) p n =
      if base + expansion k p n ≤ gas then
        .ok ((k.expand p n).frame src inv (gas-(base+expansion k p n))) else .error .OutOfGas := by
  unfold chargeMem
  by_cases fits : base+expansion k p n ≤ gas
  · have h : ((k.frame src inv gas).consumeGas base paid).canExpandMemory p n := by
      change expansion k p n ≤ gas-base; omega
    rw [dite_eq_left h,ite_eq_left fits]
    simp only [State.consumeMemExp,State.consumeGas,Local.frame,Local.expand,expansion,
      MachineState.memExpansionDelta,Nat.sub_sub]
  · have h : ¬ ((k.frame src inv gas).consumeGas base paid).canExpandMemory p n := by
      change ¬ expansion k p n ≤ gas-base; omega
    rw [dite_eq_right h,ite_eq_right fits]

private theorem charge_copy_frame (k : Local) (src : ByteArray) (inv : Invocation)
    (gas base dst p n : Nat) (paid : base ≤ gas) :
    chargeMem2 ((k.frame src inv gas).consumeGas base paid) dst n p n =
      if base + copyExpansion k dst p n ≤ gas then
        .ok ((k.expandCopy dst p n).frame src inv (gas-(base+copyExpansion k dst p n)))
      else .error .OutOfGas := by
  unfold chargeMem2
  by_cases fits : base+copyExpansion k dst p n ≤ gas
  · have h : ((k.frame src inv gas).consumeGas base paid).canExpandMemory2 dst n p n := by
      change copyExpansion k dst p n ≤ gas-base; omega
    rw [dite_eq_left h,ite_eq_left fits]
    simp only [State.consumeMemExp2,State.consumeGas,Local.frame,Local.expandCopy,copyExpansion,
      MachineState.memExpansionDelta2,Nat.sub_sub]
  · have h : ¬ ((k.frame src inv gas).consumeGas base paid).canExpandMemory2 dst n p n := by
      change ¬ copyExpansion k dst p n ≤ gas-base; omega
    rw [dite_eq_right h,ite_eq_right fits]

private theorem simple_more (k next : Local) (src : ByteArray) (inv : Invocation) (gas cost : Nat)
    (f : (h : cost ≤ gas) → Except ExecutionException State)
    (paid : ∀ h, f h = .ok (next.frame src inv (gas-cost))) :
    finish (k.frame src inv gas) (if h : cost ≤ gas then f h else .error .OutOfGas) =
      (Effect.mk cost (.more next)).apply k src inv gas := by
  by_cases h : cost ≤ gas <;> simp [h,paid,finish,Effect.apply]

private theorem checkpoint_paid {before after actual : State} {cost gas : Nat}
    (h : cost ≤ gas) (same : actual = after) :
    actual = if cost ≤ gas then after else before := by rw [ite_eq_left h,same]

private theorem checkpoint_failed {before after actual : State} {cost gas : Nat}
    (h : ¬ cost ≤ gas) (same : actual = before) :
    actual = if cost ≤ gas then after else before := by rw [ite_eq_right h,same]

/-- The reference first pays a base charge, then EXP's exponent-byte cost.
    A single checkpoint is exact because neither check can emit a world event.
    Both failures must use the original pre-instruction frame. -/
private theorem exp_correct (k : Local) (src : ByteArray) (inv : Invocation)
    (gas : Nat) (a b : UInt256) (rest : List UInt256) (stk : k.stack = a::b::rest) :
    let s := k.frame src inv gas
    let base := Gas.baseCost .Osaka .EXP
    let extra := Gas.expByteCost .Osaka b
    let next := k.advance 1 (UInt256.expFast a b :: rest)
    finish s (if h : base ≤ gas then stepF.stopArith s (s.consumeGas base h) .EXP
      else .error .OutOfGas) = (Effect.mk (base+extra) (.more next)).apply k src inv gas := by
  dsimp only
  simp only [stepF.stopArith,show (k.frame src inv gas).stack = k.stack from rfl,stk,
    show (k.frame src inv gas).fork = .Osaka from rfl]
  simp only [Effect.apply]
  split
  · rename_i hb
    simp only [show ((k.frame src inv gas).consumeGas _ hb).gasAvailable =
      gas - Gas.baseCost .Osaka .EXP from rfl]
    split <;> split <;> try omega
    · simp only [finish,State.consumeGas,State.replaceStackAndIncrPC,Local.frame,
        Local.advance,Nat.sub_sub]
    · rfl
  · split <;> first | omega | rfl

private theorem arith_correct (k : Local) (src : ByteArray) (inv : Invocation) (gas : Nat)
    (a : Operation.StopArithOps) (e : Effect) (found : arithEffect k a = some e) :
    let s := k.frame src inv gas
    finish s (if h : Gas.baseCost .Osaka (.StopArith a) ≤ gas then
      stepF.stopArith s (s.consumeGas _ h) a else .error .OutOfGas) = e.apply k src inv gas := by
  dsimp only
  cases a with
  | STOP => cases found; rfl
  | EXP =>
    simp only [arithEffect] at found
    split at found <;> try contradiction
    rename_i a b rest stk
    cases found
    exact exp_correct k src inv gas a b rest stk
  | _ =>
    simp only [arithEffect,binary,ternary,localStep] at found
    split at found <;> try contradiction
    rename_i stk
    cases found
    apply simple_more
    intro h
    simp only [stepF.stopArith,show (k.frame src inv gas).stack = k.stack from rfl,stk]
    rfl

private theorem bit_correct (k : Local) (src : ByteArray) (inv : Invocation) (gas : Nat)
    (b : Operation.CompareBitwiseOps) (e : Effect) (found : bitEffect k b = some e) :
    let s := k.frame src inv gas
    finish s (if h : Gas.baseCost .Osaka (.CompBit b) ≤ gas then
      stepF.compBit s (s.consumeGas _ h) b else .error .OutOfGas) = e.apply k src inv gas := by
  dsimp only
  cases b <;> simp only [bitEffect,unary,binary,localStep] at found <;>
    split at found <;> try contradiction
  all_goals
    rename_i stk
    cases found
    apply simple_more
    intro h
    simp only [stepF.compBit,show (k.frame src inv gas).stack = k.stack from rfl,stk]
    rfl

set_option linter.unusedSimpArgs false in
theorem effect_correct (k : Local) (src : ByteArray) (inv : Invocation) (gas : Nat)
    (o : Op) (imm : Imm) (e : Effect) (found : effect? k imm o = some e) :
    let s := k.frame src inv gas
    finish s (if h : Gas.baseCost .Osaka o.operation ≤ gas then
      o.paid s (s.consumeGas _ h) imm else .error .OutOfGas) = e.apply k src inv gas := by
  dsimp only
  cases o with
  | push p =>
    simp only [effect?] at found
    split at found
    · rename_i hw
      cases found
      apply simple_more; intro h
      simp only [Op.paid,stepF.push,hw]; rfl
    · cases found
      apply simple_more; intro h
      simp_all only [Op.paid,stepF.push]; rfl
    · contradiction
  | pop =>
    simp only [effect?] at found
    split at found
    · rename_i w rest hs
      cases found
      apply simple_more; intro h
      simp only [Op.paid,stepF.stackMemFlow,show (k.frame src inv gas).stack = k.stack from rfl,hs]; rfl
    · contradiction
  | arith a => exact arith_correct k src inv gas a e found
  | bits b => exact bit_correct k src inv gas b e found
  | dup d | swap d =>
    simp only [effect?,localStep] at found
    split at found <;> try contradiction
    rename_i item hs
    cases found
    apply simple_more
    intro h
    simp only [Op.paid,stepF.dup,stepF.swap,show (k.frame src inv gas).stack = k.stack from rfl,hs]
    rfl
  | pc | msize | dest =>
    cases found
    apply simple_more; intro h; rfl
  | load =>
    simp only [effect?] at found
    split at found <;> try contradiction
    rename_i p xs hs
    cases found
    simp only [Op.paid,stepF.stackMemFlow,show (k.frame src inv gas).stack = k.stack from rfl,hs]
    simp only [Effect.apply,loadEffect]
    split
    · rw [charge_frame]
      split <;> rename_i item eqCase <;> split at eqCase <;> cases eqCase
      · apply checkpoint_paid; omega; rfl
      · apply checkpoint_failed; omega; rfl
    · apply checkpoint_failed; omega; rfl
  | hash | copy =>
    simp only [effect?] at found
    split at found <;> try contradiction
    rename_i hs
    split at found <;> try contradiction
    cases found
    simp only [Op.paid,stepF.keccak,stepF.stackMemFlow,show (k.frame src inv gas).stack = k.stack from rfl,hs]
    simp only [Effect.apply,hashEffect,copyEffect]
    split
    · first | rw [charge_frame] | rw [charge_copy_frame]
      split <;> rename_i item eqCase <;> split at eqCase <;> cases eqCase
      · split
        · apply checkpoint_paid
          · rename_i extra
            simp only [Local.frame] at extra
            omega
          · simp only [Local.frame,State.consumeGas,State.replaceStackAndIncrPC,Local.advance,
              Local.expand,Local.expandCopy,MachineState.mcopy,Nat.sub_sub,finish]
        · apply checkpoint_failed
          · rename_i extra
            simp only [Local.frame] at extra
            omega
          · rfl
      · apply checkpoint_failed; omega; rfl
    · apply checkpoint_failed; omega; rfl
  | store | store8 | ret | rev =>
    simp only [effect?] at found
    split at found <;> try contradiction
    rename_i p v xs hs
    split at found <;> try contradiction
    cases found
    unfold Op.paid
    simp only [stepF.stackMemFlow,stepF.system]
    simp only [show (k.frame src inv gas).stack = k.stack from rfl,hs]
    unfold Effect.apply
    simp only [storeEffect,exitEffect,Bool.false_eq_true,ite_false,ite_true]
    split
    · rename_i hb
      rw [charge_frame]
      split <;> rename_i item eqCase <;> split at eqCase <;> cases eqCase <;>
        simp_all [finish,Outcome.mark,Local.frame,Local.advance,
          State.replaceStackAndIncrPC,MachineState.mstore,MachineState.mstore8,Local.expand] <;> omega
    · rename_i hb
      have no (n : Nat) {b : Nat} (h : ¬ b ≤ gas) : ¬ b+n ≤ gas := by omega
      simp only [ite_eq_right (no _ hb)]
      rfl

end DecompilerBase.Formal

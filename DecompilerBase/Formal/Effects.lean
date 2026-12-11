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
    rw [dif_pos h,if_pos fits]
    simp only [State.consumeMemExp,State.consumeGas,Local.frame,Local.expand,expansion,
      MachineState.memExpansionDelta,Nat.sub_sub]
  · have h : ¬ ((k.frame src inv gas).consumeGas base paid).canExpandMemory p n := by
      change ¬ expansion k p n ≤ gas-base; omega
    rw [dif_neg h,if_neg fits]

private theorem simple_more (k next : Local) (src : ByteArray) (inv : Invocation) (gas cost : Nat)
    (f : (h : cost ≤ gas) → Except ExecutionException State)
    (paid : ∀ h, f h = .ok (next.frame src inv (gas-cost))) :
    finish (k.frame src inv gas) (if h : cost ≤ gas then f h else .error .OutOfGas) =
      (Effect.mk cost (.more next)).apply k src inv gas := by
  by_cases h : cost ≤ gas <;> simp [h,paid,finish,Effect.apply]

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
  | stop =>
    cases found
    rfl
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
    simp only [storeEffect,exitEffect,Bool.false_eq_true,if_false,if_true]
    split
    · rename_i hb
      rw [charge_frame]
      split <;> rename_i item eqCase <;> split at eqCase <;> cases eqCase <;>
        simp_all [finish,EvmLang.Exit.mark,EvmLang.Bytes.eval,Local.frame,Local.advance,
          State.replaceStackAndIncrPC,MachineState.mstore,MachineState.mstore8,Local.expand] <;> omega
    · rename_i hb
      have no (n : Nat) {b : Nat} (h : ¬ b ≤ gas) : ¬ b+n ≤ gas := by omega
      simp only [if_neg (no _ hb)]
      rfl

end DecompilerBase.Formal

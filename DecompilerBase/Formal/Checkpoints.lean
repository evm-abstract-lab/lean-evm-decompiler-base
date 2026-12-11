import EvmSemantics.EVM.State
import EvmSemantics.EVM.Precompile

/-!
A proof index for the EVM analyser. It records the exact series of charges
and the terminal observation of one closed, interaction-free path. This
internal witness has no public syntax, interpreter entry or text format.
Only a structured document can cross the language boundary.
-/
namespace DecompilerBase.Formal
open EvmSemantics EVM

inductive Outcome where
  | stop | returned (data : List UInt8) | reverted (data : List UInt8)
  deriving DecidableEq

inductive Schedule where
  | charge (cost : Nat) (next : Schedule)
  | finish (cost : Nat) (exit : Outcome)
  deriving DecidableEq

def Schedule.steps : Schedule → Nat
  | .charge _ next => next.steps + 1
  | .finish .. => 1

structure Mark where
  gas : Nat
  halt : HaltKind
  data : ByteArray := .empty

def Outcome.mark (gas : Nat) : Outcome → Mark
  | .stop => ⟨gas,.Success,.empty⟩
  | .returned b => ⟨gas,.Returned,⟨b.toArray⟩⟩
  | .reverted b => ⟨gas,.Reverted,⟨b.toArray⟩⟩

def outOfGas (gas : Nat) : Mark := ⟨gas,.Exception .OutOfGas,.empty⟩

/-- Keep the first failure, including the pre-checkpoint frame gas. -/
def Schedule.ordinary : Schedule → Nat → List Mark
  | .charge cost next, gas =>
    if cost ≤ gas then ⟨gas-cost,.Running,.empty⟩ :: next.ordinary (gas-cost) else [outOfGas gas]
  | .finish cost action, gas =>
    if cost ≤ gas then [action.mark (gas-cost)] else [outOfGas gas]

structure Entry where
  config : PrecompileConfig
  codeAddress : AccountAddress
  calldata : ByteArray
  gas : Nat

/-- An active precompile bypasses even a nonempty source path. -/
def Schedule.trace (p : Schedule) (entry : Entry) : List Mark :=
  if active : Precompile.isPrecompileWithConfig entry.config .Osaka entry.codeAddress then
    match Precompile.runWithConfig entry.config .Osaka entry.codeAddress entry.calldata entry.gas active with
    | .success out used => [⟨entry.gas-used,.Returned,out⟩]
    | .outOfGas => [outOfGas 0]
  else p.ordinary entry.gas

end DecompilerBase.Formal

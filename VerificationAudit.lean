import Lean

open Lean

namespace TrustedProofAudit

-- This executable is compiled before any candidate import. It never elaborates
-- candidate-selected syntax or enables imported initializers/extensions.
private def stateList : Expr :=
  mkApp (mkConst ``List [Level.zero]) (mkConst `EvmSemantics.EVM.State)

private def observer : Expr := mkConst `Decompiler.fullTrace

private def passType : Expr :=
  mkApp2 (mkConst `Decompiler.Pass) stateList observer

private def passesType : Expr := mkApp (mkConst ``List [Level.zero]) passType

private def contextsType : Expr :=
  mkApp (mkConst ``Option [Level.zero]) (mkConst ``Nat)

private def decompile (source passes strategy contexts : Expr) : Expr :=
  mkAppN (mkConst `Decompiler.decompile)
    #[stateList, observer, source, passes, strategy, contexts]

private def outputIR (program : Expr) : Expr :=
  mkApp (mkConst `Decompiler.Program.toHIR) program

private def defaultType : Expr :=
  let nilPasses := mkApp (mkConst ``List.nil [Level.zero]) passType
  let noContexts := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Nat)
  let compile := Expr.lam `source (mkConst ``ByteArray)
    (outputIR (decompile (.bvar 0) nilPasses
      (mkConst `Decompiler.Structure.Strategy.dispatcher) noContexts)) .default
  mkApp (mkConst `DecompilerBase.Correct) compile

private def allModesType : Expr :=
  let result := decompile (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)
  let goal := mkAppN (mkConst `Decompiler.HIR.SoundFor)
    #[stateList, observer, .bvar 3, outputIR result]
  Expr.forallE `source (mkConst ``ByteArray)
    (.forallE `passes passesType
      (.forallE `strategy (mkConst `Decompiler.Structure.Strategy)
        (.forallE `memoryContexts contextsType goal .default) .default) .default) .default

private def executionType : Expr :=
  let result := decompile (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1)
  let machineType := mkConst `Decompiler.Machine
  let machine := mkApp (mkConst `Decompiler.machine) result
  let initial := mkApp2 (mkConst `Decompiler.Machine.start)
    machine (.bvar 0)
  let reference := mkApp2 (mkConst `Decompiler.HIR.Machine.start)
    (mkApp (mkConst `Decompiler.HIR.machine) (outputIR result)) (.bvar 0)
  let execution := mkAppN (mkConst `DecompilerBase.ExecutionCorrect)
    #[mkConst `Decompiler.IR.Activation, initial,
      mkConst `Decompiler.IR.Activation.step, mkConst `Decompiler.IR.Activation.done,
      mkConst `Decompiler.IR.Activation.observe, reference]
  let admitted := mkApp3 (mkConst ``Eq [Level.one])
    (mkApp (mkConst ``Option [Level.zero]) machineType)
    (mkApp (mkConst `Decompiler.prepare) result)
    (mkApp2 (mkConst ``Option.some [Level.zero]) machineType machine)
  let sameSource := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``ByteArray)
    (mkApp (mkConst `Decompiler.Machine.runtime) machine) (.bvar 4)
  let goal := mkApp2 (mkConst ``And) admitted (mkApp2 (mkConst ``And) sameSource execution)
  Expr.forallE `source (mkConst ``ByteArray)
    (.forallE `passes passesType
      (.forallE `strategy (mkConst `Decompiler.Structure.Strategy)
        (.forallE `memoryContexts contextsType
          (.forallE `entry (mkConst `Decompiler.Invocation) goal .default) .default) .default) .default) .default

/-- The certified language value must be the stored first field of the actual
    output structure, rather than an editable function computing a separate
    correct-looking sidecar. Read raw declaration terms, not candidate-provided
    projection metadata or environment extensions. -/
private def auditStoredOutput (env : Environment) : IO Unit := do
  let name := `Decompiler.Program.toHIR
  let some (.defnInfo info) := env.checked.get.find? name |
    throw <| IO.userError "missing actual output HIR projection"
  let program := mkConst `Decompiler.Program
  let expected := Expr.forallE `self program (mkConst `Decompiler.HIR.Program) .default
  match Kernel.isDefEq env {} info.type expected with
  | .ok true => pure ()
  | _ => throw <| IO.userError "actual output projection has a different HIR type"
  match info.value with
  | .lam _ domain (.proj structureName 0 (.bvar 0)) _ =>
    unless structureName == `Decompiler.Program && domain == program do
      throw <| IO.userError "output HIR must be the stored first projection of Decompiler.Program"
  | _ => throw <| IO.userError "output HIR must be the stored first projection of Decompiler.Program"
  IO.println "PASS: actual output HIR is the stored Program.toHIR field"

-- Recurse over actual constant types and values, deliberately ignoring cached
-- axiom metadata exported by untrusted modules and all environment extensions.
private partial def axioms (env : Environment) (pending : List Name)
    (seen : NameSet := {}) (found : Array Name := #[]) : Except String (Array Name) := do
  match pending with
  | [] => return found
  | name :: rest =>
    if seen.contains name then return ← axioms env rest seen found
    let seen := seen.insert name
    let some info := env.checked.get.find? name |
      throw s!"missing referenced constant: {name}"
    let mut used := info.type.getUsedConstants.toList
    let mut found := found
    match info with
    | .axiomInfo _ => found := found.push name
    | .defnInfo value => used := value.value.getUsedConstants.toList ++ used
    | .thmInfo value => used := value.value.getUsedConstants.toList ++ used
    | .opaqueInfo value => used := value.value.getUsedConstants.toList ++ used
    | .inductInfo value => used := value.ctors ++ used
    | _ => pure ()
    axioms env (used ++ rest) seen found

private def audit (env : Environment) (name : Name) (expected : Expr) : IO Unit := do
  let some (.thmInfo info) := env.checked.get.find? name |
    throw <| IO.userError s!"missing required theorem: {name}"
  unless info.levelParams.isEmpty do
    throw <| IO.userError s!"unexpected universe parameters: {name}"
  match Kernel.check env {} expected with
  | .error _ => throw <| IO.userError s!"trusted expected type is ill-typed: {name}"
  | .ok _ => pure ()
  match Kernel.isDefEq env {} info.type expected with
  | .ok true => pure ()
  | _ => throw <| IO.userError s!"theorem type does not match fixed contract: {name}"
  -- Also typecheck the delivered proof value itself; complete fresh replay of
  -- all dependency declarations remains the separate leanchecker gate.
  match Kernel.check env {} info.value with
  | .error _ => throw <| IO.userError s!"kernel rejected theorem proof: {name}"
  | .ok actual =>
    unless Kernel.isDefEqGuarded env {} actual expected do
      throw <| IO.userError s!"proof does not establish the fixed contract: {name}"
  let dependencies ← match axioms env [name] with
    | .ok dependencies => pure dependencies
    | .error message => throw <| IO.userError message
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for dependency in dependencies do
    unless allowed.contains dependency do
      throw <| IO.userError s!"unapproved axiom in {name}: {dependency}"
  IO.println s!"PASS: {name}; fixed kernel-checked type; axioms {dependencies}"

def run : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `DecompilerBaseAcceptance }] {}
    (trustLevel := 0) (loadExts := false)
  auditStoredOutput env
  audit env `DecompilerBaseAcceptance.default_entry defaultType
  audit env `DecompilerBaseAcceptance.all_modes allModesType
  audit env `DecompilerBaseAcceptance.actual_execution executionType
  let actualHIR := Expr.lam `source (mkConst ``ByteArray)
    (mkApp (mkConst `Decompiler.Program.toHIR)
      (decompile (.bvar 0) (mkApp (mkConst ``List.nil [Level.zero]) passType)
        (mkConst `Decompiler.Structure.Strategy.dispatcher) (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Nat)))) .default
  audit env `DecompilerBaseAcceptance.formal_text
    (mkApp2 (mkConst `DecompilerBase.Formal.GeneratorCorrect) (mkConst `Decompiler.Formal.generate) actualHIR)
  audit env `DecompilerBaseAcceptance.formal_wire
    (mkApp2 (mkConst `DecompilerBase.Formal.WireCorrect) (mkConst `Decompiler.Formal.generate)
      (mkConst `Decompiler.Formal.artifact))
  audit env `DecompilerBaseAcceptance.expression_wire
    (mkApp2 (mkConst `DecompilerBase.Formal.ExpressionWireCorrect) (mkConst `Decompiler.Formal.expressionText)
      (mkConst `Decompiler.Formal.artifact))

end TrustedProofAudit

def main : IO UInt32 := do
  try
    TrustedProofAudit.run
    return 0
  catch error =>
    IO.eprintln s!"FAIL: {error}"
    return 1

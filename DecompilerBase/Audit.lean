import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace DecompilerBase.Audit

/-- This predicate is elaborated in the trusted base, before importing any
    candidate. In particular, no candidate `BEq Name` instance participates. -/
private def approved (name : _root_.Lean.Name) : _root_.Bool :=
  _root_.Bool.or (_root_.Lean.Name.beq name `propext)
    (_root_.Bool.or (_root_.Lean.Name.beq name `Classical.choice)
      (_root_.Lean.Name.beq name `Quot.sound))

private def check (name : _root_.Lean.Name) : _root_.Lean.Elab.Command.CommandElabM Unit := do
  let _ ← _root_.Lean.getConstInfo name
  let dependencies ← _root_.Lean.collectAxioms name
  unless _root_.Array.all dependencies approved do
    _root_.Lean.throwError "unapproved axioms in {name}: {dependencies}"

/-- The trusted audit chooses all target names itself. Its references, monad
    instances, equality, and error reporting are compiled before the candidate.
    The acceptance file calls this fixed function with no candidate arguments. -/
def checkAcceptance : _root_.Lean.Elab.Command.CommandElabM Unit := do
  check `DecompilerBaseAcceptance.all_modes
  check `DecompilerBaseAcceptance.default_entry
  check `DecompilerBaseAcceptance.actual_execution
  check `DecompilerBaseAcceptance.formal_text
  check `DecompilerBaseAcceptance.formal_wire
  check `DecompilerBaseAcceptance.expression_wire

end DecompilerBase.Audit

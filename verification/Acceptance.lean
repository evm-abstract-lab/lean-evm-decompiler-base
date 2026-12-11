-- This file is copied by the base-owned verifier after candidate sources have
-- been imported into a fresh workspace. The candidate cannot select its target.
import Decompiler.Soundness
import Decompiler.Contract
import Decompiler.Formal.Artifact
import DecompilerBase.Contract
import DecompilerBase.Audit

namespace DecompilerBaseAcceptance

/-- Cover the actual public implementation, every byte string, both/all
    implementation strategies, all context budgets, and verified extra passes. -/
theorem all_modes (source : _root_.ByteArray)
    (passes : _root_.List (_root_.Decompiler.Pass _root_.Decompiler.fullTrace))
    (strategy : _root_.Decompiler.Structure.Strategy)
    (memoryContexts : _root_.Option _root_.Nat) :
    _root_.Decompiler.HIR.SoundFor _root_.Decompiler.fullTrace source
      (_root_.Decompiler.decompile _root_.Decompiler.fullTrace source passes strategy memoryContexts).toHIR :=
  _root_.Decompiler.decompile_hir_sound _root_.Decompiler.fullTrace source passes strategy memoryContexts

/-- Also require an unconditional concrete public entry. This prevents the
    configuration quantifier from being the sole route to acceptance. -/
theorem default_entry :
    _root_.DecompilerBase.Correct (fun source =>
      (_root_.Decompiler.decompile _root_.Decompiler.fullTrace source
        _root_.List.nil _root_.Decompiler.Structure.Strategy.dispatcher _root_.Option.none).toHIR) :=
  fun source => _root_.DecompilerBaseAcceptance.all_modes source
    _root_.List.nil _root_.Decompiler.Structure.Strategy.dispatcher _root_.Option.none

/-- Bind the optimized executor to the same actual output IR. The transition,
    halt test, observation and starting entry are named explicitly; an editable
    implementation-side `Allows` predicate cannot stand in for this obligation. -/
theorem actual_execution (source : _root_.ByteArray)
    (passes : _root_.List (_root_.Decompiler.Pass _root_.Decompiler.fullTrace))
    (strategy : _root_.Decompiler.Structure.Strategy)
    (memoryContexts : _root_.Option _root_.Nat)
    (entry : _root_.Decompiler.Invocation) :
    _root_.Decompiler.prepare
        (_root_.Decompiler.decompile _root_.Decompiler.fullTrace source passes strategy memoryContexts) =
      _root_.Option.some (_root_.Decompiler.machine
        (_root_.Decompiler.decompile _root_.Decompiler.fullTrace source passes strategy memoryContexts)) ∧
    (_root_.Decompiler.machine
      (_root_.Decompiler.decompile _root_.Decompiler.fullTrace source passes strategy memoryContexts)).runtime = source ∧
    _root_.DecompilerBase.ExecutionCorrect
      ((_root_.Decompiler.machine
        (_root_.Decompiler.decompile _root_.Decompiler.fullTrace source passes strategy memoryContexts)).start entry)
      _root_.Decompiler.IR.Activation.step
      _root_.Decompiler.IR.Activation.done
      _root_.Decompiler.IR.Activation.observe
      ((_root_.Decompiler.HIR.machine
        (_root_.Decompiler.decompile _root_.Decompiler.fullTrace source passes strategy memoryContexts).toHIR).start entry) :=
  ⟨(_root_.Decompiler.decompile_admitted source passes strategy memoryContexts).1,
    (_root_.Decompiler.decompile_admitted source passes strategy memoryContexts).2,
    _root_.Decompiler.decompile_execution_correct source passes strategy memoryContexts entry⟩

theorem formal_text :
    _root_.DecompilerBase.Formal.GeneratorCorrect _root_.Decompiler.Formal.generate (fun src =>
      (_root_.Decompiler.decompile _root_.Decompiler.fullTrace src
        _root_.List.nil _root_.Decompiler.Structure.Strategy.dispatcher _root_.Option.none).toHIR) :=
  _root_.Decompiler.Formal.generate_correct

theorem formal_wire :
    _root_.DecompilerBase.Formal.WireCorrect _root_.Decompiler.Formal.generate _root_.Decompiler.Formal.artifact :=
  _root_.Decompiler.Formal.artifact_correct

theorem expression_wire :
    _root_.DecompilerBase.Formal.ExpressionWireCorrect _root_.Decompiler.Formal.expressionText
      _root_.Decompiler.Formal.artifact :=
  _root_.Decompiler.Formal.expression_wire_correct

run_cmd _root_.DecompilerBase.Audit.checkAcceptance

end DecompilerBaseAcceptance

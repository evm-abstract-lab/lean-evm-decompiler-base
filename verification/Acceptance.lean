-- This file is copied by the base-owned verifier after candidate sources have
-- been imported into a fresh workspace. The candidate cannot select its target.
import Decompiler.Soundness
import DecompilerBase.Contract
import DecompilerBase.Audit

namespace DecompilerBaseAcceptance

/-- Cover the actual public implementation, every byte string, both/all
    implementation strategies, all context budgets, and verified extra passes. -/
theorem all_modes (source : _root_.ByteArray)
    (passes : _root_.List _root_.DecompilerBase.FullTracePass)
    (strategy : _root_.Decompiler.Structure.Strategy)
    (memoryContexts : _root_.Option _root_.Nat) :
    _root_.Decompiler.SoundFor _root_.Decompiler.fullTrace source
      (_root_.Decompiler.decompile _root_.Decompiler.fullTrace source passes strategy memoryContexts) :=
  _root_.Decompiler.decompile_sound _root_.Decompiler.fullTrace source passes strategy memoryContexts

/-- Also require an unconditional concrete public entry. This prevents the
    configuration quantifier from being the sole route to acceptance. -/
theorem default_entry :
    _root_.DecompilerBase.Correct (fun source =>
      _root_.Decompiler.decompile _root_.Decompiler.fullTrace source
        _root_.List.nil _root_.Decompiler.Structure.Strategy.dispatcher _root_.Option.none) :=
  fun source => _root_.DecompilerBaseAcceptance.all_modes source
    _root_.List.nil _root_.Decompiler.Structure.Strategy.dispatcher _root_.Option.none

run_cmd _root_.DecompilerBase.Audit.checkAcceptance

end DecompilerBaseAcceptance

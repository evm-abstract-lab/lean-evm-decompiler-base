import DecompilerBase.Pass
import DecompilerBase.Execution

namespace DecompilerBase

/-- The public contract fixes the observation to every finite full-state trace.
    It keeps all three fields of `SoundFor`: source admission/identity, exact
    behavioral equivalence, and coverage of reachable normal in-frame edges.
    There is no bytecode-validity premise or implementation-selected observer. -/
def Correct (compile : ByteArray → Decompiler.HIR.Program) : Prop :=
  ∀ source, Decompiler.HIR.SoundFor Decompiler.fullTrace source (compile source)

/-- A reusable implementation must supply a proof about its own output. This
    structure does not by itself bind a CLI, serializer, or native executable. -/
structure CertifiedDecompiler where
  compile : ByteArray → Decompiler.HIR.Program
  correct : Correct compile

/-- Optimizers may change independently of the semantic base when their
    preservation proof targets the fixed full-trace observation. -/
abbrev FullTracePass := Decompiler.HIR.Pass Decompiler.fullTrace

/-- Compose any list of verified passes without weakening the public contract. -/
def CertifiedDecompiler.optimize (compiler : CertifiedDecompiler)
    (passes : List FullTracePass) : CertifiedDecompiler where
  compile := fun source =>
    passes.foldl (fun ir pass => pass.run source ir) (compiler.compile source)
  correct := fun source => Decompiler.HIR.Pass.fold_sound (compiler.correct source) passes

end DecompilerBase

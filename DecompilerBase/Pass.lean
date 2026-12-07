import DecompilerBase.Semantics

namespace Decompiler.HIR

open EvmSemantics.EVM

/-- Every pass preserves admission, the chosen finite observations and CFG coverage. -/
structure Pass {α : Type} (observe : List State → Option α) where
  run : ByteArray → Program → Program
  preserves : ∀ code ir, SoundFor observe code ir → SoundFor observe code (run code ir)

theorem Pass.fold_sound {α : Type} {observe : List State → Option α} {code : ByteArray}
    {ir : Program} (sound : SoundFor observe code ir) (passes : List (Pass observe)) :
    SoundFor observe code (passes.foldl (fun p pass => pass.run code p) ir) := by
  apply List.foldlRecOn (motive := SoundFor observe code) passes
  · exact sound
  · intro p ih pass _
    exact pass.preserves code p ih

end Decompiler.HIR

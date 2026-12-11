import DecompilerBase.Formal.Structured
import Lean.Data.Json
import EvmSemantics.Data.Hex

/-!
One publication contract. The acceptance template supplies the actual three
production functions and the actual HIR projection. A candidate cannot change
the semantics by choosing a different observation function.
-/
namespace DecompilerBase.Structured
open Decompiler

def GeneratorCorrect (generate : ByteArray → Delivery) (actualHIR : ByteArray → HIR.Program) : Prop :=
  ∃ producer : Producer, ∀ src,
    (generate src).hir = actualHIR src ∧ HIR.SoundFor fullTrace src (generate src).hir ∧
    (generate src).high = Structured.decompile producer src ∧
    ∀ out, (generate src).high = .ok out → Correct src out

theorem generator_sound (produce : Producer) (hir : ByteArray → HIR.Program)
    (certified : ∀ src, HIR.SoundFor fullTrace src (hir src)) :
    GeneratorCorrect (fun src => ⟨hir src, Structured.decompile produce src⟩) hir :=
  ⟨produce,fun src => ⟨rfl,certified src,rfl,fun _ ok =>
    actual_output_sound produce (Structured.decompile produce) (fun _ => rfl) ok⟩⟩

/-- The CLI has a reading and a canonical projection. They must come from
    the same checked document. Neither can silently display a failed result. -/
def CommandCorrect (generate : ByteArray → Delivery)
    (command : Bool → ByteArray → Except Diagnostic String) : Prop :=
  ∀ full src, command full src =
    (generate src).high.map (fun output => if full then output.text else output.reading)

/-- The on-wire document and visible expression are both fixed. A certified
    label also requires a semantic proof for the bytes in this request. -/
def WireCorrect (generate : ByteArray → Delivery) (emit : ByteArray → Lean.Json) : Prop :=
  ∀ src, let document := emit src
    let formal := document.getObjValD "formal"
    document.getObjValD "source" = .str ("0x" ++ EvmSemantics.Hex.bytesToHex src) ∧
    match (generate src).high with
    | .ok out => formal.getObjValD "status" = .str "certified" ∧
        formal.getObjValD "text" = .str out.text ∧
        formal.getObjValD "reading" = .str out.reading ∧ Correct src out
    | .error err => formal.getObjValD "status" = .str "hir-only" ∧
        formal.getObjValD "pc" = Lean.toJson err.pc ∧ formal.getObjValD "reason" = .str err.reason ∧
        formal.getObjValD "text" = .null ∧ formal.getObjValD "reading" = .null

end DecompilerBase.Structured

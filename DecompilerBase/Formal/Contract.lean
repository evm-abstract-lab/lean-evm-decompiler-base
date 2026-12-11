import DecompilerBase.Formal.Derive
import DecompilerBase.Contract
import Lean.Data.Json
import EvmSemantics.Data.Hex

namespace DecompilerBase.Formal

open Decompiler

/-- Version identity and the entire byte image travel with the ordered witness.
    Byte equality keeps even different sources with equal semantics distinct. -/
structure Certificate where
  source : ByteArray
  language : String
  profile : String
  fork : String
  model : String
  rows : List Row
  deriving DecidableEq

structure Output where
  text : String
  certificate : Certificate
  deriving DecidableEq

def certify {src} (p : Checked src {}) : Output :=
  ⟨(EvmLang.printLocated p.program).text,
    ⟨src,"evm-lang/1","unrestricted-message","Osaka","2f8714d6ba960a3de67720019b54513f5bc1a2e3",p.rows⟩⟩

def produce (source : ByteArray) : Except Failure Output := (analyze source).map certify

/-- Independent fixed checker. Reconstruct the derivation from the supplied
    physical bytes, then check every delivered field, including the full text. -/
def check (source : ByteArray) (out : Output) : Bool :=
  match analyze source with
  | .error _ => false
  | .ok p => decide (out = certify p)

theorem check_sound {source out} (ok : check source out = true) : FinalTextCorrect source out.text := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i p h
    have same := of_decide_eq_true ok
    subst out
    exact p.correct

/-- Direct instruction provenance is checked against the supplied source and
    the actual parsed text. Costs and effects are tied to each decoded site.
    This theorem makes no assertion about auxiliary visual dependencies. -/
theorem check_located {source out} (ok : check source out = true) :
    out.certificate.source = source ∧
    ∃ program, EvmLang.parseWhole out.text = some program ∧
      Located source {} program out.certificate.rows ∧
      Covers source 0 out.certificate.rows ∧ out.certificate.rows.length = program.steps := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i p _
    have same := of_decide_eq_true ok
    subst out
    exact ⟨rfl,p.program,EvmLang.parse_printLocated _,p.located,p.located.coverage⟩

theorem produced_checked {src out} (h : produce src = .ok out) : check src out = true := by
  unfold produce at h
  unfold check
  cases a : analyze src with
  | error f => simp [a,Except.map] at h
  | ok p =>
    simp [a,Except.map] at h ⊢
    exact h.symm

/-- Real public delivery always retains its base-certified HIR, including on
    a diagnosed high-level rejection. -/
structure Delivery where
  hir : HIR.Program
  high : Except Failure Output

def GeneratorCorrect (generate : ByteArray → Delivery) (actualHIR : ByteArray → HIR.Program) : Prop :=
  ∀ src, (generate src).hir = actualHIR src ∧ HIR.SoundFor fullTrace src (generate src).hir ∧
    (generate src).high = produce src ∧
    ∀ out, (generate src).high = .ok out → check src out = true ∧ FinalTextCorrect src out.text

/-- The external envelope carries the same input and outcome as the public
    typed delivery. A rejected program cannot appear as a certified document. -/
def WireCorrect (generate : ByteArray → Delivery) (emit : ByteArray → Lean.Json) : Prop :=
  ∀ src, let document := emit src
    let formal := document.getObjValD "formal"
    document.getObjValD "source" = .str ("0x" ++ EvmSemantics.Hex.bytesToHex src) ∧
    match (generate src).high with
    | .ok out => formal.getObjValD "status" = .str "certified" ∧
        formal.getObjValD "text" = .str out.text ∧ FinalTextCorrect src out.text
    | .error err => formal.getObjValD "status" = .str "hir-only" ∧
        formal.getObjValD "pc" = Lean.toJson err.pc ∧ formal.getObjValD "reason" = .str err.reason

theorem decompile_sound (generate : ByteArray → Delivery) (actualHIR : ByteArray → HIR.Program)
    (hir : ∀ src, (generate src).hir = actualHIR src)
    (previous : ∀ src, HIR.SoundFor fullTrace src (actualHIR src))
    (fixed : ∀ src, (generate src).high = produce src) : GeneratorCorrect generate actualHIR := by
  intro src
  refine ⟨hir src,hir src ▸ previous src,fixed src,?_⟩
  intro out accepted
  have ok := produced_checked ((fixed src).symm.trans accepted)
  exact ⟨ok,check_sound ok⟩

end DecompilerBase.Formal

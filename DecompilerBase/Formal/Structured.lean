import DecompilerBase.Contract
import DecompilerBase.Formal.Equivalence
import EvmLang.Check

/-!
The production boundary for proof-carrying structured text. No recovery
algorithm is imported. A producer supplies local simulation evidence, never
a configurable evaluator, observation relation, acceptance predicate or
axiom. The source can be any byte array. All invocations, including all
entry gas amounts, are universally quantified *after* the text is fixed.
-/
namespace DecompilerBase.Structured

open Decompiler EvmLang.High

def FinalTextCorrect (source : ByteArray) (text : String) : Prop :=
  ∃ d, parseWhole text = some d ∧ d.valid = true ∧ d.pretty = text ∧
    ∀ inv : Invocation,
      Equivalent reference (inv.start source) (language d) (d.start (input inv))

/-- The exact formal string, default reading and occurrence maps are all
    part of the output. An offset into one view cannot index the other. -/
structure Output where
  text : String
  reading : String
  formalSpans : List Span
  readingSpans : List Span
  deriving DecidableEq

def render (d : Document) : Output :=
  ⟨d.pretty,d.reading,(d.located true).spans,(d.located false).spans⟩

def Correct (src : ByteArray) (out : Output) : Prop :=
  FinalTextCorrect src out.text ∧
  ∃ d, parseWhole out.text = some d ∧ out = render d

/-- A kernel-checked proof of local obligations is mandatory *before* a
    candidate can be presented. The Boolean check below only tests the
    bindings and syntax. A naked Boolean from an untrusted process is not
    evidence for any of these propositions. -/
structure Evidence where
  source : ByteArray
  document : Document
  proof : Certificate source document

def check (src : ByteArray) (out : Output) (e : Evidence) : Bool :=
  decide (e.source = src ∧ parseWhole out.text = some e.document ∧ out = render e.document)

theorem check_sound {src out e} (h : check src out e = true) : Correct src out := by
  obtain ⟨rfl,parsed,equal⟩ := of_decide_eq_true h
  obtain ⟨raw,valid⟩ := parseWhole_iff.mp parsed
  exact ⟨⟨e.document,parsed,valid,canonical raw,e.proof.correct⟩,e.document,parsed,equal⟩

theorem check_replay {src out e} (ok : check src out e = true) {p}
    (parsed : parseWhole out.text = some p) :
    p = e.document ∧ out.reading = p.reading ∧
    (∀ i n, p.run i n = e.document.run i n) := by
  have h := (of_decide_eq_true ok).2
  cases Option.some.inj (parsed.symm.trans h.1)
  exact ⟨rfl,by rw [h.2]; rfl,fun _ _ => rfl⟩

structure Diagnostic where
  pc : Option Nat
  node : Option Path
  reason : String

/-- The output branch always goes through the trusted rendering and check.
    A producer can return a diagnostic at any time. -/
abbrev Producer := ByteArray → Except Diagnostic Evidence

def publish (src : ByteArray) (e : Evidence) : Except Diagnostic Output :=
  let out := render e.document
  if check src out e then .ok out
  else .error ⟨none,some [0],"source, round-trip or static validation failed"⟩

def decompile (generate : Producer) (source : ByteArray) : Except Diagnostic Output :=
  (generate source).bind (publish source)

theorem publish_sound {src e out} (ok : publish src e = .ok out) :
    check src out e = true ∧ Correct src out := by
  unfold publish at ok
  dsimp only at ok
  split at ok
  · rename_i checked
    cases ok
    exact ⟨checked,check_sound checked⟩
  · contradiction

theorem decompile_sound (generate : Producer) {src out}
    (ok : decompile generate src = .ok out) :
    FinalTextCorrect src out.text ∧
    (∃ d, parseWhole out.text = some d ∧ out = render d) ∧
    ∃ e, generate src = .ok e ∧ check src out e = true := by
  unfold decompile at ok
  cases h : generate src with
  | error failure => simp [h,Except.bind] at ok
  | ok e =>
    have checked := publish_sound (src := src) (e := e) (out := out) (by
      simpa [h,Except.bind] using ok)
    exact ⟨checked.2.1,checked.2.2,e,rfl,checked.1⟩

/-- A future implementation may provide a different entry point, but the
    proof must relate its actual returned output to this checked boundary.
    Equality of the internal AST alone is insufficient. -/
theorem actual_output_sound (generate : Producer)
    (actual : ByteArray → Except Diagnostic Output)
    (bound : ∀ src, actual src = decompile generate src)
    {src out} (ok : actual src = .ok out) : Correct src out := by
  rw [bound] at ok
  have h := decompile_sound generate ok
  exact ⟨h.1,h.2.1⟩

structure Delivery where
  hir : HIR.Program
  high : Except Diagnostic Output

def deliver (hir : CertifiedDecompiler) (generate : Producer) (src : ByteArray) : Delivery :=
  ⟨hir.compile src,decompile generate src⟩

theorem deliver_sound (hir : CertifiedDecompiler) (generate : Producer) (src : ByteArray) :
    HIR.SoundFor fullTrace src (deliver hir generate src).hir ∧
    ∀ out, (deliver hir generate src).high = .ok out → Correct src out :=
  ⟨hir.correct src,fun _ ok => actual_output_sound generate (decompile generate) (fun _ => rfl) ok⟩

/-- A specialization never discharges the general contract. The explicit
    witness prevents a vacuous assertion over an empty input class. -/
def Specialized (src : ByteArray) (text : String) («requires» : Invocation → Prop) : Prop :=
  (∃ inv, requires inv) ∧ ∃ d, parseWhole text = some d ∧
    ∀ inv : Invocation, requires inv →
      Equivalent reference (inv.start src) (language d) (d.start (input inv))

theorem FinalTextCorrect.specialize {src text} (ok : FinalTextCorrect src text)
    {requires : Invocation → Prop} (nonempty : ∃ inv, requires inv) :
    Specialized src text requires := by
  obtain ⟨d,parsed,_,_,eq⟩ := ok
  exact ⟨nonempty,d,parsed,fun i _ => eq i⟩

end DecompilerBase.Structured

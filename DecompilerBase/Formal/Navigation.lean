import DecompilerBase.Formal.Bridge

/-!
Occurrence identity and navigation are separate from behaviour. These are
contracts for evidence supplied with future source maps. No candidate gets
a claim of data dependence from a span check alone.
-/
namespace DecompilerBase.Structured.Navigation

open Decompiler EvmSemantics EVM EvmLang.High

inductive Role where
  | region | value | resource
  deriving Repr, DecidableEq

structure Site where
  pc : Nat
  hirIndex : Nat
  first : Nat
  past : Nat
  deriving Repr, DecidableEq

/-- The PC must be a physical opcode boundary. An immediate can be a
    byte origin but cannot be used as a new instruction. Require the
    concrete HIR slot to contain the very instruction for that opcode. -/
def Physical (src : ByteArray) (hir : HIR.Program) (site : Site) : Prop :=
  hir.source = src ∧ site.hirIndex = site.pc ∧
  (∃ pre op post, decode src.toList = pre ++ op :: post ∧
    codeSize pre = site.pc ∧ site.pc ≤ site.first ∧ site.first < site.past ∧
    site.past ≤ site.pc + op.size ∧ site.past ≤ src.size) ∧
  ∃ inst, hir.executable.statements[site.hirIndex]? = some inst ∧
    (IR.Body.ofBytes src).statements[site.pc]? = some inst

structure Claim where
  node : Path
  role : Role
  origins : List Site
  deriving Repr, DecidableEq

def present (view : Located) (node : Path) : Prop :=
  ∃ span ∈ view.spans, span.path = node ∧ span.first < span.past ∧
    span.past ≤ view.text.utf8ByteSize

/-- A well-formed address book carries no semantic provenance claim. -/
def LocatedClaim (src : ByteArray) (hir : HIR.Program) (d : Document) (c : Claim) : Prop :=
  present (d.located true) c.node ∧ present (d.located false) c.node ∧
  c.origins ≠ [] ∧ ∀ site ∈ c.origins, Physical src hir site

/-- A conservative whole-program region for the main expression. It must
    contain *every* reachable physical instruction of the root frame. The
    quantifier includes paths with failure and zero observable events so
    far. No bytecode is invented for precompiles or implicit end-of-code. -/
def RootCoverage (src : ByteArray) (c : Claim) : Prop :=
  c.node = [0] ∧ c.role = .region ∧
  ∀ (inv : Invocation) n es s, Steps reference n (inv.start src) es s →
    s.callStack = [] → s.isRunning = true → precompileActive s = false →
    s.pc.toNat < src.size →
    ∃ site ∈ c.origins, site.pc = s.pc.toNat ∧ site.first = site.pc

/-- Proof-carrying acceptance for a coarse, explicitly conservative region.
    Finer semantic claims require separate evidence. A set of in-range PCs
    does not become a value slice or a cost explanation by relabelling it. -/
structure RootEvidence (src : ByteArray) (hir : HIR.Program) (out : Output) (c : Claim) where
  parsed : Document
  link : parseWhole out.text = some parsed
  correctView : out = render parsed
  locations : LocatedClaim src hir parsed c
  coverage : RootCoverage src c

theorem reachable_site {src hir out c} (ok : RootEvidence src hir out c)
    (hirOK : HIR.SoundFor fullTrace src hir) (inv : Invocation)
    {events last} (path : IRTrace src hir inv events last)
    (top : last.callStack = []) (live : last.isRunning = true)
    (ordinary : precompileActive last = false) (physical : last.pc.toNat < src.size) :
    ∃ site ∈ c.origins, site.hirIndex = last.pc.toNat ∧
      site.first = last.pc.toNat ∧ Physical src hir site := by
  obtain ⟨n,steps⟩ := (ir_iff hirOK inv events last).mp path
  obtain ⟨site,member,pc,start⟩ :=
    ok.coverage.2.2 inv n events last steps top live ordinary physical
  have valid := ok.locations.2.2.2 site member
  exact ⟨site,member,valid.2.1.trans pc,start.trans pc,valid⟩

/-- Keep every matching occurrence when a site is shared or duplicated. -/
def reverse (claims : List Claim) (byte : Nat) : List Claim :=
  claims.filter fun c => c.origins.any (fun s => decide (s.first ≤ byte ∧ byte < s.past))

theorem reverse_iff {claims byte c} : c ∈ reverse claims byte ↔
    c ∈ claims ∧ ∃ site ∈ c.origins, site.first ≤ byte ∧ byte < site.past := by
  simp [reverse,List.any_eq_true]

end DecompilerBase.Structured.Navigation

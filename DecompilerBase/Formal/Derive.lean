import DecompilerBase.Formal.Effects

namespace DecompilerBase.Formal

open Decompiler EvmSemantics EVM

structure Row where
  pc : Nat
  width : Nat
  opcode : Nat
  cost : Nat
  deriving Repr, DecidableEq

structure Failure where
  pc : Nat
  reason : String
  deriving Repr, DecidableEq

/-- A direct source range contains a real opcode byte and its entire physical
    PUSH payload. No virtual zero padding can appear as a source byte. -/
def Row.Physical (row : Row) (src : ByteArray) : Prop :=
  ∃ byte : UInt8, src[row.pc]? = some byte ∧ row.opcode = byte.toNat ∧
    row.width = 1 + pushWidth byte ∧ row.pc + row.width ≤ src.size

def Site.row {src k} (site : Site src k) (cost : Nat) : Row :=
  ⟨k.pc.toNat,site.width,site.byte.toNat,cost⟩

theorem Site.row_physical {src k} (site : Site src k) (cost : Nat) :
    (site.row cost).Physical src := by
  refine ⟨site.byte,site.physical,rfl,rfl,?_⟩
  obtain ⟨inside,_⟩ := getElem?_eq_some_iff.mp site.physical
  have full := site.complete
  change k.pc.toNat + (1 + pushWidth site.byte) ≤ src.size
  omega

/-- Physical intervals partition the entire suffix starting at the supplied
    byte position. In particular the next row starts exactly at the previous
    end, and the final end is the size of the source image. -/
def Covers (src : ByteArray) : Nat → List Row → Prop
  | pos, [] => pos = src.size
  | pos, row::rest =>
    row.pc = pos ∧ row.Physical src ∧ Covers src (row.pc + row.width) rest

/-- Bind each static syntax row to its decoded source site and its calculated
    cost. Static coverage does not imply that all sites execute for every gas
    budget, nor that a given data-dependency set is minimal. -/
inductive Located (src : ByteArray) : Local → EvmLang.Program → List Row → Prop where
  | more {k next cost tail rows} (site : Site src k)
      (effect : effect? k site.imm site.op = some ⟨cost,.more next⟩)
      (adjacent : next.pc.toNat = k.pc.toNat + site.width)
      (rest : Located src next tail rows) :
      Located src k (.charge cost tail) (site.row cost::rows)
  | last {k next cost out} (site : Site src k)
      (effect : effect? k site.imm site.op = some ⟨cost,.exit next out⟩)
      (endOfImage : k.pc.toNat + site.width = src.size) :
      Located src k (.finish cost out) [site.row cost]

theorem Located.coverage {src k p rows} (h : Located src k p rows) :
    Covers src k.pc.toNat rows ∧ rows.length = p.steps := by
  induction h with
  | more site _ adjacent _ ih =>
    exact ⟨⟨rfl,site.row_physical _,adjacent ▸ ih.1⟩,congrArg Nat.succ ih.2⟩
  | last site _ last => exact ⟨⟨rfl,site.row_physical _,last⟩,rfl⟩

/-- Every row retrieved by index or membership refers to actual bytes, even
    when a consumer inspects it without walking the rest of the certificate. -/
theorem Covers.physical {src pc rows} (h : Covers src pc rows) {row : Row} (mem : row ∈ rows) :
    row.Physical src := by
  induction rows generalizing pc with
  | nil => contradiction
  | cons first rest ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact h.2.1
    · exact ih h.2.2 later

structure Checked (src : ByteArray) (k : Local) where
  program : EvmLang.Program
  rows : List Row
  located : Located src k program rows
  sound : ∀ inv gas, ordinary inv → ExactRun (k.frame src inv gas) (program.ordinary gas)

private theorem worldFrame (k n : Local) (src : ByteArray) (inv : Invocation) (g h : Nat) :
    SameWorld (k.frame src inv g) (n.frame src inv h) := ⟨rfl,rfl,rfl,rfl⟩

private theorem exhausted (k : Local) (src : ByteArray) (inv : Invocation) (g : Nat)
    (quiet : noInteraction (k.frame src inv g) = true)
    (step : Osaka.next (k.frame src inv g) = {k.frame src inv g with halt := .Exception .OutOfGas}) :
    ExactRun (k.frame src inv g) [EvmLang.outOfGas g] :=
  ExactRun.cons rfl quiet step ⟨rfl,rfl,rfl,rfl⟩ rfl (.done rfl)

private theorem endFrame (k n : Local) (src : ByteArray) (inv : Invocation) (g h : Nat) (out : EvmLang.Exit)
    (quiet : noInteraction (k.frame src inv g) = true)
    (step : Osaka.next (k.frame src inv g) =
      {n.frame src inv h with halt := (out.mark h).halt, hReturn := (out.mark h).data}) :
    ExactRun (k.frame src inv g) [out.mark h] := by
  cases out <;> exact ExactRun.cons rfl quiet step ⟨rfl,rfl,rfl,rfl⟩ rfl (.done rfl)

private def siteFailure (src : ByteArray) (k : Local) : String := Id.run do
  let pc := k.pc.toNat
  let some byte := src[pc]? | return "missing explicit terminal instruction"
  if pushWidth byte > src.size-(pc+1) then return "truncated PUSH immediate"
  let some (opcode,_) := decode src pc | return "invalid or unavailable Osaka opcode"
  if (op? opcode).isNone then return "opcode outside certified fragment"
  return "EVM stack capacity exceeded"

def derive (src : ByteArray) (k : Local) : Nat → Except Failure (Checked src k)
  | 0 => .error ⟨k.pc.toNat,"instruction budget"⟩
  | fuel+1 => do
    let pc := k.pc.toNat
    let some site := site? src k | throw ⟨pc,siteFailure src k⟩
    match found : effect? k site.imm site.op with
    | none => throw ⟨pc,if k.stack.length < site.op.operation.popArity then "operand stack underflow"
                        else "constant memory exceeds materialization limit"⟩
    | some ⟨cost,change⟩ =>
      let row := site.row cost
      match form : change with
      | .more next =>
        if adjacent : next.pc.toNat = pc+site.width then
          let tail ← derive src next fuel
          return ⟨.charge cost tail.program,row::tail.rows,
            .more site (by rw [form] at found; exact found) adjacent tail.located,
            fun inv gas normal => by
              have step := (site.step inv gas normal).trans (effect_correct k src inv gas _ _ _ found)
              have quiet := site.quiet inv gas
              by_cases pays : cost ≤ gas
              · simp only [Effect.apply,if_pos pays,form] at step
                simp only [EvmLang.Program.ordinary,if_pos pays]
                exact ExactRun.cons rfl quiet step (worldFrame ..) rfl (tail.sound inv _ normal)
              · simp only [Effect.apply,if_neg pays] at step
                simpa only [EvmLang.Program.ordinary,if_neg pays] using exhausted k src inv gas quiet step⟩
        else throw ⟨pc,"nonlinear instruction boundary"⟩
      | .exit next out =>
        if last : pc+site.width = src.size then
          return ⟨.finish cost out,[row],
            .last (next := next) site (by rw [form] at found; exact found) last,
            fun inv gas normal => by
              have step := (site.step inv gas normal).trans (effect_correct k src inv gas _ _ _ found)
              have quiet := site.quiet inv gas
              by_cases pays : cost ≤ gas
              · simp only [Effect.apply,if_pos pays,form] at step
                simpa only [EvmLang.Program.ordinary,if_pos pays] using endFrame k next src inv gas _ out quiet step
              · simp only [Effect.apply,if_neg pays] at step
                simpa only [EvmLang.Program.ordinary,if_neg pays] using exhausted k src inv gas quiet step⟩
        else throw ⟨pc,"unmapped bytes after terminal instruction"⟩

private theorem prePad (s t : State)
    (active : Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig s.fork s.executionEnv.codeAddr = true) :
    Osaka.padFinalPush s t = t := by
  unfold Osaka.padFinalPush
  cases h : s.executionEnv.code[s.pc.toNat]? <;> simp [h,active]


private theorem atPrecompile (src : ByteArray) (inv : Invocation) (p : EvmLang.Program)
    (active : Precompile.isPrecompileWithConfig inv.environment.precompileConfig .Osaka inv.environment.codeAddr = true) :
    ExactRun (inv.start src) (p.run (entryOf inv)) := by
  let s := inv.start src
  have activeS : Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig s.fork s.executionEnv.codeAddr = true := active
  have quiet : noInteraction s = true := by simp [noInteraction,activeS]
  have transition : Osaka.next s =
      match Precompile.runWithConfig inv.environment.precompileConfig .Osaka inv.environment.codeAddr
        inv.environment.calldata inv.gas active with
      | .success out used => {s with halt := .Returned,hReturn := out,gasAvailable := inv.gas-used}
      | .outOfGas => {s with halt := .Exception .OutOfGas,hReturn := .empty,gasAvailable := 0} := by
    rw [Osaka.next,prePad _ _ activeS]
    have raw : EVM.stepFE s =
        (match Precompile.runWithConfig inv.environment.precompileConfig .Osaka inv.environment.codeAddr
          inv.environment.calldata inv.gas active with
        | .success out used => .ok {s with halt := .Returned,hReturn := out,gasAvailable := inv.gas-used}
        | .outOfGas => .ok {s with halt := .Exception .OutOfGas,hReturn := .empty,gasAvailable := 0}) := by
      unfold EVM.stepFE
      simp only [Id.run,show s.halt = .Running from rfl]
      split
      · rfl
      · rename_i h
        change Precompile.isPrecompileWithConfig inv.environment.precompileConfig .Osaka inv.environment.codeAddr = false at h
        simp_all
    rw [EVM.stepF,raw]
    cases Precompile.runWithConfig inv.environment.precompileConfig .Osaka inv.environment.codeAddr inv.environment.calldata inv.gas active <;> rfl
  change ExactRun s _
  unfold EvmLang.Program.run
  have entryActive : Precompile.isPrecompileWithConfig (entryOf inv).config .Osaka (entryOf inv).codeAddress = true := active
  rw [dif_pos entryActive]
  dsimp only [entryOf]
  cases result : Precompile.runWithConfig inv.environment.precompileConfig .Osaka inv.environment.codeAddr inv.environment.calldata inv.gas active <;> rw [result] at transition <;>
    exact ExactRun.cons rfl quiet transition ⟨rfl,rfl,rfl,rfl⟩ rfl (.done rfl)

theorem Checked.correct {src} (h : Checked src {}) : FinalTextCorrect src (EvmLang.pretty h.program) := by
  refine ⟨_,EvmLang.parse_pretty _,fun inv => ?_⟩
  cases mode : Precompile.isPrecompileWithConfig inv.environment.precompileConfig .Osaka inv.environment.codeAddr with
  | false =>
    have inactive : ¬ Precompile.isPrecompileWithConfig inv.environment.precompileConfig .Osaka inv.environment.codeAddr = true := by simp [mode]
    unfold EvmLang.Program.run
    have entryInactive : ¬ Precompile.isPrecompileWithConfig (entryOf inv).config .Osaka (entryOf inv).codeAddress = true := inactive
    rw [dif_neg entryInactive]
    exact h.sound inv inv.gas mode
  | true => exact atPrecompile src inv h.program mode

def analyze (src : ByteArray) := derive src {} (min (src.size+1) 4096)

end DecompilerBase.Formal

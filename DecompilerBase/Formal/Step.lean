import DecompilerBase.Formal.Behavior

namespace DecompilerBase.Formal

open Decompiler EvmSemantics EVM

structure Local where
  pc : UInt256 := 0
  stack : List UInt256 := []
  memory : ByteArray := .empty
  words : UInt256 := 0
  deriving Inhabited

def Local.frame (k : Local) (src : ByteArray) (inv : Invocation) (gas : Nat) : State :=
  {inv.start src with pc := k.pc, stack := k.stack, memory := k.memory, activeWords := k.words, gasAvailable := gas}

def ordinary (inv : Invocation) :=
  Precompile.isPrecompileWithConfig inv.environment.precompileConfig .Osaka inv.environment.codeAddr = false

inductive Op where
  | push (p : Operation.PushOp) | dup (d : Operation.DupOp) | swap (d : Operation.SwapOp)
  | arith (a : Operation.StopArithOps) | bits (o : Operation.CompareBitwiseOps)
  | pc | msize | dest | pop | load | store | store8 | copy | hash | ret | rev

/-- STOP is the terminating member of the reference arithmetic opcode family. -/
@[match_pattern] abbrev Op.stop : Op := .arith .STOP

def Op.operation : Op → Operation
  | .arith a => .StopArith a | .bits b => .CompBit b | .dup d => .Dup d | .swap d => .Swap d
  | .pc => .StackMemFlow .PC | .msize => .StackMemFlow .MSIZE | .dest => .StackMemFlow .JUMPDEST
  | .load => .StackMemFlow .MLOAD | .copy => .StackMemFlow .MCOPY | .hash => .Keccak .KECCAK256
  | .push p => .Push p | .pop => .StackMemFlow .POP | .store => .StackMemFlow .MSTORE
  | .store8 => .StackMemFlow .MSTORE8
  | .ret => .System .RETURN | .rev => .System .REVERT

def op? : (o : Operation) → Option {k : Op // k.operation = o}
  | .Push p => some ⟨.push p,rfl⟩
  | .Dup d => some ⟨.dup d,rfl⟩
  | .Swap d => some ⟨.swap d,rfl⟩
  | .StopArith a => some ⟨.arith a,rfl⟩
  | .CompBit b => some ⟨.bits b,rfl⟩
  | .Keccak .KECCAK256 => some ⟨.hash,rfl⟩
  | .StackMemFlow .PC => some ⟨.pc,rfl⟩
  | .StackMemFlow .JUMPDEST => some ⟨.dest,rfl⟩
  | .StackMemFlow .MSIZE => some ⟨.msize,rfl⟩
  | .StackMemFlow .MLOAD => some ⟨.load,rfl⟩
  | .StackMemFlow .MCOPY => some ⟨.copy,rfl⟩
  | .StackMemFlow .POP => some ⟨.pop,rfl⟩
  | .StackMemFlow .MSTORE => some ⟨.store,rfl⟩
  | .StackMemFlow .MSTORE8 => some ⟨.store8,rfl⟩
  | .System .RETURN => some ⟨.ret,rfl⟩
  | .System .REVERT => some ⟨.rev,rfl⟩
  | _ => none

abbrev Imm := Option (UInt256 × Nat)

def decode (src : ByteArray) (pc : Nat) : Option (Operation × Imm) := do
  let (op,imm) ← Decode.decodeAt src pc
  if op.availableInFork .Osaka then some (op,imm) else none

structure Site (src : ByteArray) (k : Local) where
  op : Op
  imm : Imm
  byte : UInt8
  physical : src[k.pc.toNat]? = some byte
  complete : pushWidth byte ≤ src.size-(k.pc.toNat+1)
  instruction : decode src k.pc.toNat = some (op.operation,imm)
  capacity : k.stack.length + op.operation.pushArity ≤ 1024 + op.operation.popArity

def site? (src : ByteArray) (k : Local) : Option (Site src k) := do
  match physical : src[k.pc.toNat]? with
  | none => none
  | some byte =>
    if full : pushWidth byte ≤ src.size-(k.pc.toNat+1) then
      match actual : decode src k.pc.toNat with
      | none => none
      | some (o,imm) =>
        let ⟨op,eq⟩ ← op? o
        if cap : k.stack.length+op.operation.pushArity ≤ 1024+op.operation.popArity then
          return ⟨op,imm,byte,physical,full,eq ▸ actual,cap⟩
        else none
    else none

def Site.width {src k} (r : Site src k) := 1+pushWidth r.byte

def Op.paid (s paid : State) (imm : Imm) : Op → Except ExecutionException State
  | .push p => stepF.push s paid p imm
  | .dup d => stepF.dup s paid d
  | .swap d => stepF.swap s paid d
  | .arith a => stepF.stopArith s paid a
  | .bits b => stepF.compBit s paid b
  | .pc => stepF.stackMemFlow s paid .PC
  | .dest => stepF.stackMemFlow s paid .JUMPDEST
  | .msize => stepF.stackMemFlow s paid .MSIZE
  | .load => stepF.stackMemFlow s paid .MLOAD
  | .copy => stepF.stackMemFlow s paid .MCOPY
  | .hash => stepF.keccak s paid .KECCAK256
  | .pop => stepF.stackMemFlow s paid .POP
  | .store => stepF.stackMemFlow s paid .MSTORE
  | .store8 => stepF.stackMemFlow s paid .MSTORE8
  | .ret => stepF.system s paid .RETURN
  | .rev => stepF.system s paid .REVERT

def finish (s : State) : Except ExecutionException State → State
  | .ok t => t | .error err => {s with halt := .Exception err}

private theorem decoded_step (s : State) (o : Op) (imm : Imm) (running : s.halt = .Running)
    (regular : Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig s.fork s.executionEnv.codeAddr = false)
    (rd : s.decoded = some (o.operation,imm))
    (cap : s.stack.length+o.operation.pushArity ≤ 1024+o.operation.popArity) :
    EVM.stepF s = finish s (if h : Gas.baseCost s.fork o.operation ≤ s.gasAvailable then
      o.paid s (s.consumeGas _ h) imm else .error .OutOfGas) := by
  change Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig s.executionEnv.fork s.executionEnv.codeAddr = false at regular
  change finish s (stepFE s) = _
  congr 1
  unfold EVM.stepFE
  simp only [Id.run,running]
  split
  · simp_all
  · simp only [rd,if_neg (Nat.not_lt.mpr cap)]
    cases o <;> rfl

theorem Site.step {src k} (r : Site src k) (inv : Invocation) (gas : Nat) (reg : ordinary inv) :
    let s := k.frame src inv gas
    Osaka.next s = finish s (if h : Gas.baseCost .Osaka r.op.operation ≤ gas then
      r.op.paid s (s.consumeGas _ h) r.imm else .error .OutOfGas) := by
  let s := k.frame src inv gas
  have rd : s.decoded = some (r.op.operation,r.imm) := r.instruction
  have dispatch := decoded_step s r.op r.imm rfl reg rd r.capacity
  change Osaka.padFinalPush s (EVM.stepF s) = _
  unfold Osaka.padFinalPush
  have byte : s.executionEnv.code[s.pc.toNat]? = some r.byte := r.physical
  have full : pushWidth r.byte - (s.executionEnv.code.size-(s.pc.toNat+1)) = 0 := Nat.sub_eq_zero_of_le r.complete
  simp only [byte,full,beq_self_eq_true,Bool.true_or,if_true]
  exact dispatch

theorem Site.quiet {src k} (r : Site src k) (inv : Invocation) (gas : Nat) :
    noInteraction (k.frame src inv gas) = true := by
  have rd : (k.frame src inv gas).decoded = some (r.op.operation,r.imm) := r.instruction
  simp only [noInteraction,State.decodedOp,rd,Option.map_some,Option.any_some]
  cases r.op <;> simp [Op.operation,localOp]

inductive Change where
  | more (after : Local)
  | exit (after : Local) (value : EvmLang.Exit)

structure Effect where
  cost : Nat
  change : Change

def Effect.apply (e : Effect) (before : Local) (src : ByteArray) (inv : Invocation) (gas : Nat) : State :=
  if e.cost ≤ gas then
    match e.change with
    | .more k => k.frame src inv (gas-e.cost)
    | .exit k value =>
      let out := value.mark (gas-e.cost)
      {k.frame src inv (gas-e.cost) with halt := out.halt,hReturn := out.data}
  else {before.frame src inv gas with halt := .Exception .OutOfGas}

def Local.advance (k : Local) (width : Nat) (xs : List UInt256) :=
  {k with pc := k.pc + UInt256.ofNat width, stack := xs}

def Local.expand (k : Local) (p n : Nat) : Local :=
  {k with words := UInt256.ofNat (MachineState.activeWordsAfter k.words.toNat p n)}

def expansion (k : Local) (p n : Nat) := MachineState.memExpansionDelta k.words.toNat p n

/-- MCOPY touches both ranges before applying its per-word cost. Compute the
    high-water mark without narrowing the intermediate to an EVM integer. -/
def Local.expandCopy (k : Local) (dst src size : Nat) : Local :=
  let first := MachineState.activeWordsAfter k.words.toNat dst size
  {k with words := UInt256.ofNat (MachineState.activeWordsAfter first src size)}

def copyExpansion (k : Local) (dst src size : Nat) :=
  MachineState.memExpansionDelta2 k.words.toNat dst size src size

def loadEffect (k : Local) (p : UInt256) (rest : List UInt256) : Effect :=
  let value := MachineState.readWord k.memory p.toNat
  ⟨Gas.baseCost .Osaka Op.load.operation + expansion k p.toNat 32,
    .more ((k.expand p.toNat 32).advance 1 (value::rest))⟩

def hashEffect (k : Local) (p n : UInt256) (rest : List UInt256) : Effect :=
  let data := MachineState.readPadded k.memory p.toNat n.toNat
  let next := (k.expand p.toNat n.toNat).advance 1 (EvmSemantics.keccak256 data::rest)
  ⟨Gas.baseCost .Osaka Op.hash.operation + expansion k p.toNat n.toNat + Gas.keccakWordCost n,
    .more next⟩

/-- Read the *entire* immutable source snapshot before changing any byte,
    including when the destination overlaps the source at a higher address. -/
def copyEffect (k : Local) (dst src n : UInt256) (rest : List UInt256) : Effect :=
  let snapshot := MachineState.readPadded k.memory src.toNat n.toNat
  let next := (k.expandCopy dst.toNat src.toNat n.toNat).advance 1 rest
  ⟨Gas.baseCost .Osaka Op.copy.operation + copyExpansion k dst.toNat src.toNat n.toNat + Gas.copyWordCost n,
    .more {next with memory := MachineState.writeBytes k.memory snapshot dst.toNat}⟩

/-- All operands are known here. These computations only build an exact
    certificate for a closed expression. Operand order follows the EVM stack,
    including the shift count on top and modulus in the third position. -/
def localStep (k : Local) (op : Operation) (xs : List UInt256) : Option Effect :=
  some ⟨Gas.baseCost .Osaka op, .more (k.advance 1 xs)⟩

def unary (k : Local) (op : Operation) (f : UInt256 → UInt256) : Option Effect :=
  match k.stack with
  | a::rest => localStep k op (f a::rest)
  | _ => none

def binary (k : Local) (op : Operation) (f : UInt256 → UInt256 → UInt256) : Option Effect :=
  match k.stack with
  | a::b::rest => localStep k op (f a b::rest)
  | _ => none

def ternary (k : Local) (op : Operation) (f : UInt256 → UInt256 → UInt256 → UInt256) : Option Effect :=
  match k.stack with
  | a::b::n::rest => localStep k op (f a b n::rest)
  | _ => none

def arithEffect (k : Local) : Operation.StopArithOps → Option Effect
  | .STOP => some ⟨Gas.baseCost .Osaka .STOP,.exit k .stop⟩
  | .ADD => binary k .ADD (· + ·)
  | .MUL => binary k .MUL (· * ·)
  | .SUB => binary k .SUB (· - ·)
  | .DIV => binary k .DIV (· / ·)
  | .SDIV => binary k .SDIV UInt256.sdiv
  | .MOD => binary k .MOD (· % ·)
  | .SMOD => binary k .SMOD UInt256.smod
  | .ADDMOD => ternary k .ADDMOD UInt256.addMod
  | .MULMOD => ternary k .MULMOD UInt256.mulMod
  | .SIGNEXTEND => binary k .SIGNEXTEND UInt256.signExtend
  | .EXP => match k.stack with
    | a::b::rest =>
      some ⟨Gas.baseCost .Osaka .EXP + Gas.expByteCost .Osaka b,
        .more (k.advance 1 (UInt256.expFast a b::rest))⟩
    | _ => none

def bitEffect (k : Local) : Operation.CompareBitwiseOps → Option Effect
  | .LT => binary k .LT UInt256.lt
  | .GT => binary k .GT UInt256.gt
  | .SLT => binary k .SLT UInt256.slt
  | .SGT => binary k .SGT UInt256.sgt
  | .EQ => binary k .EQ UInt256.eq
  | .ISZERO => unary k .ISZERO UInt256.isZero
  | .AND => binary k .AND UInt256.land
  | .OR => binary k .OR UInt256.lor
  | .XOR => binary k .XOR UInt256.xor
  | .NOT => unary k .NOT UInt256.lnot
  | .BYTE => binary k .BYTE UInt256.byteAt
  | .SHL => binary k .SHL (fun sh x => UInt256.shiftLeft x sh)
  | .SHR => binary k .SHR (fun sh x => UInt256.shiftRight x sh)
  | .SAR => binary k .SAR (fun sh x => UInt256.sar x sh)
  | .CLZ => unary k .CLZ UInt256.clz

def storeEffect (k : Local) (op : Op) (p v : UInt256) (rest : List UInt256) (byte : Bool) : Effect :=
  let n := if byte then 1 else 32
  let data : ByteArray := if byte then ⟨#[UInt8.ofNat (v.toNat%256)]⟩ else Data.Bytes.natToBytesPadded v.toNat 32
  let next := (k.expand p.toNat n).advance 1 rest
  ⟨Gas.baseCost .Osaka op.operation + expansion k p.toNat n,
    .more {next with memory := MachineState.writeBytes k.memory data p.toNat}⟩

def exitEffect (k : Local) (op : Op) (p n : UInt256) (rest : List UInt256) (rev : Bool) : Effect :=
  let data := EvmLang.Bytes.literal (MachineState.readPadded k.memory p.toNat n.toNat).data.toList
  let next := k.expand p.toNat n.toNat
  ⟨Gas.baseCost .Osaka op.operation + expansion k p.toNat n.toNat,
    .exit {next with stack := rest} (if rev then .reverted data else .returned data)⟩

/-- The memory ceiling bounds compiler materialization, never the input gas
    or the EVM's address domain. Unsupported effects have no certificate. -/
def effect? (k : Local) (imm : Imm) : Op → Option Effect
  | .push p => match p.width.val,imm with
    | 0,_ => some ⟨Gas.baseCost .Osaka (.Push p),.more (k.advance 1 (0::k.stack))⟩
    | _+1,some (w,n) => some ⟨Gas.baseCost .Osaka (.Push p),.more (k.advance (n+1) (w::k.stack))⟩
    | _,_ => none
  | .arith a => arithEffect k a
  | .bits b => bitEffect k b
  | .dup d => match k.stack[d.idx.val]? with
    | some v => localStep k (.Dup d) (v::k.stack)
    | none => none
  | .swap d => match k.stack.exchange 0 (d.idx.val+1) with
    | some xs => localStep k (.Swap d) xs
    | none => none
  | .pc => localStep k .PC (k.pc::k.stack)
  | .msize => localStep k .MSIZE (UInt256.ofNat (32*k.words.toNat)::k.stack)
  | .dest => localStep k .JUMPDEST k.stack
  | .load => match k.stack with
    | p::rest => some (loadEffect k p rest)
    | _ => none
  | .hash => match k.stack with
    | p::n::rest => if n.toNat ≤ 4096 then some (hashEffect k p n rest) else none
    | _ => none
  | .copy => match k.stack with
    | dst::src::n::rest =>
      if n.toNat = 0 ∨ dst.toNat + n.toNat ≤ 4096 then some (copyEffect k dst src n rest)
      else none
    | _ => none
  | .pop => match k.stack with
    | _::rest => some ⟨Gas.baseCost .Osaka (.StackMemFlow .POP),.more (k.advance 1 rest)⟩
    | _ => none
  | .store => match k.stack with
    | p::v::rest => if p.toNat+32 ≤ 4096 then some (storeEffect k .store p v rest false) else none
    | _ => none
  | .store8 => match k.stack with
    | p::v::rest => if p.toNat+1 ≤ 4096 then some (storeEffect k .store8 p v rest true) else none
    | _ => none
  | .ret => match k.stack with
    | p::n::rest => if n.toNat ≤ 4096 then some (exitEffect k .ret p n rest false) else none
    | _ => none
  | .rev => match k.stack with
    | p::n::rest => if n.toNat ≤ 4096 then some (exitEffect k .rev p n rest true) else none
    | _ => none

end DecompilerBase.Formal

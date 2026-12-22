import Zisk.ISA.Operations

/-!
# Instructions

An instruction runs an operation on two operands, `a` and `b`, which gives a result `c` and a flag.
Each operand is an immediate, a word of memory, a register or the previous result, and `b` may also
be loaded from an address relative to `a`. The instruction may store `c`, or the return address, to
memory, at a fixed address or one relative to `a`, or to a register; and then jumps by one of two
offsets, the first if the flag is set, or, for a computed jump with the flag clear, to `c` plus the
first (`nextPc` gives every case). A valid instruction is one the machine can run (`Instr.Valid`).

This file says what an instruction is; what running one does is the machine's (`State.step`).
-/

namespace Zisk

/-- An instruction of the program. -/
structure Instr where
  /-- The operation. -/
  op : ℕ
  /-- Whether the operation is external. -/
  external : Bool
  /-- Whether operand `a` is immediate. -/
  aSrcImm : Bool
  /-- Whether operand `a` is read from memory. -/
  aSrcMem : Bool
  /-- The immediate value of operand `a`, or the byte address it is read from if `aSrcMem` is
  true. -/
  aImm : ℕ
  /-- Whether operand `b` is immediate. -/
  bSrcImm : Bool
  /-- Whether operand `b` is read from memory. -/
  bSrcMem : Bool
  /-- The immediate value of operand `b`, or the byte address it is read from if `bSrcMem` is
  true. -/
  bImm : ℕ
  /-- Whether the result is stored to memory. -/
  storeMem : Bool
  /-- The byte address the result is stored to. -/
  storeOffset : ℕ
  /-- The first jump offset. -/
  jmp1 : ℤ
  /-- The second jump offset. -/
  jmp2 : ℤ
  /-- Whether the next `pc` is computed from the result `c`. -/
  setPc : Bool
  /-- Whether operand `b` is loaded indirectly: from the byte address `a + bIndOffset`. -/
  bSrcInd : Bool
  /-- The signed offset of an indirect load of `b` from `a`. -/
  bIndOffset : ℤ
  /-- Whether the result is stored indirectly: to the byte address `a + storeIndOffset`. -/
  storeInd : Bool
  /-- The signed offset of an indirect store from `a`. -/
  storeIndOffset : ℤ
  /-- The bytes an indirect load or store reads or writes. -/
  indWidth : ℕ
  /-- Whether operand `a` is read from a register. -/
  aSrcReg : Bool
  /-- Whether operand `b` is read from a register. -/
  bSrcReg : Bool
  /-- Whether the result is stored to a register. -/
  storeReg : Bool
  /-- Whether the value stored is the return address `pc + jmp2`, rather than the result. -/
  storePc : Bool
  /-- Whether the operation is a 32-bit one. -/
  m32 : Bool

/-- The operations the machine runs itself. -/
def mainOps : List ℕ := [OP_FLAG, OP_COPYB, OP_FCALL_PARAM, OP_FCALL, OP_FCALL_GET, OP_HALT]

/-- Whether the instruction halts the run with an error. -/
def Instr.halts (ins : Instr) : Bool := !ins.external && decide (ins.op = OP_HALT)

/-- Whether the instruction accesses memory. -/
def Instr.accessesMemory (ins : Instr) : Bool :=
  ins.aSrcMem || ins.bSrcMem || ins.bSrcInd || ins.storeMem || ins.storeInd

/-- The instruction the machine runs that no program can provide. -/
def Instr.fallback : Instr :=
  ⟨OP_HALT, false, false, false, 0, false, false, 0, false, 0, 0, 0, false, false, 0, false, 0, 8,
    false, false, false, false, false⟩

/-- A valid instruction: one the machine can run. -/
structure Instr.Valid (ins : Instr) : Prop where
  /-- An external operation is one of the operations an instruction may run. -/
  external : ins.external → ins.op ∈ instructionOps
  /-- An operation that is not external is one the machine runs itself. -/
  internal : ins.external = false → ins.op ∈ mainOps
  /-- The immediate of `a` is a 64-bit value. -/
  aImm : ins.aImm < 2 ^ 64
  /-- The immediate of `b` is a 64-bit value. -/
  bImm : ins.bImm < 2 ^ 64
  /-- The address a direct store writes to is below `2³³`. -/
  storeOffset : ins.storeOffset < 2 ^ 33
  /-- The address `a` is read from is below `2³³`. -/
  aMem : ins.aSrcMem = true → ins.aImm < 2 ^ 33
  /-- The address `b` is read from is below `2³³`. -/
  bMem : ins.bSrcMem = true → ins.bImm < 2 ^ 33
  /-- `a` comes from an immediate or from memory, not both. -/
  aSrc : ins.aSrcImm = true → ins.aSrcMem = false
  /-- `b` comes from an immediate or from memory, not both. -/
  bSrc : ins.bSrcImm = true → ins.bSrcMem = false
  /-- An indirect load of `b` is its only source. -/
  bInd : ins.bSrcInd = true → ins.bSrcImm = false ∧ ins.bSrcMem = false
  /-- A store is direct or indirect, not both. -/
  storeKind : ins.storeInd = true → ins.storeMem = false
  /-- An indirect access reads or writes 1, 2, 4 or 8 bytes. -/
  indWidth : ins.bSrcInd = true ∨ ins.storeInd = true →
    ins.indWidth = 1 ∨ ins.indWidth = 2 ∨ ins.indWidth = 4 ∨ ins.indWidth = 8
  /-- The offsets of indirect accesses are below `2³²` in size. -/
  bIndOffset : ins.bIndOffset.natAbs < 2 ^ 32
  /-- The offset of an indirect store is below `2³²` in size. -/
  storeIndOffset : ins.storeIndOffset.natAbs < 2 ^ 32
  /-- `a` read from a register comes from nowhere else, and names one of `r1` to `r39`. -/
  aReg : ins.aSrcReg = true →
    ins.aSrcImm = false ∧ ins.aSrcMem = false ∧ 1 ≤ ins.aImm ∧ ins.aImm ≤ 39
  /-- `b` read from a register comes from nowhere else, and names one of `r1` to `r39`. -/
  bReg : ins.bSrcReg = true →
    ins.bSrcImm = false ∧ ins.bSrcMem = false ∧ ins.bSrcInd = false ∧ 1 ≤ ins.bImm ∧ ins.bImm ≤ 39
  /-- A store to a register is the only store, and names one of `r1` to `r39`. -/
  storeRegKind : ins.storeReg = true →
    ins.storeMem = false ∧ ins.storeInd = false ∧ 1 ≤ ins.storeOffset ∧ ins.storeOffset ≤ 39
  /-- Whether the operation is 32-bits. -/
  m32 : ins.m32 = true → ins.external = true ∧ ins.op ∈ m32Ops
  /-- The first jump offset is below `2³²` in size. -/
  jmp1 : ins.jmp1.natAbs < 2 ^ 32
  /-- The second jump offset is below `2³²` in size. -/
  jmp2 : ins.jmp2.natAbs < 2 ^ 32

/-- The fallback is a valid instruction. -/
lemma Instr.fallback_valid : Instr.fallback.Valid := by
  constructor <;> simp [Instr.fallback, mainOps]

end Zisk

import Mathlib.Data.List.Find
import Zisk.ISA.MemoryMap
import Zisk.ISA.Operations

/-!
# Programs

A program is a sequence of instructions, each at an address. An instruction runs an operation on
two operands, `a` and `b`, which gives a result `c` and a flag. Each operand is an immediate, a word
of memory or the previous result, and `b` may also be loaded from an address relative to `a`. The
instruction may store `c` to memory, at a fixed address or one relative to `a`, and then jumps by
one of two offsets, the first if the flag is set, or, for a computed jump, to `c` plus the first.
A valid program is one the machine can run (`Program.Valid`).

A program also has data, in rows of four 64-bit words, as ZisK packs it into its ROM: read-only
data in the ROM's region, and read-write data, the RAM's initial contents (`DataRow`).

The run starts at the instruction at `BOOT_ADDR` and ends at the one at `END_PC_ADDR`. The first
instruction makes no memory access: in ZisK, the program's data is written into memory at the
store of the first step, after its loads, and ZisK's BIOS starts with an instruction that only
jumps.
-/

namespace Zisk

/-- The address of the first instruction. -/
def BOOT_ADDR : ℕ := 0x1000

/-- The address the run ends at. -/
def END_PC_ADDR : ℕ := 0x1004

/-- Where the BIOS's entry/exit block starts. -/
def ENTRY_EXIT_JMP_ADDR : ℕ := BOOT_ADDR + 4 * 2

/-- Where `ecall` jumps: the BIOS's ecall handler, after the entry/exit block's 13 setup and
output instructions and its jump to the end. -/
def ECALL_HANDLER_ADDR : ℕ := ENTRY_EXIT_JMP_ADDR + 4 * (13 + 1)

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

/-- The operations the machine runs itself, not external. -/
def mainOps : List ℕ := [OP_FLAG, OP_COPYB, OP_FCALL_PARAM, OP_FCALL, OP_FCALL_GET, OP_HALT]

/-- Whether the instruction halts the run with an error: a `HALT`, run by the machine itself. -/
def Instr.halts (ins : Instr) : Bool := !ins.external && decide (ins.op = OP_HALT)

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

/-- A row of a program's data. -/
structure DataRow where
  /-- The byte address of the first word. -/
  addr : ℕ
  /-- Whether the data is read-only (`true`), or read-write (`false`). -/
  rom : Bool
  /-- The first word. -/
  w0 : ℕ
  /-- The second word, at `addr + 8`. -/
  w1 : ℕ
  /-- The third word, at `addr + 16`. -/
  w2 : ℕ
  /-- The fourth word, at `addr + 24`. -/
  w3 : ℕ
deriving DecidableEq

/-- The words of a data row, at their byte addresses. -/
def DataRow.words (d : DataRow) : List (ℕ × ℕ) :=
  [(d.addr, d.w0), (d.addr + 8, d.w1), (d.addr + 16, d.w2), (d.addr + 24, d.w3)]

/-- A valid data row. -/
def DataRow.Valid (d : DataRow) : Prop :=
  d.addr % 8 = 0 ∧
    (if d.rom then ROM_ADDR ≤ d.addr ∧ d.addr + 32 ≤ ROM_ADDR + ROM_SIZE
      else RAM_ADDR ≤ d.addr ∧ d.addr + 32 ≤ RAM_ADDR + RAM_WINDOW_SIZE) ∧
    d.w0 < 2 ^ 64 ∧ d.w1 < 2 ^ 64 ∧ d.w2 < 2 ^ 64 ∧ d.w3 < 2 ^ 64

/-- Whether a data row is valid is decidable. -/
instance (d : DataRow) : Decidable d.Valid := by unfold DataRow.Valid; infer_instance

/-- The rows of the ROM a program may fill: its instructions and its data rows. -/
def MAX_PROGRAM_ROWS : ℕ := 2 ^ 22

/-- What a program is: a sequence of instructions, each at a specific address, and its data. -/
structure Program where
  /-- The number of instructions. -/
  size : ℕ
  /-- The address of each instruction. -/
  addr : ℕ → ℕ
  /-- Each instruction. -/
  instr : ℕ → Instr
  /-- Its data. -/
  data : List DataRow := []

/-- The words of a program's data, at their byte addresses. -/
def Program.dataWords (prog : Program) : List (ℕ × ℕ) := prog.data.flatMap DataRow.words

/-- The byte at the byte address `a` of a program's data: of the word that holds it, or 0. -/
def Program.dataByte (prog : Program) (a : ℕ) : ℕ :=
  match prog.dataWords.find? (fun x => decide (x.1 ≤ a ∧ a < x.1 + 8)) with
  | some (b, v) => v / 256 ^ (a - b) % 256
  | none => 0

/-- Whether the instruction accesses memory. -/
def Instr.accessesMemory (ins : Instr) : Bool :=
  ins.aSrcMem || ins.bSrcMem || ins.bSrcInd || ins.storeMem || ins.storeInd

/-- The instruction the machine runs where the program has none: a `HALT`, so that a run that
gets there fails. -/
def Instr.fallback : Instr :=
  ⟨OP_HALT, false, false, false, 0, false, false, 0, false, 0, 0, 0, false, false, 0, false, 0, 8,
    false, false, false, false, false⟩

/-- The instruction at `pc`: the program's there, or the fallback. The machine looks `pc` up as
an integer; the lookup is the same for any type the addresses map into, such as the field elements
the AIRs hold. -/
def Program.at {R : Type*} [NatCast R] [DecidableEq R] (prog : Program) (pc : R) : Instr :=
  match (List.range prog.size).find? (fun r => decide ((prog.addr r : R) = pc)) with
  | some r => prog.instr r
  | none => Instr.fallback

/-- A valid program: one the machine can run. -/
structure Program.Valid (prog : Program) : Prop where
  /-- The program has at least one instruction. -/
  size : 0 < prog.size
  /-- No two instructions share an address. -/
  addr : ∀ r < prog.size, ∀ s < prog.size, prog.addr r = prog.addr s → r = s
  /-- Every instruction is at an address below `2³²`. -/
  addrs : ∀ r < prog.size, prog.addr r < 2 ^ 32
  /-- Every instruction of the program is valid. -/
  instr : ∀ r < prog.size, (prog.instr r).Valid
  /-- The first instruction makes no memory access. -/
  boot : (prog.at (BOOT_ADDR : ℤ)).accessesMemory = false
  /-- The instructions and the data rows fit in the ROM. -/
  rows : prog.size + prog.data.length ≤ MAX_PROGRAM_ROWS
  /-- Every data row is valid. -/
  data : ∀ d ∈ prog.data, d.Valid
  /-- No two words of the data share an address. -/
  dataAddr : (prog.dataWords.map Prod.fst).Nodup
  /-- An instruction that stores its return address `pc + jmp2` is at an address below `2³²`, and
  the return address is below `2³²` too. -/
  storePc : ∀ r < prog.size, (prog.instr r).storePc = true → prog.addr r < 2 ^ 32 ∧
    0 ≤ (prog.addr r : ℤ) + (prog.instr r).jmp2 ∧ (prog.addr r : ℤ) + (prog.instr r).jmp2 < 2 ^ 32

variable {R : Type*} [NatCast R] [DecidableEq R]

/-- When no two instructions share an address in `R`, the instruction at the address of
instruction `r` is instruction `r`. -/
lemma Program.at_eq (prog : Program)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : R) = prog.addr s → r = s)
    {r : ℕ} (hr : r < prog.size) {pc : R} (h : (prog.addr r : R) = pc) :
    prog.at pc = prog.instr r := by
  unfold Program.at
  cases hfind : (List.range prog.size).find? (fun r => decide ((prog.addr r : R) = pc)) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (decide_eq_true h) (hfind r (List.mem_range.2 hr))
  | some s =>
    have hs := List.find?_some hfind
    have hmem := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    simp only [decide_eq_true_eq] at hs
    simp only
    rw [haddr s hmem r hr (hs.trans h.symm)]

/-- The instruction at `pc` is that of an instruction at `pc`, or the fallback where none is. -/
lemma Program.at_cases' (prog : Program) (pc : R) :
    (∃ r < prog.size, (prog.addr r : R) = pc ∧ prog.at pc = prog.instr r) ∨
      ((∀ r < prog.size, (prog.addr r : R) ≠ pc) ∧ prog.at pc = Instr.fallback) := by
  unfold Program.at
  split
  · rename_i r hr
    exact .inl ⟨r, List.mem_range.1 (List.mem_of_find?_eq_some hr),
      by simpa using List.find?_some hr, rfl⟩
  · rename_i hn
    refine .inr ⟨fun r hr e => ?_, rfl⟩
    rw [List.find?_eq_none] at hn
    exact hn r (List.mem_range.2 hr) (by simpa using e)

/-- The instruction at `pc` is the program's or the fallback, as the program's are valid and the
fallback jumps by 0, its jumps are below `2³²` in size. -/
lemma Program.at_jmp (prog : Program) (hins : ∀ r < prog.size, (prog.instr r).Valid) (pc : R) :
    (prog.at pc).jmp1.natAbs < 2 ^ 32 ∧ (prog.at pc).jmp2.natAbs < 2 ^ 32 := by
  unfold Program.at
  split
  · rename_i r hr
    have := hins r (List.mem_range.1 (List.mem_of_find?_eq_some hr))
    exact ⟨this.jmp1, this.jmp2⟩
  · simp [Instr.fallback]

/-- Where the instruction does not halt, it is the program's: `pc` is the address of one, as the
fallback halts. -/
lemma Program.addr_of_halts_false (prog : Program) {pc : R}
    (h : (prog.at pc).halts = false) : ∃ r < prog.size, (prog.addr r : R) = pc := by
  unfold Program.at at h
  split at h
  · rename_i r hr
    exact ⟨r, List.mem_range.1 (List.mem_of_find?_eq_some hr), by simpa using List.find?_some hr⟩
  · simp [Instr.fallback, Instr.halts] at h

end Zisk

import Mathlib.Data.List.Find
import Zisk.ISA.Instr
import Zisk.ISA.Memory

/-!
# Programs

A program is a sequence of instructions (`Instr`), each at an address. A valid program is one the
machine can run (`Program.Valid`).

A program also has data: read-only data in the ROM's region, and read-write data, the RAM's initial
contents (`DataRow`). The program's data is written into memory at the store of the first step, after
its loads

The run starts at the instruction at `BOOT_ADDR` and ends at the one at `END_PC_ADDR`.
-/

namespace Zisk

/-- The address of the first instruction. -/
def BOOT_ADDR : ℕ := 0x1000

/-- The address the run ends at. -/
def END_PC_ADDR : ℕ := 0x1004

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
instance DataRow.decidableValid (d : DataRow) : Decidable d.Valid := by unfold DataRow.Valid; infer_instance

/-- The rows of the ROM a program may fill. -/
def MAX_PROGRAM_ROWS : ℕ := 2 ^ 22

/-- What a program is. -/
structure Program where
  /-- The number of instructions. -/
  size : ℕ
  /-- The address of each instruction. -/
  addr : ℕ → ℕ
  /-- Each instruction. -/
  instr : ℕ → Instr
  /-- Its data. -/
  data : List DataRow := []

/-- The words of a program's data. -/
def Program.dataWords (prog : Program) : List (ℕ × ℕ) := prog.data.flatMap DataRow.words

/-- The byte at the byte address `a` of a program's data. -/
def Program.dataByte (prog : Program) (a : ℕ) : ℕ :=
  match prog.dataWords.find? (fun x => decide (x.1 ≤ a ∧ a < x.1 + 8)) with
  | some (b, v) => v / 256 ^ (a - b) % 256
  | none => 0

/-- The instruction at `pc`. -/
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
  /-- An instruction that stores its return address `pc + jmp2` stores one below `2³²`. -/
  storePc : ∀ r < prog.size, (prog.instr r).storePc = true →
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

/-- The instruction at any `pc` of a valid program is valid. -/
lemma Program.at_valid (prog : Program)
    (hins : ∀ r < prog.size, (prog.instr r).Valid) (pc : R) : (prog.at pc).Valid := by
  rcases prog.at_cases' pc with ⟨r, hr, -, e⟩ | ⟨-, e⟩
  · rw [e]; exact hins r hr
  · rw [e]; exact Instr.fallback_valid

/-- Where the instruction does not halt, it is the program's: `pc` is the address of one, as the
fallback halts. -/
lemma Program.addr_of_halts_false (prog : Program) {pc : R}
    (h : (prog.at pc).halts = false) : ∃ r < prog.size, (prog.addr r : R) = pc := by
  unfold Program.at at h
  split at h
  · rename_i r hr
    exact ⟨r, List.mem_range.1 (List.mem_of_find?_eq_some hr), by simpa using List.find?_some hr⟩
  · simp [Instr.fallback, Instr.halts] at h

/-! ## Programs as Lists -/

/-- The instruction programs fall back to where there is none, a `HALT`. -/
instance : Inhabited Instr := ⟨Instr.fallback⟩

/-- A program from its instructions at their addresses, and its data. -/
def Program.ofList (l : List (ℕ × Instr)) (data : List DataRow := []) : Program where
  size := l.length
  addr r := (l.getD r (0, default)).1
  instr r := (l.getD r (0, default)).2
  data := data

/-- The instruction at the address `pc` -/
def Program.atNat (prog : Program) (pc : ℕ) : Instr :=
  match (List.range prog.size).find? (fun r => decide (prog.addr r = pc)) with
  | some r => prog.instr r
  | none => Instr.fallback

/-- The instruction at a natural number, as an integer, is the one at that natural number. -/
lemma Program.at_natCast_int (prog : Program) (pc : ℕ) : prog.at (pc : ℤ) = prog.atNat pc := by
  have h : (List.range prog.size).find? (fun r => decide ((prog.addr r : ℤ) = pc)) =
      (List.range prog.size).find? (fun r => decide (prog.addr r = pc)) := by
    apply List.find?_congr
    intro r _
    simp only [Nat.cast_inj]
  unfold Program.at Program.atNat
  rw [h]

end Zisk

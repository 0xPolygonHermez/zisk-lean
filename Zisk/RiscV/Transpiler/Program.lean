import Zisk.ISA.Bios
import Zisk.RiscV.Machine
import Zisk.RiscV.Transpiler.Translate

/-!
# RISC-V Programs and Their Transpilations

What a RISC-V program is, as ZisK loads it (`RvProgram`), and what it means for a ZisK program to be
its transpilation (`Translates`): each instruction our decoder reads translated at its address, the
program's bytes as the ZisK program's data, but those of its execute-only code, and ZisK's BIOS.
The transpiler of an ELF file builds one (`Zisk/RiscV/Transpiler/Elf.lean`).
-/

open PilLean

namespace Zisk.RiscV

/-! ## The RISC-V Program -/

/-- A RISC-V program as ZisK loads it. -/
structure RvProgram where
  /-- The instruction word at each address of the code, none elsewhere. -/
  code : ℕ → Option ℕ
  /-- Where the program starts. -/
  entry : ℕ
  /-- The byte at each address. -/
  data : ℕ → ℕ
  /-- Each byte is below 256. -/
  data_lt : ∀ a, data a < 256
  /-- The bytes of the execute-only code: ZisK's memory does not hold them, and a load of one is
  outside the theorem (`Breaks`). -/
  execOnly : ℕ → Prop
  /-- An execute-only byte is a byte of an instruction of the code. -/
  execOnly_code : ∀ a, execOnly a → ∃ c w, code c = some w ∧ c ≤ a ∧ a < c + 4
  /-- The code is in memory. -/
  code_in_data : ∀ a w, code a = some w → loadN data a 4 = w
  /-- The code is in the ROM, at 4-aligned addresses. -/
  code_in_rom : ∀ a w, code a = some w → ROM_ADDR ≤ a ∧ a + 4 ≤ ROM_ADDR + ROM_SIZE ∧ a % 4 = 0
  /-- The program starts at an instruction. -/
  entry_code : ∃ w, code entry = some w

/-- The return address the BIOS gives the program. -/
def RA0 : BitVec 64 := BitVec.ofNat 64 BIOS_RETURN_ADDR

/-- The memory `P` starts with on the input `input`. -/
def RvProgram.mem0 (P : RvProgram) (input : ℕ → ℕ) : ℕ → BitVec 8 := fun a =>
  BitVec.ofNat 8
    (if INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE then input a else P.data a)

/-! ## The Transpilation -/

/-- The ZisK program `prog` is the transpilation of `P`. -/
structure Translates (P : RvProgram) (prog : Program) : Prop where
  /-- Each instruction of `P` our decoder reads is translated in `prog`. A word it does not read,
  which a run of `P` cannot reach without breaking (`Breaks`), asks for nothing: the code of a
  real program holds such words (CSR instructions, padding) whether it runs them or not. -/
  code : ∀ a w inst, P.code a = some w → decode w = some inst →
    ∃ ia, ∀ e ∈ translate w a ia inst, prog.atNat e.1 = e.2
  /-- `prog` starts its memory with `P`'s bytes, but those of its execute-only code. -/
  data : ∀ a, ¬ P.execOnly a → prog.dataByte a = P.data a
  /-- `prog` holds ZisK's BIOS, which calls `P`'s entry. -/
  bios : ∀ e ∈ bios P.entry, prog.atNat e.1 = e.2
  /-- Every instruction of `prog` is at an address below `2³²`. -/
  addrs : ∀ r < prog.size, prog.addr r < 2 ^ 32
  /-- No instruction of `prog` is where a RISC-V jump fails`. -/
  holes : ∀ r < prog.size, prog.addr r % 4 ≠ 2 ∧ prog.addr r ≠ TRAP_ADDR.toNat

/-! ## The Lemmas -/

/-- Where a RISC-V jump fails, at an address `4k + 2` or at `TRAP_ADDR`, the transpilation of `P`
has no instruction: ZisK's machine runs the fallback, a `HALT`. -/
lemma Translates.halts_at {P : RvProgram} {prog : Program} (htr : Translates P prog) {a : ℕ}
    (h : a % 4 = 2 ∨ a = TRAP_ADDR.toNat) : (prog.at (a : ℤ)).halts = true := by
  by_contra hh
  obtain ⟨r, hr, he⟩ := prog.addr_of_halts_false (Bool.eq_false_iff.2 hh)
  have e : prog.addr r = a := by exact_mod_cast he
  have := htr.holes r hr
  rw [e] at this
  omega

/-- An execute-only byte is in the ROM. -/
lemma RvProgram.execOnly_rom (P : RvProgram) {a : ℕ} (h : P.execOnly a) :
    ROM_ADDR ≤ a ∧ a < ROM_ADDR + ROM_SIZE := by
  obtain ⟨c, w, hc, h1, h2⟩ := P.execOnly_code a h
  have := P.code_in_rom c w hc
  omega

/-- The transpilation of `P` holds the BIOS. -/
lemma Translates.hasBios {P : RvProgram} {prog : Program} (htr : Translates P prog) :
    prog.HasBios P.entry := by
  intro e he
  rw [prog.at_natCast_int]
  exact htr.bios e he

end Zisk.RiscV

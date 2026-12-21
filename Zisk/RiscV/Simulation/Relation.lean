import Zisk.RiscV.Transpiler.Program
import Zisk.RiscV.Sail.Exec
import Zisk.RiscV.Sail.Decode

/-!
# The Relation of a RISC-V Run to ZisK's

How a state of the RISC-V machine and one of ZisK's run are related (`Related`), what the machine
keeps along a run (`RvInv`), what the theorem assumes a program does not do (`Breaks`), and what it
assumes of ZisK's run (`InRegionsUntil`), with the facts about them that are proved. What a RISC-V
program is, and what it means for a ZisK program to be its transpilation, is in
`Zisk/RiscV/Transpiler/Program.lean`.
-/

open PilLean

namespace Zisk.RiscV

/-! ## The Relation -/

/-- Whether the byte at `a` is in one of ZisK's regions. -/
def InRegions (a : ℕ) : Prop :=
  (INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE) ∨
    (ROM_ADDR ≤ a ∧ a < ROM_ADDR + ROM_SIZE) ∨ (RAM_ADDR ≤ a ∧ a < RAM_ADDR + RAM_WINDOW_SIZE)

/-- Whether the byte at `a` is in ZisK's RAM, the one region it writes. -/
def InRam (a : ℕ) : Prop := RAM_ADDR ≤ a ∧ a < RAM_ADDR + RAM_WINDOW_SIZE

/-- Whether the byte at `a` is in ZisK's system area. -/
def InSystemArea (a : ℕ) : Prop := SYS_ADDR ≤ a ∧ a < OUTPUT_ADDR

/-- The machine's state `s` and ZisK's state `z` are related. -/
structure Related (s : RvState) (z : State) : Prop where
  /-- The same pc. -/
  pc : ((s.regs .PC).toNat : ℤ) = z.pc
  /-- The same general registers. -/
  regs : ∀ i, 1 ≤ i → i < 32 → (s.x i).toNat = z.regs i
  /-- The same bytes in the regions, but the system area. -/
  mem : ∀ a, InRegions a → ¬ InSystemArea a → (s.mem a).toNat = z.mem a

/-- What the machine keeps along a run of `P`, from its start to the state `s`. -/
structure RvInv (P : RvProgram) (s : RvState) : Prop where
  /-- What a step needs of the state. -/
  ready : s.Ready
  /-- Traps go to `TRAP_ADDR`. -/
  mtvec : s.regs .mtvec = TRAP_ADDR
  /-- The ROM holds `P`'s bytes. -/
  rom : ∀ a, ROM_ADDR ≤ a → a < ROM_ADDR + ROM_SIZE → (s.mem a).toNat = P.data a

/-! ## What the Theorem Assumes Away -/

/-- Whether the `width` bytes from `a` touch ZisK's system area. -/
def TouchesSystemArea (a width : ℕ) : Prop := ∃ i < width, InSystemArea (a + i)

/-- Whether a read of `width` bytes from `a` reads part of the free input but is not the 8-byte
read of it. -/
def PartlyFreeInput (a width : ℕ) : Prop :=
  (∃ i < width, FREE_INPUT_ADDR ≤ a + i ∧ a + i < FREE_INPUT_ADDR + 8) ∧
    ¬ (a = FREE_INPUT_ADDR ∧ width = 8)

/-- The address and the width of the memory access of the word `w` from the state `s`, if it is a
load or a store. -/
def memAccess (s : RvState) (w : ℕ) : Option (ℕ × ℕ) :=
  match decode w with
  | some (.load op) => some (u64 ((s.x (rs1 w)).toNat + immI w), op.zop.2)
  | some (.store op) => some (u64 ((s.x (rs1 w)).toNat + immS w), op.width)
  | _ => none

/-- The state `s` of the machine running `P` is about to do something ZisK and RISC-V disagree on,
which the theorem assumes the program does not do:

* Run a word that is not `P`'s code, but return to the BIOS.
* Run a word of `P` outside what `decode` describes.
* Make an `ecall` other than the exit system call.
* Access ZisK's system area, or read part of the free input. -/
def Breaks (P : RvProgram) (s : RvState) : Prop :=
  let pc := (s.regs .PC).toNat
  (P.code pc = none ∧ s.regs .PC ≠ RA0) ∨
  (∃ w, P.code pc = some w ∧ decode w = none) ∨
  (∃ w, P.code pc = some w ∧ decode w = some .ecall ∧ s.regs .x17 ≠ SYS_EXIT) ∨
  (∃ w a width, P.code pc = some w ∧ memAccess s w = some (a, width) ∧
    (TouchesSystemArea a width ∨ PartlyFreeInput a width))

/-! ## ZisK's BIOS and Regions -/

/-- The value of each RISC-V step's free input, from ZisK's free values at the step its
transpilation reads it. -/
def fiOf (zfree : ℕ → ℕ × ℕ) (t : ℕ) : BitVec 64 := BitVec.ofNat 64 (zfree t).2

/-- ZisK's run reaches `END_PC_ADDR` within `k` steps after step `t`, having published, as public
output `i`, the word at `OUTPUT_ADDR + 8 i` of its memory at step `t`. -/
def PublishesFrom (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (t : ℕ) : Prop :=
  ∃ k, (State.run prog input free (t + k)).pc = (END_PC_ADDR : ℤ) ∧
    ∀ i < NUM_PUBLIC_OUTPUTS, ∃ j < k, WritesOutput prog input free (t + j) i
      (loadN (State.run prog input free t).mem (OUTPUT_ADDR + 8 * i) 8)

/-- The memory writes of the ZisK instruction `ins` from the state `z`, with the free values `f`,
each as its address and its width: none, or its store. -/
def zStores (ins : Instr) (z : State) (f : ℕ × ℕ) : List (ℕ × ℕ) :=
  let a := ins.srcA z.c (withFree z.mem f.1) z.regs
  if ins.storeMem then [(ins.storeOffset, 8)]
    else if ins.storeInd then [(indAddr a ins.storeIndOffset, ins.indWidth)] else []

/-- The memory accesses of the ZisK instruction `ins` from the state `z`, with the free values `f`,
each as its address and its width: its reads, then its store. -/
def zAccesses (ins : Instr) (z : State) (f : ℕ × ℕ) : List (ℕ × ℕ) :=
  let a := ins.srcA z.c (withFree z.mem f.1) z.regs
  (if !ins.aSrcImm && ins.aSrcMem then [(ins.aImm, 8)] else []) ++
  (if !ins.bSrcImm && ins.bSrcMem then [(ins.bImm, 8)] else []) ++
  (if !ins.bSrcImm && !ins.bSrcMem && !ins.bSrcReg && ins.bSrcInd then
    [(indAddr a ins.bIndOffset, ins.indWidth)] else []) ++
  zStores ins z f

/-- ZisK's run of `prog`, in its first `n` steps, accesses no memory outside its regions, and writes
none outside its RAM: the ROM and the input are read-only. -/
def InRegionsUntil (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (n : ℕ) : Prop :=
  ∀ k < n,
    (∀ e ∈ zAccesses (prog.at (State.run prog input free k).pc)
      (State.run prog input free k) (free k), ∀ i < e.2, InRegions (e.1 + i)) ∧
    (∀ e ∈ zStores (prog.at (State.run prog input free k).pc)
      (State.run prog input free k) (free k), ∀ i < e.2, InRam (e.1 + i))

/-- ZisK's run of `prog`, in its first `n` steps, makes its computed jumps from a result below
`2³²`, and lands at an address between 0 and `2³²`. -/
def JumpsUntil (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (n : ℕ) : Prop :=
  ∀ k < n, ((prog.at (State.run prog input free k).pc).setPc = true →
      (State.run prog input free (k + 1)).c < 2 ^ 32) ∧
    0 ≤ (State.run prog input free (k + 1)).pc ∧ (State.run prog input free (k + 1)).pc < 2 ^ 32

/-! ## The Lemmas -/

/-- Along a run of `P`, the word at the pc is `P`'s instruction there. -/
lemma RvInv.word {P : RvProgram} {s : RvState} (hinv : RvInv P s) {w : ℕ}
    (hcode : P.code (s.regs .PC).toNat = some w) : s.word.toNat = w := by
  obtain ⟨hlo, hhi, -⟩ := P.code_in_rom _ _ hcode
  rw [← P.code_in_data _ _ hcode]
  unfold RvState.word readBytes loadN
  generalize (s.regs .PC).toNat = pc at hcode hlo hhi ⊢
  -- the four bytes from the pc are in the ROM, and are `P`'s
  have hb : ∀ i < 4, (s.mem (pc + i)).toNat = P.data (pc + i) :=
    fun i hi => hinv.rom _ (by omega) (by omega)
  have b0 := hb 0 (by norm_num)
  have b1 := hb 1 (by norm_num)
  have b2 := hb 2 (by norm_num)
  have b3 := hb 3 (by norm_num)
  have l0 := b0 ▸ (s.mem (pc + 0)).isLt
  have l1 := b1 ▸ (s.mem (pc + 1)).isLt
  have l2 := b2 ▸ (s.mem (pc + 2)).isLt
  have l3 := b3 ▸ (s.mem (pc + 3)).isLt
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, BitVec.toNat_ofNat, b0, b1, b2, b3]
  -- four bytes fit in 32 bits
  exact Nat.mod_eq_of_lt (by omega)

/-- **ZisK's jumps.** A run of the transpilation of `P` that reaches `END_PC_ADDR` at step `n`
without failing, as `ziskSystem_run` gives, makes every computed jump from a result below `2³²` and
lands below `2³²`, at any number of steps: up to `n`, at the program's addresses, as it runs no
fallback; from `n` on, it stays at `END_PC_ADDR`, whose instruction does not jump. -/
theorem jumpsUntil_of_run {P : RvProgram} {prog : Program} (htr : Translates P prog)
    {input : ℕ → ℕ} {free : ℕ → ℕ × ℕ} {n : ℕ}
    (hend : (State.run prog input free n).pc = (END_PC_ADDR : ℤ))
    (hnf : NoFail prog input free n) (m : ℕ) : JumpsUntil prog input free m := by
  have hat := htr.hasBios.at_end
  -- from `n` on, the run stays at `END_PC_ADDR`
  have hstay := bios_end htr.hasBios hend
  have hendv : 0 ≤ ((END_PC_ADDR : ℕ) : ℤ) ∧ ((END_PC_ADDR : ℕ) : ℤ) < 2 ^ 32 := by
    unfold END_PC_ADDR; norm_num
  intro k _
  by_cases hk : k < n
  -- before `n`: the jumps are from results below `2³²`, to the program's addresses or the end
  · refine ⟨fun h => Nat.lt_of_not_le fun hge => hnf k hk (.inr ⟨h, hge⟩), ?_⟩
    by_cases hk1 : k + 1 < n
    · obtain ⟨r, hr, e⟩ := prog.addr_of_halts_false
        (Bool.eq_false_iff.2 fun h => hnf (k + 1) hk1 (.inl h))
      rw [← e]
      exact ⟨by positivity, by exact_mod_cast htr.addrs r hr⟩
    · rw [show k + 1 = n + 0 by omega, hstay]
      exact hendv
  -- from `n` on: at the end, which does not jump
  · obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
    refine ⟨fun h => ?_, ?_⟩
    · rw [hstay, hat] at h
      simp [mk] at h
    · rw [show n + j + 1 = n + (j + 1) by ring, hstay]
      exact hendv

/-- Returning to the BIOS, ZisK's run publishes the output and ends. -/
lemma publishesFrom_of_return {prog : Program} {entry : ℕ} (hb : prog.HasBios entry)
    {input : ℕ → ℕ} {free : ℕ → ℕ × ℕ} {t : ℕ}
    (ht : (State.run prog input free t).pc = (BIOS_RETURN_ADDR : ℤ)) :
    PublishesFrom prog input free t :=
  ⟨165, (bios_output hb ht).1, fun i hi => ⟨5 + 5 * i, by simp [NUM_PUBLIC_OUTPUTS] at hi; omega,
    by rw [← add_assoc]; exact (bios_output hb ht).2 i hi⟩⟩

end Zisk.RiscV

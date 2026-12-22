import Zisk.Registers

/-!
# What an Accepted Proof Shows

Putting it together. The Main segments of an accepted proof, in order, are the rows of the run:
row `t` is row `t % N` of segment `t / N` (`Rows`). Each access of a row is resolved by a tree of
ops of MemAlign and MemAlignByte down to messages the memory holds (`ziskSystem_resolve`); its
loads are at the row's first two steps, and the writes of its store at most two steps after the
store (`load_shape`, `store_shape`).

The input of the run is what InputData's reads return: at each word of its region, the one value
all its reads there return (`ziskSystem_inputs`). Those reads, sorted, followed by Mem's log, are
one log from the memory the run on that input starts with. So every read of the log, row by row,
returns the memory the run holds then (`PilLean.reads_of_rows`): a load of a row returns the bytes
of the run's memory (`load_of_tree`), and its store writes the words of the run's memory after it
(`store_of_tree`). By induction every row is one step of the run from `BOOT_ADDR` (`run_of_rows`).
So the run reaches `END_PC_ADDR` with `c = 0`, and writes every public output on the way
(`ziskSystem_run`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

open Main

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-! ## Words and Limbs -/

/-- A word as its two 32-bit limbs in the field. -/
def split (v : ℕ) : ZMod p × ZMod p := (((v % 2 ^ 32 : ℕ) : ZMod p), ((v / 2 ^ 32 : ℕ) : ZMod p))

omit [Fact (2 ^ 36 < p)] in
/-- 32-bit limbs are the limbs of the word they make. -/
lemma split_limbs {c0 c1 : ZMod p} (h0 : c0.val < 2 ^ 32) :
    split (limbs c0 c1) = (c0, c1) := by
  have e0 : (c0.val + 2 ^ 32 * c1.val) % 2 ^ 32 = c0.val := by omega
  have e1 : (c0.val + 2 ^ 32 * c1.val) / 2 ^ 32 = c1.val := by omega
  simp only [split, limbs]
  rw [e0, e1]
  simp

/-- The limbs of a 64-bit word are 32-bit, and make the word. -/
lemma limbs_of_split {x0 x1 : ZMod p} {v : ℕ} (hv : v < 2 ^ 64) (h : (x0, x1) = split v) :
    x0.val < 2 ^ 32 ∧ x1.val < 2 ^ 32 ∧ limbs x0 x1 = v := by
  have hp := (Fact.out : 2 ^ 36 < p)
  simp only [split, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := limbs_split (p := p) (by omega) hv
  exact ⟨h2, h3, h1⟩

/-- The limbs of a word, as numbers. -/
lemma split_vals {W : ℕ} (hW : W < 2 ^ 64) :
    (split (p := p) W).1.val = W % 2 ^ 32 ∧ (split (p := p) W).2.val = W / 2 ^ 32 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  exact ⟨val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)⟩

/-! ## The Free Input -/

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The free input's word is the inputs' first. -/
lemma free_word : 8 * INPUT_INTERNAL_BASE_ADDR = FREE_INPUT_ADDR := by decide

/-- The free value a load of `w` bytes from `a` of the value `v` sees. -/
def freeWord (a w v : ℕ) : ℕ :=
  bytesN (fun k => if a ≤ FREE_INPUT_ADDR + k ∧ FREE_INPUT_ADDR + k < a + w then
    v / 256 ^ (FREE_INPUT_ADDR + k - a) % 256 else 0) 8

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- Byte `k` of a free value. -/
lemma freeWord_byte (a w v : ℕ) {k : ℕ} (hk : k < 8) :
    freeWord a w v / 256 ^ k % 256 = if a ≤ FREE_INPUT_ADDR + k ∧ FREE_INPUT_ADDR + k < a + w then
      v / 256 ^ (FREE_INPUT_ADDR + k - a) % 256 else 0 := by
  have := bytesN_window (o := k) (w := 1) (n := 8) (x := fun k =>
    if a ≤ FREE_INPUT_ADDR + k ∧ FREE_INPUT_ADDR + k < a + w then
      v / 256 ^ (FREE_INPUT_ADDR + k - a) % 256 else 0)
    (fun k _ => by split_ifs <;> omega) (by omega)
  simpa [freeWord, bytesN] using this

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- **A load that sees a free value.** If the `w` bytes of `v` from `a` are the bytes of `mem` outside
the free input's word, they are the bytes of `mem` with the free value `freeWord a w v`. -/
lemma loadN_withFree {mem : ℕ → ℕ} {a w v : ℕ} (hv : v < 256 ^ w)
    (h : ∀ j < w, ¬ (FREE_INPUT_ADDR ≤ a + j ∧ a + j < FREE_INPUT_ADDR + 8) →
      v / 256 ^ j % 256 = mem (a + j)) :
    loadN (withFree mem (freeWord a w v)) a w = v := by
  rw [loadN, ← bytesN_eq_sum]
  conv_rhs => rw [← Nat.mod_eq_of_lt hv, ← bytesN_bytes]
  refine bytesN_congr fun j hj => ?_
  simp only [withFree, store8, storeN]
  split_ifs with hin
  · rw [freeWord_byte _ _ _ (by omega),
      show FREE_INPUT_ADDR + (a + j - FREE_INPUT_ADDR) = a + j by omega]
    split_ifs with hc
    · rw [Nat.add_sub_cancel_left]
    · exact absurd ⟨by omega, by omega⟩ hc
  · exact (h j hj hin).symm

/-! ## Rows of the Run -/

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The row after `t`: the next row of the same segment, or the first of the next. -/
lemma succ_div_mod {N : ℕ} (hN : 0 < N) (t : ℕ) :
    (t % N + 1 < N ∧ (t + 1) / N = t / N ∧ (t + 1) % N = t % N + 1) ∨
      (t % N + 1 = N ∧ (t + 1) / N = t / N + 1 ∧ (t + 1) % N = 0) := by
  have e := Nat.div_add_mod t N
  have hr := Nat.mod_lt t hN
  rcases Nat.lt_or_eq_of_le (show t % N + 1 ≤ N by omega) with h | h
  · left
    have : t + 1 = N * (t / N) + (t % N + 1) := by omega
    refine ⟨h, ?_, ?_⟩
    · rw [this, Nat.mul_add_div hN, Nat.div_eq_of_lt h, add_zero]
    · rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · right
    have : t + 1 = N * (t / N + 1) := by rw [Nat.mul_add, mul_one]; omega
    refine ⟨h, ?_, ?_⟩
    · rw [this, Nat.mul_div_cancel_left _ hN]
    · rw [this, Nat.mul_mod_right]

omit [Fact (2 ^ 36 < p)] in
/-- The accesses of a row: the load of `a`, the load of `b` and the store of the value stored, those
it makes. -/
lemma mem_rowAccesses {inst : Instance (ZMod p)} {j : ℕ}
    {x : MemAccess (ZMod p × ZMod p)} :
    x ∈ rowAccesses inst j ↔
      (aSrcMemVal inst j = 1 ∧
        x = ⟨false, (aOffsetVal inst j).val, memStepVal inst j 0, (aVal inst j 0, aVal inst j 1)⟩) ∨
      (bSrcMemVal inst j + bSrcIndVal inst j = 1 ∧
        x = ⟨false, (addr1Val inst j).val, memStepVal inst j 1, (bVal inst j 0, bVal inst j 1)⟩) ∨
      (storeMemVal inst j + storeIndVal inst j = 1 ∧
        x = ⟨true, (addr2Val inst j).val, memStepVal inst j 2,
          (storeValueVal inst j 0, storeValueVal inst j 1)⟩) := by
  simp only [rowAccesses, rowAccessesW, List.map_append, List.mem_append]
  split_ifs <;> simp_all [or_assoc]



omit [Fact (2 ^ 36 < p)] in
/-- A flag of the instruction, read on a row, is 1 only if it is set. -/
lemma flag_of_one (hp : 1 < p) {f : Bool} {x : ZMod p} (hx : x = 1)
    (e : x = (f.toNat : ZMod p)) : f = true := by
  have : Fact (1 < p) := ⟨hp⟩
  cases f
  · rw [e] at hx; simp at hx
  · rfl

/-- The Main segments of a proof, in order: `I 0, …, I (m - 1)`. Each establishes `MainSpec` with
the public inputs `publics`, and is numbered by its place; the first starts at `BOOT_ADDR` with
`c = 0`; each other starts where the one before ended; and the last ends at `END_PC_ADDR` with
`c = 0`. -/
structure Rows (N : ℕ) (prog : Program) (publics : ℕ → ZMod p) (m : ℕ)
    (I : ℕ → Instance (ZMod p)) : Prop where
  /-- Every segment establishes `MainSpec`. -/
  spec : ∀ s < m, MainSpec N prog publics (I s)
  /-- Segment `s` has segment number `s`. -/
  seg : ∀ s < m, ((I s).airval 1).val = s
  /-- Segment `s` starts at step `s · N`. -/
  initStep : ∀ s < m, ((I s).airval 125).val = s * N
  /-- The first segment starts at `BOOT_ADDR`. -/
  startPc : pcVal (I 0) 0 = (BOOT_ADDR : ZMod p)
  /-- The first segment starts with `c = 0`. -/
  startC : ∀ k < 2, prevCVal (I 0) 0 k = 0
  /-- Each other segment starts at the program counter the one before it ends at. -/
  linkPc : ∀ s, s + 1 < m → pcVal (I (s + 1)) 0 = nextPcVal (I s) (N - 1)
  /-- Each other segment starts with the result `c` the one before it ends with. -/
  linkC : ∀ s, s + 1 < m → ∀ k < 2, prevCVal (I (s + 1)) 0 k = cVal (I s) (N - 1) k
  /-- The last segment ends at `END_PC_ADDR`. -/
  endPc : nextPcVal (I (m - 1)) (N - 1) = (END_PC_ADDR : ZMod p)
  /-- The last segment ends with `c = 0`. -/
  endC : ∀ k < 2, cVal (I (m - 1)) (N - 1) k = 0

/-- Row `t` of the run starts from step `t` of the run. -/
def RowStarts (N : ℕ) (prog : Program) (I : ℕ → Instance (ZMod p))
    (val : ℕ → ℕ → ZMod p × ZMod p) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (t : ℕ) : Prop :=
  (pcVal (I (t / N)) (t % N) = ((State.run prog input free t).pc : ZMod p) ∧
      0 ≤ (State.run prog input free t).pc ∧ (State.run prog input free t).pc < 2 ^ 32) ∧
    (prevCVal (I (t / N)) (t % N) 0).val < 2 ^ 32 ∧
    (prevCVal (I (t / N)) (t % N) 1).val < 2 ^ 32 ∧
    limbs (prevCVal (I (t / N)) (t % N) 0) (prevCVal (I (t / N)) (t % N) 1) =
      (State.run prog input free t).c ∧
    (∀ a, (State.run prog input free t).mem a < 256) ∧
    ∀ R, (val R (4 * t + 1)).1.val < 2 ^ 32 ∧ (val R (4 * t + 1)).2.val < 2 ^ 32 ∧
      (State.run prog input free t).regs R =
        limbs (val R (4 * t + 1)).1 (val R (4 * t + 1)).2

/-- The free values row `j` of `inst` sees: those of its loads of `a` and of `b`. -/
def rowFreeOf (inst : Instance (ZMod p)) (j : ℕ) : ℕ × ℕ :=
  (freeWord (aOffsetVal inst j).val 8 (limbs (aVal inst j 0) (aVal inst j 1)),
    freeWord (addr1Val inst j).val (bytesBVal inst j).val (limbs (bVal inst j 0) (bVal inst j 1)))

/-- The free values of the rows of the run. -/
def rowFree (N : ℕ) (I : ℕ → Instance (ZMod p)) (t : ℕ) : ℕ × ℕ := rowFreeOf (I (t / N)) (t % N)

section
variable {N : ℕ} {prog : Program} {publics : ℕ → ZMod p} {m : ℕ} {I : ℕ → Instance (ZMod p)}
  {val : ℕ → ℕ → ZMod p × ZMod p} {input : ℕ → ℕ} {free : ℕ → ℕ × ℕ}



omit [Fact (2 ^ 36 < p)] in
/-- The accesses of a row with their widths: the load of `a`, of 8 bytes; the load of `b` and the
store, of their widths. -/
lemma mem_rowAccessesW {inst : Instance (ZMod p)} {j : ℕ}
    {y : MemAccess (ZMod p × ZMod p) × ZMod p} :
    y ∈ rowAccessesW inst j ↔
      (aSrcMemVal inst j = 1 ∧
        y = (⟨false, (aOffsetVal inst j).val, memStepVal inst j 0, (aVal inst j 0, aVal inst j 1)⟩,
          8)) ∨
      (bSrcMemVal inst j + bSrcIndVal inst j = 1 ∧
        y = (⟨false, (addr1Val inst j).val, memStepVal inst j 1, (bVal inst j 0, bVal inst j 1)⟩,
          bytesBVal inst j)) ∨
      (storeMemVal inst j + storeIndVal inst j = 1 ∧
        y = (⟨true, (addr2Val inst j).val, memStepVal inst j 2,
          (storeValueVal inst j 0, storeValueVal inst j 1)⟩, bytesCVal inst j)) := by
  simp only [rowAccessesW, List.mem_append]
  split_ifs <;> simp_all [or_assoc]

/-- A load of a row reads the memory `mem`: at an address below `2³³`, its value, in 32-bit
limbs, is the bytes of `mem` from that address, as many as its width. -/
def ReadsMem (mem : ℕ → ℕ) (y : MemAccess (ZMod p × ZMod p) × ZMod p) : Prop :=
  y.1.addr < 2 ^ 33 ∧ y.1.value.1.val < 2 ^ 32 ∧ y.1.value.2.val < 2 ^ 32 ∧
    limbs y.1.value.1 y.1.value.2 = loadN mem y.1.addr y.2.val

/-- **A row's loads.** If the loads of a row read the memory, and its reads from registers the
registers `regs`, its operands loaded from memory are the memory's, and those read from registers
the registers'. -/
lemma loadsFrom_of_reads {prog : Program} {inst : Instance (ZMod p)} {j : ℕ} {mem regs : ℕ → ℕ}
    (hr : RowReads prog inst j)
    (hread : ∀ y ∈ rowAccessesW inst j, y.1.write = false →
      ReadsMem (withFree mem (freeWord y.1.addr y.2.val (limbs y.1.value.1 y.1.value.2))) y)
    (hregA : aSrcRegVal inst j = 1 → (aVal inst j 0).val < 2 ^ 32 ∧ (aVal inst j 1).val < 2 ^ 32 ∧
      limbs (aVal inst j 0) (aVal inst j 1) = regs (aOffsetVal inst j).val)
    (hregB : bSrcRegVal inst j = 1 → (bVal inst j 0).val < 2 ^ 32 ∧ (bVal inst j 1).val < 2 ^ 32 ∧
      limbs (bVal inst j 0) (bVal inst j 1) = regs (bOffsetVal inst j).val) :
    LoadsFrom (withFree mem (rowFreeOf inst j).1) (withFree mem (rowFreeOf inst j).2) regs inst
      j := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have h8 : ((8 : ZMod p)).val = 8 := val_natCast_of_lt (n := 8) (by omega)
  obtain ⟨hv, -, -, -, hBM, -, -, -, -, hBI, -, hW, -⟩ := hr
  refine ⟨fun hA => ?_, fun hB => ?_, fun hI => ?_, hregA, hregB⟩
  · obtain ⟨-, h0, h1, e⟩ := hread _ (mem_rowAccessesW.2 (.inl ⟨hA, rfl⟩)) rfl
    simp only [h8] at e
    exact ⟨h0, h1, e⟩
  · -- a direct load of `b`: not indirect, at `b_offset_imm0`, of 8 bytes
    have hm := flag_of_one (by omega) hB hBM
    have hind : (prog.at (pcVal inst j)).bSrcInd = false := by
      cases h' : (prog.at (pcVal inst j)).bSrcInd
      · rfl
      · simp [(hv.bInd h').2] at hm
    have hI0 : bSrcIndVal inst j = 0 := by rw [hBI, hind]; simp
    have hs : bSrcMemVal inst j + bSrcIndVal inst j = 1 := by rw [hB, hI0, add_zero]
    obtain ⟨-, h0, h1, e⟩ := hread _ (mem_rowAccessesW.2 (.inr (.inl ⟨hs, rfl⟩))) rfl
    have ea : (addr1Val inst j).val = (bOffsetVal inst j).val := by
      simp only [addr1Val, hI0, zero_mul, add_zero]
    have ew : (bytesBVal inst j).val = 8 := by
      simp only [bytesBVal, hI0, zero_mul, zero_add, h8]
    refine ⟨h0, h1, ?_⟩
    rw [load8, ← ea, ← ew]
    exact e
  · -- an indirect load of `b`: of `ind_width` bytes
    have hi := flag_of_one (by omega) hI hBI
    have hM0 : bSrcMemVal inst j = 0 := by rw [hBM, (hv.bInd hi).2]; simp
    have hs : bSrcMemVal inst j + bSrcIndVal inst j = 1 := by rw [hI, hM0, zero_add]
    obtain ⟨ha, h0, h1, e⟩ :=
      hread _ (mem_rowAccessesW.2 (.inr (.inl ⟨hs, rfl⟩))) rfl
    have hbw : bytesBVal inst j = indWidthVal inst j := by simp [bytesBVal, hI]
    refine ⟨h0, h1, ha, ?_⟩
    rw [← hbw]
    exact e

omit [Fact (2 ^ 36 < p)] in
/-- **The store of a row**, of 8 bytes or of one, at an address below `2³³`: its bytes of `c` at
the address of its access, if it stores. -/
lemma store_eq {prog : Program} {inst : Instance (ZMod p)} {j : ℕ} (hp : 2 ^ 34 < p)
    (hr : RowReads prog inst j) (ha0 : (aVal inst j 0).val < 2 ^ 32)
    (hb : ∀ x ∈ rowAccesses inst j, x.addr < 2 ^ 33) (mem : ℕ → ℕ) (c : ℕ) :
    (prog.at (pcVal inst j)).store (limbs (aVal inst j 0) (aVal inst j 1)) mem c =
      if storeMemVal inst j + storeIndVal inst j = 1 then
        storeN mem (addr2Val inst j).val c (bytesCVal inst j).val
      else mem := by
  obtain ⟨hv, -, -, -, -, hSM, -, -, hS, -, hSI, hW, ha1, -⟩ := hr
  have hy : storeMemVal inst j + storeIndVal inst j = 1 →
      ((⟨true, (addr2Val inst j).val, memStepVal inst j 2,
        (storeValueVal inst j 0, storeValueVal inst j 1)⟩ : MemAccess (ZMod p × ZMod p)),
        bytesCVal inst j) ∈ rowAccessesW inst j :=
    fun hs => mem_rowAccessesW |>.2 (.inr (.inr ⟨hs, rfl⟩))
  have hx : storeMemVal inst j + storeIndVal inst j = 1 →
      (⟨true, (addr2Val inst j).val, memStepVal inst j 2,
        (storeValueVal inst j 0, storeValueVal inst j 1)⟩ :
        MemAccess (ZMod p × ZMod p)) ∈ rowAccesses inst j :=
    fun hs => List.mem_map.2 ⟨_, hy hs, rfl⟩
  cases hm : (prog.at (pcVal inst j)).storeMem
  · cases hi : (prog.at (pcVal inst j)).storeInd
    · -- no store
      have : storeMemVal inst j + storeIndVal inst j = 0 := by rw [hSM, hSI, hm, hi]; simp
      rw [this, ite_eq_right zero_ne_one]
      simp [Instr.store, hm, hi]
    · -- an indirect store, at `a + store_offset`, of `ind_width` bytes
      have hs : storeMemVal inst j + storeIndVal inst j = 1 := by rw [hSM, hSI, hm, hi]; simp
      have hI1 : storeIndVal inst j = 1 := by rw [hSI, hi]; simp
      have hwidth : (bytesCVal inst j).val = (prog.at (pcVal inst j)).indWidth := by
        simp only [bytesCVal, hI1, one_mul, sub_add_cancel, hW]
        have := hv.indWidth (.inr hi)
        exact val_natCast_of_lt (by omega)
      -- the pointer: `a`, of 33 bits
      obtain ⟨hlt, hcast⟩ := indPtr_limbs ha0 (ha1 (.inr hi))
      have eaddr : indAddr (limbs (aVal inst j 0) (aVal inst j 1))
          (prog.at (pcVal inst j)).storeIndOffset = (addr2Val inst j).val := by
        refine indAddr_of_field hp hlt hv.storeIndOffset (hb _ (hx hs)) ?_
        rw [ZMod.natCast_zmod_val, hcast, addr2Val, indPtrVal, hS, hI1, one_mul]
        simp [Instr.storeOffset0, hi]
      rw [ite_eq_left hs, hwidth]
      simp only [Instr.store, hm, hi, Bool.false_eq_true, ite_false, ite_true, eaddr]
  · -- a direct store, at `store_offset`, of 8 bytes
    have hi : (prog.at (pcVal inst j)).storeInd = false := by
      cases h' : (prog.at (pcVal inst j)).storeInd
      · rfl
      · simp [hv.storeKind h'] at hm
    have hs : storeMemVal inst j + storeIndVal inst j = 1 := by rw [hSM, hSI, hm, hi]; simp
    have hI0 : storeIndVal inst j = 0 := by rw [hSI, hi]; simp
    have hoff : (addr2Val inst j).val = (prog.at (pcVal inst j)).storeOffset := by
      rw [addr2Val, hS, hI0, zero_mul, add_zero]
      simp only [Instr.storeOffset0, hi, Bool.false_eq_true, ite_false, Int.cast_natCast]
      exact val_natCast_of_lt (by have := hv.storeOffset; omega)
    have h8 : (bytesCVal inst j).val = 8 := by
      simp only [bytesCVal, hI0, zero_mul, zero_add]
      exact val_natCast_of_lt (n := 8) (by omega)
    rw [ite_eq_left hs, hoff, h8]
    simp [Instr.store, hm, store8]

omit [Fact (2 ^ 36 < p)] in
/-- **The registers after a row.** A step stores to the register the row stores to, if it does,
and leaves the others. -/
lemma storeRegs_eq {prog : Program} {inst : Instance (ZMod p)} {j : ℕ} (hp : 2 ^ 32 < p)
    (hr : RowReads prog inst j) (regs : ℕ → ℕ) (v R : ℕ) :
    (prog.at (pcVal inst j)).storeRegs regs v R =
      if storeRegVal inst j = 1 ∧ R = (storeOffsetVal inst j).val then v else regs R := by
  obtain ⟨hv, -, -, -, -, -, -, -, hS, -, -, -, -, -, -, hSR, -⟩ := hr
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  unfold Instr.storeRegs
  cases h : (prog.at (pcVal inst j)).storeReg
  · rw [hSR, h]
    simp [h01]
  · obtain ⟨-, hi, -, h2⟩ := hv.storeRegKind h
    have hoff : (storeOffsetVal inst j).val = (prog.at (pcVal inst j)).storeOffset := by
      rw [hS, Instr.storeOffset0, ite_eq_right (by simp [hi]), Int.cast_natCast,
        val_natCast_of_lt (by omega)]
    rw [hSR, h, hoff]
    simp [Function.update_apply]

/-- **A step's writes are its row's.** If row `j` runs the instruction of the state `s`, its pointer
`a` the step's operand `a`, each write of the step, its address and its width, is a write of the
row. -/
lemma rowWrite_of_write {prog : Program} {inst : Instance (ZMod p)} {j : ℕ}
    (hr : RowReads prog inst j) {s : State} {f : ℕ × ℕ}
    (hat : prog.at s.pc = prog.at (pcVal inst j))
    (ha : limbs (aVal inst j 0) (aVal inst j 1) =
      (prog.at (pcVal inst j)).srcA s.c (withFree s.mem f.1) s.regs)
    (ha0 : (aVal inst j 0).val < 2 ^ 32) (hb : ∀ y ∈ rowAccessesW inst j, y.1.addr < 2 ^ 33)
    {e : ℕ × ℕ} (he : e ∈ (prog.at s.pc).writes s f) :
    ∃ y ∈ rowAccessesW inst j, y.1.write = true ∧ y.1.addr = e.1 ∧ y.2.val = e.2 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have h8 : ((8 : ZMod p)).val = 8 := val_natCast_of_lt (n := 8) (by omega)
  obtain ⟨hv, -, -, -, -, hSM, -, -, hSO, -, hSI, hW, ha1, -⟩ := hr
  rw [hat] at he
  simp only [Instr.writes] at he
  set ins := prog.at (pcVal inst j) with hins
  have hy (hs : storeMemVal inst j + storeIndVal inst j = 1) :=
    mem_rowAccessesW (inst := inst) (j := j) |>.2 (.inr (.inr ⟨hs, rfl⟩))
  cases hm : ins.storeMem
  · cases hi : ins.storeInd
    · simp [hm, hi] at he
    · -- an indirect store: of `ind_width` bytes at `a + offset`
      simp only [hm, hi, Bool.false_eq_true, ite_false, ite_true, List.mem_singleton] at he
      subst he
      have hM0 : storeMemVal inst j = 0 := by rw [hSM, hm]; simp
      have hI1 : storeIndVal inst j = 1 := by rw [hSI, hi]; simp
      have hs : storeMemVal inst j + storeIndVal inst j = 1 := by rw [hM0, hI1, zero_add]
      refine ⟨_, hy hs, rfl, ?_, ?_⟩
      · obtain ⟨hlt, hcast⟩ := indPtr_limbs ha0 (ha1 (.inr hi))
        rw [← ha]
        refine (indAddr_of_field (lt_trans (by norm_num) hp) hlt hv.storeIndOffset
          (hb _ (hy hs)) ?_).symm
        rw [ZMod.natCast_zmod_val, hcast]
        simp only [addr2Val, indPtrVal, hSO, Instr.storeOffset0, hi, ite_true, hI1, one_mul]
      · show (bytesCVal inst j).val = ins.indWidth
        rw [bytesCVal, hI1, one_mul, sub_add_cancel, hW, val_natCast_of_lt]
        have := hv.indWidth (.inr hi); omega
  · -- a direct store: of 8 bytes at its offset
    have hi : ins.storeInd = false := by
      cases h : ins.storeInd
      · rfl
      · simp [(hv.storeKind h)] at hm
    simp only [hm, ite_true, List.mem_singleton] at he
    subst he
    have hM1 : storeMemVal inst j = 1 := by rw [hSM, hm]; simp
    have hI0 : storeIndVal inst j = 0 := by rw [hSI, hi]; simp
    have hs : storeMemVal inst j + storeIndVal inst j = 1 := by rw [hM1, hI0, add_zero]
    refine ⟨_, hy hs, rfl, ?_, ?_⟩
    · show (addr2Val inst j).val = ins.storeOffset
      have := hv.storeOffset
      simp only [addr2Val, hI0, zero_mul, add_zero, hSO, Instr.storeOffset0, hi,
        Bool.false_eq_true, ite_false, Int.cast_natCast]
      exact val_natCast_of_lt (by omega)
    · show (bytesCVal inst j).val = 8
      simp only [bytesCVal, hI0, zero_mul, zero_add, h8]

/-- **A step's accesses are its row's.** If row `j` runs the instruction of the state `s`, its
pointer `a` the step's operand `a`, each access of the step, its address and its width, is an access
of the row. -/
lemma rowAccess_of_access {prog : Program} {inst : Instance (ZMod p)} {j : ℕ}
    (hr : RowReads prog inst j) {s : State} {f : ℕ × ℕ}
    (hat : prog.at s.pc = prog.at (pcVal inst j))
    (ha : limbs (aVal inst j 0) (aVal inst j 1) =
      (prog.at (pcVal inst j)).srcA s.c (withFree s.mem f.1) s.regs)
    (ha0 : (aVal inst j 0).val < 2 ^ 32) (hb : ∀ y ∈ rowAccessesW inst j, y.1.addr < 2 ^ 33)
    {e : ℕ × ℕ} (he : e ∈ (prog.at s.pc).accesses s f) :
    ∃ y ∈ rowAccessesW inst j, y.1.addr = e.1 ∧ y.2.val = e.2 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have h8 : ((8 : ZMod p)).val = 8 := val_natCast_of_lt (n := 8) (by omega)
  have hrw := hr
  obtain ⟨hv, -, -, hAM, hBM, -, hAO, hBO, -, hBI, -, hW, ha1, -⟩ := hr
  have hat' := hat
  rw [hat] at he
  simp only [Instr.accesses, List.mem_append] at he
  set ins := prog.at (pcVal inst j) with hins
  rcases he with ((hA | hB) | hI) | hS
  · -- the load of `a`: 8 bytes at its offset
    split_ifs at hA with hg
    · simp only [List.mem_singleton] at hA
      subst hA
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hg
      have hA1 : aSrcMemVal inst j = 1 := by rw [hAM, hg.2]; simp
      refine ⟨_, mem_rowAccessesW.2 (.inl ⟨hA1, rfl⟩), ?_, h8⟩
      show (aOffsetVal inst j).val = ins.aImm
      have := hv.aMem hg.2
      rw [hAO, Instr.aOffset0, ite_eq_right (by simp [hg.1])]
      exact val_natCast_of_lt (by omega)
    · simp at hA
  · -- the direct load of `b`: 8 bytes at its offset
    split_ifs at hB with hg
    · simp only [List.mem_singleton] at hB
      subst hB
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hg
      have hind : ins.bSrcInd = false := by
        cases h : ins.bSrcInd
        · rfl
        · simp [(hv.bInd h).2] at hg
      have hB1 : bSrcMemVal inst j = 1 := by rw [hBM, hg.2]; simp
      have hI0 : bSrcIndVal inst j = 0 := by rw [hBI, hind]; simp
      have hs : bSrcMemVal inst j + bSrcIndVal inst j = 1 := by rw [hB1, hI0, add_zero]
      refine ⟨_, mem_rowAccessesW.2 (.inr (.inl ⟨hs, rfl⟩)), ?_, ?_⟩
      · show (addr1Val inst j).val = ins.bImm
        have := hv.bMem hg.2
        simp only [addr1Val, hI0, zero_mul, add_zero, hBO, Instr.bOffset0, hind,
          hg.1, Bool.false_eq_true, ite_false, Int.cast_natCast]
        exact val_natCast_of_lt (by omega)
      · show (bytesBVal inst j).val = 8
        simp only [bytesBVal, hI0, zero_mul, zero_add, h8]
    · simp at hB
  · -- the indirect load of `b`: `ind_width` bytes at `a + offset`
    split_ifs at hI with hg
    · simp only [List.mem_singleton] at hI
      subst hI
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hg
      have hind : ins.bSrcInd = true := hg.2
      have hM0 : bSrcMemVal inst j = 0 := by rw [hBM, (hv.bInd hind).2]; simp
      have hI1 : bSrcIndVal inst j = 1 := by rw [hBI, hind]; simp
      have hs : bSrcMemVal inst j + bSrcIndVal inst j = 1 := by rw [hM0, hI1, zero_add]
      have hy := mem_rowAccessesW (inst := inst) (j := j) |>.2 (.inr (.inl ⟨hs, rfl⟩))
      refine ⟨_, hy, ?_, ?_⟩
      · obtain ⟨hlt, hcast⟩ := indPtr_limbs ha0 (ha1 (.inl hind))
        show (addr1Val inst j).val = _
        rw [← ha]
        refine (indAddr_of_field (lt_trans (by norm_num) hp) hlt hv.bIndOffset
          (hb _ hy) ?_).symm
        rw [ZMod.natCast_zmod_val, hcast]
        simp only [addr1Val, indPtrVal, hBO, Instr.bOffset0, hind, ite_true, hI1, one_mul]
      · show (bytesBVal inst j).val = ins.indWidth
        rw [bytesBVal, hI1, one_mul, sub_add_cancel, hW, val_natCast_of_lt]
        have := hv.indWidth (.inl hind); omega
    · simp at hI
  · -- the store
    obtain ⟨y, hy, -, h⟩ := rowWrite_of_write hrw hat' ha ha0 hb (by rw [hat']; exact hS)
    exact ⟨y, hy, h⟩

omit [Fact (2 ^ 36 < p)] in
/-- One row is one step: from step `t`, if its loads read the memory and the registers, the run
moves to a program counter that is the row's `next_pc` in the field, and to its result, in 32-bit
limbs, with the value stored stored to memory or to a register if the row stores it. -/
theorem rows_step (rows : Rows N prog publics m I) (hN : 0 < N) {t : ℕ} (ht : t < m * N)
    (hs : RowStarts N prog I val input free t)
    (hload : LoadsFrom (withFree (State.run prog input free t).mem (free t).1)
      (withFree (State.run prog input free t).mem (free t).2)
      (State.run prog input free t).regs (I (t / N)) (t % N)) :
    (cVal (I (t / N)) (t % N) 0).val < 2 ^ 32 ∧ (cVal (I (t / N)) (t % N) 1).val < 2 ^ 32 ∧
      ((State.run prog input free (t + 1)).pc : ZMod p) = nextPcVal (I (t / N)) (t % N) ∧
      State.run prog input free (t + 1) =
        ⟨(State.run prog input free (t + 1)).pc,
          limbs (cVal (I (t / N)) (t % N) 0) (cVal (I (t / N)) (t % N) 1),
          (prog.at (pcVal (I (t / N)) (t % N))).store
            (limbs (aVal (I (t / N)) (t % N) 0) (aVal (I (t / N)) (t % N) 1))
            (State.run prog input free t).mem
            (limbs (storeValueVal (I (t / N)) (t % N) 0) (storeValueVal (I (t / N)) (t % N) 1)),
          (prog.at (pcVal (I (t / N)) (t % N))).storeRegs
            (State.run prog input free t).regs
            (limbs (storeValueVal (I (t / N)) (t % N) 0) (storeValueVal (I (t / N)) (t % N) 1))⟩ ∧
      (⟨(State.run prog input free t).pc,
          limbs (prevCVal (I (t / N)) (t % N) 0) (prevCVal (I (t / N)) (t % N) 1),
          (State.run prog input free t).mem,
          (State.run prog input free t).regs⟩ : State).OutputAgrees prog (free t)
            (publicOutput publics) ∧
      limbs (aVal (I (t / N)) (t % N) 0) (aVal (I (t / N)) (t % N) 1) =
        (prog.at (pcVal (I (t / N)) (t % N))).srcA (State.run prog input free t).c
          (withFree (State.run prog input free t).mem (free t).1)
          (State.run prog input free t).regs ∧
      limbs (bVal (I (t / N)) (t % N) 0) (bVal (I (t / N)) (t % N) 1) =
        (prog.at (pcVal (I (t / N)) (t % N))).srcB
          (limbs (aVal (I (t / N)) (t % N) 0) (aVal (I (t / N)) (t % N) 1))
          (State.run prog input free t).c
          (withFree (State.run prog input free t).mem (free t).2)
          (State.run prog input free t).regs ∧
      (aVal (I (t / N)) (t % N) 0).val < 2 ^ 32 ∧ (aVal (I (t / N)) (t % N) 1).val < 2 ^ 32 ∧
      (storeValueVal (I (t / N)) (t % N) 0).val < 2 ^ 32 ∧
      (storeValueVal (I (t / N)) (t % N) 1).val < 2 ^ 32 := by
  obtain ⟨⟨hpc, hz0, hz1⟩, h0, h1, hc, -⟩ := hs
  have hsm : t / N < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
  obtain ⟨c0, c1, epc, e, out, ha, hb, xa0, xa1, sv0, sv1⟩ :=
    (rows.spec _ hsm).step _ (Nat.mod_lt t hN) h0 h1 _ hz0 hz1 hpc.symm _ _ _ hload
  have hσ : State.run prog input free t =
      ⟨(State.run prog input free t).pc,
        limbs (prevCVal (I (t / N)) (t % N) 0) (prevCVal (I (t / N)) (t % N) 1),
        (State.run prog input free t).mem,
        (State.run prog input free t).regs⟩ := by
    ext <;> simp [hc]
  rw [← hσ] at epc e
  refine ⟨c0, c1, epc, e, ?_, ?_, ?_, xa0, xa1, sv0, sv1⟩
  · exact out
  · rw [ha, hc]
  · rw [hb, hc]

/-- Step `t` moves the program counter to within `2³⁵` of 0. -/
lemma rows_pc_bound (rows : Rows N prog publics m I) (hN : 0 < N) (hprog : prog.Valid) {t : ℕ}
    (ht : t < m * N) (hs : RowStarts N prog I val input free t)
    (hload : LoadsFrom (withFree (State.run prog input free t).mem (free t).1)
      (withFree (State.run prog input free t).mem (free t).2)
      (State.run prog input free t).regs (I (t / N)) (t % N)) :
    -2 ^ 35 < (State.run prog input free (t + 1)).pc ∧
      (State.run prog input free (t + 1)).pc < 2 ^ 35 := by
  obtain ⟨c0, -, -, e, -⟩ := rows_step rows hN ht hs hload
  refine State.step_pc_bound prog hprog.instr (free t) hs.1.2.1 hs.1.2.2 fun hset => ?_
  have h1 := (rows.spec _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht))).narrow (t % N)
    (Nat.mod_lt _ hN) (by rw [hs.1.1, hprog.at_intCast hs.1.2.1 hs.1.2.2]; exact hset)
  change (State.run prog input free (t + 1)).c < 2 ^ 32
  rw [e]
  simpa [limbs, h1] using c0

/-- The row after `t` starts from step `t + 1`. -/
lemma rows_next (rows : Rows N prog publics m I) (hN : 0 < N) (hprog : prog.Valid) {t : ℕ}
    (ht : t + 1 < m * N) (hs : RowStarts N prog I val input free t)
    (hload : LoadsFrom (withFree (State.run prog input free t).mem (free t).1)
      (withFree (State.run prog input free t).mem (free t).2)
      (State.run prog input free t).regs (I (t / N)) (t % N))
    (hreg : RegsRow N I val t) :
    RowStarts N prog I val input free (t + 1) := by
  obtain ⟨c0, c1, epc, e, -, -, -, -, -, sv0, sv1⟩ := rows_step rows hN (by omega) hs hload
  have hmem := hs.2.2.2.2.1
  have hsm : t / N < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hp := (Fact.out : 2 ^ 36 < p)
  -- the next row's `pc` is the row's `next_pc`
  have hsm1 : (t + 1) / N < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hpcN : pcVal (I ((t + 1) / N)) ((t + 1) % N) = nextPcVal (I (t / N)) (t % N) := by
    rcases succ_div_mod hN t with ⟨hj, hd, hm⟩ | ⟨hj, hd, hm⟩
    · rw [hd, hm]
      exact (rows.spec _ hsm).pcNext _ hj
    · have hsm' : t / N + 1 < m := by rwa [hd] at hsm1
      rw [hd, hm, rows.linkPc _ hsm', show t % N = N - 1 by omega]
  -- it is the address of an instruction, as the row does not halt; and the run's program counter,
  -- within `2³⁵` of 0, is that address
  obtain ⟨r, hr, hra⟩ := prog.addr_of_halts_false ((rows.spec _ hsm1).noHalt _ (Nat.mod_lt _ hN))
  have hb : -2 ^ 35 < (State.run prog input free (t + 1)).pc ∧
      (State.run prog input free (t + 1)).pc < 2 ^ 35 :=
    rows_pc_bound rows hN hprog (by omega) hs hload
  have ha := hprog.addrs r hr
  have hpc' : (State.run prog input free (t + 1)).pc = prog.addr r := by
    refine intCast_inj_of_abs_lt (p := p) ?_ ?_
    · rw [abs_lt]
      have : (2 : ℤ) ^ 36 < p := by exact_mod_cast hp
      constructor <;> omega
    · rw [Int.cast_natCast, epc, ← hpcN, hra]
  have hfirst : pcVal (I ((t + 1) / N)) ((t + 1) % N) =
        ((State.run prog input free (t + 1)).pc : ZMod p) ∧
      0 ≤ (State.run prog input free (t + 1)).pc ∧ (State.run prog input free (t + 1)).pc < 2 ^ 32 :=
    ⟨hpcN.trans epc.symm, by omega, by omega⟩
  -- the memory still holds bytes
  have hmem' : ∀ a, (State.run prog input free (t + 1)).mem a < 256 := by
    intro a
    rw [e]
    simp only [Instr.store]
    split_ifs
    · exact store8_lt hmem _ _ a
    · exact storeN_lt hmem _ _ _ a
    · exact hmem a
  -- the registers hold what the row leaves in them
  have hregs' : ∀ R, (val R (4 * (t + 1) + 1)).1.val < 2 ^ 32 ∧
      (val R (4 * (t + 1) + 1)).2.val < 2 ^ 32 ∧
      (State.run prog input free (t + 1)).regs R =
        limbs (val R (4 * (t + 1) + 1)).1 (val R (4 * (t + 1) + 1)).2 := by
    intro R
    rw [show 4 * (t + 1) + 1 = 4 * t + 5 by ring, hreg.2.2 R, e]
    simp only
    rw [storeRegs_eq (by omega) ((rows.spec _ hsm).reads _ (Nat.mod_lt t hN))]
    split_ifs
    · exact ⟨sv0, sv1, rfl⟩
    · exact hs.2.2.2.2.2 R
  unfold RowStarts
  refine ⟨hfirst, ?_⟩
  rw [e]
  rcases succ_div_mod hN t with ⟨hj, hd, hm⟩ | ⟨hj, hd, hm⟩
  · -- the next row of the same segment
    rw [hd, hm]
    have hprev : ∀ k, prevCVal (I (t / N)) (t % N + 1) k = cVal (I (t / N)) (t % N) k := by
      intro k; simp [prevCVal]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hprev]; exact c0
    · rw [hprev]; exact c1
    · rw [hprev, hprev]
    · rw [← e]; exact hmem'
    · rw [← e]; exact hregs'
  · -- the first row of the next segment
    rw [hd, hm]
    have hsm' : t / N + 1 < m := by
      have := Nat.div_lt_of_lt_mul (show t + 1 < N * m by rw [Nat.mul_comm]; omega)
      rwa [hd] at this
    have hj' : t % N = N - 1 := by omega
    have hprev : ∀ k < 2, prevCVal (I (t / N + 1)) 0 k = cVal (I (t / N)) (t % N) k := by
      intro k hk; rw [rows.linkC _ hsm' k hk, hj']
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hprev 0 (by norm_num)]; exact c0
    · rw [hprev 1 (by norm_num)]; exact c1
    · rw [hprev 0 (by norm_num), hprev 1 (by norm_num)]
    · rw [← e]; exact hmem'
    · rw [← e]; exact hregs'

/-! ## The Memory of a Row, through Its Trees -/

omit [Fact (2 ^ 36 < p)] in
/-- The fields of a word access of Mem, at its byte address. -/
lemma accessMsg_get (x : MemAccess (ZMod p × ZMod p)) :
    (accessMsg (toBytes x))[0]! =
        (if x.write then (MEMORY_STORE_OP : ZMod p) else (MEMORY_LOAD_OP : ZMod p)) ∧
      (accessMsg (toBytes x))[1]! = ((8 * x.addr : ℕ) : ZMod p) ∧
      (accessMsg (toBytes x))[2]! = (x.step : ZMod p) ∧ (accessMsg (toBytes x))[3]! = 8 ∧
      msgNum (accessMsg (toBytes x)) = limbs x.value.1 x.value.2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨wr, a, s, v⟩ := x
    cases wr <;> simp [accessMsg, toBytes]
  all_goals simp [accessMsg, toBytes, msgNum]

omit [Fact (2 ^ 36 < p)] in
/-- A word access of Mem, at a word address below `2³⁰`, is a message Mem may push. -/
lemma leafMsg_access {x : MemAccess (ZMod p × ZMod p)} (hx : x.addr < 2 ^ 30) :
    LeafMsg (accessMsg (toBytes x)) := by
  refine ⟨by simp [accessMsg], ?_, (accessMsg_get x).2.2.2.1, x.addr, hx, ?_⟩
  · rw [(accessMsg_get x).1]; split_ifs <;> simp
  · rw [(accessMsg_get x).2.1]; push_cast; ring

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A number of 8 bytes whose bytes from `w` on are `0` is below `256ʷ`. -/
lemma lt_of_bytes_zero {V w : ℕ} (hV : V < 256 ^ 8) (hw : w ≤ 8)
    (hz : ∀ j, w ≤ j → V / 256 ^ j % 256 = 0) : V < 256 ^ w := by
  have e := bytesN_bytes V 8
  rw [Nat.mod_eq_of_lt hV, show 8 = w + (8 - w) by omega, bytesN_split,
    bytesN_zeros (n := 8 - w) fun k _ => hz (w + k) (by omega), mul_zero, add_zero] at e
  rw [← e]
  exact bytesN_lt fun k _ => Nat.mod_lt _ (by norm_num)

/-- A word read from the memory `mem`, as a message: canonical, and its bytes are `mem`'s. -/
lemma read_bytes {mem : ℕ → ℕ} (hmem : ∀ a, mem a < 256) {x : MemAccess (ZMod p × ZMod p)}
    (hv : x.value = split (load8 mem (8 * x.addr))) :
    Canon (accessMsg (toBytes x)) ∧
      ∀ i < 8, byteAt (accessMsg (toBytes x)) i = mem (8 * x.addr + i) := by
  have hW := load8_lt hmem (8 * x.addr)
  obtain ⟨h0, h1, e⟩ := limbs_of_split (p := p) hW (by rw [← hv])
  refine ⟨by simpa [Canon, accessMsg, toBytes] using ⟨h0, h1⟩, fun i hi => ?_⟩
  rw [byteAt, (accessMsg_get x).2.2.2.2, e, load8_byte hmem _ hi]

/-- **What a load resolves to.** A load resolved by a tree whose leaves are the memories' word
accesses at word addresses below `2³⁰`, its reads returning the words of `mem`, is of width 1, 2, 4 or 8, at an
address below `2³³`, and its value, in 32-bit limbs, is the bytes of `mem` from there. -/
theorem load_of_tree (hp : 2 ^ 40 < p) {mem : ℕ → ℕ} (hmem : ∀ a, mem a < 256)
    {q : Array (ZMod p)} {L : List (Array (ZMod p))} (ht : Tree q L)
    (hq0 : q[0]! = (MEMORY_LOAD_OP : ZMod p))
    (hleaf : ∀ ℓ ∈ L, ∃ x : MemAccess (ZMod p × ZMod p), x.addr < 2 ^ 30 ∧
      ℓ = accessMsg (toBytes x) ∧ (x.write = false →
        (x.addr = INPUT_INTERNAL_BASE_ADDR → x.value.1.val < 2 ^ 32 ∧ x.value.2.val < 2 ^ 32) ∧
        (x.addr ≠ INPUT_INTERNAL_BASE_ADDR → x.value = split (load8 mem (8 * x.addr)))) ∧
      (x.write = true → x.addr ≠ INPUT_INTERNAL_BASE_ADDR)) :
    ∃ w : ℕ, (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) ∧ q[3]! = (w : ZMod p) ∧ q[1]!.val < 2 ^ 33 ∧
      Canon q ∧ msgNum q = loadN (withFree mem (freeWord q[1]!.val w (msgNum q))) q[1]!.val w := by
  have hp2 : 2 < p := by omega
  have hF := free_word
  -- the leaves: the memories' messages, canonical where they read
  have hL : ∀ ℓ ∈ L, LeafMsg ℓ ∧ (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) → Canon ℓ) := by
    intro ℓ hℓ
    obtain ⟨x, hx, rfl, hv, -⟩ := hleaf ℓ hℓ
    refine ⟨leafMsg_access hx, fun h0 => ?_⟩
    have hw : x.write = false := by
      cases hxw : x.write
      · rfl
      · rw [(accessMsg_get x).1, hxw] at h0; exact absurd h0.symm (load_ne_store hp2)
    by_cases hb : x.addr = INPUT_INTERNAL_BASE_ADDR
    · simpa [Canon, accessMsg, toBytes] using (hv hw).1 hb
    · exact (read_bytes hmem ((hv hw).2 hb)).1
  obtain ⟨hshape, hcq, w, hw, h3, hz, hb⟩ := load_tree hp ht hq0 hL
  -- byte `j` of the load is the byte of `mem` at its address, outside the free input's word
  have byte (j : ℕ) (hj : j < w) : ∃ a : ℕ, a < 2 ^ 33 ∧ q[1]! + (j : ZMod p) = (a : ZMod p) ∧
      (¬ (FREE_INPUT_ADDR ≤ a ∧ a < FREE_INPUT_ADDR + 8) → byteAt q j = mem a) := by
    obtain ⟨ℓ, hℓ, i, hi, ea, eb⟩ := hb j hj
    obtain ⟨x, hx, rfl, hv, -⟩ := hleaf ℓ hℓ
    have hr : x.write = false := by
      have := (hshape _ hℓ).1
      cases hxw : x.write
      · rfl
      · rw [(accessMsg_get x).1, hxw] at this; exact absurd this.symm (load_ne_store hp2)
    refine ⟨8 * x.addr + i, by omega, by rw [ea, (accessMsg_get x).2.1]; push_cast; ring,
      fun hout => ?_⟩
    have hxb : x.addr ≠ INPUT_INTERNAL_BASE_ADDR := fun h => hout ⟨by omega, by omega⟩
    rw [eb, (read_bytes hmem ((hv hr).2 hxb)).2 i hi]
  have hw8 : w ≤ 8 := by omega
  -- its address: that of its first byte
  obtain ⟨a0, ha0, ea0, -⟩ := byte 0 (by omega)
  have hA : q[1]!.val = a0 := by
    rw [Nat.cast_zero, add_zero] at ea0
    rw [ea0, ZMod.val_natCast_of_lt (by omega)]
  refine ⟨w, hw, h3, by omega, hcq, ?_⟩
  -- its value: its bytes below its width
  have hlt : msgNum q < 256 ^ w := by
    have : msgNum q < 2 ^ 64 := by
      have := hcq.1; have := hcq.2; simp only [msgNum, limbs]; omega
    exact lt_of_bytes_zero (by simpa using this) hw8 hz
  refine (loadN_withFree hlt fun j hj hout => ?_).symm
  obtain ⟨a, ha, ea, eb⟩ := byte j hj
  have : ((q[1]!.val + j : ℕ) : ZMod p) = (a : ZMod p) := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact ea
  have e := natCast_inj (p := p) (by omega) (by omega) this
  rw [← byteAt, e, eb (e ▸ hout)]

omit [Fact (2 ^ 36 < p)] in
/-- A canonical message's value, as limbs, splits its value. -/
lemma split_msgNum {m : Array (ZMod p)} (hc : Canon m) : split (msgNum m) = (m[4]!, m[5]!) :=
  split_limbs hc.1

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The word a canonical message holds, from its bytes. -/
lemma msgNum_of_bytes {m : Array (ZMod p)} (hc : Canon m) {f : ℕ → ℕ}
    (hf : ∀ i < 8, byteAt m i = f i) : msgNum m = bytesN f 8 := by
  have : msgNum m < 256 ^ 8 := by
    have := hc.1; have := hc.2; simp only [msgNum, limbs]; norm_num; omega
  rw [← Nat.mod_eq_of_lt this, ← bytesN_bytes]
  exact bytesN_congr hf

/-- **What a store resolves to.** A canonical store resolved by a tree whose leaves are Mem's word
accesses at word addresses below `2³⁰`, with distinct addresses and steps, its reads returning the
words of `mem`, is of width 1, 2, 4 or 8, at an address below `2³³`; each word it writes holds the
word of `mem` with the store's bytes written in (`storeN`); and a word it does not write is
untouched by them. -/
theorem store_of_tree (hp : 2 ^ 40 < p) {mem : ℕ → ℕ} (hmem : ∀ a, mem a < 256)
    {q : Array (ZMod p)} {L : List (Array (ZMod p))} (ht : Tree q L)
    (hq0 : q[0]! = (MEMORY_STORE_OP : ZMod p)) (hcq : Canon q)
    (hleaf : ∀ ℓ ∈ L, ∃ x : MemAccess (ZMod p × ZMod p), x.addr < 2 ^ 30 ∧
      ℓ = accessMsg (toBytes x) ∧ (x.write = false →
        (x.addr = INPUT_INTERNAL_BASE_ADDR → x.value.1.val < 2 ^ 32 ∧ x.value.2.val < 2 ^ 32) ∧
        (x.addr ≠ INPUT_INTERNAL_BASE_ADDR → x.value = split (load8 mem (8 * x.addr)))) ∧
      (x.write = true → x.addr ≠ INPUT_INTERNAL_BASE_ADDR))
    (hnd : WriteKeys L) :
    ∃ w : ℕ, (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) ∧ q[3]! = (w : ZMod p) ∧ q[1]!.val < 2 ^ 33 ∧
      (∀ ℓ ∈ L, ∀ x : MemAccess (ZMod p × ZMod p), x.addr < 2 ^ 30 → ℓ = accessMsg (toBytes x) →
        x.write = true →
        x.value = split (load8 (storeN mem q[1]!.val (msgNum q) w) (8 * x.addr))) ∧
      (∀ n : ℕ, (∀ ℓ ∈ L, ∀ x : MemAccess (ZMod p × ZMod p), x.addr < 2 ^ 30 →
        ℓ = accessMsg (toBytes x) → x.write = true → x.addr ≠ n) →
        load8 (storeN mem q[1]!.val (msgNum q) w) (8 * n) = load8 mem (8 * n)) := by
  have hp2 : 2 < p := by omega
  -- a leaf's access writes exactly when the leaf is a store
  have wr (x : MemAccess (ZMod p × ZMod p)) :
      (accessMsg (toBytes x))[0]! = (MEMORY_STORE_OP : ZMod p) ↔ x.write = true := by
    rw [(accessMsg_get x).1]
    cases x.write <;> simp [(load_ne_store hp2)]
  have hL : ∀ ℓ ∈ L, LeafMsg ℓ ∧ (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) → Canon ℓ) := by
    intro ℓ hℓ
    obtain ⟨x, hx, rfl, hv, -⟩ := hleaf ℓ hℓ
    refine ⟨leafMsg_access hx, fun h0 => ?_⟩
    have hw : x.write = false := by
      cases hxw : x.write
      · rfl
      · rw [(accessMsg_get x).1, hxw] at h0; exact absurd h0.symm (load_ne_store hp2)
    by_cases hb : x.addr = INPUT_INTERNAL_BASE_ADDR
    · simpa [Canon, accessMsg, toBytes] using (hv hw).1 hb
    · exact (read_bytes hmem ((hv hw).2 hb)).1
  -- the same message, the same word
  have same_addr {x y : MemAccess (ZMod p × ZMod p)} (hx : x.addr < 2 ^ 30) (hy : y.addr < 2 ^ 30)
      (i j : ℕ) (hi : i < 8) (hj : j < 8)
      (h : (accessMsg (toBytes x))[1]! + (i : ZMod p) = (accessMsg (toBytes y))[1]! + (j : ZMod p)) :
      8 * x.addr + i = 8 * y.addr + j := by
    rw [(accessMsg_get x).2.1, (accessMsg_get y).2.1] at h
    exact natCast_inj (p := p) (by omega) (by omega) (by push_cast at h ⊢; exact h)
  rcases store_tree hp ht hq0 hL hnd with hL1 | ⟨w, hw, h3, -, d, hd, -, hcov, hfacts⟩
  · -- the store is a word of Mem
    subst hL1
    obtain ⟨x0, hx0, e0, -, -⟩ := hleaf q (by simp)
    have hA : q[1]!.val = 8 * x0.addr := by
      rw [e0, (accessMsg_get x0).2.1, ZMod.val_natCast_of_lt (by omega)]
    refine ⟨8, by omega, by rw [e0, (accessMsg_get x0).2.2.2.1]; simp, by omega,
      fun ℓ hℓ x hx e hxw => ?_, fun n hno => ?_⟩
    · simp only [List.mem_singleton] at hℓ
      rw [hℓ] at e
      have hxa : x.addr = x0.addr := by
        have := same_addr hx hx0 0 0 (by norm_num) (by norm_num) (by rw [← e, ← e0])
        omega
      have hc : msgNum q < 2 ^ 64 := by
        have := hcq.1; have := hcq.2; simp only [msgNum, limbs]; omega
      rw [hA, ← hxa, show storeN mem (8 * x.addr) (msgNum q) 8 = store8 mem (8 * x.addr) (msgNum q)
        from rfl, load8_store8_self _ _ hc, split_msgNum hcq, e]
      simp [accessMsg, toBytes]
    · rw [hA]
      have hne : x0.addr ≠ n := hno q (by simp) x0 hx0 e0 ((wr x0).1 (e0 ▸ hq0))
      exact load8_storeN_of_disjoint _ _ (by omega)
  · -- the store goes through ops: its address, from its first byte
    obtain ⟨ℓ0, hℓ0, hs0, i0, hi0, e0⟩ := hcov 0 (by omega)
    obtain ⟨x0, hx0, rfl, -, -⟩ := hleaf ℓ0 hℓ0
    have hA : q[1]!.val = 8 * x0.addr + i0 := by
      rw [Nat.cast_zero, add_zero, (accessMsg_get x0).2.1] at e0
      rw [← e0]
      push_cast
      rw [show (8 : ZMod p) * x0.addr + i0 = ((8 * x0.addr + i0 : ℕ) : ZMod p) by push_cast; ring,
        ZMod.val_natCast_of_lt (by omega)]
    -- addresses near the store are numbers
    have near (x : MemAccess (ZMod p × ZMod p)) (hx : x.addr < 2 ^ 30) (i j : ℕ) (hi : i < 8)
        (hj : j < 8) : (accessMsg (toBytes x))[1]! + (i : ZMod p) = q[1]! + (j : ZMod p) ↔
          8 * x.addr + i = q[1]!.val + j := by
      have eq : q[1]! = ((q[1]!.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val _).symm
      constructor
      · intro h
        rw [eq, (accessMsg_get x).2.1] at h
        exact natCast_inj (p := p) (by omega) (by omega) (by push_cast at h ⊢; exact h)
      · intro h
        rw [eq, (accessMsg_get x).2.1]
        have := congrArg (Nat.cast : ℕ → ZMod p) h
        push_cast at this ⊢
        exact this
    have hw8 : w ≤ 8 := by omega
    refine ⟨w, hw, h3, by omega, fun ℓ hℓ x hx e hxw => ?_, fun n hno => ?_⟩
    · -- a word it writes: its bytes, the store's in the window and `mem`'s around it
      subst e
      obtain ⟨hcl, hb⟩ := hfacts _ hℓ ((wr x).2 hxw)
      have hval : x.value = (((accessMsg (toBytes x))[4]!), ((accessMsg (toBytes x))[5]!)) := by
        simp [accessMsg, toBytes]
      rw [hval, ← split_msgNum hcl, load8_eq_bytesN, msgNum_of_bytes hcl (f := fun i =>
        storeN mem q[1]!.val (msgNum q) w (8 * x.addr + i))]
      intro i hi
      rcases hb i hi with ⟨j, hj, ea, eb⟩ | ⟨hne, ℓ', hℓ', hl', i', hi', ea, eb⟩
      · have := (near x hx i j hi (by omega)).1 ea
        rw [eb, storeN]
        split_ifs with hc
        · rw [show 8 * x.addr + i - q[1]!.val = j by omega, byteAt]
        · exact absurd ⟨by omega, by omega⟩ hc
      · obtain ⟨x', hx', rfl, hv', -⟩ := hleaf ℓ' hℓ'
        have hr' : x'.write = false := by
          cases hxw' : x'.write
          · rfl
          · exact absurd ((wr x').2 hxw') (by rw [hl']; exact load_ne_store hp2)
        have ha' := same_addr hx' hx i' i hi' hi ea
        -- the read is of the word written, not the free input's
        obtain ⟨x1, hx1, e1, -, hw1⟩ := hleaf _ hℓ
        have hx1a : x.addr = x1.addr := by
          have := same_addr hx hx1 0 0 (by norm_num) (by norm_num) (by rw [← e1])
          omega
        have hx1w : x1.write = true := (wr x1).1 (by rw [← e1]; exact (wr x).2 hxw)
        have hxb : x'.addr ≠ INPUT_INTERNAL_BASE_ADDR := by
          have := hw1 hx1w; omega
        rw [eb, (read_bytes hmem ((hv' hr').2 hxb)).2 i' hi', ha', storeN]
        split_ifs with hin
        swap; · rfl
        exact absurd ((near x hx i _ hi (by omega)).2 (by omega))
          (hne (8 * x.addr + i - q[1]!.val) (by omega))
    · -- a word it does not write: no byte of the window is in it
      apply load8_storeN_of_disjoint
      by_contra hov
      push Not at hov
      -- the byte of both, and the word that holds it
      set k := max q[1]!.val (8 * n)
      obtain ⟨ℓ, hℓ, hs, i, hi, e⟩ := hcov (k - q[1]!.val) (by omega)
      obtain ⟨x, hx, rfl, -, -⟩ := hleaf ℓ hℓ
      have := (near x hx i _ hi (by omega)).1 e
      exact hno _ hℓ x hx rfl ((wr x).1 hs) (by omega)

omit [Fact (2 ^ 36 < p)] in
/-- The fields of the message of an access of a row. -/
lemma accessMsgW_get (x : MemAccess (ZMod p × ZMod p)) (w : ZMod p) :
    (accessMsgW x w)[0]! =
        (if x.write then (MEMORY_STORE_OP : ZMod p) else (MEMORY_LOAD_OP : ZMod p)) ∧
      (accessMsgW x w)[1]! = (x.addr : ZMod p) ∧ (accessMsgW x w)[2]! = (x.step : ZMod p) ∧
      (accessMsgW x w)[3]! = w ∧ msgNum (accessMsgW x w) = limbs x.value.1 x.value.2 ∧
      (Canon (accessMsgW x w) ↔ x.value.1.val < 2 ^ 32 ∧ x.value.2.val < 2 ^ 32) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨wr, a, s, v⟩ := x
    cases wr <;> simp [accessMsgW]
  all_goals simp [accessMsgW, msgNum, Canon]

omit [Fact (2 ^ 36 < p)] in
/-- The accesses of a row are at addresses below `p`: the values of its address columns. -/
lemma rowAccessesW_addr_lt {inst : Instance (ZMod p)} {j : ℕ}
    {y : MemAccess (ZMod p × ZMod p) × ZMod p} (hy : y ∈ rowAccessesW inst j) : y.1.addr < p := by
  rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ZMod.val_lt _

omit [Fact (2 ^ 36 < p)] in
/-- **Where the bytes of an access are, as numbers.** An access `x` of `w` bytes, resolved by a
tree whose leaves are the messages of accesses among `Mall`, at word addresses below `2³⁰`, is at an
address below `2³³` and has 1, 2, 4 or 8 bytes; and each of them is a byte of the word of one of
those accesses, of one that writes if `x` does. -/
lemma bytes_of_tree (hp : 2 ^ 40 < p) {Mall : List (MemAccess (ZMod p × ZMod p))}
    (hAll : ∀ z ∈ Mall, z.addr < 2 ^ 30) {x : MemAccess (ZMod p × ZMod p)} {w : ZMod p}
    {L : List (Array (ZMod p))} (ht : Tree (accessMsgW x w) L)
    (hleaf : ∀ ℓ ∈ L, ∃ z ∈ Mall, ℓ = accessMsg (toBytes z)) (hx : x.addr < p) :
    x.addr < 2 ^ 33 ∧ (w.val = 1 ∨ w.val = 2 ∨ w.val = 4 ∨ w.val = 8) ∧
      ∀ k < w.val, ∃ z ∈ Mall, ∃ i < 8, x.addr + k = 8 * z.addr + i ∧
        (x.write = true → z.write = true) := by
  have hp2 : 2 < p := by omega
  obtain ⟨n, hn, e3, hcov⟩ := Tree.covers hp ht fun ℓ hℓ => by
    obtain ⟨z, hz, rfl⟩ := hleaf ℓ hℓ
    exact leafMsg_access (hAll z hz)
  obtain ⟨g0, g1, -, g3, -⟩ := accessMsgW_get x w
  rw [g3] at e3
  have hwv : w.val = n := by rw [e3]; exact val_natCast_of_lt (by omega)
  -- byte `k`, as numbers, if it does not wrap around `p`
  have byte (k : ℕ) (hk : k < n) (hsmall : x.addr + k < p) : ∃ z ∈ Mall, ∃ i < 8,
      x.addr + k = 8 * z.addr + i ∧ (x.write = true → z.write = true) := by
    obtain ⟨ℓ, hℓ, i, hi, ea, es⟩ := hcov k hk
    obtain ⟨z, hz, rfl⟩ := hleaf ℓ hℓ
    obtain ⟨f0, f1, -⟩ := accessMsg_get z
    rw [g1, f1] at ea
    have hz30 := hAll z hz
    refine ⟨z, hz, i, hi, natCast_inj (p := p) hsmall (by omega) (by push_cast at ea ⊢; exact ea),
      fun hw => ?_⟩
    by_contra hzw
    simp only [Bool.not_eq_true] at hzw
    rw [g0, f0, hw, hzw] at es
    exact load_ne_store hp2 (by simpa using es)
  -- the first byte bounds the address, so that no other wraps
  obtain ⟨z0, hz0, i0, hi0, e0, -⟩ := byte 0 (by omega) (by omega)
  have h33 : x.addr < 2 ^ 33 := by have := hAll z0 hz0; omega
  exact ⟨h33, by rw [hwv]; exact hn, fun k hk => byte k (by omega) (by omega)⟩

/-- **The run.** Let the Main segments of a proof, in order, be `rows`, and `input` bytes.
Suppose the memories' accesses `Mall` are at word addresses below `2³⁰`, and some of them `A`,
those below step `2³⁹` among them, are a log from the memory the run on `input` starts with, once
the writes are below that step; each access of a row is resolved by a tree in `T` (one per access)
down to the memories' accesses, with no two writes among the leaves at the same address and step;
and every write of the memories is a leaf of one. Then every row starts from the step of the run on
`input` it is, and its loads read the memory and, by the registers' values `val`, the registers;
and after its `m · N` steps the run is at `END_PC_ADDR` with `c = 0`. -/
theorem run_of_rows (rows : Rows N prog publics m I) (hprog : prog.Valid) (hN : 0 < N) (hm : 0 < m)
    (hT : m * N ≤ MAX_STEPS) (hp40 : 2 ^ 40 < p) (hin : ∀ a, input a < 256)
    {Mall A : List (MemAccess (ZMod p × ZMod p))}
    (hAll : ∀ x ∈ Mall, x.addr < 2 ^ 30 ∧ x.step < p)
    (hAM : ∀ x ∈ A, x ∈ Mall)
    (hMA : ∀ x ∈ Mall, x.step < 2 ^ 39 → x.addr ≠ INPUT_INTERNAL_BASE_ADDR → x ∈ A)
    (hfreeR : ∀ x ∈ Mall, x.addr = INPUT_INTERNAL_BASE_ADDR →
      x.write = false ∧ x.value.1.val < 2 ^ 32 ∧ x.value.2.val < 2 ^ 32)
    (init : ℕ → ZMod p × ZMod p)
    (hlogOf : (∀ x ∈ Mall, x.write = true → x.step < 2 ^ 39) →
      ∃ R : List (MemAccess (ZMod p × ZMod p)), A.Perm R ∧ LogFrom init none R)
    (hboot0 : rowAccessesW (I 0) 0 = [])
    {T : List (Array (ZMod p) × List (Array (ZMod p)))}
    (htree : ∀ e ∈ T, Tree e.1 e.2)
    (hTrow : ∀ e ∈ T, ∃ s < m, ∃ j < N, ∃ y ∈ rowAccessesW (I s) j, e.1 = accessMsgW y.1 y.2)
    (hrowT : ∀ s < m, ∀ j < N, ∀ y ∈ rowAccessesW (I s) j, ∃ L, (accessMsgW y.1 y.2, L) ∈ T)
    (hTfst : (T.map Prod.fst).Nodup)
    (hleaf : ∀ e ∈ T, ∀ ℓ ∈ e.2, ∃ x ∈ Mall, ℓ = accessMsg (toBytes x))
    (hnd : WriteKeys (T.flatMap Prod.snd))
    (hwrites : ∀ x ∈ Mall, x.write = true → (∃ e ∈ T, accessMsg (toBytes x) ∈ e.2) ∨
      (x.step = MEMORY_INIT_STEP ∧ x.value = split (load8 (bootMem prog input) (8 * x.addr))))
    (hinitKeep : ∀ a, (∀ x ∈ Mall, x.write = true → x.addr = a → x.step ≠ MEMORY_INIT_STEP) →
      init a = split (load8 (bootMem prog input) (8 * a)))
    (hval1 : ∀ R, val R 1 = (0, 0)) (hregs : ∀ t < m * N, RegsRow N I val t) :
    (∀ t < m * N, RowStarts N prog I val input (rowFree N I) t ∧
      LoadsFrom (withFree (State.run prog input (rowFree N I) t).mem (rowFree N I t).1)
        (withFree (State.run prog input (rowFree N I) t).mem (rowFree N I t).2)
        (State.run prog input (rowFree N I) t).regs (I (t / N)) (t % N)) ∧
    (State.run prog input (rowFree N I) (m * N)).pc = END_PC_ADDR ∧
    (State.run prog input (rowFree N I) (m * N)).c = 0 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hp2 : 2 < p := by omega
  have hTb : m * N ≤ 2 ^ 36 := by simpa [MAX_STEPS, MAX_STEP_BITS] using hT
  have hdiv (t : ℕ) (ht : t < m * N) : t / N < m :=
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
  have hrow (s j : ℕ) (hs : s < m) (hj : j < N) : s * N + j < m * N ∧
      (s * N + j) / N = s ∧ (s * N + j) % N = j := by
    obtain ⟨e1, e2⟩ := div_mod_of_lt (s := s) hj
    refine ⟨?_, e1, e2⟩
    calc s * N + j < s * N + N := by omega
      _ = (s + 1) * N := by ring
      _ ≤ m * N := Nat.mul_le_mul_right N hs
  -- row `t` makes its memory accesses at steps `1 + 4 t + k`
  have hstepVal (t : ℕ) (ht : t < m * N) (k : ℕ) :
      memStepVal (I (t / N)) (t % N) k = 1 + 4 * t + k := by
    rw [memStepVal, rows.initStep _ (hdiv t ht), Nat.div_add_mod']
  -- the memory of the run, and its words
  set mem : ℕ → ℕ → ℕ := fun t => (State.run prog input (rowFree N I) t).mem with hmemdef
  set W : ℕ → ℕ → ZMod p × ZMod p :=
    fun t a => if t = 0 then init a else split (load8 (mem t) (8 * a)) with hWdef
  have hmem0 : mem 0 = bootMem prog input := rfl
  -- row 0 makes no access, so it does not store
  have hsel0 : ¬ (storeMemVal (I 0) 0 + storeIndVal (I 0) 0 = 1) := fun h => by
    have := mem_rowAccessesW (inst := I 0) (j := 0) |>.2 (.inr (.inr ⟨h, rfl⟩))
    rw [hboot0] at this; exact absurd this (List.not_mem_nil)
  /- The accesses of the rows, and their trees. -/
  -- the row of a tree
  have rowOf : ∀ e ∈ T, ∃ t < m * N, ∃ y ∈ rowAccessesW (I (t / N)) (t % N),
      e.1 = accessMsgW y.1 y.2 := by
    intro e he
    obtain ⟨s, hs, j, hj, y, hy, e1⟩ := hTrow e he
    obtain ⟨ht, e2, e3⟩ := hrow s j hs hj
    exact ⟨s * N + j, ht, y, by rw [e2, e3]; exact hy, e1⟩
  -- the accesses of a row: loads at its first two steps, its store at the third
  have slot (t : ℕ) (ht : t < m * N) (y : MemAccess (ZMod p × ZMod p) × ZMod p)
      (hy : y ∈ rowAccessesW (I (t / N)) (t % N)) :
      (y.1.write = false ∧ (y.1.step = 1 + 4 * t ∨ y.1.step = 1 + 4 * t + 1)) ∨
        (y.1.write = true ∧ y.1.step = 1 + 4 * t + 2) := by
    rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl ⟨rfl, .inl (by simpa using hstepVal t ht 0)⟩
    · exact .inl ⟨rfl, .inr (hstepVal t ht 1)⟩
    · exact .inr ⟨rfl, hstepVal t ht 2⟩
  -- two accesses of rows at the same step are the same access
  have same_access (t t' : ℕ) (ht : t < m * N) (ht' : t' < m * N)
      (y y' : MemAccess (ZMod p × ZMod p) × ZMod p)
      (hy : y ∈ rowAccessesW (I (t / N)) (t % N))
      (hy' : y' ∈ rowAccessesW (I (t' / N)) (t' % N)) (hs : y.1.step = y'.1.step) : y = y' := by
    have htt : t = t' := by
      rcases slot t ht y hy with ⟨-, h | h⟩ | ⟨-, h⟩ <;>
        rcases slot t' ht' y' hy' with ⟨-, h' | h'⟩ | ⟨-, h'⟩ <;> omega
    subst htt
    rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      rcases mem_rowAccessesW.1 hy' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      first | rfl | (simp only [hstepVal t ht] at hs; omega)
  -- one tree per access
  have tree_unique (e e' : Array (ZMod p) × List (Array (ZMod p))) (he : e ∈ T) (he' : e' ∈ T)
      (h : e.1 = e'.1) : e = e' := List.inj_on_of_nodup_map hTfst he he' h
  -- a tree's leaves: Mem's accesses, with distinct addresses and steps
  have treeKeys (e : Array (ZMod p) × List (Array (ZMod p))) (he : e ∈ T) :
      WriteKeys e.2 := by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem he
    refine hnd.sublist ?_
    simp only [List.flatMap_append, List.flatMap_cons]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have treeLeaf (e : Array (ZMod p) × List (Array (ZMod p))) (he : e ∈ T) :
      ∀ ℓ ∈ e.2, LeafMsg ℓ := by
    intro ℓ hℓ
    obtain ⟨x, hx, rfl⟩ := hleaf e he ℓ hℓ
    exact leafMsg_access (hAll x hx).1
  -- an access of Mem writes exactly when its message is a store
  have wr (x : MemAccess (ZMod p × ZMod p)) :
      (accessMsg (toBytes x))[0]! = (MEMORY_STORE_OP : ZMod p) ↔ x.write = true := by
    rw [(accessMsg_get x).1]
    cases x.write <;> simp [(load_ne_store hp2)]
  -- a step of a leaf, as a number
  have stepNat (x : MemAccess (ZMod p × ZMod p)) (hx : x ∈ Mall) (n : ℕ) (hn : n < 2 ^ 39)
      (h : (accessMsg (toBytes x))[2]! = (n : ZMod p)) : x.step = n := by
    rw [(accessMsg_get x).2.2.1] at h
    exact natCast_inj (p := p) (hAll x hx).2 (by omega) h
  /- Where the leaves of row `t` are. -/
  -- `x` is a leaf of a tree of row `t`
  let LeafOf (t : ℕ) (x : MemAccess (ZMod p × ZMod p)) : Prop :=
    ∃ e ∈ T, (∃ y ∈ rowAccessesW (I (t / N)) (t % N), e.1 = accessMsgW y.1 y.2) ∧
      accessMsg (toBytes x) ∈ e.2
  -- the shape of a tree of row `t`: a load's leaves are reads at its step; a store's are itself,
  -- or writes one or two steps later and reads before them
  have treeShape (t : ℕ) (ht : t < m * N) (e : Array (ZMod p) × List (Array (ZMod p)))
      (he : e ∈ T) (y : MemAccess (ZMod p × ZMod p) × ZMod p)
      (hy : y ∈ rowAccessesW (I (t / N)) (t % N)) (hey : e.1 = accessMsgW y.1 y.2) :
      (y.1.write = false → ∀ x ∈ Mall, accessMsg (toBytes x) ∈ e.2 →
        x.write = false ∧ x.step = y.1.step) ∧
      (y.1.write = true → e.2 = [e.1] ∨ ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ ∀ x ∈ Mall,
        accessMsg (toBytes x) ∈ e.2 → (x.write = true ∧ x.step = 4 * t + 3 + d) ∨
          (x.write = false ∧ (x.step = 4 * t + 3 ∨ (d = 2 ∧ x.step = 4 * t + 4)))) := by
    have hys : y.1.step ≤ 4 * t + 3 := by
      rcases slot t ht y hy with ⟨-, h | h⟩ | ⟨-, h⟩ <;> omega
    obtain ⟨g0, -, g2, -⟩ := accessMsgW_get y.1 y.2
    refine ⟨fun hr x hx hl => ?_, fun hw => ?_⟩
    · have := load_shape hp40 (htree e he) (by rw [hey, g0, hr]; simp) (treeLeaf e he) _ hl
      refine ⟨?_, stepNat x hx _ (by omega) (by rw [this.2, hey, g2])⟩
      cases hxw : x.write
      · rfl
      · exact absurd ((wr x).2 hxw) (by rw [this.1]; exact load_ne_store hp2)
    · have hy3 : y.1.step = 4 * t + 3 := by
        rcases slot t ht y hy with ⟨h, -⟩ | ⟨-, h⟩
        · rw [hw] at h; exact absurd h (by simp)
        · omega
      rcases store_shape hp40 (htree e he) (by rw [hey, g0, hw]; simp) (treeLeaf e he)
        (treeKeys e he) with h | ⟨d, hd, hl⟩
      · exact .inl h
      · refine .inr ⟨d, hd, fun x hx hxl => ?_⟩
        rcases hl _ hxl with ⟨h0, h2⟩ | ⟨h0, h2⟩
        · refine .inl ⟨(wr x).1 h0, stepNat x hx _ (by omega) ?_⟩
          rw [h2, hey, g2, hy3]; push_cast; ring
        · have hr : x.write = false := by
            cases hxw : x.write
            · rfl
            · exact absurd ((wr x).2 hxw) (by rw [h0]; exact load_ne_store hp2)
          refine .inr ⟨hr, ?_⟩
          rcases h2 with h2 | ⟨rfl, h2⟩
          · exact .inl (stepNat x hx _ (by omega) (by rw [h2, hey, g2, hy3]))
          · exact .inr ⟨rfl, stepNat x hx _ (by omega) (by rw [h2, hey, g2, hy3]; push_cast; ring)⟩
  -- the steps of the leaves of row `t`
  have leafWin (t : ℕ) (ht : t < m * N) (x : MemAccess (ZMod p × ZMod p)) (hx : x ∈ Mall)
      (hl : LeafOf t x) : 4 * t + 1 ≤ x.step ∧ x.step ≤ 4 * t + 5 ∧
        (x.write = true → 4 * t + 3 ≤ x.step) ∧ (x.write = false → x.step ≤ 4 * t + 4) := by
    obtain ⟨e, he, ⟨y, hy, hey⟩, hxl⟩ := hl
    obtain ⟨hL, hS⟩ := treeShape t ht e he y hy hey
    rcases slot t ht y hy with ⟨hr, h⟩ | ⟨hw, h⟩
    · obtain ⟨hxr, hxs⟩ := hL hr x hx hxl
      rw [hxr]; simp only [Bool.false_eq_true, false_imp_iff, true_and, forall_const]
      omega
    · rcases hS hw with h1 | ⟨d, hd, hl⟩
      · rw [h1, List.mem_singleton, hey] at hxl
        have hxw : x.write = true := (wr x).1 (by rw [hxl]; simp [accessMsgW, hw])
        have := stepNat x hx (1 + 4 * t + 2) (by omega)
          (by rw [hxl, (accessMsgW_get _ _).2.2.1, h])
        rw [hxw]; simp only [true_imp_iff, Bool.true_eq_false, false_imp_iff, and_true]
        omega
      · rcases hl x hx hxl with ⟨hxw, hs⟩ | ⟨hxr, hs | ⟨-, hs⟩⟩
        · rw [hxw]
          simp only [true_imp_iff, Bool.true_eq_false, false_imp_iff, and_true]
          omega
        all_goals
          rw [hxr]
          simp only [Bool.false_eq_true, false_imp_iff, true_imp_iff, true_and]
          omega
  -- in a row, the reads of its trees come before their writes
  have readBefore (t : ℕ) (ht : t < m * N) (x y : MemAccess (ZMod p × ZMod p)) (hx : x ∈ Mall)
      (hy : y ∈ Mall) (hlx : LeafOf t x) (hly : LeafOf t y) (hxw : x.write = true)
      (hyr : y.write = false) : y.step < x.step := by
    obtain ⟨e, he, ⟨a, ha, hea⟩, hxl⟩ := hlx
    obtain ⟨e', he', ⟨b, hb, heb⟩, hyl⟩ := hly
    -- the write is in the store's tree
    have haw : a.1.write = true := by
      cases haw : a.1.write
      · exact absurd ((treeShape t ht e he a ha hea).1 haw x hx hxl).1 (by rw [hxw]; simp)
      · rfl
    have hxs := (leafWin t ht x hx ⟨e, he, ⟨a, ha, hea⟩, hxl⟩).2.2.1 hxw
    rcases slot t ht b hb with ⟨hbr, hbs⟩ | ⟨hbw, hbs⟩
    · -- the read is a load's: at the first two steps
      have := ((treeShape t ht e' he' b hb heb).1 hbr y hy hyl).2
      omega
    · -- the read is in the store's tree too, the same tree
      have hab : a = b := same_access t t ht ht a b ha hb (by
        rcases slot t ht a ha with ⟨h, -⟩ | ⟨-, h⟩
        · rw [haw] at h; exact absurd h (by simp)
        · omega)
      have hee : e = e' := tree_unique e e' he he' (by rw [hea, heb, hab])
      subst hee
      rcases (treeShape t ht e he a ha hea).2 haw with h1 | ⟨d, hd, hl⟩
      · rw [h1, List.mem_singleton, heb] at hyl
        have : y.write = true := (wr y).1 (by rw [hyl]; simp [accessMsgW, hbw])
        rw [hyr] at this; exact absurd this (by simp)
      · rcases hl x hx hxl with ⟨-, hxs'⟩ | ⟨hxr, -⟩
        · rcases hl y hy hyl with ⟨hyw, -⟩ | ⟨-, hys | ⟨hd2, hys⟩⟩
          · rw [hyr] at hyw; exact absurd hyw (by simp)
          · omega
          · omega
        · rw [hxw] at hxr; exact absurd hxr (by simp)
  -- row 0 has no trees
  have noLeaf0 (x : MemAccess (ZMod p × ZMod p)) : ¬ LeafOf 0 x := by
    rintro ⟨e, -, ⟨y, hy, -⟩, -⟩
    simp only [Nat.zero_div, Nat.zero_mod, hboot0] at hy
    exact absurd hy List.not_mem_nil
  -- every write of the memories is a leaf of some row, or an initialization of the program's data
  have writeCases (x : MemAccess (ZMod p × ZMod p)) (hx : x ∈ Mall) (hxw : x.write = true) :
      (∃ t < m * N, LeafOf t x) ∨ (x.step = 3 ∧
        x.value = split (load8 (bootMem prog input) (8 * x.addr))) := by
    rcases hwrites x hx hxw with ⟨e, he, hxl⟩ | h
    · obtain ⟨t, ht, y, hy, hey⟩ := rowOf e he
      exact .inl ⟨t, ht, e, he, ⟨y, hy, hey⟩, hxl⟩
    · exact .inr h
  -- the leaves are below step `2³⁹`: the log keeps them, but at the free input's word
  have leafKept (t : ℕ) (ht : t < m * N) (x : MemAccess (ZMod p × ZMod p)) (hx : x ∈ Mall)
      (hl : LeafOf t x) (hxb : x.addr ≠ INPUT_INTERNAL_BASE_ADDR) : x ∈ A :=
    hMA x hx (by have := (leafWin t ht x hx hl).2.1; omega) hxb
  -- no write is at the free input's word
  have wNotFree (x : MemAccess (ZMod p × ZMod p)) (hx : x ∈ Mall) (hxw : x.write = true) :
      x.addr ≠ INPUT_INTERNAL_BASE_ADDR := fun h => by
    have := (hfreeR x hx h).1; rw [hxw] at this; exact absurd this (by simp)
  -- every write of Mem is at a step of the run: Mem's log keeps it
  obtain ⟨R, hperm, hlog⟩ := hlogOf fun x hx hxw => by
    rcases writeCases x hx hxw with ⟨t, ht, hl⟩ | ⟨h3, -⟩
    · have := (leafWin t ht x hx hl).2.1
      omega
    · omega
  /- Row by row. -/
  -- the reads of row `t`: the reads of its trees
  let rd : ℕ → MemAccess (ZMod p × ZMod p) → Prop := fun t y => y ∈ A ∧ y.write = false ∧ LeafOf t y
  -- after row 0, the words of a row are the run's memory
  have toSplit (t : ℕ) (hreads : ∀ y, rd t y → y.value = W t y.addr) :
      ∀ y, rd t y → y.value = split (load8 (mem t) (8 * y.addr)) := by
    intro y hy
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact absurd hy.2.2 (noLeaf0 y)
    · rw [hreads y hy]; simp [hWdef, ht0.ne']
  -- a leaf of row `t`, for the trees' lemmas: a read of the free input's word, of a 64-bit value;
  -- another read, of the memory the reads of the row return; or a write, elsewhere
  have leafFacts (t : ℕ) (ht : t < m * N) (mem' : ℕ → ℕ)
      (hreads : ∀ y, rd t y → y.value = split (load8 mem' (8 * y.addr)))
      (x : MemAccess (ZMod p × ZMod p)) (hx : x ∈ Mall) (hl : LeafOf t x) :
      (x.write = false →
        (x.addr = INPUT_INTERNAL_BASE_ADDR → x.value.1.val < 2 ^ 32 ∧ x.value.2.val < 2 ^ 32) ∧
        (x.addr ≠ INPUT_INTERNAL_BASE_ADDR → x.value = split (load8 mem' (8 * x.addr)))) ∧
      (x.write = true → x.addr ≠ INPUT_INTERNAL_BASE_ADDR) :=
    ⟨fun hxr => ⟨fun hb => (hfreeR x hx hb).2,
      fun hxb => hreads x ⟨leafKept t ht x hx hl hxb, hxr, hl⟩⟩, wNotFree x hx⟩
  -- the reads of a row's trees return its memory: its loads read it, with their free values
  have readsMem (t : ℕ) (ht : t < m * N) (hmemB : ∀ a, mem t a < 256)
      (hreads : ∀ y, rd t y → y.value = split (load8 (mem t) (8 * y.addr)))
      (y : MemAccess (ZMod p × ZMod p) × ZMod p)
      (hy : y ∈ rowAccessesW (I (t / N)) (t % N)) (hr : y.1.write = false) :
      ReadsMem (withFree (mem t) (freeWord y.1.addr y.2.val (limbs y.1.value.1 y.1.value.2))) y := by
    obtain ⟨L, hL⟩ := hrowT _ (hdiv t ht) _ (Nat.mod_lt t hN) y hy
    obtain ⟨g0, g1, -, g3, gn, gc⟩ := accessMsgW_get y.1 y.2
    obtain ⟨w, hw, h3, ha, hc, hnum⟩ := load_of_tree hp40 hmemB (htree _ hL)
      (by rw [g0, hr]; simp) (fun ℓ hℓ => by
        obtain ⟨x, hx, rfl⟩ := hleaf _ hL ℓ hℓ
        have hl : LeafOf t x := ⟨_, hL, ⟨y, hy, rfl⟩, hℓ⟩
        exact ⟨x, (hAll x hx).1, rfl, leafFacts t ht (mem t) hreads x hx hl⟩)
    have hyA : y.1.addr < p := by
      rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ZMod.val_lt _
    have hA : (accessMsgW y.1 y.2)[1]!.val = y.1.addr := by
      rw [g1, ZMod.val_natCast_of_lt hyA]
    have hW : y.2.val = w := by
      rw [← g3, h3, ZMod.val_natCast_of_lt (by omega)]
    obtain ⟨c0, c1⟩ := gc.1 hc
    rw [hA, ← hW, gn] at hnum
    exact ⟨hA ▸ ha, c0, c1, hnum⟩
  have rowLoads (t : ℕ) (ht : t < m * N) (hs : RowStarts N prog I val input (rowFree N I) t)
      (hreads : ∀ y, rd t y → y.value = split (load8 (mem t) (8 * y.addr))) :
      LoadsFrom (withFree (mem t) (rowFree N I t).1) (withFree (mem t) (rowFree N I t).2)
        (State.run prog input (rowFree N I) t).regs (I (t / N)) (t % N) := by
    -- a read from a register: what the register holds at the row's first step
    have reg (v0 v1 : ZMod p) (R : ℕ) (e : (v0, v1) = val R (4 * t + 1)) :
        v0.val < 2 ^ 32 ∧ v1.val < 2 ^ 32 ∧
          limbs v0 v1 = (State.run prog input (rowFree N I) t).regs R := by
      obtain ⟨b0, b1, hR⟩ := hs.2.2.2.2.2 R
      rw [← e] at b0 b1 hR
      exact ⟨b0, b1, hR.symm⟩
    exact loadsFrom_of_reads ((rows.spec _ (hdiv t ht)).reads _ (Nat.mod_lt t hN))
      (readsMem t ht hs.2.2.2.2.1 hreads) (fun h => reg _ _ _ ((hregs t ht).1 h))
      (fun h => reg _ _ _ ((hregs t ht).2.1 h))
  -- the first row starts from the start of the run
  have hboot : ∀ a, bootMem prog input a < 256 := fun a => by
    unfold bootMem Program.dataByte
    split_ifs
    · exact hin a
    · split
      · exact Nat.mod_lt _ (by norm_num)
      · norm_num
  have start : RowStarts N prog I val input (rowFree N I) 0 := by
    simp [RowStarts, State.run, rows.startPc, BOOT_ADDR, rows.startC 0 (by norm_num),
      rows.startC 1 (by norm_num), State.boot, limbs, hboot, hval1]
  -- the rows up to `t` start from their steps, if the reads before `t` read the memory
  have starts (t : ℕ) (ht : t < m * N)
      (hreads : ∀ t' < t, ∀ y, rd t' y → y.value = split (load8 (mem t') (8 * y.addr))) :
      RowStarts N prog I val input (rowFree N I) t := by
    induction t with
    | zero => exact start
    | succ t ih =>
      have hs := ih (by omega) fun t' ht' => hreads t' (by omega)
      exact rows_next rows hN hprog ht hs (rowLoads t (by omega) hs (hreads t (by omega)))
        (hregs t (by omega))
  -- every read of the rows returns its row's memory
  have hloads := reads_of_rows init hperm hlog (m * N) W rd
    (fun t ht y ⟨hyA, hyr, hl⟩ => by
      have hyM := hAM y hyA
      obtain ⟨h1, -, -, h4⟩ := leafWin t ht y hyM hl
      have h4 := h4 hyr
      have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => noLeaf0 y (h ▸ hl)
      refine ⟨hyA, hyr, h1, h4, fun x hx hxw hxa hxs => ?_⟩
      rcases writeCases x (hAM x hx) hxw with ⟨t', ht', hlx⟩ | ⟨h3, -⟩
      · obtain ⟨-, g2, g3, -⟩ := leafWin t' ht' x (hAM x hx) hlx
        have g3 := g3 hxw
        rcases Nat.lt_trichotomy t' t with h | rfl | h
        · omega
        · have := readBefore t' ht x y (hAM x hx) hyM hlx hl hxw hyr; omega
        · omega
      · omega)
    (fun x hx hxw => by
      rcases writeCases x (hAM x hx) hxw with ⟨t, ht, hl⟩ | ⟨h3, -⟩
      · obtain ⟨-, h2, h3, -⟩ := leafWin t ht x (hAM x hx) hl
        exact ⟨t, ht, h3 hxw, h2⟩
      · exact ⟨0, Nat.mul_pos hm hN, by omega, by omega⟩)
    (by intro a; simp [hWdef])
    (fun r hr hreads₀ => by
      have hreads : ∀ t ≤ r, ∀ y, rd t y → y.value = split (load8 (mem t) (8 * y.addr)) :=
        fun t ht => toSplit t (hreads₀ t ht)
      have hs := starts r hr fun t' ht' => hreads t' (by omega)
      have hmemB := hs.2.2.2.2.1
      obtain ⟨-, -, -, e, -, -, -, xa0, -, c0, c1⟩ := rows_step rows hN hr hs
        (rowLoads r hr hs (hreads r le_rfl))
      have hrr := (rows.spec _ (hdiv r hr)).reads _ (Nat.mod_lt r hN)
      -- the memory after the row: its store, if it stores
      have hmemE : mem (r + 1) = (prog.at (pcVal (I (r / N)) (r % N))).store
          (limbs (aVal (I (r / N)) (r % N) 0) (aVal (I (r / N)) (r % N) 1)) (mem r)
          (limbs (storeValueVal (I (r / N)) (r % N) 0) (storeValueVal (I (r / N)) (r % N) 1)) := by
        rw [hmemdef]
        dsimp only
        rw [e]
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · -- row 0 makes no access: the initializations of the program's data write their words
        have hmem1 : mem 1 = mem 0 := by
          simp only [Nat.zero_div, Nat.zero_mod] at hmemE hrr xa0
          rw [hmemE, store_eq (by omega) hrr xa0 (fun x hx => by
            simp [rowAccesses, hboot0] at hx)]
          simp only [hsel0, ↓reduceIte]
        refine ⟨fun x hx hxw h1 h2 => ?_, fun a hno => ?_⟩
        · rcases writeCases x (hAM x hx) hxw with ⟨t', ht', hl⟩ | ⟨-, hv⟩
          · obtain ⟨-, -, g3, -⟩ := leafWin t' ht' x (hAM x hx) hl
            have := g3 hxw
            obtain rfl : t' = 0 := by omega
            exact absurd hl (noLeaf0 x)
          · rw [hv]
            simp [hWdef, hmem1, hmem0]
        · have hk := hinitKeep a fun x hx hxw hxa h3 => by
            unfold MEMORY_INIT_STEP at h3
            exact hno x (hMA x hx (by omega) (wNotFree x hx hxw)) hxw hxa (by omega)
          simp [hWdef, hmem1, hmem0, hk]
      have eW (t : ℕ) (ht : 0 < t) : W t = fun a => split (load8 (mem t) (8 * a)) := by
        funext a; simp [hWdef, ht.ne']
      rw [eW (r + 1) (by omega), eW r hr0]
      -- a write of the log in row `r`'s window is a leaf of a tree of row `r`'s store
      have writeOf (x : MemAccess (ZMod p × ZMod p)) (hx : x ∈ A) (hxw : x.write = true)
          (h1 : 4 * r + 3 ≤ x.step) (h2 : x.step ≤ 4 * r + 5) :
          ∃ e ∈ T, ∃ y ∈ rowAccessesW (I (r / N)) (r % N), y.1.write = true ∧
            e.1 = accessMsgW y.1 y.2 ∧ accessMsg (toBytes x) ∈ e.2 := by
        obtain ⟨t', ht', hl⟩ := (writeCases x (hAM x hx) hxw).resolve_right fun h => by omega
        obtain ⟨-, g2', g3', -⟩ := leafWin t' ht' x (hAM x hx) hl
        have := g3' hxw
        obtain rfl : t' = r := by omega
        obtain ⟨e', he', ⟨ya, hya, hea⟩, hxl⟩ := hl
        refine ⟨e', he', ya, hya, ?_, hea, hxl⟩
        cases hyaw : ya.1.write
        · exact absurd ((treeShape t' ht' e' he' ya hya hea).1 hyaw x (hAM x hx) hxl).1
            (by rw [hxw]; simp)
        · rfl
      -- a read of row `r`'s trees, as a leaf, returns `r`'s memory
      have leafReads (e : Array (ZMod p) × List (Array (ZMod p))) (he : e ∈ T)
          (y : MemAccess (ZMod p × ZMod p) × ZMod p) (hy : y ∈ rowAccessesW (I (r / N)) (r % N))
          (hey : e.1 = accessMsgW y.1 y.2) : ∀ ℓ ∈ e.2, ∃ x : MemAccess (ZMod p × ZMod p),
            x.addr < 2 ^ 30 ∧ ℓ = accessMsg (toBytes x) ∧ (x.write = false →
              (x.addr = INPUT_INTERNAL_BASE_ADDR → x.value.1.val < 2 ^ 32 ∧
                x.value.2.val < 2 ^ 32) ∧
              (x.addr ≠ INPUT_INTERNAL_BASE_ADDR → x.value = split (load8 (mem r) (8 * x.addr)))) ∧
            (x.write = true → x.addr ≠ INPUT_INTERNAL_BASE_ADDR) := by
        intro ℓ hℓ
        obtain ⟨x, hx, rfl⟩ := hleaf e he ℓ hℓ
        have hl : LeafOf r x := ⟨e, he, ⟨y, hy, hey⟩, hℓ⟩
        exact ⟨x, (hAll x hx).1, rfl, leafFacts r hr (mem r) (hreads r le_rfl) x hx hl⟩
      by_cases hsel : storeMemVal (I (r / N)) (r % N) + storeIndVal (I (r / N)) (r % N) = 1
      · -- the row stores: its tree
        have hyst := mem_rowAccessesW (inst := I (r / N)) (j := r % N) |>.2
          (.inr (.inr ⟨hsel, rfl⟩))
        set yst : MemAccess (ZMod p × ZMod p) × ZMod p := ⟨⟨true, (addr2Val (I (r / N)) (r % N)).val,
          memStepVal (I (r / N)) (r % N) 2,
          (storeValueVal (I (r / N)) (r % N) 0, storeValueVal (I (r / N)) (r % N) 1)⟩,
          bytesCVal (I (r / N)) (r % N)⟩ with hyst_def
        obtain ⟨L, hL⟩ := hrowT _ (hdiv r hr) _ (Nat.mod_lt r hN) yst hyst
        obtain ⟨g0, g1, -, g3, gn, gc⟩ := accessMsgW_get yst.1 yst.2
        obtain ⟨w, hw, h3, hA, hwrite, hframe⟩ := store_of_tree hp40 hmemB (htree _ hL)
          (by rw [g0]; simp [hyst_def]) (gc.2 ⟨c0, c1⟩) (leafReads _ hL yst hyst rfl)
          (treeKeys _ hL)
        have hA' : (accessMsgW yst.1 yst.2)[1]!.val = (addr2Val (I (r / N)) (r % N)).val := by
          rw [g1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        have hW' : (bytesCVal (I (r / N)) (r % N)).val = w := by
          have : bytesCVal (I (r / N)) (r % N) = (w : ZMod p) := by rw [← h3, g3]
          rw [this, ZMod.val_natCast_of_lt (by omega)]
        -- the row's accesses are at addresses below `2³³`
        have hb : ∀ x ∈ rowAccesses (I (r / N)) (r % N), x.addr < 2 ^ 33 := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          cases hyw : y.1.write
          · exact (readsMem r hr hmemB (hreads r le_rfl) y hy hyw).1
          · have : y = yst := same_access r r hr hr y yst hy hyst (by
              rcases slot r hr y hy with ⟨h, -⟩ | ⟨-, h⟩
              · rw [hyw] at h; exact absurd h (by simp)
              · rw [h, hyst_def]; simp [hstepVal r hr 2])
            rw [this]
            show (addr2Val (I (r / N)) (r % N)).val < 2 ^ 33
            rw [← hA']; exact hA
        have hmem1 : mem (r + 1) = storeN (mem r) (addr2Val (I (r / N)) (r % N)).val
            (limbs (storeValueVal (I (r / N)) (r % N) 0) (storeValueVal (I (r / N)) (r % N) 1))
            w := by
          rw [hmemE, store_eq (by omega) hrr xa0 hb]
          simp only [hsel, ↓reduceIte]
          rw [hW']
        refine ⟨fun x hx hxw h1 h2 => ?_, fun a hno => ?_⟩
        · -- a word it writes
          obtain ⟨e', he', y, hy, hyw, hey, hxl⟩ := writeOf x hx hxw h1 h2
          have hyy : y = yst := same_access r r hr hr y yst hy hyst (by
            rcases slot r hr y hy with ⟨h, -⟩ | ⟨-, h⟩
            · rw [hyw] at h; exact absurd h (by simp)
            · rw [h, hyst_def]; simp [hstepVal r hr 2])
          have hee : e' = (accessMsgW yst.1 yst.2, L) := tree_unique e' _ he' hL (by rw [hey, hyy])
          rw [hee] at hxl
          rw [hwrite _ hxl x (hAll x (hAM x hx)).1 rfl hxw]
          show _ = split (load8 (mem (r + 1)) (8 * x.addr))
          rw [hmem1, hA', gn]
        · -- a word it does not write
          simp only [hmem1]
          congr 1
          rw [← hA', show limbs (storeValueVal (I (r / N)) (r % N) 0)
            (storeValueVal (I (r / N)) (r % N) 1) = msgNum (accessMsgW yst.1 yst.2) by rw [gn]]
          refine hframe a fun ℓ hℓ x hx e'' hxw => ?_
          obtain ⟨x0, hx0, e0⟩ := hleaf _ hL ℓ hℓ
          -- the same message as a leaf of Mem: the same word, and a write
          have ha0 : x.addr = x0.addr := by
            have := congrArg (·[1]!) (e''.symm.trans e0)
            simp only [(accessMsg_get x).2.1, (accessMsg_get x0).2.1] at this
            have := natCast_inj (p := p) (by omega) (by have := (hAll x0 hx0).1; omega) this
            omega
          have hw0 : x0.write = true := (wr x0).1 (by rw [← e0, e'']; exact (wr x).2 hxw)
          have hl0 : LeafOf r x0 := ⟨_, hL, ⟨yst, hyst, rfl⟩, e0 ▸ hℓ⟩
          obtain ⟨-, w2, w3, -⟩ := leafWin r hr x0 hx0 hl0
          intro hxa
          exact hno x0 (leafKept r hr x0 hx0 hl0 (wNotFree x0 hx0 hw0)) hw0 (ha0 ▸ hxa)
            ⟨w3 hw0, w2⟩
      · -- the row does not store: its memory stays
        have hb : ∀ x ∈ rowAccesses (I (r / N)) (r % N), x.addr < 2 ^ 33 := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          cases hyw : y.1.write
          · exact (readsMem r hr hmemB (hreads r le_rfl) y hy hyw).1
          · rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, rfl⟩
            · simp at hyw
            · simp at hyw
            · exact absurd h hsel
        have hmem1 : mem (r + 1) = mem r := by
          rw [hmemE, store_eq (by omega) hrr xa0 hb]
          simp only [hsel, ↓reduceIte]
        refine ⟨fun x hx hxw h1 h2 => ?_, fun a _ => by simp only [hmem1]⟩
        obtain ⟨e', he', y, hy, hyw, -, -⟩ := writeOf x hx hxw h1 h2
        rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, rfl⟩
        · simp at hyw
        · simp at hyw
        · exact absurd h hsel)
  -- so every row starts from its step, and reads the memory
  have all : ∀ t < m * N, RowStarts N prog I val input (rowFree N I) t ∧
      LoadsFrom (withFree (State.run prog input (rowFree N I) t).mem (rowFree N I t).1)
        (withFree (State.run prog input (rowFree N I) t).mem (rowFree N I t).2)
        (State.run prog input (rowFree N I) t).regs (I (t / N)) (t % N) := by
    intro t ht
    have hs := starts t ht fun t' ht' => toSplit t' (hloads t' (by omega))
    exact ⟨hs, rowLoads t ht hs (toSplit t (hloads t ht))⟩
  refine ⟨all, ?_⟩
  -- the last row ends the run
  have hlast : m * N - 1 < m * N := by
    have : 0 < m * N := Nat.mul_pos hm hN
    omega
  obtain ⟨hs, hl⟩ := all _ hlast
  obtain ⟨-, -, epc, e, -⟩ := rows_step rows hN hlast hs hl
  obtain ⟨e1, e2⟩ := div_mod_of_lt (s := m - 1) (show N - 1 < N by omega)
  have ht : (m - 1) * N + (N - 1) = m * N - 1 := by
    rcases m with _ | m
    · omega
    · simp only [Nat.add_sub_cancel, Nat.add_mul, one_mul]; omega
  rw [ht] at e1 e2
  rw [show m * N = m * N - 1 + 1 by omega]
  refine ⟨?_, ?_⟩
  · -- the last `next_pc` is `END_PC_ADDR` in the field, and the run's program counter is within
    -- `2³⁵` of 0
    have hb := rows_pc_bound rows hN hprog hlast hs hl
    refine intCast_inj_of_abs_lt (p := p) ?_ ?_
    · rw [abs_lt]
      have : (2 : ℤ) ^ 36 < p := by exact_mod_cast hp
      simp only [END_PC_ADDR, Nat.cast_ofNat]
      constructor <;> omega
    · rw [epc, e1, e2, rows.endPc, Int.cast_natCast]
  · rw [e]
    simp only [e1, e2, rows.endC 0 (by norm_num), rows.endC 1 (by norm_num)]
    simp [limbs]

omit [Fact (2 ^ 36 < p)] in
/-- The accesses of a row are in the order of their steps. -/
lemma rowAccessesW_sorted (inst : Instance (ZMod p)) (j : ℕ) :
    (rowAccessesW inst j).Pairwise fun y y' => y.1.step < y'.1.step := by
  simp only [rowAccessesW]
  split_ifs <;> simp [memStepVal]

omit [Fact (2 ^ 36 < p)] in
/-- **Main's messages are distinct**: each is at its own step, as Main's segments, in the order of
their numbers `0, …, m - 1`, each starting at step `k · N` for its number `k`, run at most
`MAX_STEPS` steps. -/
theorem mainMsgs_nodup (hp40 : 2 ^ 40 < p) {N m : ℕ} (hT : m * N ≤ MAX_STEPS)
    {L order : List (Instance (ZMod p))} (hperm : L.Perm order)
    (hmap : order.map (fun inst => (inst.airval 1).val) = List.range m)
    (hinit : ∀ inst ∈ order, (inst.airval 125).val = (inst.airval 1).val * N) :
    (L.flatMap (Main.msgs N)).Nodup := by
  have hTb : m * N ≤ 2 ^ 36 := by simpa [MAX_STEPS, MAX_STEP_BITS] using hT
  rw [(hperm.flatMap_right _).nodup_iff]
  -- the step of a message, as a number
  let f : Array (ZMod p) → ℕ := fun x => x[2]!.val
  have hseg : ∀ inst ∈ order, (inst.airval 1).val < m := by
    intro inst hinst
    have := List.mem_map_of_mem (f := fun inst : Instance (ZMod p) => (inst.airval 1).val) hinst
    rw [hmap] at this
    exact List.mem_range.1 this
  -- an access of row `j` of segment `s` is at step `1 + 4 (s N + j) + k`, `k < 3`, as its message
  have hacc : ∀ inst ∈ order, ∀ j < N, ∀ y ∈ rowAccessesW inst j,
      f (accessMsgW y.1 y.2) = y.1.step ∧ ∃ k < 3, y.1.step = 1 + 4 * ((inst.airval 1).val * N + j) + k := by
    intro inst hinst j hj y hy
    have hs := hseg inst hinst
    have hlt : (inst.airval 1).val * N + j < m * N :=
      calc (inst.airval 1).val * N + j < (inst.airval 1).val * N + N := by omega
        _ = ((inst.airval 1).val + 1) * N := by ring
        _ ≤ m * N := Nat.mul_le_mul_right N hs
    have hk : ∃ k < 3, y.1.step = 1 + 4 * ((inst.airval 1).val * N + j) + k := by
      rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨0, by omega, by simp [memStepVal, hinit inst hinst]⟩
      · exact ⟨1, by omega, by simp [memStepVal, hinit inst hinst]⟩
      · exact ⟨2, by omega, by simp [memStepVal, hinit inst hinst]⟩
    obtain ⟨k, hk3, ek⟩ := hk
    refine ⟨?_, k, hk3, ek⟩
    simp only [f, (accessMsgW_get _ _).2.2.1]
    exact ZMod.val_natCast_of_lt (by omega)
  have hstep : ∀ inst ∈ order, ∀ j < N, ∀ x ∈ rowMsgs inst j,
      ∃ k < 3, f x = 1 + 4 * ((inst.airval 1).val * N + j) + k := by
    intro inst hinst j hj x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e1, k, hk, ek⟩ := hacc inst hinst j hj y hy
    exact ⟨k, hk, e1.trans ek⟩
  have hpw : (order.flatMap (Main.msgs N)).Pairwise fun x y => f x < f y := by
    rw [List.pairwise_flatMap]
    refine ⟨fun inst hinst => ?_, ?_⟩
    · -- within a segment: row by row, access by access
      rw [Main.msgs, List.pairwise_flatMap]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [rowMsgs, List.pairwise_map]
        refine (rowAccessesW_sorted inst j).imp_of_mem fun {y y'} hy hy' h => ?_
        have hj' := List.mem_range.1 hj
        rw [(hacc inst hinst j hj' y hy).1, (hacc inst hinst j hj' y' hy').1]
        exact h
      · refine (List.pairwise_lt_range).imp_of_mem fun {j j'} hj hj' h x hx y hy => ?_
        obtain ⟨k, hk, ek⟩ := hstep inst hinst j (List.mem_range.1 hj) x hx
        obtain ⟨k', hk', ek'⟩ := hstep inst hinst j' (List.mem_range.1 hj') y hy
        rw [ek, ek']
        omega
    · -- across segments: in the order of their numbers
      have hord : order.Pairwise fun a b => (a.airval 1).val < (b.airval 1).val := by
        rw [← List.pairwise_map (f := fun inst : Instance (ZMod p) => (inst.airval 1).val), hmap]
        exact List.pairwise_lt_range
      refine hord.imp_of_mem fun {a b} ha hb h x hx y hy => ?_
      obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨j', hj', hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨k, hk, ek⟩ := hstep a ha j (List.mem_range.1 hj) x hx
      obtain ⟨k', hk', ek'⟩ := hstep b hb j' (List.mem_range.1 hj') y hy
      rw [ek, ek']
      have := List.mem_range.1 hj
      have : (a.airval 1).val * N + N ≤ (b.airval 1).val * N := by
        have := Nat.mul_le_mul_right N (show (a.airval 1).val + 1 ≤ (b.airval 1).val by omega)
        rwa [Nat.add_mul, one_mul] at this
      omega
  exact hpw.imp fun {x y} (h : f x < f y) (e : x = y) => by subst e; exact Nat.lt_irrefl _ h

end


/-! ## The Program's Data

Where the program's data sits in the memory the run starts with: each word of a data row, at its
address, in the ROM's region or the RAM (`load8_bootMem_data`); and 0 at an address of 8 bytes that
holds none (`load8_bootMem_noData`).
-/

section
variable {prog : Program} {input : ℕ → ℕ}

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A word of a data row of a valid program: at an address of 8 bytes, 64-bit, inside the row's
region. -/
lemma rowWord_facts (hprog : prog.Valid) {d : DataRow} (hd : d ∈ prog.data) {wd : ℕ × ℕ}
    (hwd : wd ∈ d.words) :
    wd.1 % 8 = 0 ∧ wd.2 < 2 ^ 64 ∧
      (d.rom = true → ROM_ADDR ≤ wd.1 ∧ wd.1 + 8 ≤ ROM_ADDR + ROM_SIZE) ∧
      (d.rom = false → RAM_ADDR ≤ wd.1 ∧ wd.1 + 8 ≤ RAM_ADDR + RAM_WINDOW_SIZE) := by
  obtain ⟨h8, hreg, h0, h1, h2, h3⟩ := hprog.data d hd
  simp only [DataRow.words, List.mem_cons, List.not_mem_nil, or_false] at hwd
  cases hr : d.rom <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hreg <;>
    rcases hwd with rfl | rfl | rfl | rfl <;> simp <;> omega

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A word of a valid program's data: at an address of 8 bytes, 64-bit, inside its row's region. -/
lemma dataWord_facts (hprog : prog.Valid) {a v : ℕ} (hw : (a, v) ∈ prog.dataWords) :
    ∃ d ∈ prog.data, (a, v) ∈ d.words ∧ a % 8 = 0 ∧ v < 2 ^ 64 ∧
      (d.rom = true → ROM_ADDR ≤ a ∧ a + 8 ≤ ROM_ADDR + ROM_SIZE) ∧
      (d.rom = false → RAM_ADDR ≤ a ∧ a + 8 ≤ RAM_ADDR + RAM_WINDOW_SIZE) := by
  obtain ⟨d, hd, hwd⟩ := List.mem_flatMap.1 hw
  obtain ⟨h8, hreg, h0, h1, h2, h3⟩ := hprog.data d hd
  refine ⟨d, hd, hwd, ?_⟩
  simp only [DataRow.words, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hwd
  cases hr : d.rom <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hreg <;>
    rcases hwd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp <;> omega

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The byte `k` of a word of a valid program's data, at its address plus `k`, is the byte `k` of
the word: no other word holds it. -/
lemma dataByte_of_word (hprog : prog.Valid) {a v : ℕ} (hw : (a, v) ∈ prog.dataWords) {k : ℕ}
    (hk : k < 8) : prog.dataByte (a + k) = v / 256 ^ k % 256 := by
  obtain ⟨-, -, -, ha, -⟩ := dataWord_facts hprog hw
  unfold Program.dataByte
  cases hf : prog.dataWords.find? (fun x => decide (x.1 ≤ a + k ∧ a + k < x.1 + 8)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp; omega) (hf _ hw)
  | some x =>
    obtain ⟨b, v'⟩ := x
    have hx := List.mem_of_find?_eq_some hf
    have hpx := List.find?_some hf
    simp only [decide_eq_true_eq] at hpx
    obtain ⟨-, -, -, hb, -⟩ := dataWord_facts hprog hx
    obtain rfl : b = a := by omega
    obtain rfl : v' = v := by
      have := List.inj_on_of_nodup_map hprog.dataAddr hx hw rfl
      simp only [Prod.mk.injEq] at this
      exact this.2
    simp

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A byte that no word of a valid program's data holds is 0. -/
lemma dataByte_of_none (hprog : prog.Valid) {a k : ℕ} (ha : a % 8 = 0) (hk : k < 8)
    (hno : ∀ v, (a, v) ∉ prog.dataWords) : prog.dataByte (a + k) = 0 := by
  unfold Program.dataByte
  cases hf : prog.dataWords.find? (fun x => decide (x.1 ≤ a + k ∧ a + k < x.1 + 8)) with
  | none => rfl
  | some x =>
    obtain ⟨b, v'⟩ := x
    have hx := List.mem_of_find?_eq_some hf
    have hpx := List.find?_some hf
    simp only [decide_eq_true_eq] at hpx
    obtain ⟨-, -, -, hb, -⟩ := dataWord_facts hprog hx
    obtain rfl : b = a := by omega
    exact absurd hx (hno v')

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The memory the run starts with holds each word of the program's data at its address. -/
lemma load8_bootMem_data (hprog : prog.Valid) {a v : ℕ} (hw : (a, v) ∈ prog.dataWords) :
    load8 (bootMem prog input) a = v := by
  obtain ⟨d, -, -, -, hv, hrom, hram⟩ := dataWord_facts hprog hw
  have hreg : INPUT_ADDR + INPUT_WINDOW_SIZE ≤ a := by
    cases hr : d.rom
    · have := hram hr; simp only [RAM_ADDR, INPUT_ADDR, INPUT_WINDOW_SIZE] at this ⊢; omega
    · have := hrom hr; simp only [ROM_ADDR, INPUT_ADDR, INPUT_WINDOW_SIZE] at this ⊢; omega
  rw [load8_eq_bytesN, ← Nat.mod_eq_of_lt (show v < 256 ^ 8 by simpa using hv), ← bytesN_bytes]
  refine bytesN_congr fun k hk => ?_
  have : ¬ (INPUT_ADDR ≤ a + k ∧ a + k < INPUT_ADDR + INPUT_WINDOW_SIZE) := by omega
  simp only [bootMem, this, ↓reduceIte]
  exact dataByte_of_word hprog hw hk

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The memory the run starts with holds 0 at an address of 8 bytes, past the input data, that
holds no word of the program's data. -/
lemma load8_bootMem_noData (hprog : prog.Valid) {a : ℕ} (ha : a % 8 = 0)
    (hreg : INPUT_ADDR + INPUT_WINDOW_SIZE ≤ a) (hno : ∀ v, (a, v) ∉ prog.dataWords) :
    load8 (bootMem prog input) a = 0 := by
  rw [load8_eq_bytesN]
  refine bytesN_zeros fun k hk => ?_
  have : ¬ (INPUT_ADDR ≤ a + k ∧ a + k < INPUT_ADDR + INPUT_WINDOW_SIZE) := by omega
  simp only [bootMem, this, ↓reduceIte]
  exact dataByte_of_none hprog ha hk hno

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The messages the ROM pulls are the words of the program's data, each written by its row's
operation at the store of the first step. -/
lemma mem_dataMsgs {m : Array (ZMod p)} :
    m ∈ prog.dataMsgs ↔ ∃ d ∈ prog.data, ∃ wd ∈ d.words, m = d.wordMsg wd := by
  simp only [Program.dataMsgs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨d, hd, wd, hwd, rfl⟩; exact ⟨d, hd, wd, hwd, rfl⟩
  · rintro ⟨d, hd, wd, hwd, rfl⟩; exact ⟨d, hd, wd, hwd, rfl⟩

omit [Fact (2 ^ 36 < p)] in
/-- The fields of the message of a word of data. -/
@[simp] lemma DataRow.wordMsg_get (d : DataRow) (wd : ℕ × ℕ) :
    (d.wordMsg (p := p) wd)[0]! = (d.op : ZMod p) ∧ (d.wordMsg (p := p) wd)[1]! = (wd.1 : ZMod p) ∧
      (d.wordMsg (p := p) wd)[2]! = (MEMORY_INIT_STEP : ZMod p) ∧ (d.wordMsg (p := p) wd)[3]! = 8 ∧
      (d.wordMsg (p := p) wd)[4]! = ((wd.2 % 2 ^ 32 : ℕ) : ZMod p) ∧
      (d.wordMsg (p := p) wd)[5]! = ((wd.2 / 2 ^ 32 : ℕ) : ZMod p) := by
  simp [DataRow.wordMsg]

end

/-! ## The Pieces of the Run

What an accepted proof gives, piece by piece, for the run: the rows of the run, in order
(`ziskSystem_rows`), whose first row makes no access (`ziskSystem_bootRow`), so that Main never
accesses memory at the step the program's data is written at (`ziskSystem_mainStep`); the input
(`ziskSystem_input`); the reads of the ROM's region, words of the program's read-only data
(`ziskSystem_romReads`); the trees of Main's accesses, with the program's read-write data written
apart from them (`ziskSystem_trees`); and the log the memories hold (`ziskSystem_bootLog`).
`ziskSystem_run` puts them together with `run_of_rows`.
-/

/-- Small numbers are distinct in the field. -/
lemma small_ne {a b : ℕ} (ha : a < 2 ^ 36) (hb : b < 2 ^ 36) (hab : a ≠ b) : (a : ZMod p) ≠ b :=
  fun h => hab (natCast_inj (by have := (Fact.out : 2 ^ 36 < p); omega)
    (by have := (Fact.out : 2 ^ 36 < p); omega) h)

omit [Fact (2 ^ 36 < p)] in
/-- The accesses Mem keeps are among its accesses. -/
lemma mem_accesses_of_kept {M : ℕ} {L : List (Instance (ZMod p))} {x : MemAccess (ZMod p × ZMod p)}
    (hx : x ∈ L.flatMap (Mem.keptAccesses M)) : x ∈ L.flatMap (Mem.accesses M) := by
  obtain ⟨inst, hinst, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hi, hk⟩ := List.mem_filter.1 hi
  have hk' : Mem.Kept inst i := of_decide_eq_true hk
  exact List.mem_flatMap.2 ⟨inst, hinst, List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi,
    decide_eq_true hk'.1⟩, rfl⟩⟩

/-- The words the log starts from: the memory the run starts with, below the RAM, and zeros in the
RAM, where the program's read-write data is written at `MEMORY_INIT_STEP`. -/
def bootInit (prog : Program) (input : ℕ → ℕ) (a : ℕ) : ZMod p × ZMod p :=
  if INTERNAL_BASE_ADDR ≤ a then (0, 0) else split (load8 (bootMem prog input) (8 * a))

section
variable {N M : ℕ} {hN : 0 < N} {hM : 0 < M} {prog : Program} {hprog : prog.Valid}
  {publics : ℕ → ZMod p}
  {w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)}

/-- The accesses of the RAM: Mem's. -/
abbrev ramAccesses (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)) :
    List (MemAccess (ZMod p × ZMod p)) :=
  (w.instances (memIndex (p := p) N M hN hM prog hprog)).flatMap (Mem.accesses M)

/-- The reads of the inputs: InputData's. -/
abbrev inputAccesses (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)) :
    List (MemAccess (ZMod p × ZMod p)) :=
  (w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).flatMap (InputData.accesses M)

/-- The reads of the ROM's region: RomData's. -/
abbrev romDataReads (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)) :
    List (MemAccess (ZMod p × ZMod p)) :=
  (w.instances (romDataIndex (p := p) N M hN hM prog hprog)).flatMap (RomData.reads M)

/-- The accesses of the three memories. -/
abbrev allAccesses (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)) :
    List (MemAccess (ZMod p × ZMod p)) :=
  ramAccesses w ++ inputAccesses w ++ romDataReads w

/-- The accesses of the log: the reads of the inputs and of the ROM's region, once each, and the
accesses Mem keeps. -/
abbrev logAccesses (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)) :
    List (MemAccess (ZMod p × ZMod p)) :=
  ((inputAccesses w).filter (·.addr ≠ INPUT_INTERNAL_BASE_ADDR)).dedup ++ (romDataReads w).dedup ++
    (w.instances (memIndex (p := p) N M hN hM prog hprog)).flatMap (Mem.keptAccesses M)

/-- **The rows of the run.** The Main instances of an accepted proof, in order of their segment
numbers, are the rows of a run of at most `MAX_STEPS` steps (`Rows`): `m` segments, segment `s`
being `I s`, every Main instance one of them, and only the last one the last. Their accesses are
distinct. -/
theorem ziskSystem_rows (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (hp : 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ m, ∃ I : ℕ → Instance (ZMod p), 0 < m ∧ Rows N prog publics m I ∧ m * N ≤ MAX_STEPS ∧
      (∀ s < m, I s ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog)) ∧
      (∀ inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog),
        (inst.airval 1).val < m ∧ inst = I (inst.airval 1).val) ∧
      (mainMsgs w).Nodup ∧
      (w.instances (mainIndex (p := p) N M hN hM prog hprog)).Perm ((List.range m).map I) ∧
      (∀ s < m, (I s).airval 0 = if s + 1 = m then 1 else 0) := by
  set L := w.instances (mainIndex (p := p) N M hN hM prog hprog) with hL
  -- the Main segments, in order
  obtain ⟨m, hm, hlt, hex, huniq, h0, hlink, hlastIff, hfin, hinit⟩ :=
    ziskSystem_segments N M hN hM prog hprog hN_max publics w accepts
  obtain ⟨order, hperm, hmap⟩ :=
    exists_perm_of_segments L (fun inst : Instance (ZMod p) => (inst.airval 1).val) m hlt hex huniq
  have hlen : order.length = m := by simpa using congrArg List.length hmap
  obtain ⟨inst0, -⟩ := hex 0 hm
  set I : ℕ → Instance (ZMod p) := fun s => order.getD s inst0 with hIdef
  have hI : ∀ s < m, I s ∈ L ∧ ((I s).airval 1).val = s := by
    intro s hs
    have hs' : s < order.length := by omega
    have e : I s = order[s] := List.getD_eq_getElem _ _ hs'
    have := congrArg (·[s]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hs', List.getElem?_range hs,
      Option.map_some, Option.some.injEq] at this
    exact ⟨e ▸ hperm.symm.subset (List.getElem_mem hs'), e ▸ this⟩
  -- a Main instance is the segment of its number
  have huniqI : ∀ inst ∈ L, inst = I (inst.airval 1).val := by
    intro inst hinst
    have hs := hlt inst hinst
    exact eq_of_countP_le_one (huniq (inst.airval 1).val) hinst (hI _ hs).1 (by simp)
      (by simp [(hI _ hs).2])
  have main (s : ℕ) (hs : s < m) := ziskSystem_main N M hN hM prog hprog publics w accepts (hI s hs).1
  -- the last segment is the last
  have hlastI : (I (m - 1)).airval 0 = 1 :=
    (hlastIff _ (hI _ (by omega)).1).2 (by rw [(hI _ (by omega)).2]; omega)
  obtain ⟨f5, f6, f7⟩ := hfin _ (hI _ (by omega)).1 hlastI
  have rows : Rows N prog publics m I :=
    { spec := fun s hs => (main s hs).1
      seg := fun s hs => (hI s hs).2
      initStep := fun s hs => by rw [hinit _ (hI s hs).1, (hI s hs).2]
      startPc := by
        obtain ⟨e2, -, -⟩ := h0 _ (hI 0 hm).1 (hI 0 hm).2
        rw [(main 0 hm).1.initialPc hN, e2]
      startC := by
        obtain ⟨-, e3, e4⟩ := h0 _ (hI 0 hm).1 (hI 0 hm).2
        intro k hk
        interval_cases k <;> simp [prevCVal, e3, e4]
      linkPc := by
        intro s hs
        obtain ⟨e2, -, -⟩ := hlink _ (hI s (by omega)).1 _ (hI (s + 1) hs).1
          (by rw [(hI s (by omega)).2, (hI (s + 1) hs).2])
        rw [(main (s + 1) hs).1.initialPc hN, e2, (main s (by omega)).1.nextPc hN]
      linkC := by
        intro s hs k hk
        obtain ⟨-, e3, e4⟩ := hlink _ (hI s (by omega)).1 _ (hI (s + 1) hs).1
          (by rw [(hI s (by omega)).2, (hI (s + 1) hs).2])
        have l0 := (main s (by omega)).1.lastC hN 0 (by norm_num)
        have l1 := (main s (by omega)).1.lastC hN 1 (by norm_num)
        interval_cases k
        · simpa [prevCVal, e3] using l0
        · simpa [prevCVal, e4] using l1
      endPc := by rw [← (main (m - 1) (by omega)).1.nextPc hN, f5]
      endC := by
        intro k hk
        have l := (main (m - 1) (by omega)).1.lastC hN k hk
        interval_cases k
        · rw [← l]; simpa using f6
        · rw [← l]; simpa using f7 }
  -- the run takes at most `MAX_STEPS` steps
  have hT : m * N ≤ MAX_STEPS := by
    have := steps_le_max hN hN_max ((main (m - 1) (by omega)).1.segment hN)
    rw [(hI (m - 1) (by omega)).2] at this
    calc m * N = (m - 1) * N + N := by
          rcases m with _ | m
          · omega
          · simp [Nat.add_mul]
      _ ≤ MAX_STEPS := this
  -- the segments, in order
  have horder : order = (List.range m).map I := by
    refine List.ext_getElem (by simp [hlen]) fun s h1 _ => ?_
    simp [hIdef, List.getElem?_eq_getElem h1]
  -- only the last segment is the last
  have hlastI' : ∀ s < m, (I s).airval 0 = if s + 1 = m then 1 else 0 := by
    intro s hs
    have hiff := hlastIff _ (hI s hs).1
    rw [(hI s hs).2] at hiff
    split_ifs with h
    · exact hiff.2 h
    · have hb := eval_bool (main s hs).2 (x := isLastSegment) (by simp [mainAir]) hN
      simp only [isLastSegment, Expr.eval_airval, Air.env_airval] at hb
      rcases hb with hb | hb
      · exact hb
      · exact absurd (hiff.1 hb) h
  exact ⟨m, I, hm, rows, hT, fun s hs => (hI s hs).1,
    fun inst hinst => ⟨hlt inst hinst, huniqI inst hinst⟩, mainMsgs_nodup hp hT hperm hmap
      fun inst hinst => hinit inst (hperm.mem_iff.2 hinst),
    horder ▸ hperm, hlastI'⟩

/-- **The first row makes no access.** The first row of the first segment runs the instruction at
`BOOT_ADDR`, which makes no memory access (`Program.Valid.boot`). -/
theorem ziskSystem_bootRow (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog), (inst.airval 1).val = 0 →
      rowAccessesW inst 0 = [] := by
  intro inst hinst hs
  obtain ⟨-, -, -, -, -, h0, -⟩ := ziskSystem_segments N M hN hM prog hprog hN_max publics w accepts
  have main := (ziskSystem_main N M hN hM prog hprog publics w accepts hinst).1
  obtain ⟨e2, -, -⟩ := h0 inst hinst hs
  obtain ⟨-, -, -, hAMv, hBMv, hSMv, -, -, -, hBIv, hSIv, -, -⟩ := main.reads 0 hN
  have hboot := hprog.boot
  rw [← hprog.at_intCast (p := p) (by simp [BOOT_ADDR]) (by simp [BOOT_ADDR]), Int.cast_natCast,
    ← e2, ← main.initialPc hN] at hboot
  simp only [Instr.accessesMemory, Bool.or_eq_false_iff] at hboot
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hboot
  rw [List.eq_nil_iff_forall_not_mem]
  intro y hy
  rcases mem_rowAccessesW.1 hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rw [hAMv, h1] at h; simp at h
  · rw [hBMv, hBIv, h2, h3] at h; simp at h
  · rw [hSMv, hSIv, h4, h5] at h; simp at h

/-- **Main never accesses memory at `MEMORY_INIT_STEP`**, the step the program's data is written at:
its row `t` accesses memory at steps `4 t + 1` to `4 t + 3`, and its first row makes none. -/
theorem ziskSystem_mainStep (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (hp : 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ msg ∈ mainMsgs w, msg[2]! ≠ (MEMORY_INIT_STEP : ZMod p) := by
  intro msg hmsg h3
  obtain ⟨inst, hinst, h⟩ := List.mem_flatMap.1 hmsg
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  rw [(accessMsgW_get y.1 y.2).2.2.1] at h3
  have hj' := List.mem_range.1 hj
  -- the segment starts at step `k · N`, for its number `k`
  obtain ⟨-, -, -, -, -, -, -, -, -, hinit⟩ :=
    ziskSystem_segments N M hN hM prog hprog hN_max publics w accepts
  -- the row is one of the first `MAX_STEPS`
  have hsn : (inst.airval 1).val * N + N ≤ 2 ^ 36 := by
    have := steps_le_max hN hN_max
      ((ziskSystem_main N M hN hM prog hprog publics w accepts hinst).1.segment hN)
    simpa [MAX_STEPS, MAX_STEP_BITS] using this
  rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    simp only [memStepVal, hinit inst hinst] at h3 <;>
    have := natCast_inj (p := p) (by omega) (by simp [MEMORY_INIT_STEP]; omega) h3 <;>
    simp only [MEMORY_INIT_STEP] at this
  · omega
  · omega
  · -- the store of the first row: there is none
    have h0 : (inst.airval 1).val = 0 ∧ j = 0 := by
      constructor
      · by_contra h; have := Nat.mul_le_mul_right N (Nat.one_le_iff_ne_zero.2 h); omega
      · omega
    rw [h0.2, ziskSystem_bootRow hN hN_max accepts inst hinst h0.1] at hy
    exact absurd hy List.not_mem_nil

/-- **The input.** In an accepted proof, there is an input, in bytes, whose words every read of
InputData returns, at its address. -/
theorem ziskSystem_input (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ input : ℕ → ℕ, (∀ b, input b < 256) ∧
      ∀ x ∈ inputAccesses w, x.addr ≠ INPUT_INTERNAL_BASE_ADDR →
        split (load8 (bootMem prog input) (8 * x.addr)) = x.value := by
  have hpM32 : M * 2 ^ 32 + 2 ^ 34 < p := by
    nlinarith
  obtain ⟨hInpA, hInpV⟩ := ziskSystem_inputs N M hN hM prog hprog hpM32 publics w accepts
  -- the input: the value the reads return at each word, in bytes
  classical
  set word : ℕ → ℕ := fun a =>
    if h : ∃ x ∈ inputAccesses w, x.addr = a then limbs h.choose.value.1 h.choose.value.2 else 0
    with hword
  set input : ℕ → ℕ := fun b => word (b / 8) / 256 ^ (b % 8) % 256 with hinput
  refine ⟨input, fun b => Nat.mod_lt _ (by norm_num), fun x hx hxb => ?_⟩
  -- a read returns the word of the input at its address
  have hex : ∃ y ∈ inputAccesses w, y.addr = x.addr := ⟨x, hx, rfl⟩
  obtain ⟨hy, hya⟩ := hex.choose_spec
  have hv : hex.choose.value = x.value := hInpV _ hy x hx hya (by rw [hya]; exact hxb)
  obtain ⟨-, hlo, hhi, c0, c1⟩ := hInpA x hx
  have hw : word x.addr = limbs x.value.1 x.value.2 := by
    simp only [hword, hex, ↓reduceDIte, hv]
  have hlt : word x.addr < 256 ^ 8 := by rw [hw]; simp only [limbs]; omega
  have hload : load8 (bootMem prog input) (8 * x.addr) = word x.addr := by
    rw [load8_eq_bytesN, ← Nat.mod_eq_of_lt hlt, ← bytesN_bytes]
    refine bytesN_congr fun k hk => ?_
    have hreg :
        INPUT_ADDR ≤ 8 * x.addr + k ∧ 8 * x.addr + k < INPUT_ADDR + INPUT_WINDOW_SIZE := by
      have := input_internal_addrs
      simp only [INPUT_ADDR, INPUT_WINDOW_SIZE] at this ⊢; omega
    simp only [bootMem, hreg, and_self, ↓reduceIte, hinput]
    rw [show (8 * x.addr + k) / 8 = x.addr by omega, show (8 * x.addr + k) % 8 = k by omega]
  rw [hload, hw, split_limbs c0]

/-- What Main and the relays pull from the memory bus are loads and stores. -/
lemma ziskSystem_pullOps
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ msg ∈ mainMsgs w ++ relayPulls w publics,
      msg[0]! = (MEMORY_LOAD_OP : ZMod p) ∨ msg[0]! = (MEMORY_STORE_OP : ZMod p) := by
  obtain ⟨O, -, -, hOpull⟩ := ziskSystem_ops accepts
  intro msg hmsg
  rcases List.mem_append.1 hmsg with h | h
  · obtain ⟨inst, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨j, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 h
    rw [(accessMsgW_get y.1 y.2).1]
    split_ifs <;> simp
  · obtain ⟨o, -, h⟩ := List.mem_flatMap.1 (hOpull.subset h)
    exact MemOp.pulls_op o msg h

/-- **The reads of the ROM's region return the program's data.** Every read of RomData is a load of
a word of the program's read-only data, at its address. It repeats an initialization of RomData
(`ziskSystem_romData`), which only the ROM pulls: Main and the relays pull loads and stores. -/
theorem ziskSystem_romReads
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ x ∈ romDataReads w, x.write = false ∧ ∃ d ∈ prog.data, d.rom = true ∧ ∃ wd ∈ d.words,
      8 * x.addr = wd.1 ∧ x.value = split wd.2 := by
  obtain ⟨hbus, -⟩ := ziskSystem_memMsgPerm accepts
  -- an initialization RomData pushes is a word of the program's read-only data
  have hinitData : ∀ msg ∈ (w.instances (romDataIndex (p := p) N M hN hM prog hprog)).flatMap (RomData.msgs M),
      msg[0]! = (MEMORY_ROM_INIT_OP : ZMod p) →
      ∃ d ∈ prog.data, d.rom = true ∧ ∃ wd ∈ d.words, msg = d.wordMsg wd := by
    intro msg hmsg h4
    have hnot : ¬ (msg[0]! = (MEMORY_LOAD_OP : ZMod p) ∨ msg[0]! = (MEMORY_STORE_OP : ZMod p)) := by
      rw [h4]; rintro (h | h)
      · exact small_ne (a := 4) (b := 1) (by norm_num) (by norm_num) (by norm_num) h
      · exact small_ne (a := 4) (b := 2) (by norm_num) (by norm_num) (by norm_num) h
    have hm' := hbus.symm.subset (List.mem_append_left _ (List.mem_append_right _ hmsg))
    rcases List.mem_append.1 hm' with h | h
    · rcases List.mem_append.1 h with h | h
      · exact absurd (ziskSystem_pullOps accepts msg (List.mem_append_left _ h)) hnot
      · obtain ⟨-, -, h⟩ := List.mem_flatMap.1 h
        obtain ⟨d, hd, wd, hwd, rfl⟩ := mem_dataMsgs.1 h
        refine ⟨d, hd, ?_, wd, hwd, rfl⟩
        cases hr : d.rom
        · rw [(DataRow.wordMsg_get d wd).1] at h4
          simp only [DataRow.op, hr, Bool.false_eq_true, ↓reduceIte] at h4
          exact absurd h4 (small_ne (by decide) (by decide) (by decide))
        · rfl
    · exact absurd (ziskSystem_pullOps accepts msg (List.mem_append_right _ h)) hnot
  -- each read repeats an initialization, a word of the program's read-only data
  intro x hx
  obtain ⟨inst, hinst, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hi, -⟩ := List.mem_filter.1 hi
  obtain ⟨inst', hinst', j, hj, ⟨hac, hsel, -⟩, hentry⟩ :=
    ziskSystem_romData N M hN hM prog hprog publics w accepts inst hinst i (List.mem_range.1 hi)
  have hmsg : RomData.rowMsg inst' j ∈
      (w.instances (romDataIndex (p := p) N M hN hM prog hprog)).flatMap (RomData.msgs M) :=
    List.mem_flatMap.2 ⟨inst', hinst', List.mem_map.2 ⟨j, List.mem_filter.2
      ⟨List.mem_range.2 hj, by simp [hsel]⟩, rfl⟩⟩
  obtain ⟨d, hd, hrom, wd, hwd, e⟩ := hinitData _ hmsg (by
    simp only [RomData.rowMsg, hac, MEMORY_ROM_INIT_OP]; norm_num)
  obtain ⟨ha8, -, hreg, -⟩ := rowWord_facts hprog hd hwd
  have hreg := hreg hrom
  have e1 : inst'.witness 1 j * 8 = (wd.1 : ZMod p) := by
    simpa [RomData.rowMsg] using congrArg (·[1]!) e
  have e3 : inst'.witness 3 j = ((wd.2 % 2 ^ 32 : ℕ) : ZMod p) := by
    simpa [RomData.rowMsg] using congrArg (·[4]!) e
  have e4 : inst'.witness 4 j = ((wd.2 / 2 ^ 32 : ℕ) : ZMod p) := by
    simpa [RomData.rowMsg] using congrArg (·[5]!) e
  simp only [RomData.entry, Prod.mk.injEq] at hentry
  obtain ⟨ea, ev0, ev1⟩ := hentry
  -- the word address: `wd.1 / 8`
  have h8 : (8 : ZMod p) ≠ 0 := by
    simpa using small_ne (p := p) (a := 8) (b := 0) (by norm_num) (by norm_num) (by norm_num)
  have hw1 : inst.witness 1 i = ((wd.1 / 8 : ℕ) : ZMod p) := by
    refine mul_right_cancel₀ h8 ?_
    rw [← ea, e1, ← Nat.cast_ofNat (R := ZMod p) (n := 8), ← Nat.cast_mul, Nat.div_mul_cancel
      (Nat.dvd_of_mod_eq_zero ha8)]
  have hp36 := (Fact.out : 2 ^ 36 < p)
  refine ⟨rfl, d, hd, hrom, wd, hwd, ?_, ?_⟩
  · simp only [RomData.read, hw1]
    rw [ZMod.val_natCast_of_lt (by simp only [ROM_ADDR, ROM_SIZE] at hreg; omega)]
    omega
  · simp only [RomData.read, split, ← ev0, ← ev1, e3, e4]

/-- The RAM's accesses are at its words. -/
lemma ziskSystem_ramAccess (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ x ∈ ramAccesses w, INTERNAL_BASE_ADDR ≤ x.addr ∧ x.addr ≤ INTERNAL_END_ADDR := by
  have hpM34 : M * 2 ^ 38 + 2 ^ 34 < p := by
    nlinarith
  intro x hx
  obtain ⟨inst, hinst, hxi⟩ := List.mem_flatMap.1 hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hxi
  obtain ⟨hi, -⟩ := List.mem_filter.1 hi
  obtain ⟨hb', hr, -⟩ := ziskSystem_mem_bounds accepts inst hinst
  exact Mem.addr_le hpM34 hM (accepts.1 _ inst hinst) hb' hr i (List.mem_range.1 hi)

/-- **The memories' accesses are at word addresses below `2³⁰`, at steps below `p`.** -/
theorem ziskSystem_accessBounds (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ x ∈ allAccesses w, x.addr < 2 ^ 30 ∧ x.step < p := by
  have hb := internal_addrs
  have hib := input_internal_addrs
  have hpM32 : M * 2 ^ 32 + 2 ^ 34 < p := by
    nlinarith
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with h | h
    · obtain ⟨inst, -, hxi⟩ := List.mem_flatMap.1 h
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hxi
      have := ziskSystem_ramAccess hpM accepts _ h
      exact ⟨by omega, by simp only [Mem.access, Mem.stepVal]; exact ZMod.val_lt _⟩
    · obtain ⟨inst, -, hxi⟩ := List.mem_flatMap.1 h
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hxi
      have := (ziskSystem_inputs N M hN hM prog hprog hpM32 publics w accepts).1 _ h
      exact ⟨by omega, by simp only [InputData.access]; exact ZMod.val_lt _⟩
  · obtain ⟨-, d, hd, hrom, wd, hwd, ha, -⟩ := ziskSystem_romReads accepts x hx
    obtain ⟨-, -, hreg, -⟩ := rowWord_facts hprog hd hwd
    have := hreg hrom
    obtain ⟨inst, -, hxi⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hxi
    simp only [ROM_ADDR, ROM_SIZE] at this
    exact ⟨by omega, by simp only [RomData.read]; exact ZMod.val_lt _⟩

/-- **The memories' accesses are in the regions.** Each byte of the word of an access of the
memories is in the input data's region, the ROM's or the RAM; of a write, in the RAM. -/
theorem ziskSystem_accessRegions (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ x ∈ allAccesses w, ∀ i < 8,
      InRegions (8 * x.addr + i) ∧ (x.write = true → InRam (8 * x.addr + i)) := by
  have hb := internal_addrs
  have hib := input_internal_addrs
  have hpM32 : M * 2 ^ 32 + 2 ^ 34 < p := by
    nlinarith
  intro x hx i hi
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with h | h
    · -- Mem's: the RAM
      have := ziskSystem_ramAccess hpM accepts _ h
      rw [hb.1, hb.2] at this
      have hr : InRam (8 * x.addr + i) := by
        unfold InRam; simp only [RAM_ADDR, RAM_WINDOW_SIZE]; omega
      exact ⟨by unfold InRegions; exact .inr (.inr hr), fun _ => hr⟩
    · -- InputData's: the input data's region, read only
      obtain ⟨hw, h0, h1, -⟩ :=
        (ziskSystem_inputs N M hN hM prog hprog hpM32 publics w accepts).1 x h
      rw [hib.1] at h0
      rw [hib.2] at h1
      refine ⟨by unfold InRegions; left; simp only [INPUT_ADDR, INPUT_WINDOW_SIZE]; omega,
        fun h => by simp [hw] at h⟩
  · -- RomData's reads: the ROM's data
    obtain ⟨hw, d, hd, hrom, wd, hwd, ha, -⟩ := ziskSystem_romReads accepts x hx
    obtain ⟨-, -, hreg, -⟩ := rowWord_facts hprog hd hwd
    have := hreg hrom
    simp only [ROM_ADDR, ROM_SIZE] at this
    refine ⟨by unfold InRegions; right; left; simp only [ROM_ADDR, ROM_SIZE]; omega,
      fun h => by simp [hw] at h⟩

/-- **The memories' loads and stores are word accesses.** Each message of the memories with the
operation of a load or a store is a leaf message, a word access, and the message of one of their
accesses: Mem's, InputData's, or a read of RomData, whose initializations have another operation.
-/
theorem ziskSystem_memLeaf (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ ℓ ∈ memMsgs w, (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∨ ℓ[0]! = (MEMORY_STORE_OP : ZMod p)) →
      LeafMsg ℓ ∧ ∃ x ∈ allAccesses w, ℓ = accessMsg (toBytes x) := by
  have hAll := ziskSystem_accessBounds hpM accepts
  intro ℓ hmem hops
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ allAccesses w, ℓ = accessMsg (toBytes x) := by
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact ⟨x, List.mem_append_left _ hx, rfl⟩
    · -- a message of RomData with the operation of a load or a store: a load, not an
      -- initialization
      obtain ⟨inst, hinst, h⟩ := List.mem_flatMap.1 h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
      obtain ⟨hi, hsel⟩ := List.mem_filter.1 hi
      have hi' := List.mem_range.1 hi
      have hac := RomData.eval_bool (accepts.1 _ inst hinst) (x := RomData.addrChange)
        (by simp [romDataAir]) hi'
      simp only [RomData.addrChange,
        Air.eval_witness_cur _ _ (show i < (romDataAir M).N from hi')] at hac
      rcases hac with h0 | h1
      · refine ⟨RomData.read inst i, List.mem_append_right _ (List.mem_flatMap.2 ⟨inst, hinst,
          List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, by simpa [h0] using hsel⟩, rfl⟩⟩), ?_⟩
        simp [RomData.rowMsg, RomData.read, accessMsg, toBytes, h0, MEMORY_LOAD_OP, mul_comm]
      · exfalso
        simp only [RomData.rowMsg, h1] at hops
        norm_num at hops
        rcases hops with h | h
        · exact small_ne (a := 4) (b := 1) (by norm_num) (by norm_num) (by norm_num)
            (by simpa [MEMORY_LOAD_OP] using h)
        · exact small_ne (a := 4) (b := 2) (by norm_num) (by norm_num) (by norm_num)
            (by simpa [MEMORY_STORE_OP] using h)
  exact ⟨leafMsg_access (hAll x hx).1, x, hx, rfl⟩

/-- A memory access whose message is a word of the program's data is a write of the program's
read-write data at its address, at `MEMORY_INIT_STEP`: reads of the ROM's data have another
operation. -/
lemma dataWrite_fields (hprog : prog.Valid) {x : MemAccess (ZMod p × ZMod p)}
    (ha : x.addr < 2 ^ 30) (hs : x.step < p) {d : DataRow} (hd : d ∈ prog.data) {wd : ℕ × ℕ}
    (hwd : wd ∈ d.words) (e : accessMsg (toBytes x) = d.wordMsg wd) :
    d.rom = false ∧ x.write = true ∧ 8 * x.addr = wd.1 ∧ x.step = MEMORY_INIT_STEP ∧
      x.value = split wd.2 := by
  have hp36 := (Fact.out : 2 ^ 36 < p)
  obtain ⟨ha8, hv, hrom, hram⟩ := rowWord_facts hprog hd hwd
  have e0 := congrArg (·[0]!) e
  have e1 := congrArg (·[1]!) e
  have e2 := congrArg (·[2]!) e
  have e4 := congrArg (·[4]!) e
  have e5 := congrArg (·[5]!) e
  simp only [(accessMsg_get x).1, (accessMsg_get x).2.1, (accessMsg_get x).2.2.1,
    (DataRow.wordMsg_get d wd).1, (DataRow.wordMsg_get d wd).2.1,
    (DataRow.wordMsg_get d wd).2.2.1] at e0 e1 e2
  -- a store of the RAM's data: a load is not the operation of any data row
  have hxw : x.write = true ∧ d.rom = false := by
    cases hw : x.write <;> cases hr : d.rom <;>
      simp only [hw, hr, DataRow.op, Bool.false_eq_true, ↓reduceIte] at e0 <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact absurd e0 (small_ne (by decide) (by decide) (by decide))
  have hreg := hram hxw.2
  simp only [RAM_ADDR, RAM_WINDOW_SIZE] at hreg
  refine ⟨hxw.2, hxw.1, natCast_inj (p := p) (by omega) (by omega) e1,
    natCast_inj (p := p) hs (by simp [MEMORY_INIT_STEP]; omega) e2, ?_⟩
  simp only [accessMsg, toBytes, DataRow.wordMsg] at e4 e5
  simp only [split]
  exact Prod.ext (by simpa using e4) (by simpa using e5)

/-- **The trees of Main's accesses.** In an accepted proof with a Main instance, each access of
Main is resolved by a tree of ops (`T`, one per access) whose leaves are the memories' accesses,
with no two writes among them at one address and step. Every write of the memories is a leaf of one
of them, or a word of the program's read-write data at `MEMORY_INIT_STEP`; and every such word is
written by one.

The ROM's words of data are resolved too, apart from Main's accesses, which are never at
`MEMORY_INIT_STEP` (`ziskSystem_mainStep`): an initialization is pushed by RomData only, and a
word of read-write data is an aligned store, so a single write of Mem (`aligned_store_leaf`). -/
theorem ziskSystem_trees (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment)
    {inst : Instance (ZMod p)} (hinst : inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog)) :
    ∃ T : List (Array (ZMod p) × List (Array (ZMod p))),
      (T.map Prod.fst).Perm (mainMsgs w) ∧ (∀ e ∈ T, Tree e.1 e.2) ∧
      (∀ e ∈ T, ∀ ℓ ∈ e.2, ∃ x ∈ allAccesses w, ℓ = accessMsg (toBytes x)) ∧
      WriteKeys (T.flatMap Prod.snd) ∧
      (∀ x ∈ allAccesses w, x.write = true → (∃ e ∈ T, accessMsg (toBytes x) ∈ e.2) ∨
        x.step = MEMORY_INIT_STEP ∧ ∃ d ∈ prog.data, ∃ wd ∈ d.words,
          8 * x.addr = wd.1 ∧ x.value = split wd.2) ∧
      (∀ d ∈ prog.data, d.rom = false → ∀ wd ∈ d.words, ∃ x ∈ allAccesses w, x.write = true ∧
        8 * x.addr = wd.1 ∧ x.step = MEMORY_INIT_STEP) := by
  have hp : 2 ^ 40 < p := lt_of_le_of_lt (Nat.le_add_left _ _) hpM
  have hAll := ziskSystem_accessBounds hpM accepts
  obtain ⟨T, G, hTf, htree, hMem, hG⟩ := ziskSystem_resolve accepts
  -- Main's trees: those not at `MEMORY_INIT_STEP`
  have romStep : ∀ msg ∈ romPulls w, msg[2]! = (MEMORY_INIT_STEP : ZMod p) := by
    intro msg hmsg
    obtain ⟨-, -, h⟩ := List.mem_flatMap.1 hmsg
    obtain ⟨d, -, wd, -, rfl⟩ := mem_dataMsgs.1 h
    exact (DataRow.wordMsg_get d wd).2.2.1
  set Tm := T.filter fun e => decide (e.1[2]! ≠ (MEMORY_INIT_STEP : ZMod p)) with hTm
  have hTmf : (Tm.map Prod.fst).Perm (mainMsgs w) := by
    have := hTf.filter (fun msg => decide (msg[2]! ≠ (MEMORY_INIT_STEP : ZMod p)))
    rw [List.filter_map, List.filter_append,
      (List.filter_eq_self (l := mainMsgs w)).2
        (fun msg hm => by simpa using ziskSystem_mainStep hN hN_max hp accepts msg hm),
      (List.filter_eq_nil_iff (l := romPulls w)).2 (fun msg hm => by simpa using romStep msg hm),
      List.append_nil]
      at this
    simpa [hTm, Function.comp_def] using this
  have hTmT : ∀ e ∈ Tm, e ∈ T := fun e he => (List.mem_filter.1 he).1
  -- the leaves of a tree of loads and stores: the memories' accesses
  have leafOK : ∀ e ∈ T, (e.1[0]! = (MEMORY_LOAD_OP : ZMod p) ∨
      e.1[0]! = (MEMORY_STORE_OP : ZMod p)) → ∀ ℓ ∈ e.2,
      LeafMsg ℓ ∧ ∃ x ∈ allAccesses w, ℓ = accessMsg (toBytes x) := fun e he hop ℓ hℓ =>
    ziskSystem_memLeaf hpM accepts ℓ
      (hMem.symm.subset (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, hℓ⟩)))
      (Tree.leaf_ops (htree e he) hop ℓ hℓ)
  have hleafT : ∀ e ∈ Tm, ∀ ℓ ∈ e.2, ∃ x ∈ allAccesses w, ℓ = accessMsg (toBytes x) := by
    intro e he ℓ hℓ
    have hmain : e.1 ∈ mainMsgs w := hTmf.subset (List.mem_map_of_mem he)
    exact (leafOK e (hTmT e he) (ziskSystem_pullOps accepts e.1 (List.mem_append_left _ hmain))
      ℓ hℓ).2
  -- no two writes among the leaves at one address and step
  have hndT : WriteKeys (T.flatMap Prod.snd) := by
    have hk := ziskSystem_memKeys (w := w) hpM accepts
    unfold WriteKeys at hk ⊢
    have := ((hMem.filter _).map leafKey).nodup_iff.1 hk
    rw [List.filter_append, List.map_append] at this
    exact this.sublist (List.sublist_append_left _ _)
  have hndTe : ∀ e ∈ T, WriteKeys e.2 := fun e he => hndT.sublist (sublist_flatMap_of_mem _ he)
  -- the ROM's trees: an initialization is a leaf, and so is a word of the RAM, an aligned store
  have romTree : ∀ e ∈ T, e.1 ∈ romPulls w → e.2 = [e.1] ∧
      ∃ d ∈ prog.data, ∃ wd ∈ d.words, e.1 = d.wordMsg wd := by
    intro e he hrom
    obtain ⟨-, -, h⟩ := List.mem_flatMap.1 hrom
    obtain ⟨d, hd, wd, hwd, hde⟩ := mem_dataMsgs.1 h
    refine ⟨?_, d, hd, wd, hwd, hde⟩
    obtain ⟨ha8, -, -, hreg'⟩ := rowWord_facts hprog hd hwd
    cases hr : d.rom
    · -- a word of the RAM: an aligned store of 8 bytes
      have hreg := hreg' hr
      simp only [RAM_ADDR, RAM_WINDOW_SIZE] at hreg
      have h0 : e.1[0]! = (MEMORY_STORE_OP : ZMod p) := by
        rw [hde, (DataRow.wordMsg_get d wd).1]; simp [DataRow.op, hr]
      refine aligned_store_leaf hp (htree e he) h0 (by rw [hde]; simp)
        (fun ℓ hℓ => (leafOK e he (.inr h0) ℓ hℓ).1) (hndTe e he) (k := wd.1 / 8) (by omega) ?_
      rw [hde, (DataRow.wordMsg_get d wd).2.1, ← Nat.cast_ofNat (R := ZMod p) (n := 8),
        ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha8)]
    · -- an initialization of the ROM's data: no op pushes it
      have h0 : e.1[0]! = (MEMORY_ROM_INIT_OP : ZMod p) := by
        rw [hde, (DataRow.wordMsg_get d wd).1]; simp [DataRow.op, hr]
      exact Tree.eq_leaf (htree e he)
        (by rw [h0]; exact small_ne (by decide) (by decide) (by decide))
        (by rw [h0]; exact small_ne (by decide) (by decide) (by decide))
  refine ⟨Tm, hTmf, fun e he => htree e (hTmT e he), hleafT,
    hndT.sublist ((List.filter_sublist).flatMap _), ?_, ?_⟩
  · -- every write of the memories is a leaf of a Main tree, or a word of the RAM's data
    intro x hx hxw
    have hxR : x ∈ ramAccesses w := by
      have hpM32 : M * 2 ^ 32 + 2 ^ 34 < p := by
        nlinarith
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with h | h
        · exact h
        · exact absurd hxw (by
            rw [((ziskSystem_inputs N M hN hM prog hprog hpM32 publics w accepts).1 x h).1]; simp)
      · exact absurd hxw (by rw [(ziskSystem_romReads accepts x hx).1]; simp)
    have hm : accessMsg (toBytes x) ∈ memMsgs w :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hxR))
    rcases List.mem_append.1 (hMem.subset hm) with h | h
    · obtain ⟨e, he, hxl⟩ := List.mem_flatMap.1 h
      by_cases hs : e.1[2]! = (MEMORY_INIT_STEP : ZMod p)
      · -- a tree of the ROM: the word itself
        have hrom : e.1 ∈ romPulls w := by
          rcases List.mem_append.1 (hTf.subset (List.mem_map_of_mem he)) with h' | h'
          · exact absurd hs (ziskSystem_mainStep hN hN_max hp accepts _ h')
          · exact h'
        obtain ⟨hL, d, hd, wd, hwd, hde⟩ := romTree e he hrom
        rw [hL, List.mem_singleton, hde] at hxl
        obtain ⟨-, -, ha, h3, hv⟩ :=
          dataWrite_fields hprog (hAll x hx).1 (hAll x hx).2 hd hwd hxl
        exact .inr ⟨h3, d, hd, wd, hwd, ha, hv⟩
      · exact .inl ⟨e, List.mem_filter.2 ⟨he, by simpa using hs⟩, hxl⟩
    · exact absurd (by rw [(accessMsg_get x).1, hxw]; rfl) (hG _ h)
  · -- every word of the RAM's data is written: the ROM pulls it, and only Mem holds it
    intro d hd hrd wd hwd
    obtain ⟨r, hr⟩ := ziskSystem_rom_instance N M hN hM prog hprog publics w accepts hinst
    have hpull : d.wordMsg wd ∈ romPulls w :=
      List.mem_flatMap.2 ⟨r, hr, mem_dataMsgs.2 ⟨d, hd, wd, hwd, rfl⟩⟩
    obtain ⟨e, he, he1⟩ := List.mem_map.1 (hTf.symm.subset (List.mem_append_right _ hpull))
    obtain ⟨hL, -⟩ := romTree e he (he1 ▸ hpull)
    have hm : e.1 ∈ memMsgs w :=
      hMem.symm.subset (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, by simp [hL]⟩))
    rw [he1] at hm
    rcases List.mem_append.1 hm with h | h
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      have hx' : x ∈ allAccesses w := List.mem_append_left _ hx
      obtain ⟨-, hxw, ha, hs, -⟩ :=
        dataWrite_fields hprog (hAll x hx').1 (hAll x hx').2 hd hwd hxe
      exact ⟨x, hx', hxw, ha, hs⟩
    · -- RomData does not store
      exfalso
      obtain ⟨inst, hinst, h⟩ := List.mem_flatMap.1 h
      obtain ⟨i, hi, he'⟩ := List.mem_map.1 h
      obtain ⟨hi, -⟩ := List.mem_filter.1 hi
      have hi' := List.mem_range.1 hi
      have hac := RomData.eval_bool (accepts.1 _ inst hinst) (x := RomData.addrChange)
        (by simp [romDataAir]) hi'
      simp only [RomData.addrChange,
        Air.eval_witness_cur _ _ (show i < (romDataAir M).N from hi')] at hac
      have e0 := congrArg (·[0]!) he'
      simp only [RomData.rowMsg, (DataRow.wordMsg_get d wd).1] at e0
      simp only [DataRow.op, hrd, Bool.false_eq_true, ↓reduceIte] at e0
      rcases hac with h | h <;> rw [h] at e0 <;> norm_num at e0
      · exact small_ne (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
          (by simpa [MEMORY_STORE_OP] using e0)
      · exact small_ne (a := 4) (b := 2) (by norm_num) (by norm_num) (by norm_num)
          (by simpa [MEMORY_STORE_OP] using e0)

/-- The accesses of the log are the memories' accesses, and hold all of those below step `2³⁹`. -/
lemma logAccesses_iff :
    (∀ x ∈ logAccesses w, x ∈ allAccesses w) ∧
      ∀ x ∈ allAccesses w, x.step < 2 ^ 39 → x.addr ≠ INPUT_INTERNAL_BASE_ADDR →
        x ∈ logAccesses w := by
  refine ⟨fun x hx => ?_, fun x hx hs hb => ?_⟩
  · rcases List.mem_append.1 hx with h | h
    · rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_filter.1 (List.mem_dedup.1 h)).1)
      · exact List.mem_append_right _ (List.mem_dedup.1 h)
    · exact List.mem_append_left _ (List.mem_append_left _ (mem_accesses_of_kept h))
  · rcases List.mem_append.1 hx with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨inst, hinst, hx⟩ := List.mem_flatMap.1 h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        obtain ⟨hi, hsel⟩ := List.mem_filter.1 hi
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨inst, hinst, List.mem_map.2 ⟨i,
          List.mem_filter.2 ⟨hi, decide_eq_true (⟨of_decide_eq_true hsel, hs⟩ : Mem.Kept inst i)⟩,
          rfl⟩⟩)
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_dedup.2 (List.mem_filter.2 ⟨h, by simpa using hb⟩)))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_dedup.2 h))

/-- **The log.** If the reads of InputData return the words of `input`, then, once every write is
below step `2³⁹`, the accesses of the log, sorted, are a log from `bootInit prog input`: the reads of
the inputs, sorted, then those of the ROM's region, sorted, then the RAM's accesses (by
`ziskSystem_memLog`). The three regions lie in that order. -/
theorem ziskSystem_bootLog (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment)
    {input : ℕ → ℕ}
    (hread : ∀ x ∈ inputAccesses w, x.addr ≠ INPUT_INTERNAL_BASE_ADDR →
      split (load8 (bootMem prog input) (8 * x.addr)) = x.value) :
    (∀ x ∈ allAccesses w, x.write = true → x.step < 2 ^ 39) →
      ∃ R : List (MemAccess (ZMod p × ZMod p)), (logAccesses w).Perm R ∧
        LogFrom (bootInit prog input) none R := by
  intro hwr
  have hb := internal_addrs
  have hib := input_internal_addrs
  have hpM38 : M * 2 ^ 38 + 2 ^ 40 < p := by
    nlinarith
  have hpM32 : M * 2 ^ 32 + 2 ^ 34 < p := by
    nlinarith
  have hAll := ziskSystem_accessBounds hpM accepts
  obtain ⟨hInpA, hInpV⟩ := ziskSystem_inputs N M hN hM prog hprog hpM32 publics w accepts
  -- a read of the ROM's region reads the word there, which the run starts with
  have hRdInit : ∀ x ∈ romDataReads w, x.write = false ∧ x.value = bootInit prog input x.addr ∧
      ROM_ADDR ≤ 8 * x.addr ∧ 8 * x.addr + 8 ≤ ROM_ADDR + ROM_SIZE := by
    intro x hx
    obtain ⟨hxw, d, hd, hrom, wd, hwd, ha, hv⟩ := ziskSystem_romReads accepts x hx
    obtain ⟨-, -, hreg, -⟩ := rowWord_facts hprog hd hwd
    have hreg := hreg hrom
    have hlow : ¬ INTERNAL_BASE_ADDR ≤ x.addr := by
      rw [hb.1]; simp only [ROM_ADDR, ROM_SIZE] at hreg; omega
    refine ⟨hxw, ?_, by omega, by omega⟩
    simp only [bootInit, hlow, ↓reduceIte, ha, hv]
    rw [load8_bootMem_data hprog
      (show (wd.1, wd.2) ∈ prog.dataWords from List.mem_flatMap.2 ⟨d, hd, hwd⟩)]
  -- the RAM's accesses, chained, are a log from zeros
  have mem_ram (inst : Instance (ZMod p)) (hinst : inst ∈ w.instances (memIndex (p := p) N M hN hM prog hprog))
      (i : ℕ) (hi : i < M) (hs : inst.witness 6 i = 1) : Mem.access inst i ∈ allAccesses w :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨inst, hinst,
      List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, by simpa using hs⟩, rfl⟩⟩))
  obtain ⟨orderMem, hpermMem, hlog⟩ := ziskSystem_memLog N M hN hM prog hprog hpM38 publics w
    accepts (fun inst hinst i hi hs => by
      have := (hAll _ (mem_ram inst hinst i hi hs)).1
      simp only [Mem.access] at this
      omega)
    (fun inst hinst i hi hs hw => by
      have := hwr _ (mem_ram inst hinst i hi hs) (by simp [Mem.access, hw])
      simpa [Mem.access] using this)
  have hramAddr (z : MemAccess (ZMod p × ZMod p))
      (hz : z ∈ orderMem.flatMap (Mem.keptAccesses M)) :
      INTERNAL_BASE_ADDR ≤ z.addr :=
    (ziskSystem_ramAccess hpM accepts z
      (mem_accesses_of_kept ((hpermMem.flatMap_right _).symm.subset hz))).1
  have hRlog : LogFrom (bootInit prog input) none (orderMem.flatMap (Mem.keptAccesses M)) :=
    hlog.congr_init fun z hz => by simp [bootInit, hramAddr z hz]
  -- the inputs' reads, sorted, are a log
  obtain ⟨S, hS, hSs⟩ := exists_sorted
    ((inputAccesses w).filter (·.addr ≠ INPUT_INTERNAL_BASE_ADDR)).dedup (List.nodup_dedup _)
    fun x hx y hy ha hs => by
      obtain ⟨hx', hxb⟩ := List.mem_filter.1 (List.mem_dedup.1 hx)
      have hy' := (List.mem_filter.1 (List.mem_dedup.1 hy)).1
      have hv := hInpV x hx' y hy' ha (by simpa using hxb)
      have hxw := (hInpA x hx').1
      have hyw := (hInpA y hy').1
      obtain ⟨xw, xa, xs, xv⟩ := x
      obtain ⟨yw, ya, ys, yv⟩ := y
      simp only at hxw hyw ha hs hv
      rw [hxw, hyw, ha, hs, hv]
  have hSlog : LogFrom (bootInit prog input) none S := logFrom_of_reads hSs fun z hz => by
    obtain ⟨hz', hzb⟩ := List.mem_filter.1 (List.mem_dedup.1 (hS.symm.subset hz))
    obtain ⟨hzw, -, hza, -⟩ := hInpA z hz'
    have hlow : ¬ INTERNAL_BASE_ADDR ≤ z.addr := by rw [hb.1, hib.2] at *; omega
    exact ⟨hzw, by
      simp only [bootInit, hlow, ↓reduceIte]; exact (hread z hz' (by simpa using hzb)).symm⟩
  -- the reads of the ROM's region, sorted, are a log
  obtain ⟨S', hS', hS's⟩ := exists_sorted (romDataReads w).dedup (List.nodup_dedup _)
    fun x hx y hy ha hs => by
      obtain ⟨hxw, hxv, -⟩ := hRdInit x (List.mem_dedup.1 hx)
      obtain ⟨hyw, hyv, -⟩ := hRdInit y (List.mem_dedup.1 hy)
      obtain ⟨xw, xa, xs, xv⟩ := x
      obtain ⟨yw, ya, ys, yv⟩ := y
      simp only at hxw hyw ha hs hxv hyv
      rw [hxw, hyw, hxv, hyv, ha, hs]
  have hS'log : LogFrom (bootInit prog input) none S' := logFrom_of_reads hS's fun z hz => by
    obtain ⟨hzw, hzv, -⟩ := hRdInit z (List.mem_dedup.1 (hS'.symm.subset hz))
    exact ⟨hzw, hzv⟩
  refine ⟨S ++ (S' ++ orderMem.flatMap (Mem.keptAccesses M)), ?_, ?_⟩
  · unfold logAccesses
    rw [List.append_assoc]
    exact hS.append (hS'.append (hpermMem.flatMap_right _))
  -- the regions in order: the inputs, the ROM's data, the RAM
  have hrest : LogFrom (bootInit prog input) none (S' ++ orderMem.flatMap (Mem.keptAccesses M)) := by
    rw [logFrom_append]
    refine ⟨hS'log, ?_⟩
    cases hl : S'.getLast? with
    | none => simpa using hRlog
    | some x =>
      simp only [Option.some_or]
      obtain ⟨-, -, -, hx8⟩ := hRdInit x (List.mem_dedup.1 (hS'.symm.subset
        (List.mem_of_getLast? hl)))
      exact hRlog.after fun z hz => by
        have := hramAddr z hz
        rw [hb.1] at this; simp only [ROM_ADDR, ROM_SIZE] at hx8; omega
  rw [logFrom_append]
  refine ⟨hSlog, ?_⟩
  cases hl : S.getLast? with
  | none => simpa using hrest
  | some x =>
    simp only [Option.some_or]
    have hx := (List.mem_filter.1 (List.mem_dedup.1 (hS.symm.subset (List.mem_of_getLast? hl)))).1
    have hxa := (hInpA x hx).2.2.1
    exact hrest.after fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨-, -, hz8, -⟩ := hRdInit z (List.mem_dedup.1 (hS'.symm.subset hz))
        rw [hib.2] at hxa; simp only [ROM_ADDR] at hz8; omega
      · have := hramAddr z hz
        rw [hib.2] at hxa; rw [hb.1] at this; omega

end

/-! ## What an Accepted Proof Shows -/

/-- **What an accepted proof shows.** If the verifier holding the commitment of a valid program's
ROM (`Program.romCommitment`) accepts the ZisK system,
with public inputs `publics`, `0 < N ≤ MAX_STEPS` rows per Main instance and `0 < M` per Mem,
InputData and RomData instance, over a field with `M · 2³⁹ + 2⁴⁰ < p`, then there are an input, in
bytes, and free values, such that the run of the program on them, from `BOOT_ADDR` with `c = 0`, is
at `END_PC_ADDR` with `c = 0` after `n ≤ MAX_STEPS` steps; none of them fails: it runs no `HALT`, nor
runs where the program has no instruction, nor makes a computed jump from a result of `2³²` or more;
every `PUBOUT` on the way writes, to an index below `NUM_PUBLIC_OUTPUTS`, the public output of that index; and every
public output is written, at some step before `n`. This holds however many segments the prover
used.

The system is the same for every program (`ziskSystem_system`); the commitment, made once per
program in preprocessing, is the program's. Both the program and the commitment are assumed to be correct.
The verifier checks that the proof opens the commitment. -/
theorem ziskSystem_run (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (hN_max : N ≤ MAX_STEPS)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p)  (prog : Program) (hprog : prog.Valid) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ input : ℕ → ℕ, (∀ a, input a < 256) ∧ ∃ free : ℕ → ℕ × ℕ, ∃ n ≤ MAX_STEPS,
      (State.run prog input free n).pc = END_PC_ADDR ∧
      (State.run prog input free n).c = 0 ∧
      NoFail n prog input free ∧ OutputsAgree n prog input free (publicOutput publics) ∧
      ∀ i < NUM_PUBLIC_OUTPUTS, ∃ k < n,
        WritesOutput prog input free k i (publicOutput publics i) := by
  have hp : 2 ^ 40 < p := lt_of_le_of_lt (Nat.le_add_left _ _) hpM
  have hb := internal_addrs
  -- the rows of the run, the input, and the trees of Main's accesses
  obtain ⟨m, I, hm, rows, hT, hImem, hIof, hnodup, hperm, hlast⟩ :=
    ziskSystem_rows hN hN_max hp accepts
  -- the registers
  obtain ⟨val, hval1, hregs⟩ :=
    ziskSystem_regs hp accepts hm hperm rows.spec rows.initStep hlast hT
  have hlt : ∀ inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog), (inst.airval 1).val < m :=
    fun inst hinst => (hIof inst hinst).1
  have huniqI : ∀ inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog), inst = I (inst.airval 1).val :=
    fun inst hinst => (hIof inst hinst).2
  obtain ⟨input, hin, hread⟩ := ziskSystem_input hpM accepts
  obtain ⟨T, hTf, htree, hleaf, hnd, hTw, hramData⟩ :=
    ziskSystem_trees hN hN_max hpM accepts (hImem 0 hm)
  -- the trees: one per access of a row
  have hTrow : ∀ e ∈ T, ∃ s < m, ∃ j < N, ∃ y ∈ rowAccessesW (I s) j,
      e.1 = accessMsgW y.1 y.2 := by
    intro e he
    have := hTf.subset (List.mem_map_of_mem (f := Prod.fst) he)
    obtain ⟨inst, hinst, hm'⟩ := List.mem_flatMap.1 this
    obtain ⟨j, hj, hm'⟩ := List.mem_flatMap.1 hm'
    obtain ⟨y, hy, e'⟩ := List.mem_map.1 hm'
    exact ⟨_, hlt inst hinst, j, List.mem_range.1 hj, y, huniqI inst hinst ▸ hy, e'.symm⟩
  have hrowT : ∀ s < m, ∀ j < N, ∀ y ∈ rowAccessesW (I s) j,
      ∃ Lt, (accessMsgW y.1 y.2, Lt) ∈ T := by
    intro s hs j hj y hy
    have : accessMsgW y.1 y.2 ∈ mainMsgs w := List.mem_flatMap.2 ⟨I s, hImem s hs,
      List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨y, hy, rfl⟩⟩⟩
    obtain ⟨e, he, e1⟩ := List.mem_map.1 (hTf.symm.subset this)
    exact ⟨e.2, by rw [← e1]; exact he⟩
  -- the writes of the memories: Main's stores, and the program's read-write data, which the run
  -- starts with
  have hwrites : ∀ x ∈ allAccesses w, x.write = true → (∃ e ∈ T, accessMsg (toBytes x) ∈ e.2) ∨
      (x.step = MEMORY_INIT_STEP ∧ x.value = split (load8 (bootMem prog input) (8 * x.addr))) := by
    intro x hx hxw
    rcases hTw x hx hxw with h | ⟨hs, d, hd, wd, hwd, ha, hv⟩
    · exact .inl h
    · refine .inr ⟨hs, ?_⟩
      rw [ha, load8_bootMem_data hprog
        (show (wd.1, wd.2) ∈ prog.dataWords from List.mem_flatMap.2 ⟨d, hd, hwd⟩)]
      exact hv
  -- a word of the RAM no write at `MEMORY_INIT_STEP` writes holds no data
  have hinitKeep : ∀ a, (∀ x ∈ allAccesses w, x.write = true → x.addr = a →
      x.step ≠ MEMORY_INIT_STEP) → bootInit (p := p) prog input a =
        split (load8 (bootMem prog input) (8 * a)) := by
    intro a hno
    by_cases ha : INTERNAL_BASE_ADDR ≤ a
    · have hra : RAM_ADDR ≤ 8 * a := by rw [hb.1] at ha; simp only [RAM_ADDR]; omega
      rw [load8_bootMem_noData hprog (by omega)
        (by simp only [INPUT_ADDR, INPUT_WINDOW_SIZE, RAM_ADDR] at hra ⊢; omega) fun v hv => ?_]
      · simp [bootInit, ha, split]
      · -- a word of the RAM's data there: a write at `MEMORY_INIT_STEP` writes it
        obtain ⟨d, hd, hwd, -, -, hrom, -⟩ := dataWord_facts hprog hv
        have hd' : d.rom = false := by
          cases hr : d.rom
          · rfl
          · have := hrom hr; simp only [ROM_ADDR, ROM_SIZE, RAM_ADDR] at this hra; omega
        obtain ⟨x, hx, hxw, hxa, hxs⟩ := hramData d hd hd' _ hwd
        exact hno x hx hxw (by simp only at hxa; omega) hxs
    · simp [bootInit, ha]
  obtain ⟨hAM, hMA⟩ := logAccesses_iff (w := w)
  -- the accesses at the free input's word: InputData's reads, of 64-bit values
  have hfreeR : ∀ x ∈ allAccesses w, x.addr = INPUT_INTERNAL_BASE_ADDR →
      x.write = false ∧ x.value.1.val < 2 ^ 32 ∧ x.value.2.val < 2 ^ 32 := by
    have hpM32 : M * 2 ^ 32 + 2 ^ 34 < p := by nlinarith
    have hib := input_internal_addrs
    intro x hx hxb
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with h | h
      · have := (ziskSystem_ramAccess hpM accepts x h).1
        rw [hb.1] at this; rw [hib.1] at hxb; omega
      · obtain ⟨hw, -, -, h0, h1⟩ := (ziskSystem_inputs N M hN hM prog hprog hpM32 publics w accepts).1 x h
        exact ⟨hw, h0, h1⟩
    · obtain ⟨-, d, hd, hrom, wd, hwd, ha, -⟩ := ziskSystem_romReads accepts x hx
      obtain ⟨-, -, hreg, -⟩ := rowWord_facts hprog hd hwd
      have := hreg hrom
      simp only [ROM_ADDR, ROM_SIZE] at this
      rw [hib.1] at hxb; omega
  obtain ⟨hrows, hpc, hc⟩ := run_of_rows (input := input) rows hprog hN hm hT hp hin
    (ziskSystem_accessBounds hpM accepts) hAM hMA hfreeR (bootInit prog input)
    (ziskSystem_bootLog hpM accepts hread)
    (ziskSystem_bootRow hN hN_max accepts (I 0) (hImem 0 hm) (rows.seg 0 hm))
    htree hTrow hrowT (hTf.nodup_iff.2 hnodup) hleaf hnd hwrites hinitKeep hval1 hregs
  -- the state of step `t`, as row `t` reads it
  have hσ (t : ℕ) (ht : t < m * N) : State.run prog input (rowFree N I) (t) =
      ⟨(State.run prog input (rowFree N I) t).pc,
        limbs (prevCVal (I (t / N)) (t % N) 0) (prevCVal (I (t / N)) (t % N) 1),
        (State.run prog input (rowFree N I) t).mem,
        (State.run prog input (rowFree N I) t).regs⟩ := by
    obtain ⟨⟨-, -, -, hc, -⟩, -⟩ := hrows t ht
    ext <;> simp [hc]
  -- the instruction of step `t` is the one row `t` runs
  have hat (t : ℕ) (ht : t < m * N) : prog.at (State.run prog input (rowFree N I) t).pc =
      prog.at (pcVal (I (t / N)) (t % N)) := by
    obtain ⟨⟨⟨hpc, h0, h1⟩, -⟩, -⟩ := hrows t ht
    rw [hpc, hprog.at_intCast h0 h1]
  refine ⟨input, hin, rowFree N I, m * N, hT, hpc, hc, ?_, ?_, ?_⟩
  · -- no step fails: no row runs a `HALT`, the fallback's too, and every byte a row
    -- accesses is one a memory holds
    intro t ht hfail
    obtain ⟨hs, hl⟩ := hrows t ht
    have hspec := rows.spec (t / N) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht))
    unfold State.Fails State.Halts State.AccessFault State.WriteFault at hfail
    rw [hat t ht] at hfail
    -- the row's accesses, through their trees
    have hj : t % N < N := Nat.mod_lt _ hN
    obtain ⟨-, -, -, -, -, hA, -, ha0, -⟩ := rows_step rows hN ht hs hl
    have hbytes (y : MemAccess (ZMod p × ZMod p) × ZMod p)
        (hy : y ∈ rowAccessesW (I (t / N)) (t % N)) : y.1.addr < 2 ^ 33 ∧
          (y.2.val = 1 ∨ y.2.val = 2 ∨ y.2.val = 4 ∨ y.2.val = 8) ∧
          ∀ k < y.2.val, ∃ z ∈ allAccesses w, ∃ i < 8, y.1.addr + k = 8 * z.addr + i ∧
            (y.1.write = true → z.write = true) := by
      obtain ⟨Lt, hLt⟩ := hrowT _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)) _ hj y hy
      exact bytes_of_tree hp (fun x hx => (ziskSystem_accessBounds hpM accepts x hx).1)
        (htree _ hLt) (hleaf _ hLt) (rowAccessesW_addr_lt hy)
    rcases hfail with h | ⟨e, he, i, hi, hreg⟩ | ⟨e, he, i, hi, hram⟩
    · rw [hspec.noHalt (t % N) (Nat.mod_lt _ hN)] at h
      exact absurd h (by decide)
    · -- an access outside the regions: each of its bytes is a byte of a memory's word
      obtain ⟨y, hy, ea, ew⟩ := rowAccess_of_access (hspec.reads _ hj) (hat t ht) hA ha0
        (fun y hy => (hbytes y hy).1) (by rw [hat t ht]; exact he)
      obtain ⟨z, hz, i', hi', ez, -⟩ := (hbytes y hy).2.2 i (by rw [ew]; exact hi)
      exact hreg (by rw [← ea, ez]; exact (ziskSystem_accessRegions hpM accepts z hz i' hi').1)
    · -- a write outside the RAM: each of its bytes is a byte of a word a memory writes
      obtain ⟨y, hy, hyw, ea, ew⟩ := rowWrite_of_write (hspec.reads _ hj) (hat t ht) hA ha0
        (fun y hy => (hbytes y hy).1) (by rw [hat t ht]; exact he)
      obtain ⟨z, hz, i', hi', ez, hzw⟩ := (hbytes y hy).2.2 i (by rw [ew]; exact hi)
      exact hram (by
        rw [← ea, ez]; exact (ziskSystem_accessRegions hpM accepts z hz i' hi').2 (hzw hyw))
  · -- every step writes only the public outputs the public inputs hold
    intro t ht
    obtain ⟨hs, hl⟩ := hrows t ht
    obtain ⟨-, -, -, -, out, -⟩ := rows_step rows hN ht hs hl
    rw [hσ t ht]
    exact out
  · -- every public output is written, by the row that pulls it
    intro i hi
    obtain ⟨inst, hinst, j, hj, hext, hop, ha, hb⟩ :=
      ziskSystem_outputs_pulled N M hN hM prog hprog publics w accepts i hi
    have hs := hlt inst hinst
    have e := huniqI inst hinst
    set s := (inst.airval 1).val with hsdef
    obtain ⟨e1, e2⟩ := div_mod_of_lt (s := s) hj
    have hk : s * N + j < m * N :=
      calc s * N + j < s * N + N := by omega
        _ = (s + 1) * N := by ring
        _ ≤ m * N := Nat.mul_le_mul_right N hs
    refine ⟨s * N + j, hk, _, rfl, ?_⟩
    obtain ⟨hst, hl⟩ := hrows _ hk
    obtain ⟨-, -, -, -, -, hA', hB', -, -⟩ := rows_step rows hN hk hst hl
    have hpcσ := hat _ hk
    simp only [e1, e2] at hA' hB' hpcσ
    rw [← e] at hA' hB' hpcσ
    rw [hpcσ]
    -- the row runs a `PUBOUT`, external
    obtain ⟨hv, hE, hO, -⟩ := (e ▸ rows.spec s hs : MainSpec N prog publics inst).reads j hj
    have hext' : (prog.at (pcVal inst j)).external = true := by
      by_contra h
      simp only [Bool.not_eq_true] at h
      rw [hE, h] at hext
      simp at hext
    have hop' : (prog.at (pcVal inst j)).op = OP_PUBOUT := by
      have hmod := mem_supportedOps_of_instructionOps (hv.external hext')
      have : (prog.at (pcVal inst j)).op < 2 ^ 8 := lt_of_mem_supportedOps hmod
      rw [hO, Instr.romOp_of_mem (hv.external hext')] at hop
      exact natCast_inj (by omega) (by simp [OP_PUBOUT]; omega) hop
    refine ⟨hext', hop', ?_, ?_⟩
    · rw [← hA', ha]
    · rw [← hA', ← hB', hb]

end Zisk

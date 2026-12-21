import Zisk.MemoryBus
import PilLean.Arguments.Links

/-!
# The Registers

Main keeps its registers `r1` to `r39` on the memory bus. Every access to a register
is a *link* (`PilLean.Link`): at its step it pulls the register holding what it leaves, and pushes
the register holding, at the step of the access before as the row claims it, what it found; a range
check makes that step strictly earlier. At the end of a segment, the flush pushes every register's
last access, and, but in the last segment, pulls it again at the flush's step: a link that changes
nothing, which the next segment's first access to the register follows on from. The global terms
pull every register holding 0 at step 0, and the last segment's flush pushes are where the
registers end.

The points balance (`ziskSystem_regPerm`), so the links of each register form one chain, in order
of their steps (`PilLean.keyed_chains`): every access finds what the register holds at its step,
the last value written to it, or 0. Row by row (`ziskSystem_regs`): a read of row `t` returns what
the register holds at step `4t + 1`, and after the row, at step `4t + 5`, a register holds what the
row stored to it, if it did, and what it held before otherwise.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

open Main

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

namespace Main

/-- The message of the register `R` holding `pt.2` at step `pt.1`. -/
def pointMsg (R : ℕ) (pt : ℕ × (ZMod p × ZMod p)) : Array (ZMod p) :=
  regPoint (R : ZMod p) (pt.1 : ZMod p) pt.2.1 pt.2.2

/-- The read of `a` from a register on row `j`, as a link with its register. -/
def aLink (inst : Instance (ZMod p)) (j : ℕ) : ℕ × Link (ZMod p × ZMod p) :=
  ((aOffsetVal inst j).val, ⟨memStepVal inst j 0, (aRegPrevVal inst j).val,
    (aVal inst j 0, aVal inst j 1), (aVal inst j 0, aVal inst j 1)⟩)

/-- The read of `b` from a register on row `j`, as a link with its register. -/
def bLink (inst : Instance (ZMod p)) (j : ℕ) : ℕ × Link (ZMod p × ZMod p) :=
  ((bOffsetVal inst j).val, ⟨memStepVal inst j 1, (bRegPrevVal inst j).val,
    (bVal inst j 0, bVal inst j 1), (bVal inst j 0, bVal inst j 1)⟩)

/-- The store to a register on row `j`, as a link with its register. -/
def sLink (inst : Instance (ZMod p)) (j : ℕ) : ℕ × Link (ZMod p × ZMod p) :=
  ((storeOffsetVal inst j).val, ⟨memStepVal inst j 2, (storeRegPrevVal inst j).val,
    (storeRegPrevValueVal inst j 0, storeRegPrevValueVal inst j 1),
    (storeValueVal inst j 0, storeValueVal inst j 1)⟩)

/-- The accesses of row `j` to its registers, as links, each with its register. -/
def rowLinks (inst : Instance (ZMod p)) (j : ℕ) : List (ℕ × Link (ZMod p × ZMod p)) :=
  (if aSrcRegVal inst j = 1 then [aLink inst j] else []) ++
  (if bSrcRegVal inst j = 1 then [bLink inst j] else []) ++
  (if storeRegVal inst j = 1 then [sLink inst j] else [])

/-- The last value of the register `r + 1` in the segment, `last_reg_value[r]`. -/
def lastValue (inst : Instance (ZMod p)) (r : ℕ) : ZMod p × ZMod p :=
  (inst.airval (8 + 3 * r), inst.airval (9 + 3 * r))

/-- The flush of a segment but the last, as links. -/
def flushLinks (N : ℕ) (inst : Instance (ZMod p)) : List (ℕ × Link (ZMod p × ZMod p)) :=
  if inst.airval 0 = 1 then [] else
    (List.range 39).map fun r => (r + 1, ⟨flushStepVal N inst, (inst.airval (10 + 3 * r)).val,
      lastValue inst r, lastValue inst r⟩)

/-- The flush's pushes, as points. -/
def flushPoints (inst : Instance (ZMod p)) : List (ℕ × (ℕ × (ZMod p × ZMod p))) :=
  (List.range 39).map fun r => (r + 1, ((inst.airval (10 + 3 * r)).val, lastValue inst r))

/-- The links of a segment: its rows' accesses to registers, then its flush, but in the last
segment. -/
def instLinks (N : ℕ) (inst : Instance (ZMod p)) : List (ℕ × Link (ZMod p × ZMod p)) :=
  (List.range N).flatMap (rowLinks inst) ++ flushLinks N inst

omit [Fact (2 ^ 36 < p)] in
/-- What a segment pulls of its registers are its links' points. -/
lemma regPulls_eq (N : ℕ) (inst : Instance (ZMod p)) :
    regPulls N inst = (instLinks N inst).map fun x => pointMsg x.1 x.2.pull := by
  rw [regPulls, instLinks, List.map_append, List.map_flatMap]
  congr 1
  · refine List.flatMap_congr fun i _ => ?_
    simp only [rowRegPulls, rowLinks]
    split_ifs <;> simp [pointMsg, Link.pull, aLink, bLink, sLink]
  · simp only [flushReloads, flushLinks]
    split_ifs <;> simp [pointMsg, Link.pull, lastValue, regPoint]

omit [Fact (2 ^ 36 < p)] in
/-- What a segment pushes of its registers are its links' previous points, then, in the last
segment, where its registers end. -/
lemma regPushes_eq (N : ℕ) (inst : Instance (ZMod p)) :
    regPushes N inst = (instLinks N inst).map (fun x => pointMsg x.1 x.2.push) ++
      if inst.airval 0 = 1 then (flushPoints inst).map fun x => pointMsg x.1 x.2 else [] := by
  rw [regPushes, instLinks, List.map_append, List.map_flatMap, List.append_assoc]
  congr 1
  · refine List.flatMap_congr fun i _ => ?_
    simp only [rowRegPushes, rowLinks]
    split_ifs <;> simp [pointMsg, Link.push, aLink, bLink, sLink]
  · simp only [flushPushes, flushLinks, flushPoints]
    split_ifs <;> simp [pointMsg, Link.push, lastValue, regPoint]

/-- The links of the segments `I 0, …, I (m - 1)`. -/
def allLinks (N m : ℕ) (I : ℕ → Instance (ZMod p)) : List (ℕ × Link (ZMod p × ZMod p)) :=
  (List.range m).flatMap fun s => instLinks N (I s)

omit [Fact (2 ^ 36 < p)] in
/-- The links of the segments are those of their rows and of their flushes. -/
lemma mem_allLinks {N m : ℕ} {I : ℕ → Instance (ZMod p)} {x : ℕ × Link (ZMod p × ZMod p)} :
    x ∈ allLinks N m I ↔
      ∃ s < m, (∃ j < N, x ∈ rowLinks (I s) j) ∨ x ∈ flushLinks N (I s) := by
  simp [allLinks, instLinks]

omit [Fact (2 ^ 36 < p)] in
/-- The links of a row: the reads of `a` and `b` and the store, those it makes. -/
lemma mem_rowLinks {inst : Instance (ZMod p)} {j : ℕ} {x : ℕ × Link (ZMod p × ZMod p)} :
    x ∈ rowLinks inst j ↔ (aSrcRegVal inst j = 1 ∧ x = aLink inst j) ∨
      (bSrcRegVal inst j = 1 ∧ x = bLink inst j) ∨
      (storeRegVal inst j = 1 ∧ x = sLink inst j) := by
  simp only [rowLinks, List.mem_append]
  split_ifs <;> simp_all [or_assoc]

omit [Fact (2 ^ 36 < p)] in
/-- The links of a flush: none in the last segment, and in the others every register `r + 1`,
reloaded with its last value. -/
lemma mem_flushLinks {N : ℕ} {inst : Instance (ZMod p)} {x : ℕ × Link (ZMod p × ZMod p)} :
    x ∈ flushLinks N inst ↔ inst.airval 0 ≠ 1 ∧ ∃ r < 39,
      x = (r + 1, ⟨flushStepVal N inst, (inst.airval (10 + 3 * r)).val, lastValue inst r,
        lastValue inst r⟩) := by
  simp only [flushLinks]
  split_ifs with h <;> simp [h, eq_comm]

end Main

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- Row `j` of segment `s` is row `s · N + j` of the run. -/
lemma div_mod_of_lt {N s j : ℕ} (hj : j < N) : (s * N + j) / N = s ∧ (s * N + j) % N = j := by
  have hN : 0 < N := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hj, add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

omit [Fact (2 ^ 36 < p)] in
/-- A row that reads the ROM accesses only the registers `r1` to `r39`. -/
lemma regKeys {prog : Program} {inst : Instance (ZMod p)} {j : ℕ} (hr : RowReads prog inst j)
    (hp : 2 ^ 32 < p) :
    (aSrcRegVal inst j = 1 → 1 ≤ (aOffsetVal inst j).val ∧ (aOffsetVal inst j).val ≤ 39) ∧
    (bSrcRegVal inst j = 1 → 1 ≤ (bOffsetVal inst j).val ∧ (bOffsetVal inst j).val ≤ 39) ∧
    (storeRegVal inst j = 1 →
      1 ≤ (storeOffsetVal inst j).val ∧ (storeOffsetVal inst j).val ≤ 39) := by
  obtain ⟨hv, -, -, -, -, -, hA, hB, hS, -, -, -, -, hAR, hBR, hSR, -⟩ := hr
  have flag {f : Bool} {x : ZMod p} (hx : x = 1) (e : x = (f.toNat : ZMod p)) : f = true := by
    cases f
    · rw [e] at hx; simp at hx
    · rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨hI, -, h1, h2⟩ := hv.aReg (flag h hAR)
    simp only [hA, Instr.aOffset0, hI, Bool.false_eq_true, ite_false]
    rw [val_natCast_of_lt (by omega)]
    exact ⟨h1, h2⟩
  · obtain ⟨hI, -, hi, h1, h2⟩ := hv.bReg (flag h hBR)
    simp only [hB, Instr.bOffset0, hi, hI, Bool.false_eq_true, ite_false, Int.cast_natCast]
    rw [val_natCast_of_lt (by omega)]
    exact ⟨h1, h2⟩
  · obtain ⟨-, hi, h1, h2⟩ := hv.storeRegKind (flag h hSR)
    rw [hS, Instr.storeOffset0, ite_eq_right (by simp [hi]), Int.cast_natCast,
      val_natCast_of_lt (by omega)]
    exact ⟨h1, h2⟩

/-- A register's point, read back from its message: the register, the step and the value. -/
def decodePoint (a : Array (ZMod p)) : ℕ × (ℕ × (ZMod p × ZMod p)) :=
  (a[1]!.val, (a[2]!.val, (a[4]!, a[5]!)))

omit [Fact (2 ^ 36 < p)] in
/-- A point whose register and step are below `p` is read back from its message. -/
lemma decodePoint_pointMsg {R : ℕ} {pt : ℕ × (ZMod p × ZMod p)} (hR : R < p) (hs : pt.1 < p) :
    decodePoint (pointMsg R pt) = (R, pt) := by
  simp [decodePoint, pointMsg, regPoint, val_natCast_of_lt hR, val_natCast_of_lt hs]

section
variable {N M : ℕ} {hN : 0 < N} {hM : 0 < M} {prog : Program} {hprog : prog.Valid}
  {publics : ℕ → ZMod p} {w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)}

/-- **The registers' points, as messages.** The global terms' initial points and every link's own
point are, up to order, every link's previous point and where the registers end, in the last
segment, when the Main segments are `I 0, …, I (m - 1)`. -/
lemma ziskSystem_pointPerm
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment)
    {m : ℕ} {I : ℕ → Instance (ZMod p)} (hm : 0 < m)
    (hperm : (w.instances (mainIndex (p := p) N M hN hM prog hprog)).Perm ((List.range m).map I))
    (hlast : ∀ s < m, (I s).airval 0 = if s + 1 = m then 1 else 0) :
    ((List.range 39).map (fun r => pointMsg (r + 1) (0, (0, 0))) ++
        (allLinks N m I).map fun x : ℕ × Link (ZMod p × ZMod p) => pointMsg x.1 x.2.pull).Perm
      ((allLinks N m I).map (fun x : ℕ × Link (ZMod p × ZMod p) => pointMsg x.1 x.2.push) ++
        (flushPoints (I (m - 1))).map fun x : ℕ × (ℕ × (ZMod p × ZMod p)) =>
          pointMsg x.1 x.2) := by
  have h := ziskSystem_regPerm accepts
  -- the initial points
  have hinit : Main.regInitMsgs (p := p) =
      (List.range 39).map fun r => pointMsg (r + 1) (0, (0, 0)) := by
    simp [Main.regInitMsgs, pointMsg]
  -- Main's pulls: its links' own points
  have hpull : (mainRegPulls w).Perm ((allLinks N m I).map fun x => pointMsg x.1 x.2.pull) := by
    refine (hperm.flatMap_right _).trans (List.Perm.of_eq ?_)
    simp [allLinks, List.flatMap_map, List.map_flatMap, regPulls_eq]
  -- Main's pushes: its links' previous points, and where the last segment ends
  have hpush : (mainRegPushes w).Perm ((allLinks N m I).map (fun x => pointMsg x.1 x.2.push) ++
      (flushPoints (I (m - 1))).map fun x => pointMsg x.1 x.2) := by
    refine (hperm.flatMap_right _).trans ?_
    simp only [List.flatMap_map, regPushes_eq]
    refine (flatMap_append_perm _ _ _).trans (List.Perm.of_eq ?_)
    congr 1
    · simp [allLinks, List.map_flatMap]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_eq_nil_iff.2 fun s hs => by
        have hs := List.mem_range.1 hs
        simp [hlast s (by omega), show s ≠ k by omega]]
      simp [hlast k (by omega)]
  rw [hinit] at h
  exact ((List.Perm.append_left _ hpull).symm.trans h).trans hpush

/-- Row `t` of the run, row `t % N` of segment `t / N`, keeps its registers in `val`: a read of
`a` or of `b` from a register returns what it holds at step `4t + 1`; and after the row, at step
`4t + 5`, a register holds what the row stored to it, if it did, and what it held at `4t + 1`
otherwise. -/
def RegsRow (N : ℕ) (I : ℕ → Instance (ZMod p)) (val : ℕ → ℕ → ZMod p × ZMod p) (t : ℕ) :
    Prop :=
  (aSrcRegVal (I (t / N)) (t % N) = 1 →
    (aVal (I (t / N)) (t % N) 0, aVal (I (t / N)) (t % N) 1) =
      val (aOffsetVal (I (t / N)) (t % N)).val (4 * t + 1)) ∧
  (bSrcRegVal (I (t / N)) (t % N) = 1 →
    (bVal (I (t / N)) (t % N) 0, bVal (I (t / N)) (t % N) 1) =
      val (bOffsetVal (I (t / N)) (t % N)).val (4 * t + 1)) ∧
  ∀ R, val R (4 * t + 5) =
    if storeRegVal (I (t / N)) (t % N) = 1 ∧ R = (storeOffsetVal (I (t / N)) (t % N)).val then
      (storeValueVal (I (t / N)) (t % N) 0, storeValueVal (I (t / N)) (t % N) 1)
    else val R (4 * t + 1)

/-- **The registers of an accepted proof.** When the Main segments are `I 0, …, I (m - 1)`, in
order, there are values `val R s` of every register `R` at every step `s`: 0 at step 1, before the
first row; and every row reads and writes them (`RegsRow`). -/
theorem ziskSystem_regs (hp : 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment)
    {m : ℕ} {I : ℕ → Instance (ZMod p)} (hm : 0 < m)
    (hperm : (w.instances (mainIndex (p := p) N M hN hM prog hprog)).Perm ((List.range m).map I))
    (hspec : ∀ s < m, MainSpec N prog publics (I s))
    (hinit : ∀ s < m, ((I s).airval 125).val = s * N)
    (hlast : ∀ s < m, (I s).airval 0 = if s + 1 = m then 1 else 0)
    (hT : m * N ≤ MAX_STEPS) :
    ∃ val : ℕ → ℕ → ZMod p × ZMod p, (∀ R, val R 1 = (0, 0)) ∧
      ∀ t < m * N, RegsRow N I val t := by
  have hMAX : m * N ≤ 2 ^ 36 := by simpa [MAX_STEPS, MAX_STEP_BITS] using hT
  set L := allLinks N m I with hL
  -- the steps of the rows and of the flushes
  have hms (s : ℕ) (hs : s < m) (j k : ℕ) :
      memStepVal (I s) j k = 1 + 4 * (s * N + j) + k := by
    simp [memStepVal, hinit s hs]
  have hfs (s : ℕ) (hs : s < m) : flushStepVal N (I s) = 4 * (s * N + N) := by
    simp [flushStepVal, hinit s hs]
  have hrow (s : ℕ) (hs : s < m) (j : ℕ) (hj : j < N) : s * N + j < m * N := by
    have := Nat.mul_le_mul_right N (show s + 1 ≤ m by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  -- every link: its register, one of `r1` to `r39`; its step, at most `4mN`; its previous step,
  -- below `p`; and a range check behind it
  have hlink : ∀ x ∈ L, 1 ≤ x.1 ∧ x.1 ≤ 39 ∧ x.2.step ≤ 4 * (m * N) ∧ x.2.prev < p ∧
      ∃ d < 2 ^ 24, (x.2.step : ZMod p) = ((x.2.prev + d + 1 : ℕ) : ZMod p) := by
    intro x hx
    obtain ⟨s, hs, ⟨j, hj, hx⟩ | hx⟩ := mem_allLinks.1 hx
    · have hsj := hrow s hs j hj
      obtain ⟨kA, kB, kS⟩ := regKeys ((hspec s hs).reads j hj) (by omega)
      obtain ⟨bA, bB, bS⟩ := (hspec s hs).regBefore j hj
      have back {F : ZMod p} {k : ℕ} (h : Before (memStepVal (I s) j k : ZMod p) F) :
          ∃ d < 2 ^ 24, (memStepVal (I s) j k : ZMod p) = ((F.val + d + 1 : ℕ) : ZMod p) := by
        obtain ⟨d, hd, e⟩ := h
        exact ⟨d, hd, by rw [e]; push_cast; rw [ZMod.natCast_zmod_val]⟩
      rcases mem_rowLinks.1 hx with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      · obtain ⟨k1, k2⟩ := kA h
        exact ⟨k1, k2, by simp only [aLink, hms s hs]; omega, ZMod.val_lt _, back (bA h)⟩
      · obtain ⟨k1, k2⟩ := kB h
        exact ⟨k1, k2, by simp only [bLink, hms s hs]; omega, ZMod.val_lt _, back (bB h)⟩
      · obtain ⟨k1, k2⟩ := kS h
        exact ⟨k1, k2, by simp only [sLink, hms s hs]; omega, ZMod.val_lt _, back (bS h)⟩
    · obtain ⟨-, r, hr, rfl⟩ := mem_flushLinks.1 hx
      obtain ⟨d, hd, e⟩ := (hspec s hs).flushBefore r hr
      have := Nat.mul_le_mul_right N (show s + 1 ≤ m by omega)
      rw [Nat.add_mul, one_mul] at this
      refine ⟨by omega, by omega, ?_, ZMod.val_lt _, d, hd, ?_⟩
      · simp only [hfs s hs]
        omega
      · simp only
        rw [e]
        push_cast
        rw [ZMod.natCast_zmod_val]
  -- the points, read back from their messages
  have hkeyed : (((List.range 39).map (· + 1)).map
      (fun R => (R, ((0 : ℕ), ((0 : ZMod p), (0 : ZMod p))))) ++
      L.map fun x : ℕ × Link (ZMod p × ZMod p) => (x.1, x.2.pull)).Perm
      (L.map (fun x : ℕ × Link (ZMod p × ZMod p) => (x.1, x.2.push)) ++
        flushPoints (I (m - 1))) := by
    have h := (ziskSystem_pointPerm accepts hm hperm hlast).map decodePoint
    rw [List.map_append, List.map_append] at h
    have e1 : List.map decodePoint ((List.range 39).map fun r => pointMsg (r + 1) (0, (0, 0))) =
        ((List.range 39).map (· + 1)).map
          (fun R => (R, ((0 : ℕ), ((0 : ZMod p), (0 : ZMod p))))) := by
      simp only [List.map_map]
      refine List.map_congr_left fun r hr => ?_
      have := List.mem_range.1 hr
      exact decodePoint_pointMsg (p := p) (by omega) (by simp only; omega)
    have e2 : List.map decodePoint (L.map fun x : ℕ × Link (ZMod p × ZMod p) =>
        pointMsg x.1 x.2.pull) = L.map fun x : ℕ × Link (ZMod p × ZMod p) => (x.1, x.2.pull) := by
      simp only [List.map_map]
      refine List.map_congr_left fun x hx => ?_
      obtain ⟨-, k2, hs, -⟩ := hlink x hx
      exact decodePoint_pointMsg (p := p) (by omega) (by simp only [Link.pull]; omega)
    have e3 : List.map decodePoint (L.map fun x : ℕ × Link (ZMod p × ZMod p) =>
        pointMsg x.1 x.2.push) = L.map fun x : ℕ × Link (ZMod p × ZMod p) => (x.1, x.2.push) := by
      simp only [List.map_map]
      refine List.map_congr_left fun x hx => ?_
      obtain ⟨-, k2, -, hpv, -⟩ := hlink x hx
      exact decodePoint_pointMsg (p := p) (by omega) (by simp only [Link.push]; omega)
    have e4 : List.map decodePoint ((flushPoints (I (m - 1))).map
        fun x : ℕ × (ℕ × (ZMod p × ZMod p)) => pointMsg x.1 x.2) = flushPoints (I (m - 1)) := by
      simp only [List.map_map]
      refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
      simp only [flushPoints, List.mem_map, List.mem_range] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact decodePoint_pointMsg (p := p) (by omega) (ZMod.val_lt _)
    rw [e1, e2, e3, e4] at h
    exact h
  -- no range check wraps around: a link's previous point is pulled, so its step is small
  have hlt : ∀ x ∈ L, x.2.prev < x.2.step := by
    intro x hx
    obtain ⟨-, -, hs, -, d, hd, e⟩ := hlink x hx
    have hprev : x.2.prev ≤ 4 * (m * N) := by
      have hin := hkeyed.symm.subset (List.mem_append_left _ (List.mem_map_of_mem (f := fun x :
        ℕ × Link (ZMod p × ZMod p) => (x.1, x.2.push)) hx))
      rcases List.mem_append.1 hin with h | h
      · obtain ⟨R, -, e⟩ := List.mem_map.1 h
        have := congrArg (·.2.1) e
        simp only [Link.push] at this
        omega
      · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
        have := congrArg (·.2.1) e
        simp only [Link.push, Link.pull] at this
        have := (hlink y hy).2.2.1
        omega
    have := natCast_inj (p := p) (by omega) (by omega) e
    omega
  -- each register's chain, over time
  obtain ⟨val, h1, hbefore, hafter, hnone⟩ := keyed_chains ((List.range 39).map (· + 1))
    ((List.nodup_range).map fun a b (h : a + 1 = b + 1) => by omega) ((0 : ZMod p), (0 : ZMod p)) L
    (flushPoints (I (m - 1)))
    (fun x hx => by
      obtain ⟨k1, k2, -⟩ := hlink x hx
      simp only [List.mem_map, List.mem_range]
      exact ⟨x.1 - 1, by omega, by omega⟩)
    (by simp [flushPoints, List.map_map, Function.comp_def]) hlt hkeyed
  refine ⟨val, h1, fun t ht => ?_⟩
  -- row `t` is row `j` of segment `s`
  have hN' : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at ht
  set s := t / N with hsdef
  set j := t % N with hjdef
  have hj : j < N := Nat.mod_lt t hN'
  have hs : s < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
  have hts : t = s * N + j := by rw [hsdef, hjdef, Nat.mul_comm]; exact (Nat.div_add_mod t N).symm
  have hstep (k : ℕ) : memStepVal (I s) j k = 4 * t + 1 + k := by rw [hms s hs]; omega
  have rowIn (x : ℕ × Link (ZMod p × ZMod p)) (h : x ∈ rowLinks (I s) j) : x ∈ L :=
    mem_allLinks.2 ⟨s, hs, .inl ⟨j, hj, h⟩⟩
  -- the links at the steps of row `t`: its own, and the flush after it
  have atStep : ∀ x ∈ L, ∀ k < 4, x.2.step = 4 * t + 1 + k →
      (k = 0 ∧ aSrcRegVal (I s) j = 1 ∧ x = aLink (I s) j) ∨
      (k = 1 ∧ bSrcRegVal (I s) j = 1 ∧ x = bLink (I s) j) ∨
      (k = 2 ∧ storeRegVal (I s) j = 1 ∧ x = sLink (I s) j) ∨ x.2.after = x.2.before := by
    intro x hx k hk hxs
    obtain ⟨s', hs', ⟨j', hj', hx⟩ | hx⟩ := mem_allLinks.1 hx
    · -- a row's link: at its step, it is row `t`'s
      have same (k' : ℕ) (hk' : k' < 3) (e : memStepVal (I s') j' k' = 4 * t + 1 + k) :
          s' = s ∧ j' = j ∧ k' = k := by
        rw [hms s' hs'] at e
        have ht' : s' * N + j' = t := by omega
        have := div_mod_of_lt (s := s') hj'
        rw [ht'] at this
        exact ⟨this.1.symm, this.2.symm, by omega⟩
      rcases mem_rowLinks.1 hx with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ := same 0 (by omega) hxs
        exact .inl ⟨rfl, h, rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ := same 1 (by omega) hxs
        exact .inr (.inl ⟨rfl, h, rfl⟩)
      · obtain ⟨rfl, rfl, rfl⟩ := same 2 (by omega) hxs
        exact .inr (.inr (.inl ⟨rfl, h, rfl⟩))
    · -- a flush: it leaves what it finds
      obtain ⟨-, r, -, rfl⟩ := mem_flushLinks.1 hx
      exact .inr (.inr (.inr rfl))
  -- a step whose links of `R` leave what they find leaves `R` as it is
  have keep (R s0 : ℕ) (h : ∀ x ∈ L, x.1 = R → x.2.step = s0 → x.2.after = x.2.before) :
      val R (s0 + 1) = val R s0 := by
    by_cases hex : ∃ x ∈ L, x.1 = R ∧ x.2.step = s0
    · obtain ⟨x, hx, rfl, rfl⟩ := hex
      rw [hafter x hx, h x hx rfl rfl, hbefore x hx]
    · exact hnone R s0 (s0 + 1) (by omega) fun x hx hR h' => hex ⟨x, hx, hR, by omega⟩
  -- the reads of `a` and `b` leave what they find
  have reads (R : ℕ) : val R (4 * t + 2) = val R (4 * t + 1) ∧
      val R (4 * t + 3) = val R (4 * t + 2) := by
    refine ⟨keep R _ fun x hx _ hxs => ?_, keep R _ fun x hx _ hxs => ?_⟩
    · rcases atStep x hx 0 (by omega) hxs with ⟨-, -, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | h
      · rfl
      · omega
      · omega
      · exact h
    · rcases atStep x hx 1 (by omega) hxs with ⟨h, -⟩ | ⟨-, -, rfl⟩ | ⟨h, -⟩ | h
      · omega
      · rfl
      · omega
      · exact h
  refine ⟨fun h => ?_, fun h => ?_, fun R => ?_⟩
  · -- the read of `a` finds what its register holds
    have := hbefore _ (rowIn _ (mem_rowLinks.2 (.inl ⟨h, rfl⟩)))
    simpa [aLink, hstep] using this
  · -- the read of `b` finds what its register holds, as the read of `a` left it
    have := hbefore _ (rowIn _ (mem_rowLinks.2 (.inr (.inl ⟨h, rfl⟩))))
    simp only [bLink, hstep] at this
    rw [this, (reads _).1]
  · -- the flush after the row leaves what it finds
    have hflush : val R (4 * t + 5) = val R (4 * t + 4) := keep R _ fun x hx _ hxs => by
      rcases atStep x hx 3 (by omega) hxs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | h
      · omega
      · omega
      · omega
      · exact h
    rw [hflush]
    split_ifs with hst
    · -- the store leaves the value stored
      obtain ⟨h, rfl⟩ := hst
      have := hafter _ (rowIn _ (mem_rowLinks.2 (.inr (.inr ⟨h, rfl⟩))))
      simpa [sLink, hstep] using this
    · -- no store to the register: nothing changes it
      have hno : val R (4 * t + 4) = val R (4 * t + 3) := keep R _ fun x hx hR hxs => by
        rcases atStep x hx 2 (by omega) hxs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, rfl⟩ | h
        · omega
        · omega
        · exact absurd ⟨h, hR.symm⟩ hst
        · exact h
      rw [hno, (reads R).2, (reads R).1]

end

end Zisk

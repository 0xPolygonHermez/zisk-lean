import Mathlib.Algebra.BigOperators.Fin
import PilLean.Arguments.Chain
import PilLean.Arguments.Memory
import Zisk.System

/-!
# The Segments Form Chains

What the continuation buses carry no predicate for, counting proves. The Main instances of an
accepted proof are its segments `0, …, n - 1`, one each, each starting where the one before ended,
from the global start, the last ending at `END_PC_ADDR` (`ziskSystem_segments`). The Mem instances
are also segments `0, …, n - 1`, one each, chained from the empty log; so their accesses, in order,
form one log from the start (`ziskSystem_memLog`). The InputData instances share their continuation
bus, apart by their `base_address`, and form a chain of their own, from the inputs' first word; so
all their reads at an address return one value (`ziskSystem_inputs`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

open Main

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-! ## Main's Segments -/

/-- `[k, 0, step, pc, c0, c1]`: segment `k` starts at `step` and `pc`, with result `(c0, c1)`. -/
def segStartMsg (k : ℕ) (b : ZMod p × ZMod p × ZMod p × ZMod p) : Array (ZMod p) :=
  #[(k : ZMod p), 0, b.1, b.2.1, b.2.2.1, b.2.2.2]

/-- `[0, 1, step, pc, c0, c1]`: the run ends at `pc`, with result `(c0, c1)`; `step` is 0. -/
def segEndMsg (b : ZMod p × ZMod p × ZMod p × ZMod p) : Array (ZMod p) :=
  #[0, 1, b.1, b.2.1, b.2.2.1, b.2.2.2]

/-- What a Main instance of an accepted proof establishes: its spec and its constraints, with the
proof's public inputs. -/
lemma ziskSystem_main (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (prog : Program) (hprog : prog.Valid)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment)
    {inst : Instance (ZMod p)} (hinst : inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog)) :
    MainSpec N prog publics inst ∧ (mainAir N).ConstraintsHold publics inst :=
  ⟨ziskSystem_main_spec accepts inst hinst, accepts.1 _ inst hinst⟩

/-- The segments of an accepted proof form one chain: its Main instances are numbered
`0, …, n - 1`, one each; segment 0 starts at `BOOT_ADDR` with `c = 0`; each starts where the one
before ended; only the last one, `n - 1`, is the last, and ends at `END_PC_ADDR` with `c = 0`; and
segment `k` starts at step `k · N`. -/
theorem ziskSystem_segments (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid) (hN_max : N ≤ MAX_STEPS) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ n, 0 < n ∧
      (∀ inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog), (inst.airval 1).val < n) ∧
      (∀ k < n, ∃ inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog), (inst.airval 1).val = k) ∧
      (∀ k, (w.instances (mainIndex (p := p) N M hN hM prog hprog)).countP (fun inst => (inst.airval 1).val = k)
        ≤ 1) ∧
      (∀ inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog), (inst.airval 1).val = 0 →
        inst.airval 2 = (BOOT_ADDR : ZMod p) ∧ inst.airval 3 = 0 ∧ inst.airval 4 = 0) ∧
      (∀ i ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog), ∀ j ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog),
        (j.airval 1).val = (i.airval 1).val + 1 →
        j.airval 2 = i.airval 5 ∧ j.airval 3 = i.airval 6 ∧ j.airval 4 = i.airval 7) ∧
      (∀ inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog),
        inst.airval 0 = 1 ↔ (inst.airval 1).val + 1 = n) ∧
      (∀ inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog), inst.airval 0 = 1 →
        inst.airval 5 = (END_PC_ADDR : ZMod p) ∧ inst.airval 6 = 0 ∧ inst.airval 7 = 0) ∧
      (∀ inst ∈ w.instances (mainIndex (p := p) N M hN hM prog hprog),
        (inst.airval 125).val = (inst.airval 1).val * N) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  set L := w.instances (mainIndex (p := p) N M hN hM prog hprog) with hL
  -- every Main instance: its segment number is in range, and its last flag a boolean
  have hseg : ∀ inst ∈ L, (inst.airval 1).val < MAX_STEPS / N := by
    intro inst hinst
    have := (ziskSystem_main N M hN hM prog hprog publics w accepts hinst).1.segment hN
    have : 1 ≤ MAX_STEPS / N := (Nat.one_le_div_iff hN).2 hN_max
    omega
  have hbool : ∀ inst ∈ L, inst.airval 0 = 0 ∨ inst.airval 0 = 1 := by
    intro inst hinst
    have hc := (ziskSystem_main N M hN hM prog hprog publics w accepts hinst).2
    simpa [isLastSegment] using eval_bool hc (x := isLastSegment) (by simp [mainAir]) hN
  have hK : MAX_STEPS / N < p := by
    have := Nat.div_le_self MAX_STEPS N
    simp only [MAX_STEPS, MAX_STEP_BITS] at this ⊢
    omega
  have one_ne := one_ne_neg_one (p := p) (by omega)
  -- by the ledgers, the global start and every segment's end are pushed on the continuation bus,
  -- and the global end and every segment's start are pulled
  have hother : ∀ j, j ≠ mainIndex (p := p) N M hN hM prog hprog → ∀ inst,
      ((ziskSystem (p := p) N M hN hM prog hprog).formal j).ledgerPushes MAIN_CONTINUATION_BUS_ID
        publics inst = [] ∧
      ((ziskSystem (p := p) N M hN hM prog hprog).formal j).ledgerPulls MAIN_CONTINUATION_BUS_ID
        publics inst = [] :=
    fun j hj => ziskSystem_ledger_eq_nil N M hN hM prog hprog j (fun _ => by decide) (absurd · hj)
      (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
      (fun _ => by decide) publics
  have epush : w.pushed publics MAIN_CONTINUATION_BUS_ID (fun k =>
      ((ziskSystem (p := p) N M hN hM prog hprog).formal k).ledgerPushes
        MAIN_CONTINUATION_BUS_ID publics) =
      segStartMsg 0 (0, (BOOT_ADDR : ZMod p), 0, 0) ::
        L.map fun inst => ((pushEnd N).eval ((mainAir N).env publics inst) 0).msg := by
    have hg : pushesOn MAIN_CONTINUATION_BUS_ID
        ((ziskSystem (p := p) N M hN hM prog hprog).system.globalInteractions publics) =
        [segStartMsg 0 (0, (BOOT_ADDR : ZMod p), 0, 0)] := by
      simp [pushesOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
        Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
        Mem.memoryStart, InputData.inputStart, RomData.romDataStart, ROM_DATA_CONTINUATION_BUS_ID, publicOutputTerm, Main.regInit, MEMORY_BUS_ID, segStartMsg, System.globalEnv,
        one_ne.symm,
        MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID, OPERATION_BUS_ID]
    have hl : ((ziskSystem (p := p) N M hN hM prog hprog).formal
        (mainIndex (p := p) N M hN hM prog hprog)).ledgerPushes MAIN_CONTINUATION_BUS_ID publics =
        fun inst => [((pushEnd N).eval ((mainAir N).env publics inst) 0).msg] := by
      funext inst
      simp [FormalAir.ledgerPushes, (ziskSystem_formal_main N M hN hM prog hprog).1,
        (ziskSystem_formal_main N M hN hM prog hprog).2.1, Main.pushes]
    rw [System.Witness.pushed_eq_single _ _ _ _ _ fun j hj inst => (hother j hj inst).1, hg, hl,
      ← List.map_eq_flatMap]
    rfl
  have epull : w.pulled publics MAIN_CONTINUATION_BUS_ID (fun k =>
      ((ziskSystem (p := p) N M hN hM prog hprog).formal k).ledgerPulls
        MAIN_CONTINUATION_BUS_ID publics) =
      segEndMsg (0, (END_PC_ADDR : ZMod p), 0, 0) ::
        L.map fun inst => (pullStart.eval ((mainAir N).env publics inst) 0).msg := by
    have hg : pullsOn MAIN_CONTINUATION_BUS_ID
        ((ziskSystem (p := p) N M hN hM prog hprog).system.globalInteractions publics) =
        [segEndMsg (0, (END_PC_ADDR : ZMod p), 0, 0)] := by
      simp [pullsOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
        Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
        Mem.memoryStart, InputData.inputStart, RomData.romDataStart, ROM_DATA_CONTINUATION_BUS_ID, publicOutputTerm, Main.regInit, MEMORY_BUS_ID, segEndMsg, System.globalEnv, one_ne,
        MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID, OPERATION_BUS_ID]
    have hl : ((ziskSystem (p := p) N M hN hM prog hprog).formal
        (mainIndex (p := p) N M hN hM prog hprog)).ledgerPulls MAIN_CONTINUATION_BUS_ID publics =
        fun inst => [(pullStart.eval ((mainAir N).env publics inst) 0).msg] := by
      funext inst
      simp [FormalAir.ledgerPulls, (ziskSystem_formal_main N M hN hM prog hprog).1,
        (ziskSystem_formal_main N M hN hM prog hprog).2.2, Main.pulls]
    rw [System.Witness.pulled_eq_single _ _ _ _ _ fun j hj inst => (hother j hj inst).2, hg, hl,
      ← List.map_eq_flatMap]
    rfl
  -- on the continuation bus, every message is pushed as many times as it is pulled
  have hcount : ∀ m : Array (ZMod p),
      (if segStartMsg 0 (0, (BOOT_ADDR : ZMod p), 0, 0) = m then 1 else 0) +
          L.countP (fun inst => ((pushEnd N).eval ((mainAir N).env publics inst) 0).msg = m) =
        (if segEndMsg (0, (END_PC_ADDR : ZMod p), 0, 0) = m then 1 else 0) +
          L.countP (fun inst => (pullStart.eval ((mainAir N).env publics inst) 0).msg = m) := by
    intro m
    have h := ((ziskSystem_matched accepts (bus := MAIN_CONTINUATION_BUS_ID) (by simp)).1).count_eq m
    rw [epush, epull, List.count_cons, List.count_cons, count_map_eq_countP,
      count_map_eq_countP] at h
    simp only [beq_iff_eq] at h
    omega
  -- the messages: injective, and starts are not ends
  have hinj : ∀ k ≤ MAX_STEPS / N, ∀ k' ≤ MAX_STEPS / N, ∀ b b' : ZMod p × ZMod p × ZMod p × ZMod p,
      segStartMsg k b = segStartMsg k' b' → k = k' ∧ b = b' := by
    intro k hk k' hk' b b' h
    simp only [segStartMsg, Array.mk.injEq, List.cons.injEq, and_true] at h
    obtain ⟨h1, -, h3, h4, h5, h6⟩ := h
    exact ⟨natCast_inj (by omega) (by omega) h1, Prod.ext h3 (Prod.ext h4 (Prod.ext h5 h6))⟩
  have hend_inj : ∀ b b' : ZMod p × ZMod p × ZMod p × ZMod p, segEndMsg b = segEndMsg b' →
      b = b' := by
    intro b b' h
    simp only [segEndMsg, Array.mk.injEq, List.cons.injEq, and_true, true_and] at h
    obtain ⟨h3, h4, h5, h6⟩ := h
    exact Prod.ext h3 (Prod.ext h4 (Prod.ext h5 h6))
  have hne : ∀ k (b b' : ZMod p × ZMod p × ZMod p × ZMod p), segStartMsg k b ≠ segEndMsg b' := by
    intro k b b' h
    simp only [segStartMsg, segEndMsg, Array.mk.injEq, List.cons.injEq] at h
    exact zero_ne_one h.2.1
  -- what each Main instance pulls and pushes
  -- the step a segment starts at, and the one the next starts at
  set S : Instance (ZMod p) → ZMod p := fun inst => inst.airval 125 with hS
  have hpull : ∀ inst ∈ L, (pullStart.eval ((mainAir N).env publics inst) 0).msg =
      segStartMsg (inst.airval 1).val (S inst, inst.airval 2, inst.airval 3, inst.airval 4) := by
    intro inst _
    simp [BusTerm.eval, pullStart, segStartMsg, segmentNumber, segmentInitialStep,
      segmentInitialPc, segmentPreviousC, hS]
  have hpush : ∀ inst ∈ L, ((pushEnd N).eval ((mainAir N).env publics inst) 0).msg =
      if decide (inst.airval 0 = 1) then
        segEndMsg ((S inst + (N : ZMod p)) * (1 - inst.airval 0), inst.airval 5, inst.airval 6, inst.airval 7)
      else segStartMsg ((inst.airval 1).val + 1)
        ((S inst + (N : ZMod p)) * (1 - inst.airval 0), inst.airval 5, inst.airval 6, inst.airval 7) := by
    intro inst hinst
    rcases hbool inst hinst with h0 | h0
    · simp [BusTerm.eval, pushEnd, nextSegmentNumber, segmentNextStep, isLastSegment,
        segmentNumber, segmentInitialStep, segmentNextPc, segmentLastC, segStartMsg, h0, hS]
    · simp [BusTerm.eval, pushEnd, nextSegmentNumber, segmentNextStep, isLastSegment,
        segmentNumber, segmentInitialStep, segmentNextPc, segmentLastC, segEndMsg, h0, hS]
  obtain ⟨n, hn0, hlt, hex, huniq, h0, hlink, hlast, hfin⟩ := chain_of_counts L (MAX_STEPS / N)
    (fun inst => (inst.airval 1).val) (fun inst => decide (inst.airval 0 = 1))
    (fun inst => (S inst, inst.airval 2, inst.airval 3, inst.airval 4))
    (fun inst => ((S inst + (N : ZMod p)) * (1 - inst.airval 0), inst.airval 5, inst.airval 6, inst.airval 7))
    segStartMsg segEndMsg
    (fun inst => (pullStart.eval ((mainAir N).env publics inst) 0).msg)
    (fun inst => ((pushEnd N).eval ((mainAir N).env publics inst) 0).msg)
    (0, (BOOT_ADDR : ZMod p), 0, 0) (0, (END_PC_ADDR : ZMod p), 0, 0)
    hseg hinj hend_inj hne hpull hpush hcount
  -- segment `k` starts at step `k · N`: segment 0 at 0, and each other `N` after the one before
  have hstep : ∀ k, ∀ inst ∈ L, (inst.airval 1).val = k → S inst = ((k * N : ℕ) : ZMod p) := by
    intro k
    induction k with
    | zero =>
      intro inst hinst hs
      simpa using (Prod.ext_iff.1 (h0 inst hinst hs)).1
    | succ k ih =>
      intro j hj hs
      obtain ⟨i, hi, his⟩ := hex k (by have := hlt j hj; omega)
      obtain ⟨hnl, e⟩ := hlink i hi j hj (by rw [hs, his])
      have hi0 : i.airval 0 = 0 := by
        rcases hbool i hi with h | h
        · exact h
        · simp [h] at hnl
      have e1 := (Prod.ext_iff.1 e).1
      simp only [hi0, sub_zero, mul_one] at e1
      rw [e1, ih i hi his]
      push_cast
      ring
  refine ⟨n, hn0, hlt, hex, huniq, fun inst hinst hs => ?_, fun i hi j hj hs => ?_,
    fun inst hinst => ?_, fun inst hinst hl => ?_, fun inst hinst => ?_⟩
  · simpa [segStartMsg, Prod.ext_iff] using (Prod.ext_iff.1 (h0 inst hinst hs)).2
  · simpa [Prod.ext_iff] using (Prod.ext_iff.1 (hlink i hi j hj hs).2).2
  · simpa using hlast inst hinst
  · have := hfin inst hinst (by simpa using hl)
    simpa [Prod.ext_iff] using (Prod.ext_iff.1 this).2
  · -- the step is a number: `k · N ≤ MAX_STEPS < p`
    have hk := hseg inst hinst
    have hkN : (inst.airval 1).val * N < p := by
      have h1 : ((inst.airval 1).val + 1) * N ≤ MAX_STEPS / N * N := Nat.mul_le_mul_right N hk
      have h2 := Nat.div_mul_le_self MAX_STEPS N
      have : (inst.airval 1).val * N < MAX_STEPS := by rw [Nat.add_mul, one_mul] at h1; omega
      simp only [MAX_STEPS, MAX_STEP_BITS] at this ⊢
      omega
    show (S inst).val = _
    rw [hstep _ inst hinst rfl, ZMod.val_natCast_of_lt hkN]

/-! ## The Segments of a Memory Region

Mem and InputData share the memory continuation bus. Their messages start with their region's
`base_address`, so they never meet: on the bus, each region's segments are counted on their own
(`ziskSystem_contCounts`), and each forms one chain (`segments_of_counts`).
-/

/-- `[base_address, k, is_first, addr, step, value]`: segment `k` of the memory region at
`base_address` starts with `b`: whether it is the first, and where its accesses stand. -/
def contMsg (base k : ℕ) (b : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) : Array (ZMod p) :=
  #[(base : ZMod p), (k : ZMod p), b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2]

/-- What a segment of the memory region at `base` pulls: where it starts, from its air values
`segment_number`, `is_first_segment`, `previous_segment_addr`, `previous_segment_step` and
`previous_segment_value`. Mem and InputData keep them at the same places. -/
def contPull (base : ℕ) (inst : Instance (ZMod p)) : Array (ZMod p) :=
  contMsg base (inst.airval 0).val
    (inst.airval 1, inst.airval 5, inst.airval 6, inst.airval 3, inst.airval 4)

/-- What a segment of the memory region at `base` pushes, unless it is the last: where the next
starts, from its air values `segment_last_addr`, `segment_last_step` and `segment_last_value`. -/
def contPush (base : ℕ) (inst : Instance (ZMod p)) : Array (ZMod p) :=
  contMsg base ((inst.airval 0).val + 1)
    (0, inst.airval 9, inst.airval 10, inst.airval 7, inst.airval 8)

omit [Fact (2 ^ 36 < p)] in
/-- Mem pulls `contPull` of the RAM. -/
lemma mem_pullStart_msg (M : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    (Mem.pullStart.eval ((memAir M).env publics inst) 0).msg = contPull BASE_ADDRESS inst := by
  simp [BusTerm.eval, Mem.pullStart, contPull, contMsg, Mem.segmentNumber, Mem.isFirst,
    Mem.segmentPreviousAddr, Mem.segmentPreviousStep, Mem.segmentPreviousValue]

omit [Fact (2 ^ 36 < p)] in
/-- Mem pushes `contPush` of the RAM. -/
lemma mem_pushEnd_msg (M : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    (Mem.pushEnd.eval ((memAir M).env publics inst) 0).msg = contPush BASE_ADDRESS inst := by
  simp [BusTerm.eval, Mem.pushEnd, contPush, contMsg, Mem.segmentNumber, Mem.segmentLastAddr,
    Mem.segmentLastStep, Mem.segmentLastValue]

omit [Fact (2 ^ 36 < p)] in
/-- InputData pulls `contPull` of the inputs. -/
lemma input_pullStart_msg (M : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    (InputData.pullStart.eval ((inputDataAir M).env publics inst) 0).msg =
      contPull INPUT_BASE_ADDRESS inst := by
  simp [BusTerm.eval, InputData.pullStart, contPull, contMsg, InputData.segmentId,
    InputData.isFirst, InputData.previousSegmentAddr, InputData.previousSegmentStep,
    InputData.previousSegmentValue]

omit [Fact (2 ^ 36 < p)] in
/-- InputData pushes `contPush` of the inputs. -/
lemma input_pushEnd_msg (M : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    (InputData.pushEnd.eval ((inputDataAir M).env publics inst) 0).msg =
      contPush INPUT_BASE_ADDRESS inst := by
  simp [BusTerm.eval, InputData.pushEnd, contPush, contMsg, InputData.segmentId,
    InputData.segmentLastAddr, InputData.segmentLastStep, InputData.segmentLastValue]

omit [Fact (2 ^ 36 < p)] in
/-- **The segments of a memory region form one chain**, from their counts on the continuation
bus: if every message is pushed, from the global start `a0` or by a segment that is not the last,
as many times as it is pulled, by fewer than `p` segments, then they are numbered `0, …, n - 1`, one
each; segment 0 is the first, and starts from the region's first word `a0`, at step 0 and value 0;
and each other starts where the one before ended. -/
theorem segments_of_counts (base a0 : ℕ) (L : List (Instance (ZMod p)))
    (hcount : ∀ m : Array (ZMod p),
      (if contMsg base 0 (1, (a0 : ZMod p), 0, 0, 0) = m then 1 else 0) +
          L.countP (fun inst => decide (inst.airval 2 = 1) = false ∧ contPush base inst = m) =
        L.countP (fun inst => contPull base inst = m))
    (hlen : L.length ≤ p - 1) :
    ∃ n, 0 < n ∧ (∀ inst ∈ L, (inst.airval 0).val < n) ∧
      (∀ k < n, ∃ inst ∈ L, (inst.airval 0).val = k) ∧
      (∀ k, L.countP (fun inst => (inst.airval 0).val = k) ≤ 1) ∧
      (∀ inst ∈ L, (inst.airval 0).val = 0 →
        inst.airval 1 = 1 ∧ inst.airval 5 = (a0 : ZMod p) ∧ inst.airval 6 = 0 ∧
          inst.airval 3 = 0 ∧ inst.airval 4 = 0) ∧
      (∀ i ∈ L, ∀ j ∈ L, (j.airval 0).val = (i.airval 0).val + 1 →
        j.airval 1 = 0 ∧ j.airval 5 = i.airval 9 ∧ j.airval 6 = i.airval 10 ∧
          j.airval 3 = i.airval 7 ∧ j.airval 4 = i.airval 8) := by
  have hp := (Fact.out : p.Prime).two_le
  -- every segment number is a field element
  have hseg : ∀ inst ∈ L, (inst.airval 0).val ≤ p - 1 := by
    intro inst _
    have := ZMod.val_lt (inst.airval 0)
    omega
  -- the messages: injective for numbers below `p`, and the push after `p - 1` starts segment 0
  have hwrap : ∀ b : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p,
      contMsg base (p - 1 + 1) b = contMsg base 0 b := by
    intro b
    have : p - 1 + 1 = p := by omega
    simp [contMsg, this]
  have hinj : ∀ k ≤ p - 1, ∀ k' ≤ p - 1, ∀ b b' : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p,
      contMsg base k b = contMsg base k' b' → k = k' ∧ b = b' := by
    intro k hk k' hk' b b' h
    simp only [contMsg, Array.mk.injEq, List.cons.injEq, and_true, true_and] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨natCast_inj (by omega) (by omega) h1,
      Prod.ext h2 (Prod.ext h3 (Prod.ext h4 (Prod.ext h5 h6)))⟩
  obtain ⟨n, hn0, hlt, hex, huniq, h0, hlink, -⟩ := chain_of_counts_mod L (p - 1)
    (fun inst => (inst.airval 0).val) (fun inst => decide (inst.airval 2 = 1))
    (fun inst => (inst.airval 1, inst.airval 5, inst.airval 6, inst.airval 3, inst.airval 4))
    (fun inst => (0, inst.airval 9, inst.airval 10, inst.airval 7, inst.airval 8))
    (contMsg base) (contPull base) (contPush base)
    (1, (a0 : ZMod p), 0, 0, 0) hseg hlen hinj hwrap (fun _ _ => rfl) (fun _ _ => rfl) hcount
  refine ⟨n, hn0, hlt, hex, huniq, fun inst hinst hs => ?_, fun i hi j hj hs => ?_⟩
  · simpa [Prod.ext_iff] using h0 inst hinst hs
  · simpa [Prod.ext_iff] using (hlink i hi j hj hs).2

/-- What a Mem instance of an accepted proof establishes: its range bounds, the bound on the step
it hands on, and its constraints; `ziskSystem_mem_bounds` also gives its region. -/
lemma ziskSystem_mem (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment)
    {inst : Instance (ZMod p)} (hinst : inst ∈ w.instances (memIndex (p := p) N M hN hM prog hprog)) :
    MemBounds M inst ∧ MemLastStep M inst ∧ (memAir M).ConstraintsHold publics inst :=
  ⟨(ziskSystem_mem_bounds accepts inst hinst).1, (ziskSystem_mem_bounds accepts inst hinst).2.2,
    accepts.1 _ inst hinst⟩

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- How many times `m` is among the images of `l`, each as a list of one. -/
lemma count_flatMap_single {α β : Type} [BEq β] [LawfulBEq β] [DecidableEq β] (l : List α)
    (f : α → β) (m : β) : (l.flatMap fun a => [f a]).count m = l.countP fun a => f a = m := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : f a = m <;> simp [h, ih]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- One message per element: as many as the elements. -/
lemma length_flatMap_single {α β : Type} (l : List α) (f : α → β) :
    (l.flatMap fun a => [f a]).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **The memory continuation bus, counted.** In an accepted proof, every message on the bus is
pushed, by the two global starts or by a segment of Mem or InputData that is not the last, as many
times as a segment pulls it; and there are fewer than `p` segments. -/
theorem ziskSystem_contCounts (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid)
    (publics : ℕ → ZMod p) (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    (∀ m : Array (ZMod p),
      (if contMsg BASE_ADDRESS 0 (1, (INTERNAL_BASE_ADDR : ZMod p), 0, 0, 0) = m then 1 else 0) +
        (if contMsg INPUT_BASE_ADDRESS 0 (1, (INPUT_INTERNAL_BASE_ADDR : ZMod p), 0, 0, 0) = m
          then 1 else 0) +
        (w.instances (memIndex (p := p) N M hN hM prog hprog)).countP (fun inst =>
          decide (inst.airval 2 = 1) = false ∧ contPush BASE_ADDRESS inst = m) +
        (w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).countP (fun inst =>
          decide (inst.airval 2 = 1) = false ∧ contPush INPUT_BASE_ADDRESS inst = m) =
      (w.instances (memIndex (p := p) N M hN hM prog hprog)).countP (fun inst =>
          contPull BASE_ADDRESS inst = m) +
        (w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).countP (fun inst =>
          contPull INPUT_BASE_ADDRESS inst = m)) ∧
    (w.instances (memIndex (p := p) N M hN hM prog hprog)).length +
      (w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).length ≤ p - 1 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have one_ne := one_ne_neg_one (p := p) (by omega)
  have hd : memIndex (p := p) N M hN hM prog hprog ≠ inputDataIndex (p := p) N M hN hM prog hprog := by
    simp [memIndex, inputDataIndex]
  -- by the ledgers, only Mem and InputData push and pull on the bus
  have hother : ∀ j, j ≠ memIndex (p := p) N M hN hM prog hprog → j ≠ inputDataIndex (p := p) N M hN hM prog hprog →
      ∀ inst,
      ((ziskSystem (p := p) N M hN hM prog hprog).formal j).ledgerPushes MEMORY_CONTINUATION_BUS_ID
        publics inst = [] ∧
      ((ziskSystem (p := p) N M hN hM prog hprog).formal j).ledgerPulls MEMORY_CONTINUATION_BUS_ID
        publics inst = [] :=
    fun j hj hj' => ziskSystem_ledger_eq_nil N M hN hM prog hprog j (absurd · hj) (fun _ => by decide)
      (fun _ => by decide) (fun _ => by decide) (absurd · hj') (fun _ => by decide)
      (fun _ => by decide) publics
  have hg1 : pushesOn MEMORY_CONTINUATION_BUS_ID
      ((ziskSystem (p := p) N M hN hM prog hprog).system.globalInteractions publics) =
      [contMsg BASE_ADDRESS 0 (1, (INTERNAL_BASE_ADDR : ZMod p), 0, 0, 0),
        contMsg INPUT_BASE_ADDRESS 0 (1, (INPUT_INTERNAL_BASE_ADDR : ZMod p), 0, 0, 0)] := by
    simp [pushesOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
      Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
      Mem.memoryStart, InputData.inputStart, RomData.romDataStart, ROM_DATA_CONTINUATION_BUS_ID, publicOutputTerm, Main.regInit, MEMORY_BUS_ID, contMsg, System.globalEnv,
      MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID, OPERATION_BUS_ID]
  have hg2 : pullsOn MEMORY_CONTINUATION_BUS_ID
      ((ziskSystem (p := p) N M hN hM prog hprog).system.globalInteractions publics) = [] := by
    simp [pullsOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
      Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
      Mem.memoryStart, InputData.inputStart, RomData.romDataStart, ROM_DATA_CONTINUATION_BUS_ID, publicOutputTerm, Main.regInit, MEMORY_BUS_ID, one_ne, MAIN_CONTINUATION_BUS_ID,
      MEMORY_CONTINUATION_BUS_ID, OPERATION_BUS_ID]
  have hlm : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (memIndex (p := p) N M hN hM prog hprog)).ledgerPushes MEMORY_CONTINUATION_BUS_ID publics = fun inst =>
      if inst.airval 2 = 1 then [] else [contPush BASE_ADDRESS inst] := by
    funext inst
    by_cases h : inst.airval 2 = 1 <;>
      simp [FormalAir.ledgerPushes, (ziskSystem_formal_mem N M hN hM prog hprog).1,
        (ziskSystem_formal_mem N M hN hM prog hprog).2.1, Mem.pushes, h, mem_pushEnd_msg,
        MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID]
  have hli : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (inputDataIndex (p := p) N M hN hM prog hprog)).ledgerPushes MEMORY_CONTINUATION_BUS_ID publics =
      fun inst => if inst.airval 2 = 1 then [] else [contPush INPUT_BASE_ADDRESS inst] := by
    funext inst
    by_cases h : inst.airval 2 = 1 <;>
      simp [FormalAir.ledgerPushes, (ziskSystem_formal_inputData N M hN hM prog hprog).1,
        (ziskSystem_formal_inputData N M hN hM prog hprog).2.1, InputData.pushes, h,
        input_pushEnd_msg, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID]
  have hpm : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (memIndex (p := p) N M hN hM prog hprog)).ledgerPulls MEMORY_CONTINUATION_BUS_ID publics =
      fun inst => [contPull BASE_ADDRESS inst] := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_mem N M hN hM prog hprog).1,
      (ziskSystem_formal_mem N M hN hM prog hprog).2.2, Mem.pulls, mem_pullStart_msg]
  have hpi : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (inputDataIndex (p := p) N M hN hM prog hprog)).ledgerPulls MEMORY_CONTINUATION_BUS_ID publics =
      fun inst => [contPull INPUT_BASE_ADDRESS inst] := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_inputData N M hN hM prog hprog).1,
      (ziskSystem_formal_inputData N M hN hM prog hprog).2.2, InputData.pulls, input_pullStart_msg]
  have e1 := System.Witness.pushed_perm_pair w publics MEMORY_CONTINUATION_BUS_ID _ hd
    fun j hj hj' inst => (hother j hj hj' inst).1
  have e2 := System.Witness.pulled_perm_pair w publics MEMORY_CONTINUATION_BUS_ID _ hd
    fun j hj hj' inst => (hother j hj hj' inst).2
  rw [hg1, hlm, hli] at e1
  rw [hg2, hpm, hpi, List.nil_append] at e2
  obtain ⟨h, hlen⟩ := ziskSystem_matched accepts (bus := MEMORY_CONTINUATION_BUS_ID) (by simp)
  refine ⟨fun m => ?_, ?_⟩
  · -- every message is pushed as many times as it is pulled
    have hc := (e1.symm.trans (h.trans e2)).count_eq m
    simp only [List.cons_append, List.count_cons, List.count_append, count_flatMap_ite,
      count_flatMap_single, beq_iff_eq, List.nil_append] at hc
    split_ifs at hc ⊢ <;> omega
  · -- fewer than `p` pulls: one per segment
    rw [e2.length_eq] at hlen
    simp only [List.length_append, length_flatMap_single] at hlen
    omega

omit [Fact (2 ^ 36 < p)] in
/-- The messages a region with `base` pushes and pulls are not those of a region with another
`base`: their first field differs. -/
lemma countP_other_base {α : Type} (L : List α) (base : ℕ) (q : α → Prop) [DecidablePred q]
    (g : α → Array (ZMod p)) (hg : ∀ a, (g a)[0]! = (base : ZMod p)) {m : Array (ZMod p)}
    (hm : m[0]! ≠ (base : ZMod p)) : L.countP (fun a => q a ∧ g a = m) = 0 := by
  rw [List.countP_eq_zero]
  intro a _ ha
  simp only [decide_eq_true_eq] at ha
  exact hm (ha.2 ▸ hg a)

omit [Fact (2 ^ 36 < p)] in
/-- The first field of a message of a region is its `base_address`. -/
@[simp] lemma contMsg_get_zero (base k : ℕ) (b : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) :
    (contMsg base k b)[0]! = (base : ZMod p) := rfl

/-- The `base_address` of the RAM is not that of the inputs, even in the field. -/
lemma base_ne_input : (BASE_ADDRESS : ZMod p) ≠ (INPUT_BASE_ADDRESS : ZMod p) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  intro h
  have := natCast_inj (p := p) (by simp [BASE_ADDRESS, RAM_ADDR]; omega)
    (by simp [INPUT_BASE_ADDRESS, INPUT_ADDR]; omega) h
  simp [BASE_ADDRESS, RAM_ADDR, INPUT_BASE_ADDRESS, INPUT_ADDR] at this

/-- The Mem segments of an accepted proof form one chain: its Mem instances are numbered
`0, …, n - 1`, one each; segment 0 is the first, and starts from the empty log, at the RAM's first
word; and each other starts where the one before ended. -/
theorem ziskSystem_memSegments (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid)
    (publics : ℕ → ZMod p) (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ n, 0 < n ∧
      (∀ inst ∈ w.instances (memIndex (p := p) N M hN hM prog hprog), (inst.airval 0).val < n) ∧
      (∀ k < n, ∃ inst ∈ w.instances (memIndex (p := p) N M hN hM prog hprog), (inst.airval 0).val = k) ∧
      (∀ k, (w.instances (memIndex (p := p) N M hN hM prog hprog)).countP (fun inst => (inst.airval 0).val = k)
        ≤ 1) ∧
      (∀ inst ∈ w.instances (memIndex (p := p) N M hN hM prog hprog), (inst.airval 0).val = 0 →
        inst.airval 1 = 1 ∧ inst.airval 5 = (INTERNAL_BASE_ADDR : ZMod p) ∧ inst.airval 6 = 0 ∧
          inst.airval 3 = 0 ∧ inst.airval 4 = 0) ∧
      (∀ i ∈ w.instances (memIndex (p := p) N M hN hM prog hprog), ∀ j ∈ w.instances (memIndex (p := p) N M hN hM prog hprog),
        (j.airval 0).val = (i.airval 0).val + 1 →
        j.airval 1 = 0 ∧ j.airval 5 = i.airval 9 ∧ j.airval 6 = i.airval 10 ∧
          j.airval 3 = i.airval 7 ∧ j.airval 4 = i.airval 8) := by
  obtain ⟨hcount, hlen⟩ := ziskSystem_contCounts N M hN hM prog hprog publics w accepts
  refine segments_of_counts BASE_ADDRESS INTERNAL_BASE_ADDR _ (fun m => ?_) (by omega)
  have h := hcount m
  by_cases hm : m[0]! = (BASE_ADDRESS : ZMod p)
  · -- a message of the RAM: none of the inputs'
    have hm' : m[0]! ≠ (INPUT_BASE_ADDRESS : ZMod p) := hm ▸ base_ne_input
    rw [countP_other_base _ _ _ (contPush INPUT_BASE_ADDRESS) (fun _ => rfl) hm',
      show (w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).countP
        (fun inst => contPull INPUT_BASE_ADDRESS inst = m) = 0 by
          simpa using countP_other_base (w.instances (inputDataIndex (p := p) N M hN hM prog hprog))
            INPUT_BASE_ADDRESS (fun _ => True) (contPull INPUT_BASE_ADDRESS) (fun _ => rfl) hm'] at h
    have hne : contMsg INPUT_BASE_ADDRESS 0 (1, (INPUT_INTERNAL_BASE_ADDR : ZMod p), 0, 0, 0) ≠ m :=
      fun e => hm' (by rw [← e]; rfl)
    simp only [hne, ↓reduceIte] at h
    omega
  · -- a message of another region: none of the RAM's
    rw [countP_other_base _ _ _ (contPush BASE_ADDRESS) (fun _ => rfl) hm,
      show (w.instances (memIndex (p := p) N M hN hM prog hprog)).countP
        (fun inst => contPull BASE_ADDRESS inst = m) = 0 by
          simpa using countP_other_base (w.instances (memIndex (p := p) N M hN hM prog hprog))
            BASE_ADDRESS (fun _ => True) (contPull BASE_ADDRESS) (fun _ => rfl) hm]
    have hne : contMsg BASE_ADDRESS 0 (1, (INTERNAL_BASE_ADDR : ZMod p), 0, 0, 0) ≠ m :=
      fun e => hm (by rw [← e]; rfl)
    simp only [hne, ↓reduceIte]

/-- The InputData segments of an accepted proof form one chain: its InputData instances are
numbered `0, …, n - 1`, one each; segment 0 is the first, and starts at the inputs' first word,
with value 0; and each other starts where the one before ended. -/
theorem ziskSystem_inputSegments (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid)
    (publics : ℕ → ZMod p) (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ n, 0 < n ∧
      (∀ inst ∈ w.instances (inputDataIndex (p := p) N M hN hM prog hprog), (inst.airval 0).val < n) ∧
      (∀ k < n, ∃ inst ∈ w.instances (inputDataIndex (p := p) N M hN hM prog hprog), (inst.airval 0).val = k) ∧
      (∀ k, (w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).countP
        (fun inst => (inst.airval 0).val = k) ≤ 1) ∧
      (∀ inst ∈ w.instances (inputDataIndex (p := p) N M hN hM prog hprog), (inst.airval 0).val = 0 →
        inst.airval 1 = 1 ∧ inst.airval 5 = (INPUT_INTERNAL_BASE_ADDR : ZMod p) ∧
          inst.airval 6 = 0 ∧ inst.airval 3 = 0 ∧ inst.airval 4 = 0) ∧
      (∀ i ∈ w.instances (inputDataIndex (p := p) N M hN hM prog hprog),
        ∀ j ∈ w.instances (inputDataIndex (p := p) N M hN hM prog hprog),
        (j.airval 0).val = (i.airval 0).val + 1 →
        j.airval 1 = 0 ∧ j.airval 5 = i.airval 9 ∧ j.airval 6 = i.airval 10 ∧
          j.airval 3 = i.airval 7 ∧ j.airval 4 = i.airval 8) := by
  obtain ⟨hcount, hlen⟩ := ziskSystem_contCounts N M hN hM prog hprog publics w accepts
  refine segments_of_counts INPUT_BASE_ADDRESS INPUT_INTERNAL_BASE_ADDR _ (fun m => ?_) (by omega)
  have h := hcount m
  by_cases hm : m[0]! = (INPUT_BASE_ADDRESS : ZMod p)
  · -- a message of the inputs: none of the RAM's
    have hm' : m[0]! ≠ (BASE_ADDRESS : ZMod p) := hm ▸ base_ne_input.symm
    rw [countP_other_base _ _ _ (contPush BASE_ADDRESS) (fun _ => rfl) hm',
      show (w.instances (memIndex (p := p) N M hN hM prog hprog)).countP
        (fun inst => contPull BASE_ADDRESS inst = m) = 0 by
          simpa using countP_other_base (w.instances (memIndex (p := p) N M hN hM prog hprog))
            BASE_ADDRESS (fun _ => True) (contPull BASE_ADDRESS) (fun _ => rfl) hm'] at h
    have hne : contMsg BASE_ADDRESS 0 (1, (INTERNAL_BASE_ADDR : ZMod p), 0, 0, 0) ≠ m :=
      fun e => hm' (by rw [← e]; rfl)
    simp only [hne, ↓reduceIte] at h
    omega
  · -- a message of another region: none of the inputs'
    rw [countP_other_base _ _ _ (contPush INPUT_BASE_ADDRESS) (fun _ => rfl) hm,
      show (w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).countP
        (fun inst => contPull INPUT_BASE_ADDRESS inst = m) = 0 by
          simpa using countP_other_base (w.instances (inputDataIndex (p := p) N M hN hM prog hprog))
            INPUT_BASE_ADDRESS (fun _ => True) (contPull INPUT_BASE_ADDRESS) (fun _ => rfl) hm]
    have hne : contMsg INPUT_BASE_ADDRESS 0 (1, (INPUT_INTERNAL_BASE_ADDR : ZMod p), 0, 0, 0) ≠ m :=
      fun e => hm (by rw [← e]; rfl)
    simp only [hne, ↓reduceIte]

/-- **The clock of the log.** In an accepted proof, with `M` rows per Mem instance and
`M · 2³⁹ + 2⁴⁰ < p`, if the selected rows of its Mem instances have addresses below `2³²`, which the
region checks give, then in the order of the Mem segments no address repeats a step: Mem holds at
most one access per address and step. -/
lemma ziskSystem_memClock (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment)
    (haddr : ∀ inst ∈ w.instances (memIndex (p := p) N M hN hM prog hprog), ∀ i < M, inst.witness 6 i = 1 →
      Mem.addrVal inst i < 2 ^ 32) :
    ((w.instances (memIndex (p := p) N M hN hM prog hprog)).flatMap (Mem.entries M)).Pairwise
      DistinctSteps := by
  have hp : 2 ^ 40 < p := by omega
  obtain ⟨n, -, hlt, hex, huniq, h0, hlink⟩ :=
    ziskSystem_memSegments N M hN hM prog hprog publics w accepts
  obtain ⟨order, hperm, hmap⟩ :=
    exists_perm_of_segments _ (fun inst : Instance (ZMod p) => (inst.airval 0).val) n hlt hex huniq
  have hseg : ∀ k (hk : k < order.length), (order[k].airval 0).val = k := by
    intro k hk
    have := congrArg (·[k]?) hmap
    have hn : k < n := by
      have := congrArg List.length hmap
      simp only [List.length_map, List.length_range] at this
      omega
    simpa [hk, hn] using this
  have hmem : ∀ k (hk : k < order.length), order[k] ∈ w.instances (memIndex (p := p) N M hN hM prog hprog) :=
    fun k hk => hperm.symm.subset (List.getElem_mem hk)
  -- segment by segment: the clock so far, and the next segment starts after its last access
  have key : ∀ k ≤ order.length,
      ((order.take k).flatMap (Mem.entries M)).IsChain StepFollows ∧
      (∀ seg ∈ (order.take k).map (Mem.entries M), ∀ e ∈ seg.getLast?, e.2.val < 2 ^ 38) ∧
      ∀ hk : k < order.length, ∀ e, ((order.take k).flatMap (Mem.entries M)).getLast? = some e →
        e.1 < 2 ^ 32 ∧ order[k].airval 5 = (e.1 : ZMod p) ∧ order[k].airval 6 = e.2 ∧
          order[k].airval 1 = 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨hch, hl, hnext⟩ := ih (by omega)
      obtain ⟨hb, hls, hcon⟩ := ziskSystem_mem N M hN hM prog hprog publics w accepts (hmem k (by omega))
      have glast : ∀ l1 l2 : List (ℕ × ZMod p),
          (l1.getLast?.toList ++ l2).getLast? = (l1 ++ l2).getLast? := by
        intro l1 l2
        rw [List.getLast?_append, List.getLast?_append]
        cases l1.getLast? <;> simp
      rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append,
        List.flatMap_singleton]
      generalize hP : (order.take k).flatMap (Mem.entries M) = pre at hch hnext ⊢
      obtain ⟨hch', hout⟩ := Mem.memAir_entries hp hM hcon hb (haddr _ (hmem k (by omega)))
        (prev := pre.getLast?) (fun e he => hnext (by omega) e he)
      refine ⟨?_, ?_, fun hk' e he => ?_⟩
      · -- the chain: the prefix, then this segment after its last access
        rw [List.isChain_append]
        refine ⟨hch, ?_, fun x hx y hy => ?_⟩
        · cases hpre : pre.getLast? with
          | none => simpa [hpre] using hch'
          | some e =>
            rw [hpre, Option.toList_some, List.singleton_append] at hch'
            exact (List.isChain_cons.1 hch').2
        · rw [Option.mem_def] at hx
          rw [hx, Option.toList_some, List.singleton_append] at hch'
          exact (List.isChain_cons.1 hch').1 y hy
      · -- the last access of this segment is below `2³⁸`
        intro seg hseg' e he
        rw [List.map_append, List.mem_append] at hseg'
        rcases hseg' with hseg' | hseg'
        · exact hl seg hseg' e he
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hseg'
          subst hseg'
          have := hout e (by
            rw [glast, List.getLast?_append]
            simp only [Option.mem_def] at he
            rw [he]; simp)
          rw [← this.2.1]
          exact hls hM
      · -- the next segment starts after the last access so far
        obtain ⟨e1, e3, e4, -, -⟩ := hlink _ (hmem k (by omega)) _ (hmem (k + 1) hk')
          (by rw [hseg, hseg])
        obtain ⟨a9, a10, a32⟩ := hout e (by rw [glast]; exact he)
        exact ⟨a32, e3.trans a9, e4.trans a10, e1⟩
  obtain ⟨hch, hl, -⟩ := key order.length le_rfl
  rw [List.take_length] at hch hl
  have := steps_distinct (M := M) hpM (order.map (Mem.entries M))
    (fun seg hs => by
      obtain ⟨inst, -, rfl⟩ := List.mem_map.1 hs
      simp only [Mem.entries, Mem.accesses, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp))
    hl (by simpa [List.flatMap] using hch)
  replace this : ((order.flatMap (Mem.entries M))).Pairwise DistinctSteps := by
    simpa [List.flatMap] using this
  exact (List.Perm.pairwise_iff (fun h e => h e.symm ∘ Eq.symm) (hperm.flatMap_right _)).2 this

/-- **The log.** In an accepted proof, with `M` rows per Mem instance and `M · 2³⁸ + 2⁴⁰ < p`, if
the selected rows of its Mem instances have addresses below `2³²` and its writes steps below `2³⁹`,
which the region checks and the memory bus give, the Mem segments can be put in order, and the
accesses the log keeps (`Mem.keptAccesses`: all but reads past `2³⁹`), in that order, form one log
from the start: sorted by address and step, each read returning the value of the access before it
at its address, or 0. -/
theorem ziskSystem_memLog (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid)
    (hpM : M * 2 ^ 38 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment)
    (haddr : ∀ inst ∈ w.instances (memIndex (p := p) N M hN hM prog hprog), ∀ i < M, inst.witness 6 i = 1 →
      Mem.addrVal inst i < 2 ^ 32)
    (hwrite : ∀ inst ∈ w.instances (memIndex (p := p) N M hN hM prog hprog), ∀ i < M, inst.witness 6 i = 1 →
      inst.witness 5 i = 1 → Mem.stepVal inst i < 2 ^ 39) :
    ∃ order : List (Instance (ZMod p)), (w.instances (memIndex (p := p) N M hN hM prog hprog)).Perm order ∧
      LogFrom (fun _ => (0, 0)) none (order.flatMap (Mem.keptAccesses M)) := by
  obtain ⟨n, -, hlt, hex, huniq, h0, hlink⟩ :=
    ziskSystem_memSegments N M hN hM prog hprog publics w accepts
  -- the segments in order
  obtain ⟨order, hperm, hmap⟩ :=
    exists_perm_of_segments _ (fun inst : Instance (ZMod p) => (inst.airval 0).val) n hlt hex huniq
  have hseg : ∀ k (hk : k < order.length), (order[k].airval 0).val = k := by
    intro k hk
    have := congrArg (·[k]?) hmap
    have hn : k < n := by
      have := congrArg List.length hmap
      simp only [List.length_map, List.length_range] at this
      omega
    simpa [hk, hn] using this
  have hmem : ∀ k (hk : k < order.length), order[k] ∈ w.instances (memIndex (p := p) N M hN hM prog hprog) :=
    fun k hk => hperm.symm.subset (List.getElem_mem hk)
  refine ⟨order, hperm, ?_⟩
  -- segment by segment: the log so far is from the start, and the next segment starts where it
  -- stands
  have key : ∀ k ≤ order.length,
      LogFrom (fun _ => (0, 0)) none ((order.take k).flatMap (Mem.keptAccesses M)) ∧
      ∀ hk : k < order.length,
        Mem.Carries (((order.take k).flatMap (Mem.keptAccesses M)).getLast?.or none)
          (order[k].airval 5) (order[k].airval 6) (order[k].airval 3) (order[k].airval 4) ∧
        (order[k].airval 1 = 1 →
          ((order.take k).flatMap (Mem.keptAccesses M)).getLast?.or none = none) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨trivial, fun hk => ?_⟩
      obtain ⟨-, e3, e4, e5, e6⟩ := h0 _ (hmem 0 hk) (hseg 0 hk)
      simp [Mem.Carries, e3, e4, e5, e6]
    | succ k ih =>
      intro hk
      obtain ⟨hlog, hcar⟩ := ih (by omega)
      obtain ⟨hc, hf⟩ := hcar (by omega)
      obtain ⟨hb, hl, hcon⟩ := ziskSystem_mem N M hN hM prog hprog publics w accepts (hmem k (by omega))
      obtain ⟨hseglog, hout⟩ := Mem.memAir_segment hpM hM hcon hb hl (haddr _ (hmem k (by omega)))
        (hwrite _ (hmem k (by omega))) hc hf
      rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append,
        List.flatMap_singleton, logFrom_append, List.getLast?_append, Option.or_assoc]
      refine ⟨⟨hlog, hseglog⟩, fun hk' => ?_⟩
      -- the next segment starts where this one ended
      obtain ⟨e1, e3, e4, e5, e6⟩ := hlink _ (hmem k (by omega)) _ (hmem (k + 1) hk')
        (by rw [hseg, hseg])
      rw [e3, e4, e5, e6, e1]
      exact ⟨hout, fun h => absurd h zero_ne_one⟩
  simpa using (key order.length le_rfl).1

/-! ## The Inputs -/

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- `InputData.Next` is transitive: a higher address stays higher, and the region's first word
stays itself. -/
lemma InputData.next_trans {x y z : ℕ × (ZMod p × ZMod p)} (h1 : InputData.Next x y)
    (h2 : InputData.Next y z) : InputData.Next x z := by
  unfold InputData.Next at *
  rcases h1 with h1 | rfl | ⟨h1, h1'⟩
  · rcases h2 with h2 | rfl | ⟨h2, -⟩
    · exact .inl (h1.trans h2)
    · exact .inl h1
    · exact .inl (h2 ▸ h1)
  · exact h2
  · rcases h2 with h2 | rfl | ⟨h2, h2'⟩
    · exact .inl (h1 ▸ h2)
    · exact .inr (.inr ⟨h1, h1'⟩)
    · exact .inr (.inr ⟨h1.trans h2, h2'⟩)

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- In a list of rows each following on from the one before, two rows at the same address, other
than the region's first word, hold the same value. -/
lemma InputData.same_value {l : List (ℕ × (ZMod p × ZMod p))} (h : l.IsChain InputData.Next)
    {x y : ℕ × (ZMod p × ZMod p)} (hx : x ∈ l) (hy : y ∈ l) (ha : x.1 = y.1)
    (hb : x.1 ≠ INPUT_INTERNAL_BASE_ADDR) : x.2 = y.2 := by
  have : Trans (InputData.Next (p := p)) InputData.Next InputData.Next := ⟨InputData.next_trans⟩
  have hpw := h.pairwise
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · rcases List.pairwise_iff_getElem.1 hpw i j hi hj hij with h | h | ⟨-, h⟩
    · omega
    · rw [h]
    · exact absurd (ha.trans h) hb
  · rfl
  · rcases List.pairwise_iff_getElem.1 hpw j i hj hi hij with h | h | ⟨-, h⟩
    · omega
    · rw [h]
    · exact absurd h hb

/-- **The inputs.** In an accepted proof, with `M` rows per InputData instance and
`M · 2³² + 2³⁴ < p`, every read of InputData is a read, at a word of the inputs, of a value of two
32-bit limbs; and two reads at the same address, other than the region's first word, the free
input, return the same value: the input there. -/
theorem ziskSystem_inputs (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid)
    (hpM : M * 2 ^ 32 + 2 ^ 34 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    (∀ x ∈ (w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).flatMap (InputData.accesses M),
      x.write = false ∧ INPUT_INTERNAL_BASE_ADDR ≤ x.addr ∧ x.addr ≤ INPUT_INTERNAL_END_ADDR ∧
        x.value.1.val < 2 ^ 32 ∧ x.value.2.val < 2 ^ 32) ∧
    ∀ x ∈ (w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).flatMap (InputData.accesses M),
      ∀ y ∈ (w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).flatMap (InputData.accesses M),
        x.addr = y.addr → x.addr ≠ INPUT_INTERNAL_BASE_ADDR → x.value = y.value := by
  have hp := (Fact.out : 2 ^ 36 < p)
  set L := w.instances (inputDataIndex (p := p) N M hN hM prog hprog) with hL
  have spec (inst : Instance (ZMod p)) (hinst : inst ∈ L) :
      InputBounds M inst ∧ InputRegion M inst ∧ (inputDataAir M).ConstraintsHold publics inst :=
    ⟨(ziskSystem_input_bounds accepts inst hinst).1, (ziskSystem_input_bounds accepts inst hinst).2,
      accepts.1 _ inst hinst⟩
  -- the read of a selected row is its row's entry
  have hacc (x : MemAccess (ZMod p × ZMod p)) (hx : x ∈ L.flatMap (InputData.accesses M)) :
      ∃ inst ∈ L, ∃ i < M, x = InputData.access inst i := by
    obtain ⟨inst, hinst, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact ⟨inst, hinst, i, List.mem_range.1 (List.mem_filter.1 hi).1, rfl⟩
  refine ⟨fun x hx => ?_, fun x hx y hy hxy hxb => ?_⟩
  · obtain ⟨inst, hinst, i, hi, rfl⟩ := hacc x hx
    obtain ⟨hb, hr, hc⟩ := spec inst hinst
    obtain ⟨-, -, -, ha⟩ := inputDataAir_segment (by nlinarith) hM hc hb hr
    -- a limb of two 16-bit chunks is 32-bit
    have limb (a b : ZMod p) (ha : a.val < 2 ^ 16) (hb : b.val < 2 ^ 16) :
        (a + 65536 * b).val < 2 ^ 32 := by
      have : a + 65536 * b = ((a.val + 65536 * b.val : ℕ) : ZMod p) := by
        push_cast; simp
      rw [this, ZMod.val_natCast_of_lt (by omega)]
      omega
    have c := hb.1 i hi
    exact ⟨rfl, (ha i hi).1, (ha i hi).2, limb _ _ (c 0 (by omega)) (c 1 (by omega)),
      limb _ _ (c 2 (by omega)) (c 3 (by omega))⟩
  -- the segments in order, chained from the start
  obtain ⟨n, -, hlt, hex, huniq, h0, hlink⟩ :=
    ziskSystem_inputSegments N M hN hM prog hprog publics w accepts
  obtain ⟨order, hperm, hmap⟩ :=
    exists_perm_of_segments _ (fun inst : Instance (ZMod p) => (inst.airval 0).val) n hlt hex huniq
  have hseg : ∀ k (hk : k < order.length), (order[k].airval 0).val = k := by
    intro k hk
    have := congrArg (·[k]?) hmap
    have hn : k < n := by
      have := congrArg List.length hmap
      simp only [List.length_map, List.length_range] at this
      omega
    simpa [hk, hn] using this
  have hmem : ∀ k (hk : k < order.length), order[k] ∈ L :=
    fun k hk => hperm.symm.subset (List.getElem_mem hk)
  set s0 : ℕ × (ZMod p × ZMod p) := (INPUT_INTERNAL_BASE_ADDR, (0, 0)) with hs0
  -- segment by segment: the rows so far follow on from the start, and the next segment starts
  -- where they stand
  have key : ∀ k ≤ order.length,
      (s0 :: (order.take k).flatMap (InputData.entries M)).IsChain InputData.Next ∧
      ∀ hk : k < order.length,
        (s0 :: (order.take k).flatMap (InputData.entries M)).getLast? =
          some (InputData.start order[k]) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp, fun hk => ?_⟩
      obtain ⟨-, e5, -, e3, e4⟩ := h0 _ (hmem 0 hk) (hseg 0 hk)
      have hb := input_internal_addrs.1
      simp only [List.take_zero, List.flatMap_nil, List.getLast?_singleton, InputData.start, e5,
        e3, e4, hs0, Option.some.injEq, Prod.mk.injEq, and_true]
      rw [ZMod.val_natCast_of_lt (by omega)]
    | succ k ih =>
      intro hk
      obtain ⟨hch, hlast⟩ := ih (by omega)
      obtain ⟨hb, hr, hc⟩ := spec _ (hmem k (by omega))
      obtain ⟨hsch, hslast, -, -⟩ := inputDataAir_segment (by nlinarith) hM hc hb hr
      have hne : InputData.entries M order[k] ≠ [] := by simp [InputData.entries]; omega
      rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append,
        List.flatMap_singleton, ← List.cons_append]
      refine ⟨List.isChain_append.2 ⟨hch, hsch.tail, fun x hx y hy => ?_⟩, fun hk' => ?_⟩
      · -- the segment's first row follows on from its start, where the rows so far stand
        rw [hlast (by omega), Option.mem_def, Option.some.injEq] at hx
        subst hx
        obtain ⟨z, l, hzl⟩ := List.exists_cons_of_ne_nil hne
        rw [hzl, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        rw [hzl] at hsch
        exact (List.isChain_cons_cons.1 hsch).1
      · -- the next segment starts where this one ended
        obtain ⟨-, e5, -, e3, e4⟩ := hlink _ (hmem k (by omega)) _ (hmem (k + 1) hk')
          (by rw [hseg, hseg])
        rw [List.getLast?_append_of_ne_nil _ hne, hslast]
        simp [InputData.start, e5, e3, e4]
  have hch := (key order.length le_rfl).1
  rw [List.take_length] at hch
  -- so two reads at the same address hold the same value
  have hin (x : MemAccess (ZMod p × ZMod p)) (hx : x ∈ L.flatMap (InputData.accesses M)) :
      (x.addr, x.value) ∈ s0 :: order.flatMap (InputData.entries M) := by
    obtain ⟨inst, hinst, i, hi, rfl⟩ := hacc x hx
    refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨inst, hperm.subset hinst, ?_⟩)
    exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  exact InputData.same_value hch (hin x hx) (hin y hy) hxy hxb

/-! ## The ROM's Data -/

/-- `[k, is_first, addr, ...value]`: RomData segment `k` starts with `b`: whether it is the first,
and the address and value of the row before it. -/
def romDataMsg (k : ℕ) (b : ZMod p × ZMod p × ZMod p × ZMod p) : Array (ZMod p) :=
  #[(k : ZMod p), b.1, b.2.1, b.2.2.1, b.2.2.2]

/-- The RomData segments of an accepted proof form one chain: its RomData instances are numbered
`0, …, n - 1`, one each; segment 0 is the first; and each other starts where the one before ended,
its address and value. -/
theorem ziskSystem_romDataSegments (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid)
    (publics : ℕ → ZMod p) (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ n, 0 < n ∧
      (∀ inst ∈ w.instances (romDataIndex (p := p) N M hN hM prog hprog), (inst.airval 0).val < n) ∧
      (∀ k < n, ∃ inst ∈ w.instances (romDataIndex (p := p) N M hN hM prog hprog), (inst.airval 0).val = k) ∧
      (∀ k, (w.instances (romDataIndex (p := p) N M hN hM prog hprog)).countP
        (fun inst => (inst.airval 0).val = k) ≤ 1) ∧
      (∀ inst ∈ w.instances (romDataIndex (p := p) N M hN hM prog hprog), (inst.airval 0).val = 0 →
        inst.airval 1 = 1) ∧
      (∀ i ∈ w.instances (romDataIndex (p := p) N M hN hM prog hprog),
        ∀ j ∈ w.instances (romDataIndex (p := p) N M hN hM prog hprog),
        (j.airval 0).val = (i.airval 0).val + 1 →
        j.airval 5 = i.airval 8 ∧ j.airval 3 = i.airval 6 ∧ j.airval 4 = i.airval 7) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  set L := w.instances (romDataIndex (p := p) N M hN hM prog hprog) with hL
  have one_ne := one_ne_neg_one (p := p) (by omega)
  have hseg : ∀ inst ∈ L, (inst.airval 0).val ≤ p - 1 := by
    intro inst _
    have := ZMod.val_lt (inst.airval 0)
    omega
  -- by the ledgers, only RomData pushes and pulls on its continuation bus
  have hother : ∀ j, j ≠ romDataIndex (p := p) N M hN hM prog hprog → ∀ inst,
      ((ziskSystem (p := p) N M hN hM prog hprog).formal j).ledgerPushes ROM_DATA_CONTINUATION_BUS_ID
        publics inst = [] ∧
      ((ziskSystem (p := p) N M hN hM prog hprog).formal j).ledgerPulls ROM_DATA_CONTINUATION_BUS_ID
        publics inst = [] :=
    fun j hj => ziskSystem_ledger_eq_nil N M hN hM prog hprog j (fun _ => by decide)
      (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
      (fun _ => by decide) (absurd · hj) publics
  have hg1 : pushesOn ROM_DATA_CONTINUATION_BUS_ID
      ((ziskSystem (p := p) N M hN hM prog hprog).system.globalInteractions publics) =
      [romDataMsg 0 (1, 0, 0, 0)] := by
    simp [pushesOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
      Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
      Mem.memoryStart, InputData.inputStart, RomData.romDataStart, publicOutputTerm, Main.regInit, MEMORY_BUS_ID, romDataMsg,
      System.globalEnv, MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID,
      ROM_DATA_CONTINUATION_BUS_ID, OPERATION_BUS_ID]
  have hg2 : pullsOn ROM_DATA_CONTINUATION_BUS_ID
      ((ziskSystem (p := p) N M hN hM prog hprog).system.globalInteractions publics) = [] := by
    simp [pullsOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
      Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
      Mem.memoryStart, InputData.inputStart, RomData.romDataStart, publicOutputTerm, Main.regInit, MEMORY_BUS_ID, one_ne,
      MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID, ROM_DATA_CONTINUATION_BUS_ID,
      OPERATION_BUS_ID]
  -- what each instance pulls and pushes
  have hpull (inst : Instance (ZMod p)) :
      (RomData.pullStart.eval ((romDataAir M).env publics inst) 0).msg =
        romDataMsg (inst.airval 0).val (inst.airval 1, inst.airval 5, inst.airval 3, inst.airval 4) := by
    simp [BusTerm.eval, RomData.pullStart, romDataMsg, RomData.segmentId, RomData.isFirst,
      RomData.previousSegmentAddr, RomData.previousSegmentValue]
  have hpush (inst : Instance (ZMod p)) :
      (RomData.pushEnd.eval ((romDataAir M).env publics inst) 0).msg =
        romDataMsg ((inst.airval 0).val + 1) (0, inst.airval 8, inst.airval 6, inst.airval 7) := by
    simp [BusTerm.eval, RomData.pushEnd, romDataMsg, RomData.segmentId, RomData.segmentLastAddr,
      RomData.segmentLastValue]
  have hl1 : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (romDataIndex (p := p) N M hN hM prog hprog)).ledgerPushes ROM_DATA_CONTINUATION_BUS_ID publics =
      fun inst => if inst.airval 2 = 1 then [] else
        [romDataMsg ((inst.airval 0).val + 1) (0, inst.airval 8, inst.airval 6, inst.airval 7)] := by
    funext inst
    by_cases h : inst.airval 2 = 1 <;>
      simp [FormalAir.ledgerPushes, (ziskSystem_formal_romData N M hN hM prog hprog).1,
        (ziskSystem_formal_romData N M hN hM prog hprog).2.1, RomData.pushes, h, hpush,
        MEMORY_BUS_ID, ROM_DATA_CONTINUATION_BUS_ID]
  have hl2 : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (romDataIndex (p := p) N M hN hM prog hprog)).ledgerPulls ROM_DATA_CONTINUATION_BUS_ID publics =
      fun inst =>
        [romDataMsg (inst.airval 0).val (inst.airval 1, inst.airval 5, inst.airval 3, inst.airval 4)] := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_romData N M hN hM prog hprog).1,
      (ziskSystem_formal_romData N M hN hM prog hprog).2.2, RomData.pulls, hpull]
  have epush : w.pushed publics ROM_DATA_CONTINUATION_BUS_ID (fun k =>
      ((ziskSystem (p := p) N M hN hM prog hprog).formal k).ledgerPushes
        ROM_DATA_CONTINUATION_BUS_ID publics) =
      romDataMsg 0 (1, 0, 0, 0) :: L.flatMap fun inst => if inst.airval 2 = 1 then [] else
        [romDataMsg ((inst.airval 0).val + 1) (0, inst.airval 8, inst.airval 6, inst.airval 7)] := by
    rw [System.Witness.pushed_eq_single _ _ _ _ _ fun j hj inst => (hother j hj inst).1, hg1, hl1]
    rfl
  have epull : w.pulled publics ROM_DATA_CONTINUATION_BUS_ID (fun k =>
      ((ziskSystem (p := p) N M hN hM prog hprog).formal k).ledgerPulls
        ROM_DATA_CONTINUATION_BUS_ID publics) =
      L.flatMap fun inst =>
        [romDataMsg (inst.airval 0).val (inst.airval 1, inst.airval 5, inst.airval 3, inst.airval 4)] := by
    rw [System.Witness.pulled_eq_single _ _ _ _ _ fun j hj inst => (hother j hj inst).2, hg2, hl2,
      List.nil_append]
  obtain ⟨h, hlen⟩ := ziskSystem_matched accepts (bus := ROM_DATA_CONTINUATION_BUS_ID) (by simp)
  rw [epush, epull] at h
  rw [epull] at hlen
  have hcount : ∀ m : Array (ZMod p),
      (if romDataMsg 0 (1, 0, 0, 0) = m then 1 else 0) +
          L.countP (fun inst => decide (inst.airval 2 = 1) = false ∧
            romDataMsg ((inst.airval 0).val + 1) (0, inst.airval 8, inst.airval 6, inst.airval 7) =
              m) =
        L.countP (fun inst =>
          romDataMsg (inst.airval 0).val (inst.airval 1, inst.airval 5, inst.airval 3,
            inst.airval 4) = m) := by
    intro m
    have hc := h.count_eq m
    simp only [List.count_cons, count_flatMap_ite, count_flatMap_single, beq_iff_eq] at hc
    split_ifs at hc ⊢ <;> omega
  have hinj : ∀ k ≤ p - 1, ∀ k' ≤ p - 1, ∀ b b' : ZMod p × ZMod p × ZMod p × ZMod p,
      romDataMsg k b = romDataMsg k' b' → k = k' ∧ b = b' := by
    intro k hk k' hk' b b' h
    simp only [romDataMsg, Array.mk.injEq, List.cons.injEq, and_true] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨natCast_inj (by omega) (by omega) h1, Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5))⟩
  have hwrap : ∀ b : ZMod p × ZMod p × ZMod p × ZMod p,
      romDataMsg (p - 1 + 1) b = romDataMsg 0 b := by
    intro b
    have : p - 1 + 1 = p := by omega
    simp [romDataMsg, this]
  obtain ⟨n, hn0, hlt, hex, huniq, h0, hlink, -⟩ := chain_of_counts_mod L (p - 1)
    (fun inst => (inst.airval 0).val) (fun inst => decide (inst.airval 2 = 1))
    (fun inst => (inst.airval 1, inst.airval 5, inst.airval 3, inst.airval 4))
    (fun inst => (0, inst.airval 8, inst.airval 6, inst.airval 7))
    romDataMsg _ _ (1, 0, 0, 0) hseg (by rw [length_flatMap_single] at hlen; omega) hinj hwrap
    (fun _ _ => rfl) (fun _ _ => rfl) hcount
  refine ⟨n, hn0, hlt, hex, huniq, fun inst hinst hs => ?_, fun i hi j hj hs => ?_⟩
  · have := h0 inst hinst hs
    simp only [Prod.ext_iff] at this
    exact this.1
  · have := (hlink i hi j hj hs).2
    simp only [Prod.ext_iff] at this
    exact this.2

/-- **The ROM's data, read.** In an accepted proof, every row of every RomData instance repeats an
initialization: a row of some RomData instance at `MEMORY_INIT_STEP`, with `addr_change = 1` and
`sel = 1`, and the same address and value. -/
theorem ziskSystem_romData (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid)
    (publics : ℕ → ZMod p) (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ inst ∈ w.instances (romDataIndex (p := p) N M hN hM prog hprog), ∀ i < M,
      ∃ inst' ∈ w.instances (romDataIndex (p := p) N M hN hM prog hprog), ∃ j < M,
        RomData.IsInit inst' j ∧ RomData.entry inst' j = RomData.entry inst i := by
  set L := w.instances (romDataIndex (p := p) N M hN hM prog hprog) with hL
  obtain ⟨n, -, hlt, hex, huniq, h0, hlink⟩ :=
    ziskSystem_romDataSegments N M hN hM prog hprog publics w accepts
  obtain ⟨order, hperm, hmap⟩ :=
    exists_perm_of_segments _ (fun inst : Instance (ZMod p) => (inst.airval 0).val) n hlt hex huniq
  have hseg : ∀ k (hk : k < order.length), (order[k].airval 0).val = k := by
    intro k hk
    have := congrArg (·[k]?) hmap
    have hn : k < n := by
      have := congrArg List.length hmap
      simp only [List.length_map, List.length_range] at this
      omega
    simpa [hk, hn] using this
  have hmem : ∀ k (hk : k < order.length), order[k] ∈ L :=
    fun k hk => hperm.symm.subset (List.getElem_mem hk)
  -- an address and value some initialization holds
  let Grounded (e : ZMod p × ZMod p × ZMod p) : Prop :=
    ∃ inst' ∈ L, ∃ j < M, RomData.IsInit inst' j ∧ RomData.entry inst' j = e
  -- segment by segment
  have key : ∀ k (hk : k < order.length), ∀ i < M, Grounded (RomData.entry order[k] i) := by
    intro k
    induction k with
    | zero =>
      intro hk i hi
      have hfirst := h0 _ (hmem 0 hk) (hseg 0 hk)
      rcases (romDataAir_segment hM (accepts.1 _ _ (hmem 0 hk))).1 i hi with ⟨j, hj, hji, e⟩ |
        ⟨h1, -⟩
      · exact ⟨_, hmem 0 hk, j, hj, hji, e⟩
      · rw [hfirst] at h1; exact absurd h1 one_ne_zero
    | succ k ih =>
      intro hk i hi
      have hc := accepts.1 _ _ (hmem (k + 1) hk)
      obtain ⟨hrows, -⟩ := romDataAir_segment hM hc
      rcases hrows i hi with ⟨j, hj, hji, e⟩ | ⟨-, e⟩
      · exact ⟨_, hmem (k + 1) hk, j, hj, hji, e⟩
      · -- the start of the segment: where the one before ended, its last row
        obtain ⟨e5, e3, e4⟩ := hlink _ (hmem k (by omega)) _ (hmem (k + 1) hk)
          (by rw [hseg, hseg])
        obtain ⟨-, hlast⟩ := romDataAir_segment hM (accepts.1 _ _ (hmem k (by omega)))
        rw [e]
        have : RomData.start order[k + 1] = RomData.entry order[k] (M - 1) := by
          rw [hlast]; simp [RomData.start, RomData.last, e5, e3, e4]
        rw [this]
        exact ih (by omega) (M - 1) (by omega)
  intro inst hinst i hi
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hperm.subset hinst)
  exact key k hk i hi

end Zisk

import Mathlib.Algebra.BigOperators.Ring.Finset
import Zisk.RiscV.Transpiler.Elf

/-!
# The Transpilation of an ELF File Is Valid

What the end-to-end theorem asks of a ZisK program and of the RISC-V program it runs holds of
`transpileElf E` and of `E.toRv`, for every payload ZisK's transpiler accepts
(`ElfPayload.WellFormed`) whose program fits in the ROM (`ElfPayload.Fits`): `transpileElf E` is the
transpilation of the RISC-V program (`transpileElf_translates`), and a program the machine can run
(`transpileElf_valid`).
-/

open PilLean PilLean.Utils

namespace Zisk.RiscV

/-! ## The Translations -/

/-- A translation is one instruction at the word's address, or two: the second at the internal
address. -/
lemma translate_shape (w pc ia : ℕ) (inst : Inst) :
    (∃ x, translate w pc ia inst = [(pc, x)]) ∨
      ∃ x y, translate w pc ia inst = [(pc, x), (ia, y)] := by
  cases inst with
  | r op => cases op <;> simp [translate, twoSteps]
  | i op => cases op <;> simp [translate]
  | unary op => cases op <;> simp [translate]
  | jalr => unfold translate jalr; split_ifs <;> simp [twoSteps]
  | _ => simp [translate]

/-- An instruction of a translation that stores its return address stores the address of the next
word, or, for `ecall`, of its own. -/
lemma translate_storePc (w pc ia : ℕ) (inst : Inst) :
    ∀ e ∈ translate w pc ia inst, e.2.storePc = true →
      (e.1 : ℤ) + e.2.jmp2 = pc + 4 ∨ (e.1 : ℤ) + e.2.jmp2 = pc := by
  cases inst with
  | r op =>
    cases op <;> simp [translate, twoSteps, registerOp, zextRs1, addScratch, shAddScratch, instr]
  | i op => cases op <;> simp [translate, immediateOp, nop, hint, instr] <;> split_ifs <;> simp
  | branch op => simp [translate, branchOp]; split_ifs <;> simp [instr]
  | jalr => unfold translate jalr; split_ifs <;> simp [twoSteps, instr]
  | unary op => cases op <;> simp [translate, singleSourceOp, zeroExtendH, instr]
  | _ => simp [translate, immediateOp, loadOp, storeOp, lui, auipc, jal, nop, ecall, halt, instr]

/-! ## The Code -/

/-- The address of an instruction of the code is a word's, or an internal address: odd, from `ia`
on, and below `ia` plus twice the number of instructions. -/
lemma transpileCode_addr : ∀ (ws : List (ℕ × ℕ)) (ia : ℕ), ia % 2 = 1 →
    ∀ e ∈ transpileCode ws ia, e.1 ∈ ws.map Prod.fst ∨
      (e.1 % 2 = 1 ∧ ia ≤ e.1 ∧ e.1 < ia + 2 * (transpileCode ws ia).length)
  | [], _, _ => by simp [transpileCode]
  | (a, w) :: ws, ia, hia => by
    intro e he
    rcases hd : decode w with _ | inst <;> simp only [transpileCode, hd] at he ⊢
    · rcases transpileCode_addr ws ia hia e he with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h
    · rcases translate_shape w a ia inst with ⟨x, hx⟩ | ⟨x, y, hx⟩ <;> rw [hx] at he ⊢ <;>
        simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.map_cons] at he ⊢
      · rcases he with rfl | he
        · exact .inl (.inl rfl)
        · rcases transpileCode_addr ws _ (by omega) e he with h | h
          · exact .inl (.inr h)
          · exact .inr (by omega)
      · rcases he with rfl | rfl | he
        · exact .inl (.inl rfl)
        · exact .inr (by omega)
        · rcases transpileCode_addr ws _ (by omega) e he with h | h
          · exact .inl (.inr h)
          · exact .inr (by omega)

/-- No two instructions of the code share an address, when no two words do and their addresses are
even. -/
lemma transpileCode_nodup : ∀ (ws : List (ℕ × ℕ)) (ia : ℕ), (ws.map Prod.fst).Nodup →
    (∀ x ∈ ws, x.1 % 2 = 0) → ia % 2 = 1 → ((transpileCode ws ia).map Prod.fst).Nodup
  | [], _, _, _, _ => by simp [transpileCode]
  | (a, w) :: ws, ia, hnd, hev, hia => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hev' : ∀ x ∈ ws, x.1 % 2 = 0 := fun x hx => hev x (List.mem_cons_of_mem _ hx)
    have ha : a % 2 = 0 := hev _ (List.mem_cons_self ..)
    rcases hd : decode w with _ | inst <;> simp only [transpileCode, hd]
    · exact transpileCode_nodup ws ia hnd.2 hev' hia
    rcases translate_shape w a ia inst with ⟨x, hx⟩ | ⟨x, y, hx⟩ <;> rw [hx] <;>
      simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append,
        List.map_cons, List.nodup_cons, List.mem_cons]
    · refine ⟨fun h => ?_, transpileCode_nodup ws _ hnd.2 hev' (by omega)⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      rcases transpileCode_addr ws _ (by omega) e he with h | h
      · exact hnd.1 h
      · omega
    · refine ⟨fun h => ?_, fun h => ?_, transpileCode_nodup ws _ hnd.2 hev' (by omega)⟩
      · rcases h with h | h
        · omega
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
        rcases transpileCode_addr ws _ (by omega) e he with h | h
        · exact hnd.1 h
        · omega
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
        rcases transpileCode_addr ws _ (by omega) e he with h | h
        · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
          have := hev' x hx
          omega
        · omega

/-- The translation of each word `decode` reads is in the code, at some internal address. -/
lemma translate_sub_transpileCode : ∀ (ws : List (ℕ × ℕ)) (ia : ℕ) {a w : ℕ} {inst : Inst},
    (a, w) ∈ ws → decode w = some inst →
      ∃ ia', ∀ e ∈ translate w a ia' inst, e ∈ transpileCode ws ia
  | [], _, _, _, _, h, _ => by simp at h
  | (b, v) :: ws, ia, a, w, inst, hmem, hd => by
    rcases List.mem_cons.1 hmem with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨ia, fun e he => ?_⟩
      simp only [transpileCode, hd]
      exact List.mem_append_left _ he
    · rcases hv : decode v with _ | inst' <;> simp only [transpileCode, hv]
      · exact translate_sub_transpileCode ws _ h hd
      · obtain ⟨ia', h'⟩ := translate_sub_transpileCode ws _ h hd
        exact ⟨ia', fun e he => List.mem_append_right _ (h' e he)⟩

/-- Every instruction of the code is valid, when the word after each is below `2³²`, and so are the
internal addresses the code may use: from `ia`, two for each of its instructions. -/
lemma transpileCode_valid : ∀ (ws : List (ℕ × ℕ)) (ia : ℕ), (∀ x ∈ ws, x.1 + 4 < 2 ^ 32) →
    ia + 2 * (transpileCode ws ia).length < 2 ^ 32 → ∀ e ∈ transpileCode ws ia, e.2.Valid
  | [], _, _, _ => by simp [transpileCode]
  | (a, w) :: ws, ia, hws, hia => by
    have hws' : ∀ x ∈ ws, x.1 + 4 < 2 ^ 32 := fun x hx => hws x (List.mem_cons_of_mem _ hx)
    rcases hd : decode w with _ | inst <;> simp only [transpileCode, hd] at hia ⊢
    · exact transpileCode_valid ws ia hws' hia
    · simp only [List.length_append] at hia
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact translate_valid w (hws _ List.mem_cons_self) (by omega) _ e he
      · exact transpileCode_valid ws _ hws' (by omega) e he

/-- An instruction of the code that stores its return address stores the address of a word of the
code, or of the word after one. -/
lemma transpileCode_storePc : ∀ (ws : List (ℕ × ℕ)) (ia : ℕ), ∀ e ∈ transpileCode ws ia,
    e.2.storePc = true → ∃ x ∈ ws, (e.1 : ℤ) + e.2.jmp2 = x.1 + 4 ∨ (e.1 : ℤ) + e.2.jmp2 = x.1
  | [], _ => by simp [transpileCode]
  | (a, w) :: ws, ia => by
    unfold transpileCode
    split
    · intro e he hs
      rcases List.mem_append.1 he with he | he
      · exact ⟨(a, w), List.mem_cons_self .., translate_storePc _ _ _ _ e he hs⟩
      · obtain ⟨x, hx, h⟩ := transpileCode_storePc ws _ e he hs
        exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    · intro e he hs
      obtain ⟨x, hx, h⟩ := transpileCode_storePc ws ia e he hs
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-! ## A Program of a List -/

/-- In a program of a list with no two instructions at the same address, the instruction at the
address of each is that one. -/
lemma Program.atNat_ofList {l : List (ℕ × Instr)} (d : List DataRow)
    (hl : (l.map Prod.fst).Nodup) {e : ℕ × Instr} (he : e ∈ l) :
    (Program.ofList l d).atNat e.1 = e.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  unfold Program.atNat
  simp only [Program.ofList]
  split
  next r hr =>
    have hrl := List.mem_range.1 (List.mem_of_find?_eq_some hr)
    have hp := List.find?_some hr
    simp only [List.getD_eq_getElem _ _ hrl, decide_eq_true_eq] at hp ⊢
    have : r = i := (List.Nodup.getElem_inj_iff hl (hi := by simpa using hrl)
      (hj := by simpa using hi)).1 (by simpa using hp)
    subst this
    rfl
  next hnone =>
    rw [List.find?_eq_none] at hnone
    exact absurd (by simp [List.getElem?_eq_getElem hi]) (hnone i (List.mem_range.2 hi))

/-! ## Words of Bytes -/

/-- A word of `n + 1` bytes is its first byte, and 256 times the word of the next `n`. -/
lemma loadN_succ (mem : ℕ → ℕ) (a n : ℕ) :
    loadN mem a (n + 1) = mem a + 256 * loadN mem (a + 1) n := by
  unfold loadN
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [show a + (k + 1) = a + 1 + k by omega, pow_succ]
    ring

/-- A word of `n` bytes is below `256 ^ n`. -/
lemma loadN_lt {mem : ℕ → ℕ} : ∀ {n a : ℕ}, (∀ i < n, mem (a + i) < 256) → loadN mem a n < 256 ^ n
  | 0, _, _ => by simp [loadN]
  | n + 1, a, h => by
    rw [loadN_succ, pow_succ]
    have h0 := h 0 (by omega)
    have := loadN_lt (n := n) (a := a + 1) fun i hi => by
      rw [show a + 1 + i = a + (i + 1) by omega]; exact h _ (by omega)
    simp only [add_zero] at h0
    omega

/-- The `k`-th byte of a word of `n` bytes. -/
lemma loadN_byte {mem : ℕ → ℕ} : ∀ {n a k : ℕ}, (∀ i < n, mem (a + i) < 256) → k < n →
    loadN mem a n / 256 ^ k % 256 = mem (a + k)
  | 0, _, _, _, hk => absurd hk (by omega)
  | n + 1, a, k, h, hk => by
    have h0 := h 0 (by omega)
    simp only [add_zero] at h0
    rw [loadN_succ]
    cases k with
    | zero => simp; omega
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul,
        show (mem a + 256 * loadN mem (a + 1) n) / 256 = loadN mem (a + 1) n by omega,
        loadN_byte (fun i hi => by
          rw [show a + 1 + i = a + (i + 1) by omega]; exact h _ (by omega)) (by omega),
        show a + 1 + k = a + (k + 1) by omega]

/-! ## Merging Intervals -/

open ElfPayload in
/-- Each segment `mergeRo` gives starts where one it was given does. -/
lemma mergeRo_start : ∀ (l : List (ℕ × ℕ)), ∀ o ∈ mergeRo l, ∃ x ∈ l, o.1 = x.1
  | [] => by simp [mergeRo]
  | [c] => by simp [mergeRo]
  | c :: n :: rest => by
    intro o ho
    unfold mergeRo at ho
    split_ifs at ho with hm
    · obtain ⟨x, hx, e⟩ := mergeRo_start _ o ho
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨c, List.mem_cons_self .., e⟩
      · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), e⟩
    · rcases List.mem_cons.1 ho with rfl | ho
      · exact ⟨o, List.mem_cons_self .., rfl⟩
      · obtain ⟨x, hx, e⟩ := mergeRo_start _ o ho
        exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
termination_by l => l.length

open ElfPayload in
/-- The segments `mergeRo` gives of segments in order that do not overlap are in order,
and do not overlap even padded to 32 bytes. -/
lemma mergeRo_pairwise : ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun x y => x.1 + x.2 ≤ y.1) →
    (mergeRo l).Pairwise (fun x y => x.1 + roundUp32 x.2 ≤ y.1)
  | [], _ => by simp [mergeRo]
  | [c], _ => by simp [mergeRo]
  | c :: n :: rest, h => by
    simp only [List.pairwise_cons, List.mem_cons] at h
    obtain ⟨hc, hn, hrest⟩ := h
    have hcn := hc n (.inl rfl)
    unfold mergeRo
    split_ifs with hm
    · refine mergeRo_pairwise _ (List.pairwise_cons.2 ⟨fun y hy => ?_, hrest⟩)
      have := hn y hy
      dsimp only
      omega
    · refine List.pairwise_cons.2
        ⟨fun o ho => ?_, mergeRo_pairwise _ (List.pairwise_cons.2 ⟨hn, hrest⟩)⟩
      obtain ⟨x, hx, e⟩ := mergeRo_start _ o ho
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hn x hx
        omega
termination_by l => l.length

open ElfPayload in
/-- What `mergeRo` gives covers what it was given. -/
lemma mergeRo_cover : ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun x y => x.1 + x.2 ≤ y.1) →
    ∀ x ∈ l, ∀ a, x.1 ≤ a → a < x.1 + x.2 → ∃ o ∈ mergeRo l, o.1 ≤ a ∧ a < o.1 + o.2
  | [], _ => by simp
  | [c], _ => by
    simp only [mergeRo, List.mem_singleton, exists_eq_left, forall_eq]
    exact fun _ h1 h2 => ⟨h1, h2⟩
  | c :: n :: rest, h => by
    intro x hx a h1 h2
    simp only [List.pairwise_cons, List.mem_cons] at h
    obtain ⟨hc, hn, hrest⟩ := h
    have hcn := hc n (.inl rfl)
    unfold mergeRo
    split_ifs with hm
    · have hp : ((c.1, n.1 - c.1 + n.2) :: rest).Pairwise (fun x y => x.1 + x.2 ≤ y.1) :=
        List.pairwise_cons.2 ⟨fun y hy => by have := hn y hy; dsimp only; omega, hrest⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact mergeRo_cover _ hp _ (List.mem_cons_self ..) a h1 (by dsimp only; omega)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact mergeRo_cover _ hp _ (List.mem_cons_self ..) a (by dsimp only; omega)
          (by dsimp only; omega)
      · exact mergeRo_cover _ hp _ (List.mem_cons_of_mem _ hx) a h1 h2
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨x, List.mem_cons_self .., h1, h2⟩
      · obtain ⟨o, ho, h⟩ := mergeRo_cover _ (List.pairwise_cons.2 ⟨hn, hrest⟩) x hx a h1 h2
        exact ⟨o, List.mem_cons_of_mem _ ho, h⟩
termination_by l => l.length

open ElfPayload in
/-- What holds of the segments `mergeRo` is given, and of each merge of two, holds of
those it gives. -/
lemma mergeRo_forall (P : ℕ × ℕ → Prop)
    (hP : ∀ c n, P c → P n → c.1 + c.2 ≤ n.1 → P (c.1, n.1 - c.1 + n.2)) :
    ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun x y => x.1 + x.2 ≤ y.1) → (∀ x ∈ l, P x) →
      ∀ o ∈ mergeRo l, P o
  | [], _, _ => by simp [mergeRo]
  | [c], _, h => by simpa [mergeRo] using h
  | c :: n :: rest, h, hl => by
    simp only [List.pairwise_cons, List.mem_cons] at h
    obtain ⟨hc, hn, hrest⟩ := h
    have hcn := hc n (.inl rfl)
    unfold mergeRo
    split_ifs with hm
    · refine mergeRo_forall P hP _
        (List.pairwise_cons.2 ⟨fun y hy => by have := hn y hy; dsimp only; omega, hrest⟩)
        fun x hx => ?_
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hP c n (hl c (by simp)) (hl n (by simp)) hcn
      · exact hl x (by simp [hx])
    · intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · exact hl o (by simp)
      · exact mergeRo_forall P hP _ (List.pairwise_cons.2 ⟨hn, hrest⟩)
          (fun x hx => hl x (List.mem_cons_of_mem _ hx)) o ho
termination_by l => l.length

open ElfPayload in
/-- Each interval `mergeRw` gives starts where one it was given does. -/
lemma mergeRw_start : ∀ (l : List (ℕ × ℕ)), ∀ o ∈ mergeRw l, ∃ x ∈ l, o.1 = x.1
  | [] => by simp [mergeRw]
  | [c] => by simp [mergeRw]
  | c :: n :: rest => by
    intro o ho
    unfold mergeRw at ho
    split_ifs at ho with hm
    · obtain ⟨x, hx, e⟩ := mergeRw_start _ o ho
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨c, List.mem_cons_self .., e⟩
      · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), e⟩
    · rcases List.mem_cons.1 ho with rfl | ho
      · exact ⟨o, List.mem_cons_self .., rfl⟩
      · obtain ⟨x, hx, e⟩ := mergeRw_start _ o ho
        exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
termination_by l => l.length

open ElfPayload in
/-- The intervals `mergeRw` gives of intervals sorted by their start are apart, in order. -/
lemma mergeRw_pairwise : ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun x y => x.1 ≤ y.1) →
    (mergeRw l).Pairwise (fun x y => x.2 < y.1)
  | [], _ => by simp [mergeRw]
  | [c], _ => by simp [mergeRw]
  | c :: n :: rest, h => by
    simp only [List.pairwise_cons, List.mem_cons] at h
    obtain ⟨hc, hn, hrest⟩ := h
    unfold mergeRw
    split_ifs with hm
    · exact mergeRw_pairwise _ (List.pairwise_cons.2 ⟨fun y hy => hc y (.inr hy), hrest⟩)
    · refine List.pairwise_cons.2
        ⟨fun o ho => ?_, mergeRw_pairwise _ (List.pairwise_cons.2 ⟨hn, hrest⟩)⟩
      obtain ⟨x, hx, e⟩ := mergeRw_start _ o ho
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hn x hx
        omega
termination_by l => l.length

open ElfPayload in
/-- What `mergeRw` gives covers what it was given. -/
lemma mergeRw_cover : ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun x y => x.1 ≤ y.1) →
    ∀ x ∈ l, ∀ a, x.1 ≤ a → a < x.2 → ∃ o ∈ mergeRw l, o.1 ≤ a ∧ a < o.2
  | [], _ => by simp
  | [c], _ => by
    simp only [mergeRw, List.mem_singleton, exists_eq_left, forall_eq]
    exact fun _ h1 h2 => ⟨h1, h2⟩
  | c :: n :: rest, h => by
    intro x hx a h1 h2
    simp only [List.pairwise_cons, List.mem_cons] at h
    obtain ⟨hc, hn, hrest⟩ := h
    have hcn := hc n (.inl rfl)
    unfold mergeRw
    split_ifs with hm
    · have hp : ((c.1, max c.2 n.2) :: rest).Pairwise (fun x y => x.1 ≤ y.1) :=
        List.pairwise_cons.2 ⟨fun y hy => hc y (.inr hy), hrest⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact mergeRw_cover _ hp _ (List.mem_cons_self ..) a h1 (by dsimp only; omega)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact mergeRw_cover _ hp _ (List.mem_cons_self ..) a (by dsimp only; omega)
          (by dsimp only; omega)
      · exact mergeRw_cover _ hp _ (List.mem_cons_of_mem _ hx) a h1 h2
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨x, List.mem_cons_self .., h1, h2⟩
      · obtain ⟨o, ho, h⟩ := mergeRw_cover _ (List.pairwise_cons.2 ⟨hn, hrest⟩) x hx a h1 h2
        exact ⟨o, List.mem_cons_of_mem _ ho, h⟩
termination_by l => l.length

open ElfPayload in
/-- What holds of the intervals `mergeRw` is given, and of each merge of two, holds of those it
gives. -/
lemma mergeRw_forall (P : ℕ × ℕ → Prop) (hP : ∀ c n, P c → P n → P (c.1, max c.2 n.2)) :
    ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, P x) → ∀ o ∈ mergeRw l, P o
  | [], _ => by simp [mergeRw]
  | [c], h => by simpa [mergeRw] using h
  | c :: n :: rest, hl => by
    unfold mergeRw
    split_ifs with hm
    · refine mergeRw_forall P hP _ fun x hx => ?_
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hP c n (hl c (by simp)) (hl n (by simp))
      · exact hl x (by simp [hx])
    · intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · exact hl o (by simp)
      · exact mergeRw_forall P hP _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) o ho
termination_by l => l.length

/-! ## The Payload's Memory and Code -/

namespace ElfPayload

variable {E : ElfPayload}

/-- Whether two segments overlap does not depend on their order. -/
instance : Std.Symm DataSection.Disjoint := ⟨fun _ _ h => h.symm⟩

/-- A byte of a segment is below 256. -/
lemma _root_.Zisk.RiscV.DataSection.byte_lt (s : DataSection) (i : ℕ) : s.byte i < 256 :=
  (s.bytes.getD i 0).isLt

/-- A byte of the memory is below 256. -/
lemma byte_lt (a : ℕ) : E.byte a < 256 := by
  unfold byte; split <;> [exact DataSection.byte_lt _ _; omega]

/-- A non-zero byte of the memory is a non-zero byte of a data segment. -/
lemma byte_ne_zero {a : ℕ} (h : E.byte a ≠ 0) :
    ∃ s ∈ E.readOnly ++ E.writable, s.has a ∧ s.byte (a - s.addr) ≠ 0 := by
  unfold byte at h
  split at h
  next s hs => exact ⟨s, List.mem_of_find?_eq_some hs, by simpa using List.find?_some hs, h⟩
  next => exact absurd rfl h

/-- The byte of the memory at an address of a data segment is that segment's. -/
lemma byte_eq (hE : E.WellFormed) {s : DataSection} (hs : s ∈ E.readOnly ++ E.writable) {a : ℕ}
    (ha : s.has a) : E.byte a = s.byte (a - s.addr) := by
  unfold byte
  split
  next t ht =>
    by_cases hts : t = s
    · rw [hts]
    have hd := hE.disjoint.forall (List.mem_of_find?_eq_some ht) hs hts
    have h1 : t.addr ≤ a ∧ a < t.addr + t.bytes.length := by
      simpa [DataSection.has] using List.find?_some ht
    have h2 : s.addr ≤ a ∧ a < s.addr + s.bytes.length := by
      simpa [DataSection.has] using ha
    unfold DataSection.Disjoint DataSection.limit at hd
    omega
  next hn => exact absurd ha (by simpa using List.find?_eq_none.1 hn s hs)

/-- The words of the code, at their addresses. -/
lemma mem_codeWords {a w : ℕ} : (a, w) ∈ E.codeWords ↔
    ∃ s ∈ E.exec, ∃ k < s.bytes.length / 4, s.addr + 4 * k = a ∧ loadN s.byte (4 * k) 4 = w := by
  simp [codeWords, DataSection.words]

/-- A word of the code is in the ROM, at a 4-aligned address. -/
lemma codeWords_addr (hE : E.WellFormed) {x : ℕ × ℕ} (hx : x ∈ E.codeWords) :
    ROM_ADDR ≤ x.1 ∧ x.1 + 4 ≤ ROM_ADDR + ROM_SIZE ∧ x.1 % 4 = 0 := by
  obtain ⟨a, w⟩ := x
  obtain ⟨s, hs, k, hk, rfl, -⟩ := mem_codeWords.1 hx
  have := hE.exec s hs
  unfold DataSection.limit at this
  omega

/-- No two words of the code share an address. -/
lemma codeWords_nodup (hE : E.WellFormed) : (E.codeWords.map Prod.fst).Nodup := by
  rw [codeWords, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun s _ => ?_, hE.exec_disjoint.imp fun {s t} hst => ?_⟩
  · simp only [DataSection.words, List.map_map]
    exact (List.nodup_range).map (fun i j h => by simp at h; omega)
  · simp only [Function.onFun, DataSection.words, List.map_map]
    intro a ha hb
    simp only [List.mem_map, List.mem_range, Function.comp] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, hij⟩ := hb
    unfold DataSection.Disjoint DataSection.limit at hst
    omega

/-- The word of the code at an address is a word of the code. -/
lemma mem_of_code {a w : ℕ} (h : E.code a = some w) : (a, w) ∈ E.codeWords := by
  unfold code at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hx
  simp only [decide_eq_true_eq] at this
  rw [← this]
  exact List.mem_of_find?_eq_some hx

/-- A word of the code is the code's word at its address. -/
lemma code_of_mem {x : ℕ × ℕ} (hx : x ∈ E.codeWords) : ∃ w, E.code x.1 = some w := by
  unfold code
  have hsome : (E.codeWords.find? (·.1 = x.1)).isSome := List.find?_isSome.2 ⟨x, hx, by simp⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  exact ⟨y.2, by rw [hy]; rfl⟩

/-- The byte of the RISC-V program's memory at an address of an executable segment is that
segment's. -/
lemma memByte_eq (hE : E.WellFormed) {s : DataSection} (hs : s ∈ E.exec) {a : ℕ}
    (ha : s.has a) : E.memByte a = s.byte (a - s.addr) := by
  unfold memByte
  split
  next t ht =>
    by_cases hts : t = s
    · rw [hts]
    have hd := hE.exec_disjoint.forall (List.mem_of_find?_eq_some ht) hs hts
    have h1 : t.addr ≤ a ∧ a < t.addr + t.bytes.length := by
      simpa [DataSection.has] using List.find?_some ht
    have h2 : s.addr ≤ a ∧ a < s.addr + s.bytes.length := by
      simpa [DataSection.has] using ha
    unfold DataSection.Disjoint DataSection.limit at hd
    omega
  next hn => exact absurd ha (by simpa using List.find?_eq_none.1 hn s hs)

/-- A byte of the RISC-V program's memory is below 256. -/
lemma memByte_lt (a : ℕ) : E.memByte a < 256 := by
  unfold memByte; split <;> [exact DataSection.byte_lt _ _; exact byte_lt _]

/-- The code is in the RISC-V program's memory. -/
lemma code_in_data (hE : E.WellFormed) {a w : ℕ} (h : E.code a = some w) :
    loadN E.memByte a 4 = w := by
  obtain ⟨s, hs, k, hk, rfl, rfl⟩ := mem_codeWords.1 (mem_of_code h)
  unfold loadN
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h4 : 4 * k + 4 ≤ s.bytes.length := by omega
  have hmem : s.has (s.addr + 4 * k + i) := by
    simp only [DataSection.has, decide_eq_true_eq]
    omega
  rw [memByte_eq hE hs hmem, show s.addr + 4 * k + i - s.addr = 4 * k + i by omega]

/-- An execute-only byte is a byte of a word of the code. -/
lemma execOnly_code (hE : E.WellFormed) {a : ℕ} (h : E.ExecOnly a) :
    ∃ c w, E.code c = some w ∧ c ≤ a ∧ a < c + 4 := by
  obtain ⟨s, hs, -, ha⟩ := h
  simp only [DataSection.has, decide_eq_true_eq] at ha
  obtain ⟨-, -, -, hlen⟩ := hE.exec s hs
  have hk : (a - s.addr) / 4 < s.bytes.length / 4 := by omega
  obtain ⟨w, hw⟩ := code_of_mem (mem_codeWords.2 ⟨s, hs, _, hk, rfl, rfl⟩)
  exact ⟨_, w, hw, by omega, by omega⟩

/-- The bytes ZisK's memory holds are the RISC-V program's: all but the execute-only ones. -/
lemma byte_eq_memByte (hE : E.WellFormed) {a : ℕ} (ha : ¬ E.ExecOnly a) :
    E.byte a = E.memByte a := by
  unfold memByte
  split
  next s hs =>
    have hh : s.has a := by simpa using List.find?_some hs
    have hro : s ∈ E.readOnly := by
      by_contra h
      exact ha ⟨s, List.mem_of_find?_eq_some hs, h, hh⟩
    exact byte_eq hE (List.mem_append_left _ hro) hh
  next => rfl

/-- The code is in the ROM, at 4-aligned addresses. -/
lemma code_in_rom (hE : E.WellFormed) {a w : ℕ} (h : E.code a = some w) :
    ROM_ADDR ≤ a ∧ a + 4 ≤ ROM_ADDR + ROM_SIZE ∧ a % 4 = 0 :=
  codeWords_addr hE (mem_of_code h)

end ElfPayload

/-- **The RISC-V program of an ELF file.** Its code is the words of the executable segments, its
memory the bytes of all its segments, of which those of the executable segments that are not
readable are execute-only, and it starts at the file's entry. -/
def ElfPayload.toRv (E : ElfPayload) (hE : E.WellFormed) : RvProgram where
  code := E.code
  entry := E.entry
  data := E.memByte
  data_lt := ElfPayload.memByte_lt
  execOnly := E.ExecOnly
  execOnly_code _ h := ElfPayload.execOnly_code hE h
  code_in_data _ _ h := ElfPayload.code_in_data hE h
  code_in_rom _ _ h := ElfPayload.code_in_rom hE h
  entry_code := hE.entry

/-! ## The Data Rows -/

namespace ElfPayload

variable {E : ElfPayload}

/-- The end of the ROM. -/
local notation "ROM_END" => ROM_ADDR + ROM_SIZE

/-- The end of the RAM. -/
local notation "RAM_END" => RAM_ADDR + RAM_WINDOW_SIZE

/-- The read-only segments in the ROM, sorted, are the read-only segments in the ROM. -/
lemma mem_romSections {s : DataSection} : s ∈ E.romSections ↔ s ∈ E.readOnly ∧ s.inRom := by
  simp [romSections, (List.mergeSort_perm _ _).mem_iff]

/-- The read-only segments in the ROM, sorted, are in order, apart. -/
lemma romSections_pairwise (hE : E.WellFormed) :
    (E.romSections.map fun s => (s.addr, s.bytes.length)).Pairwise
      (fun x y => x.1 + x.2 ≤ y.1) := by
  have hsort : E.romSections.Pairwise fun s t => decide (s.addr ≤ t.addr) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; omega)
      (fun a b => by simp; omega) _
  have hdisj : E.romSections.Pairwise DataSection.Disjoint :=
    ((List.mergeSort_perm _ _).pairwise_iff (fun h => h.symm)).2
      (hE.disjoint.sublist ((List.filter_sublist).trans (List.sublist_append_left _ _)))
  rw [List.pairwise_map]
  refine (hsort.and hdisj).imp_of_mem fun {s t} hs ht ⟨h1, h2⟩ => ?_
  have hne := hE.nonempty s (List.mem_append_left _ (mem_romSections.1 hs).1)
  have hne' := hE.nonempty t (List.mem_append_left _ (mem_romSections.1 ht).1)
  simp only [decide_eq_true_eq] at h1
  unfold DataSection.Disjoint DataSection.limit at h2
  dsimp only
  omega

/-- A block of the ROM is in a merged segment, padded. -/
lemma mem_romBlocks {b : ℕ} : b ∈ E.romBlocks ↔
    ∃ o ∈ mergeRo (E.romSections.map fun s => (s.addr, s.bytes.length)),
      ∃ k < roundUp32 o.2 / 32, b = o.1 + 32 * k := by
  simp only [romBlocks, List.mem_flatMap, List.mem_map, List.mem_range]
  exact exists_congr fun o => and_congr_right fun _ => exists_congr fun k => by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩

/-- A merged segment of the ROM is 8-aligned, in the ROM, and ends in it once padded to 32 bytes. -/
lemma mergeRo_romSections (hE : E.WellFormed) :
    ∀ o ∈ mergeRo (E.romSections.map fun s => (s.addr, s.bytes.length)),
      o.1 % 8 = 0 ∧ ROM_ADDR ≤ o.1 ∧ o.1 + roundUp32 o.2 ≤ ROM_END := by
  intro o ho
  refine ⟨(hE.rom o ho).1, mergeRo_forall (fun o => ROM_ADDR ≤ o.1) (fun c n hc hn hcn => hc) _
    (romSections_pairwise hE) (fun x hx => ?_) o ho, (hE.rom o ho).2⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  obtain ⟨-, hrom⟩ := mem_romSections.1 hs
  simp only [DataSection.inRom, decide_eq_true_eq] at hrom
  exact hrom.1

/-- A block of the ROM is 8-aligned, and its 32 bytes are in the ROM. -/
lemma romBlocks_bound (hE : E.WellFormed) {b : ℕ} (hb : b ∈ E.romBlocks) :
    b % 8 = 0 ∧ ROM_ADDR ≤ b ∧ b + 32 ≤ ROM_END := by
  obtain ⟨o, ho, k, hk, rfl⟩ := mem_romBlocks.1 hb
  have := mergeRo_romSections hE o ho
  unfold roundUp32 at hk this
  omega

/-- No two blocks of the ROM overlap. -/
lemma romBlocks_pairwise (hE : E.WellFormed) :
    E.romBlocks.Pairwise fun b b' => b + 32 ≤ b' ∨ b' + 32 ≤ b := by
  rw [romBlocks, List.pairwise_flatMap]
  refine ⟨fun o _ => ?_, (mergeRo_pairwise _ (romSections_pairwise hE)).imp fun {o o'} h => ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp fun h => by omega
  · intro x hx y hy
    simp only [List.mem_map, List.mem_range] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, -, rfl⟩ := hy
    unfold roundUp32 at hi h
    omega

/-- A data segment in the RAM, trimmed and widened, is in the RAM, 32-aligned, and not empty. -/
lemma expand_bound {s : DataSection} (hs : RAM_ADDR ≤ s.addr ∧ s.limit ≤ RAM_END)
    {iv : ℕ × ℕ} (h : expand s = some iv) :
    RAM_ADDR ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ RAM_END ∧ iv.1 % 32 = 0 ∧ iv.2 % 32 = 0 := by
  unfold expand at h
  simp only at h
  split_ifs at h with hc
  obtain rfl := (Option.some.inj h).symm
  unfold DataSection.limit at hs
  dsimp only
  simp only [RAM_ADDR, RAM_WINDOW_SIZE] at hs ⊢
  refine ⟨le_max_right _ _, hc.2, by omega, ?_, by omega⟩
  rcases le_total ((s.addr + s.bytes.findIdx (· != 0)) / 32 * 32) 0xC000_0000 with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h]; omega

/-- A non-zero byte of a data segment in the RAM is in it, trimmed and widened. -/
lemma expand_cover {s : DataSection} (hs : RAM_ADDR ≤ s.addr) {i : ℕ} (hi : i < s.bytes.length)
    (h : s.byte i ≠ 0) : ∃ iv, expand s = some iv ∧ iv.1 ≤ s.addr + i ∧ s.addr + i < iv.2 := by
  have hbi : (s.bytes[i] != 0) = true := by
    simp only [DataSection.byte, List.getD_eq_getElem _ _ hi] at h
    simp only [bne_iff_ne, ne_eq]
    intro he
    exact h (by rw [he]; rfl)
  -- the first non-zero byte is at `i` or before, the last at `i` or after
  have hfirst : s.bytes.findIdx (· != 0) ≤ i := by
    by_contra hlt
    have := List.not_of_lt_findIdx (p := (· != 0)) (Nat.lt_of_not_le hlt)
    simp_all
  have hlast : s.bytes.reverse.findIdx (· != 0) ≤ s.bytes.length - 1 - i := by
    by_contra hlt
    have := List.not_of_lt_findIdx (p := (· != 0)) (Nat.lt_of_not_le hlt)
    have e : s.bytes.length - 1 - (s.bytes.length - 1 - i) = i := by omega
    simp only [List.getElem_reverse, e] at this
    simp_all
  unfold expand
  simp only
  split_ifs with hc
  swap
  · exact absurd ⟨by omega, by
      have := Nat.div_mul_le_self (s.addr + s.bytes.findIdx (· != 0)) 32
      rw [max_lt_iff]; omega⟩ hc
  refine ⟨_, rfl, ?_, by dsimp only; omega⟩
  dsimp only
  rw [max_le_iff]
  exact ⟨(Nat.div_mul_le_self _ _).trans (by omega), hs.trans (by omega)⟩

variable (E) in
/-- The intervals of the RAM, sorted and merged. -/
def ramIntervals : List (ℕ × ℕ) :=
  mergeRw ((E.ramSections.filterMap expand).mergeSort fun x y => decide (x.1 ≤ y.1))

/-- An interval of the RAM is in the RAM, 32-aligned, and not empty. -/
lemma ramIntervals_bound (hE : E.WellFormed) : ∀ o ∈ E.ramIntervals,
    RAM_ADDR ≤ o.1 ∧ o.1 < o.2 ∧ o.2 ≤ RAM_END ∧ o.1 % 32 = 0 ∧ o.2 % 32 = 0 := by
  refine mergeRw_forall _ (fun c n hc hn => ?_) _ fun x hx => ?_
  · dsimp only
    rcases le_total c.2 n.2 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  · obtain ⟨s, hs, hx⟩ := List.mem_filterMap.1 ((List.mergeSort_perm _ _).mem_iff.1 hx)
    exact expand_bound (hE.ram s hs) hx

/-- A block of the RAM is in an interval of it, and kept. -/
lemma mem_ramBlocks {b : ℕ} : b ∈ E.ramBlocks ↔ ∃ o ∈ E.ramIntervals, b ∈ E.keptBlocks o := by
  simp [ramBlocks, ramIntervals]

/-- A kept block of an interval is in it. -/
lemma mem_keptBlocks {o : ℕ × ℕ} {b : ℕ} (h : b ∈ E.keptBlocks o) :
    ∃ j < (o.2 - o.1) / 32, b = o.1 + 32 * j := by
  simp only [keptBlocks, List.mem_map, List.mem_filter, List.mem_range] at h
  obtain ⟨j, ⟨hj, -⟩, rfl⟩ := h
  exact ⟨j, hj, rfl⟩

/-- A block of the RAM is 8-aligned, and its 32 bytes are in the RAM. -/
lemma ramBlocks_bound (hE : E.WellFormed) {b : ℕ} (hb : b ∈ E.ramBlocks) :
    b % 8 = 0 ∧ RAM_ADDR ≤ b ∧ b + 32 ≤ RAM_END := by
  obtain ⟨o, ho, hb⟩ := mem_ramBlocks.1 hb
  obtain ⟨j, hj, rfl⟩ := mem_keptBlocks hb
  have := ramIntervals_bound hE o ho
  omega

/-- No two blocks of the RAM overlap. -/
lemma ramBlocks_pairwise :
    E.ramBlocks.Pairwise fun b b' => b + 32 ≤ b' ∨ b' + 32 ≤ b := by
  have hsort := List.pairwise_mergeSort (le := fun x y : ℕ × ℕ => decide (x.1 ≤ y.1))
    (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega)
    (E.ramSections.filterMap expand)
  rw [ramBlocks, List.pairwise_flatMap]
  refine ⟨fun o _ => ?_, (mergeRw_pairwise _ (hsort.imp fun h => by simpa using h)).imp_of_mem
    fun {o o'} _ ho' h => ?_⟩
  · simp only [keptBlocks, List.pairwise_map]
    exact (List.pairwise_lt_range.sublist List.filter_sublist).imp fun h => by omega
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_keptBlocks hx
    obtain ⟨j, -, rfl⟩ := mem_keptBlocks hy
    omega

/-- No block of the ROM overlaps one of the RAM, and no two blocks overlap. -/
lemma blocks_pairwise (hE : E.WellFormed) :
    (E.romBlocks ++ E.ramBlocks).Pairwise fun b b' => b + 32 ≤ b' ∨ b' + 32 ≤ b := by
  refine List.pairwise_append.2 ⟨romBlocks_pairwise hE, ramBlocks_pairwise, fun b hb b' hb' => ?_⟩
  have := romBlocks_bound hE hb
  have := ramBlocks_bound hE hb'
  simp only [ROM_ADDR, ROM_SIZE, RAM_ADDR] at *
  omega

/-- Every non-zero byte of the memory is in a block. -/
lemma blocks_cover (hE : E.WellFormed) {a : ℕ} (h : E.byte a ≠ 0) :
    ∃ b ∈ E.romBlocks ++ E.ramBlocks, b ≤ a ∧ a < b + 32 := by
  obtain ⟨s, hs, ha, hnz⟩ := byte_ne_zero h
  have ha' := ha
  simp only [DataSection.has, decide_eq_true_eq] at ha'
  by_cases hrom : s ∈ E.readOnly ∧ s.inRom = true
  · -- in a merged segment of the ROM
    obtain ⟨o, ho, h1, h2⟩ := mergeRo_cover _ (romSections_pairwise hE) (s.addr, s.bytes.length)
      (List.mem_map.2 ⟨s, mem_romSections.2 hrom, rfl⟩) a ha'.1 ha'.2
    refine ⟨o.1 + 32 * ((a - o.1) / 32), List.mem_append_left _ (mem_romBlocks.2
      ⟨o, ho, (a - o.1) / 32, ?_, rfl⟩), by omega, by omega⟩
    unfold roundUp32
    omega
  · -- in an interval of the RAM, in a block that is not zero
    have hram : s ∈ E.ramSections := by
      rcases List.mem_append.1 hs with hs | hs
      · exact List.mem_append_left _ (List.mem_filter.2 ⟨hs, by simpa [hs] using hrom⟩)
      · exact List.mem_append_right _ hs
    have hb := hE.ram s hram
    obtain ⟨iv, hiv, h1, h2⟩ := expand_cover hb.1 (i := a - s.addr) (by omega) hnz
    have hiv' : iv ∈ (E.ramSections.filterMap expand).mergeSort fun x y => decide (x.1 ≤ y.1) :=
      (List.mergeSort_perm _ _).mem_iff.2 (List.mem_filterMap.2 ⟨s, hram, hiv⟩)
    have hsort := List.pairwise_mergeSort (le := fun x y : ℕ × ℕ => decide (x.1 ≤ y.1))
      (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega)
      (E.ramSections.filterMap expand)
    obtain ⟨o, ho, h3, h4⟩ := mergeRw_cover _ (hsort.imp fun h => by simpa using h) iv hiv' a
      (by omega) (by omega)
    have hob := ramIntervals_bound hE o ho
    have hz : E.zeroBlock (o.1 + 32 * ((a - o.1) / 32)) = false := by
      by_contra hz
      simp only [Bool.not_eq_false, zeroBlock, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at hz
      have := hz ((a - o.1) % 32) (by omega)
      rw [show o.1 + 32 * ((a - o.1) / 32) + (a - o.1) % 32 = a by omega] at this
      exact h this
    refine ⟨o.1 + 32 * ((a - o.1) / 32), List.mem_append_right _ (mem_ramBlocks.2 ⟨o, ho, ?_⟩),
      by omega, by omega⟩
    simp only [keptBlocks, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨(a - o.1) / 32, ⟨by omega, by simp [hz]⟩, rfl⟩

/-! ## The Program's Data -/

/-- The words of the data of `transpileElf E`: four from each block, of the memory. -/
lemma dataWords_eq : (transpileElf E).dataWords = (E.romBlocks ++ E.ramBlocks).flatMap fun b =>
    [(b, loadN E.byte b 8), (b + 8, loadN E.byte (b + 8) 8), (b + 16, loadN E.byte (b + 16) 8),
      (b + 24, loadN E.byte (b + 24) 8)] := by
  simp [transpileElf, Program.ofList, Program.dataWords, dataRows, row, DataRow.words,
    List.flatMap_append, List.flatMap_map]

/-- The data of `transpileElf E` holds the memory of `E`. -/
lemma dataByte_transpileElf (hE : E.WellFormed) (a : ℕ) :
    (transpileElf E).dataByte a = E.byte a := by
  unfold Program.dataByte
  rw [dataWords_eq]
  split
  next b v hf =>
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hf)
    have key : ∀ q, b = q → v = loadN E.byte q 8 → v / 256 ^ (a - b) % 256 = E.byte a := by
      rintro q rfl rfl
      rw [loadN_byte (fun i _ => byte_lt _) (by omega)]
      congr 1
      omega
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact key _ h1 h2
  next hn =>
    by_contra h0
    obtain ⟨c, hc, h1, h2⟩ := blocks_cover hE (Ne.symm h0)
    have hw : (c + 8 * ((a - c) / 8), loadN E.byte (c + 8 * ((a - c) / 8)) 8) ∈
        (E.romBlocks ++ E.ramBlocks).flatMap fun b =>
          [(b, loadN E.byte b 8), (b + 8, loadN E.byte (b + 8) 8),
            (b + 16, loadN E.byte (b + 16) 8), (b + 24, loadN E.byte (b + 24) 8)] := by
      refine List.mem_flatMap.2 ⟨c, hc, ?_⟩
      rcases (show (a - c) / 8 = 0 ∨ (a - c) / 8 = 1 ∨ (a - c) / 8 = 2 ∨ (a - c) / 8 = 3 by omega)
        with h | h | h | h <;> simp [h]
    have := List.find?_eq_none.1 hn _ hw
    simp only [decide_eq_true_eq, not_and, not_lt] at this
    omega

/-- No two words of the data of `transpileElf E` share an address. -/
lemma dataAddr_nodup (hE : E.WellFormed) : ((transpileElf E).dataWords.map Prod.fst).Nodup := by
  rw [dataWords_eq, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun b _ => ?_, (blocks_pairwise hE).imp fun h => ?_⟩
  · simp
  · simp [Function.onFun]
    omega

/-- Every data row of `transpileElf E` is valid. -/
lemma dataRows_valid (hE : E.WellFormed) : ∀ d ∈ (transpileElf E).data, d.Valid := by
  have hw : ∀ q, loadN E.byte q 8 < 2 ^ 64 := fun q =>
    (loadN_lt fun i _ => byte_lt _).trans_eq (by norm_num)
  simp only [transpileElf, Program.ofList, dataRows, List.mem_append, List.mem_map]
  rintro d (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
  · have := romBlocks_bound hE hb
    simp only [DataRow.Valid, row, ite_true]
    exact ⟨this.1, ⟨this.2.1, this.2.2⟩, hw _, hw _, hw _, hw _⟩
  · have := ramBlocks_bound hE hb
    simp only [DataRow.Valid, row, Bool.false_eq_true, ite_false]
    exact ⟨this.1, ⟨this.2.1, this.2.2⟩, hw _, hw _, hw _, hw _⟩

/-! ## The Program's Instructions -/

/-- The instructions of the BIOS are below the ROM, at 4-aligned addresses other than `4`. -/
lemma bios_addr (entry : ℕ) : ∀ e ∈ bios entry, e.1 < ROM_ADDR ∧ e.1 % 4 = 0 ∧ e.1 ≠ 4 := by
  intro e he
  simp only [bios, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [ROM_ADDR, BOOT_ADDR, END_PC_ADDR, ENTRY_EXIT_JMP_ADDR, BIOS_RETURN_ADDR, ECALL_HANDLER_ADDR]

/-- No two instructions of the BIOS share an address. -/
lemma bios_nodup (entry : ℕ) : ((bios entry).map Prod.fst).Nodup := by
  simp [bios, BOOT_ADDR, END_PC_ADDR, ENTRY_EXIT_JMP_ADDR, BIOS_RETURN_ADDR, ECALL_HANDLER_ADDR]

/-- An instruction of the BIOS that stores its return address stores one below `2³²`. -/
lemma bios_storePc (entry : ℕ) : ∀ e ∈ bios entry, e.2.storePc = true →
    0 ≤ (e.1 : ℤ) + e.2.jmp2 ∧ (e.1 : ℤ) + e.2.jmp2 < 2 ^ 32 := by
  intro e he
  simp only [bios, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [Zisk.instr, BOOT_ADDR, END_PC_ADDR, ENTRY_EXIT_JMP_ADDR, BIOS_RETURN_ADDR,
    ECALL_HANDLER_ADDR]

/-- The code of `E`. -/
local notation "codeOf" E => transpileCode (ElfPayload.codeWords E) FIRST_INTERNAL_ADDR

/-- The instructions are the BIOS's and the code's. -/
lemma instrs_perm : E.instrs.Perm (bios E.entry ++ codeOf E) := by
  have h : ((codeOf E) ++ (bios E.entry).drop 2).Perm ((bios E.entry).drop 2 ++ codeOf E) :=
    List.perm_append_comm
  have := h.append_left ((bios E.entry).take 2)
  rwa [← List.append_assoc, ← List.append_assoc, List.take_append_drop] at this

/-- An instruction of the code is in the ROM, or at an internal address. -/
lemma code_addr : ∀ e ∈ codeOf E, (e.1 ∈ E.codeWords.map Prod.fst) ∨
    (e.1 % 2 = 1 ∧ ROM_ADDR < e.1 ∧ e.1 < FIRST_INTERNAL_ADDR + 2 * (codeOf E).length) := by
  intro e he
  rcases transpileCode_addr _ _ (by decide) e he with h | h
  · exact .inl h
  · exact .inr ⟨h.1, by unfold FIRST_INTERNAL_ADDR at h; omega, h.2.2⟩

/-- No two instructions share an address. -/
lemma instrs_nodup (hE : E.WellFormed) : (E.instrs.map Prod.fst).Nodup := by
  rw [(instrs_perm.map _).nodup_iff, List.map_append, List.nodup_append]
  refine ⟨bios_nodup _, transpileCode_nodup _ _ (codeWords_nodup hE)
    (fun x hx => by have := codeWords_addr hE hx; omega) (by decide), ?_⟩
  intro a ha b hb hab
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hb
  have := (bios_addr _ e he).1
  rcases code_addr f hf with h | h
  · obtain ⟨x, hx, hxf⟩ := List.mem_map.1 h
    have := codeWords_addr hE hx
    omega
  · omega

/-- Every instruction is at an address below `2³²`, not `4k + 2`, and not `4`. -/
lemma instrs_addr (hE : E.WellFormed) (hfit : E.Fits) :
    ∀ e ∈ E.instrs, e.1 < 2 ^ 32 ∧ e.1 % 4 ≠ 2 ∧ e.1 ≠ 4 := by
  intro e he
  rcases List.mem_append.1 (instrs_perm.mem_iff.1 he) with he | he
  · have := bios_addr _ e he
    simp only [ROM_ADDR] at this
    omega
  · have hlen : (codeOf E).length ≤ MAX_PROGRAM_ROWS := by
      have := instrs_perm.length_eq (l₁ := E.instrs)
      simp only [List.length_append] at this
      unfold Fits at hfit
      omega
    rcases code_addr e he with h | h
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      have := codeWords_addr hE hx
      simp only [ROM_ADDR, ROM_SIZE] at this
      omega
    · simp only [FIRST_INTERNAL_ADDR, ROM_ADDR, MAX_PROGRAM_ROWS] at h hlen
      omega

/-- The code's instructions fit in the ROM's rows. -/
lemma code_length (hfit : E.Fits) : (codeOf E).length ≤ MAX_PROGRAM_ROWS := by
  have := instrs_perm.length_eq (l₁ := E.instrs)
  simp only [List.length_append] at this
  unfold Fits at hfit
  omega

/-- Every instruction of the code is valid: its words are in the ROM, and so are its internal
addresses. -/
lemma code_valid (hE : E.WellFormed) (hfit : E.Fits) : ∀ e ∈ codeOf E, e.2.Valid := by
  have hlen := code_length hfit
  refine transpileCode_valid _ _ (fun x hx => ?_) ?_
  · have := codeWords_addr hE hx
    simp only [ROM_ADDR, ROM_SIZE] at this
    omega
  · simp only [FIRST_INTERNAL_ADDR, ROM_ADDR, MAX_PROGRAM_ROWS] at hlen ⊢
    omega

/-- The instruction at the address of an instruction is that one. -/
lemma atNat_instrs (hE : E.WellFormed) {e : ℕ × Instr} (he : e ∈ E.instrs) :
    (transpileElf E).atNat e.1 = e.2 :=
  Program.atNat_ofList _ (instrs_nodup hE) he

/-- The instruction of row `r` is one of the instructions. -/
lemma getD_mem_instrs {r : ℕ} (hr : r < E.instrs.length) :
    E.instrs.getD r (0, default) ∈ E.instrs := by
  rw [List.getD_eq_getElem _ _ hr]
  exact List.getElem_mem hr

end ElfPayload

open ElfPayload

variable {E : ElfPayload}

/-- **The transpilation of an ELF file is valid**: a program ZisK's machine can run. -/
theorem transpileElf_valid (hE : E.WellFormed) (hfit : E.Fits) : (transpileElf E).Valid where
  size := by simp [transpileElf, Program.ofList, instrs, bios]
  addr r hr s hs h := by
    simp only [transpileElf, Program.ofList] at hr hs h ⊢
    rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hs] at h
    exact (List.Nodup.getElem_inj_iff (instrs_nodup hE) (hi := by simpa using hr)
      (hj := by simpa using hs)).1 (by simpa using h)
  addrs r hr := by
    simpa [transpileElf, Program.ofList] using (instrs_addr hE hfit _ (getD_mem_instrs hr)).1
  instr r hr := by
    simp only [transpileElf, Program.ofList] at hr ⊢
    rcases List.mem_append.1 (instrs_perm.mem_iff.1 (getD_mem_instrs hr)) with h | h
    · obtain ⟨w, hw⟩ := hE.entry
      have := code_in_rom hE hw
      exact bios_valid (by simp only [ROM_ADDR, ROM_SIZE] at this; omega) _ h
    · exact code_valid hE hfit _ h
  boot := by
    have hmem : (BOOT_ADDR, Zisk.instr OP_COPYB (.imm 0) (.imm 0) .none 8 8) ∈ E.instrs := by
      simp [instrs, bios]
    rw [Program.at_natCast_int]
    rw [show BOOT_ADDR = (BOOT_ADDR, Zisk.instr OP_COPYB (.imm 0) (.imm 0) .none 8 8).1 from rfl,
      atNat_instrs hE hmem]
    simp [Zisk.instr, Instr.accessesMemory]
  rows := hfit
  data := dataRows_valid hE
  dataAddr := dataAddr_nodup hE
  storePc r hr hs := by
    simp only [transpileElf, Program.ofList] at hr hs ⊢
    rcases List.mem_append.1 (instrs_perm.mem_iff.1 (getD_mem_instrs hr)) with h | h
    · exact bios_storePc _ _ h hs
    · obtain ⟨x, hx, heq⟩ := transpileCode_storePc _ _ _ h hs
      have := codeWords_addr hE hx
      simp only [ROM_ADDR, ROM_SIZE] at this
      omega

/-- **The transpilation of an ELF file is its transpilation**: `transpileElf E` translates the
RISC-V program of `E`. -/
theorem transpileElf_translates (hE : E.WellFormed) (hfit : E.Fits) :
    Translates (E.toRv hE) (transpileElf E) where
  code a w inst hc hd := by
    obtain ⟨ia, h⟩ := translate_sub_transpileCode _ FIRST_INTERNAL_ADDR (mem_of_code hc) hd
    exact ⟨ia, fun e he =>
      atNat_instrs hE (instrs_perm.mem_iff.2 (List.mem_append_right _ (h e he)))⟩
  data a ha := (dataByte_transpileElf hE a).trans (byte_eq_memByte hE ha)
  bios e he := atNat_instrs hE (instrs_perm.mem_iff.2 (List.mem_append_left _ he))
  addrs r hr := by
    simpa [transpileElf, Program.ofList] using (instrs_addr hE hfit _ (getD_mem_instrs hr)).1
  holes r hr := by
    have := instrs_addr hE hfit _ (getD_mem_instrs (E := E) hr)
    simp only [transpileElf, Program.ofList, TRAP_ADDR]
    exact ⟨this.2.1, by simpa using this.2.2⟩

/-- **Every RISC-V ELF file has a transpilation**: what `riscv_run_of_translates` assumes of a ZisK
program holds of one, for the RISC-V program of every ELF file ZisK's transpiler accepts and whose
program fits in the ROM. -/
theorem exists_translation (hE : E.WellFormed) (hfit : E.Fits) :
    ∃ prog : Program, Translates (E.toRv hE) prog ∧ prog.Valid :=
  ⟨transpileElf E, transpileElf_translates hE hfit, transpileElf_valid hE hfit⟩

end Zisk.RiscV

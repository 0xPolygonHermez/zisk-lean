import PilLean.Utils.ByteRuns
import PilLean.Utils.Windows
import Zisk.Airs.Binary.BinaryExtensionTable

/-!
# Binary Extension, on Numbers

What a row of Binary Extension computes, on numbers. A row looks up each byte `a j` of its operand
at its offset `j`, and the table gives the byte's part of the result, `extOut op j (a j) b acc`,
in two halves. The result is the sum of the parts, half by half.

Each part lands in its own window of bits (`PilLean.Utils.Window`), so the halves add without
carries, below `2³²` each, and make the whole result (`LaneOk`). For each operation, the windows
and the value of the parts give what the operation computes (`extResult`):

* the shifts: byte `j`'s part is the byte shifted to its place, `[8j + s, 8j + s + 8)` for a shift
  left, the parts of `SRA` filling the top with the sign of the last byte;
* the 32-bit shifts and the sign extensions: the parts of a 32-bit value, sign-extended one by one,
  only one of them having the sign bit (`sext_sum_of_windows`);
* `REV8`, `ORC_B` and `PACK`: each part a whole byte, at its place or the opposite one
  (`laneOk_bytes`); `PACK_H` and `PACK_W`: two or four bytes, the second sign-extended;
* the population counts: each part a count of at most 8, in the low half (`laneOk_small`);
* the bit operations: each part its byte, byte `s / 8` changed at bit `s mod 8` (`lane_update`),
  which the table computes on the whole value, split at bit `s` (`op_byte`);
* the rotations: each part in two pieces, the byte shifted up and the bits wrapped to the bottom
  (`rot_bits`), the sixteen pieces in consecutive windows (`laneOk_of_pieces`), sign-extended for
  the 32-bit ones (`laneOk_of_pieces_sext`).

The zero counts are not a lane: the low half of each part is the byte's count, and the high half
the count entering it, which the AIR ties from byte to byte. Along that chain, the counts add up to
the zeros of the whole operand (`chain_sum`, `chain_ext`).
-/

namespace Zisk

open PilLean.Utils

open Finset

/-! ## From the Table's Bitwise Operations to Arithmetic -/

/-- `b & LS_6_BITS`, the low 6 bits. -/
lemma and_ls6 (b : ℕ) : b &&& LS_6_BITS = b % 64 := Nat.and_two_pow_sub_one_eq_mod b 6

/-- `b & LS_5_BITS`, the low 5 bits. -/
lemma and_ls5 (b : ℕ) : b &&& LS_5_BITS = b % 32 := Nat.and_two_pow_sub_one_eq_mod b 5

/-- `x & MASK_32`, the low 32 bits. -/
lemma and_mask32 (x : ℕ) : x &&& MASK_32 = x % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod x 32

/-- `x & MASK_64`, the low 64 bits. -/
lemma and_mask64 (x : ℕ) : x &&& MASK_64 = x % 2 ^ 64 := Nat.and_two_pow_sub_one_eq_mod x 64

/-- `a & SIGN_BYTE`, the sign of a byte. -/
lemma and_sign_byte {a : ℕ} (ha : a < 256) : a &&& SIGN_BYTE ≠ 0 ↔ 128 ≤ a := by
  rw [show SIGN_BYTE = 2 ^ 7 by rfl, and_two_pow_ne_zero]; omega

/-- `o & SIGN_32_BIT`, the sign of a 32-bit value. -/
lemma and_sign32 {o : ℕ} (ho : o < 2 ^ 32) : o &&& SIGN_32_BIT ≠ 0 ↔ 2 ^ 31 ≤ o := by
  rw [show SIGN_32_BIT = 2 ^ 31 by rfl, and_two_pow_ne_zero]; omega

/-- The generator's sign extension of a 32-bit value is `sextW`. -/
lemma sextOut32_eq {o : ℕ} (ho : o < 2 ^ 32) : sextOut32 o = sextW o := by
  unfold sextOut32 sextW
  by_cases h : 2 ^ 31 ≤ o
  · rw [ite_eq_left ((and_sign32 ho).2 h), ite_eq_right (by omega),
      show SE_MASK_32 = 2 ^ 32 * (2 ^ 32 - 1) by norm_num [SE_MASK_32], Nat.lor_comm,
      or_eq_add_of_lt ho]
    omega
  · rw [ite_eq_right (fun e => h ((and_sign32 ho).1 e)), ite_eq_left (by omega)]

/-- `sext32` is `sextW`. -/
lemma sext32_eq_sextW (x : ℕ) : sext32 x = sextW x := rfl

/-! ## A Lane -/

/-- What a row needs of the parts `outs j` of its eight bytes: the sums of their low and high
halves are below `2³²`, and together make `r`. -/
def LaneOk (outs : ℕ → ℕ) (r : ℕ) : Prop :=
  ∑ j ∈ range 8, outs j % 2 ^ 32 < 2 ^ 32 ∧ ∑ j ∈ range 8, outs j / 2 ^ 32 % 2 ^ 32 < 2 ^ 32 ∧
    ∑ j ∈ range 8, outs j % 2 ^ 32 + 2 ^ 32 * ∑ j ∈ range 8, outs j / 2 ^ 32 % 2 ^ 32 = r

/-- The high half of a part, from its low 64 bits. -/
lemma div_mod_eq (x : ℕ) : x / 2 ^ 32 % 2 ^ 32 = x % 2 ^ 64 / 2 ^ 32 := by
  rw [show (2 : ℕ) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num, Nat.mod_mul_right_div_self]

/-- **A lane of 64-bit parts in consecutive windows.** If the low 64 bits of the parts lie in
consecutive windows and sum to `r`, the lane gives `r`. -/
lemma laneOk_of_windows {outs t : ℕ → ℕ} {r : ℕ} (hmono : ∀ j < 8, t j ≤ t (j + 1))
    (htop : t 8 ≤ 64) (hw : ∀ j < 8, Window (t j) (t (j + 1)) (outs j % 2 ^ 64))
    (hr : ∑ j ∈ range 8, outs j % 2 ^ 64 = r) : LaneOk outs r := by
  obtain ⟨h1, h2, h3⟩ := halves_of_windows hmono htop hw
  have e1 : ∀ j, outs j % 2 ^ 64 % 2 ^ 32 = outs j % 2 ^ 32 := fun j =>
    Nat.mod_mod_of_dvd _ (by norm_num)
  simp only [e1, ← div_mod_eq] at h1 h2 h3
  exact ⟨h1, h2, h3.trans hr⟩

/-- **A lane of sign-extended 32-bit parts.** If the parts are the sign extensions of parts `o j`
of a 32-bit value, in consecutive windows, the lane gives the sign extension of their sum. -/
lemma laneOk_of_sext {outs t o : ℕ → ℕ} (hmono : ∀ j < 8, t j ≤ t (j + 1)) (htop : t 8 ≤ 32)
    (hw : ∀ j < 8, Window (t j) (t (j + 1)) (o j)) (hout : ∀ j < 8, outs j % 2 ^ 64 = sextW (o j)) :
    LaneOk outs (sextW (∑ j ∈ range 8, o j)) := by
  obtain ⟨e, h1, h2⟩ := sext_sum_of_windows hmono htop hw
  have hlt : ∀ j < 8, sextW (o j) < 2 ^ 64 := fun j hj => by rw [← hout j hj]; exact Nat.mod_lt _ (by norm_num)
  have e1 : ∀ j ∈ range 8, outs j % 2 ^ 32 = sextW (o j) % 2 ^ 32 := fun j hj => by
    rw [← hout j (mem_range.1 hj), Nat.mod_mod_of_dvd _ (by norm_num)]
  have e2 : ∀ j ∈ range 8, outs j / 2 ^ 32 % 2 ^ 32 = sextW (o j) / 2 ^ 32 % 2 ^ 32 := fun j hj => by
    rw [div_mod_eq (outs j), hout j (mem_range.1 hj), div_mod_eq (sextW (o j)),
      Nat.mod_eq_of_lt (hlt j (mem_range.1 hj))]
  refine ⟨by rw [sum_congr rfl e1]; exact h1, by rw [sum_congr rfl e2]; exact h2, ?_⟩
  rw [sum_congr rfl e1, sum_congr rfl e2, ← e, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j hj => by
    have := hlt j (mem_range.1 hj)
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))]
    exact Nat.mod_add_div _ _

/-- A lane depends only on the low 64 bits of its parts. -/
lemma laneOk_congr {outs outs' : ℕ → ℕ} {r : ℕ} (h : ∀ j < 8, outs j % 2 ^ 64 = outs' j % 2 ^ 64)
    (h' : LaneOk outs' r) : LaneOk outs r := by
  have e1 : ∀ j ∈ range 8, outs j % 2 ^ 32 = outs' j % 2 ^ 32 := fun j hj => by
    rw [← Nat.mod_mod_of_dvd (outs j) (show 2 ^ 32 ∣ 2 ^ 64 by norm_num), h j (mem_range.1 hj),
      Nat.mod_mod_of_dvd _ (by norm_num)]
  have e2 : ∀ j ∈ range 8, outs j / 2 ^ 32 % 2 ^ 32 = outs' j / 2 ^ 32 % 2 ^ 32 := fun j hj => by
    rw [div_mod_eq, h j (mem_range.1 hj), ← div_mod_eq]
  obtain ⟨h1, h2, h3⟩ := h'
  exact ⟨by rw [sum_congr rfl e1]; exact h1, by rw [sum_congr rfl e2]; exact h2,
    by rw [sum_congr rfl e1, sum_congr rfl e2]; exact h3⟩

/-! ## Bytes -/

/-- The low four bytes, the others 0. -/
def lowBytes (a : ℕ → ℕ) (j : ℕ) : ℕ := if j < 4 then a j else 0

/-- The low four bytes make the low 32 bits. -/
lemma bytesN_lowBytes (a : ℕ → ℕ) : bytesN (lowBytes a) 8 = bytesN a 4 := by
  simp [bytesN, lowBytes]

/-- The bytes of the low four bytes are bytes. -/
lemma lowBytes_lt {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) : ∀ j < 8, lowBytes a j < 256 :=
  fun j hj => by unfold lowBytes; split_ifs <;> [exact ha j hj; omega]

/-- The low 32 bits of eight bytes are their low four. -/
lemma bytesN_mod32 {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) : bytesN a 8 % 2 ^ 32 = bytesN a 4 := by
  have := ha 0 (by norm_num); have := ha 1 (by norm_num); have := ha 2 (by norm_num)
  have := ha 3 (by norm_num); have := ha 4 (by norm_num); have := ha 5 (by norm_num)
  have := ha 6 (by norm_num); have := ha 7 (by norm_num)
  simp only [bytesN]; omega

/-- The sign of eight bytes is the top bit of the last. -/
lemma bytesN_sign8 {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) : 2 ^ 63 ≤ bytesN a 8 ↔ 128 ≤ a 7 := by
  have := ha 0 (by norm_num); have := ha 1 (by norm_num); have := ha 2 (by norm_num)
  have := ha 3 (by norm_num); have := ha 4 (by norm_num); have := ha 5 (by norm_num)
  have := ha 6 (by norm_num); have := ha 7 (by norm_num)
  simp only [bytesN]; omega

/-- The sign of four bytes is the top bit of the last. -/
lemma bytesN_sign4 {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) : 2 ^ 31 ≤ bytesN a 4 ↔ 128 ≤ a 3 := by
  have := ha 0 (by norm_num); have := ha 1 (by norm_num); have := ha 2 (by norm_num)
  have := ha 3 (by norm_num)
  simp only [bytesN]; omega

/-- Eight bytes make a 64-bit value. -/
lemma bytesN_lt64 {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) : bytesN a 8 < 2 ^ 64 :=
  lt_of_lt_of_le (bytesN_lt ha) (by norm_num)

/-! ## The Shifts Left -/

/-- A byte at offset `j`, shifted left by `s`, lies in the window `[8j + s, 8j + s + 8)` of its
low `c` bits, clamped to `c`. -/
lemma window_shl {a j s c : ℕ} (ha : a < 256) :
    Window (min (8 * j + s) c) (min (8 * (j + 1) + s) c) (a * 2 ^ (8 * j) * 2 ^ s % 2 ^ c) := by
  rw [mul_assoc, ← pow_add]
  rcases le_or_gt c (8 * j + s) with h | h
  · rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 h) a)]
    exact ⟨Nat.dvd_zero _, Nat.two_pow_pos _⟩
  · refine ⟨(Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (min_le_right _ _))).2
      ((Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (Dvd.intro_left _ rfl)), ?_⟩
    rcases le_total (8 * (j + 1) + s) c with h' | h'
    · rw [min_eq_left h']
      refine lt_of_le_of_lt (Nat.mod_le _ _) ?_
      rw [show 8 * (j + 1) + s = 8 + (8 * j + s) by ring, pow_add 2 8 (8 * j + s)]
      exact Nat.mul_lt_mul_of_pos_right (by omega : a < 2 ^ 8) (Nat.two_pow_pos _)
    · rw [min_eq_right h']; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The windows of a shift left increase. -/
lemma shl_mono (s c : ℕ) : ∀ j < 8, min (8 * j + s) c ≤ min (8 * (j + 1) + s) c :=
  fun _ _ => min_le_min_right _ (by omega)

/-- The parts of a shift left by `s` of eight bytes, on `c` bits, sum to the shift of their value. -/
lemma sum_shl {a : ℕ → ℕ} {s c : ℕ} (ha : ∀ j < 8, a j < 256) (hc : c ≤ 8 * 8 + s) :
    ∑ j ∈ range 8, a j * 2 ^ (8 * j) * 2 ^ s % 2 ^ c = bytesN a 8 * 2 ^ s % 2 ^ c := by
  have hb := sum_lt_of_windows (shl_mono s c) (fun j hj => window_shl (s := s) (c := c) (ha j hj))
  rw [show min (8 * 8 + s) c = c by omega] at hb
  have := Nat.two_pow_pos (min (8 * 0 + s) c)
  rw [sum_mod_of_lt (by omega), bytesN_eq_sum, sum_mul]
  congr 1

/-- **`SLL`.** The parts of a shift left by `s < 64` make the operand shifted, on 64 bits. -/
lemma lane_sll {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_SLL j (a j) s 0) (bytesN a 8 * 2 ^ s % 2 ^ 64) := by
  have e : ∀ j, extOut OP_SLL j (a j) s 0 = a j * 2 ^ (8 * j) * 2 ^ s := fun j => by
    simp only [extOut, ite_true, Nat.shiftLeft_eq, and_ls6, Nat.mod_eq_of_lt hs]
  simp only [e]
  exact laneOk_of_windows (shl_mono s 64) (by omega) (fun j hj => window_shl (ha j hj))
    (sum_shl ha (by omega))

/-- **`SLL_U_W`.** The parts of a shift left by `s < 64` of the low 32 bits make them shifted, on
64 bits: `SLL` on the low four bytes. -/
lemma lane_sll_uw {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_SLL_U_W j (a j) s 0) (bytesN a 4 * 2 ^ s % 2 ^ 64) := by
  rw [← bytesN_lowBytes]
  refine laneOk_congr (fun j hj => ?_) (lane_sll (lowBytes_lt ha) hs)
  simp only [extOut, opcodes, Nat.shiftLeft_eq, and_ls6, and_mask64, Nat.mod_eq_of_lt hs,
    lowBytes]
  by_cases h : j < 4
  · simp [h, show ¬ 4 ≤ j by omega]
  · simp [h, show 4 ≤ j by omega]

/-! ## The Shifts Right -/

/-- A byte at offset `j`, shifted right by `s`, lies in the window `[8j - s, 8j + 8 - s)`. -/
lemma window_shr {a j s : ℕ} (ha : a < 256) :
    Window (8 * j - s) (8 * (j + 1) - s) (a * 2 ^ (8 * j) / 2 ^ s) := by
  rcases le_total s (8 * j) with h | h
  · rw [show 2 ^ (8 * j) = 2 ^ (8 * j - s) * 2 ^ s by rw [← pow_add]; congr 1; omega,
      ← mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    refine ⟨Dvd.intro_left _ rfl, ?_⟩
    rw [show 8 * (j + 1) - s = 8 + (8 * j - s) by omega, pow_add 2 8]
    exact Nat.mul_lt_mul_of_pos_right (by omega : a < 2 ^ 8) (Nat.two_pow_pos _)
  · rw [show 8 * j - s = 0 by omega]
    refine ⟨by simp, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ?_⟩
    rw [← pow_add]
    calc a * 2 ^ (8 * j) < 2 ^ 8 * 2 ^ (8 * j) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = 2 ^ (8 * (j + 1)) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (8 * (j + 1) - s + s) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The floors by `2^s` of the bytes at their places sum to the floor of their value. -/
lemma sum_shr {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    ∑ j ∈ range 8, a j * 2 ^ (8 * j) / 2 ^ s = bytesN a 8 / 2 ^ s := by
  have hb := sum_lt_of_windows (shl_mono 0 s) (fun j hj => window_shl (s := 0) (c := s) (ha j hj))
  have := Nat.two_pow_pos (min (8 * 0 + 0) s)
  have : 2 ^ min (8 * 8 + 0) s ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  simp only [pow_zero, mul_one] at hb
  rw [sum_div_of_lt (by omega), bytesN_eq_sum]
  congr 1

/-- **`SRL`.** The parts of a shift right by `s < 64` make the operand shifted. -/
lemma lane_srl {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_SRL j (a j) s 0) (bytesN a 8 / 2 ^ s) := by
  have e : ∀ j < 8, extOut OP_SRL j (a j) s 0 % 2 ^ 64 = a j * 2 ^ (8 * j) / 2 ^ s := fun j hj => by
    simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, and_ls6,
      Nat.mod_eq_of_lt hs]
    simp only [show (0x22 : ℕ) ≠ 0x21 by decide, ite_false, ite_true]
    refine Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ?_)
    calc a j * 2 ^ (8 * j) < 2 ^ 8 * 2 ^ (8 * j) :=
          Nat.mul_lt_mul_of_pos_right (by have := ha j hj; omega) (Nat.two_pow_pos _)
      _ ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  refine laneOk_of_windows (t := fun j => 8 * j - s) (fun j _ => by omega) (by omega)
    (fun j hj => by rw [e j hj]; exact window_shr (ha j hj)) ?_
  rw [sum_congr rfl fun j hj => e j (mem_range.1 hj), sum_shr ha]

/-- The sign fill of an arithmetic shift: all ones from bit `k` up, on 64 bits, over a value below
`2^k`. -/
lemma fill_eq {q k : ℕ} (hk : k ≤ 64) (hq : q < 2 ^ k) :
    (q ||| MASK_64 * 2 ^ k) % 2 ^ 64 = q + (2 ^ 64 - 2 ^ k) := by
  rw [Nat.lor_comm, mul_comm, or_eq_add_of_lt hq]
  have hP : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hk
  have := Nat.two_pow_pos k
  generalize 2 ^ k = P at *
  simp only [MASK_64]
  omega

/-- A byte at offset `j < 8` makes a value below `2⁶⁴`. -/
lemma byte_lt64 {a j : ℕ} (ha : a < 256) (hj : j < 8) : a * 2 ^ (8 * j) < 2 ^ 64 :=
  calc a * 2 ^ (8 * j) < 2 ^ 8 * 2 ^ (8 * j) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    _ ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **`SRA`.** The parts of an arithmetic shift right by `s < 64` make the operand shifted, its top
filled with its sign. -/
lemma lane_sra {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_SRA j (a j) s 0) (sraBits 64 (bytesN a 8) s) := by
  -- each part: the byte shifted, and the fill on the top byte of a negative value
  have e : ∀ j < 8, extOut OP_SRA j (a j) s 0 % 2 ^ 64 =
      a j * 2 ^ (8 * j) / 2 ^ s + (if j = 7 ∧ 128 ≤ a j then 2 ^ 64 - 2 ^ (64 - s) else 0) := by
    intro j hj
    have hq : a j * 2 ^ (8 * j) / 2 ^ s < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (byte_lt64 (ha j hj) hj)
    simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, and_ls6,
      Nat.mod_eq_of_lt hs, and_sign_byte (ha j hj)]
    simp only [show (0x23 : ℕ) ≠ 0x21 by decide, show (0x23 : ℕ) ≠ 0x22 by decide, ite_false,
      ite_true]
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      exact fill_eq (by omega) ((window_shr (s := s) (ha 7 hj)).2.trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · rw [Nat.mod_eq_of_lt hq, add_zero]
  -- the windows: byte `j` at `[8j - s, 8j + 8 - s)`, the top byte up to 64
  refine laneOk_of_windows (t := fun j => if j = 8 then 64 else 8 * j - s)
    (fun j hj => by split_ifs <;> omega) (by simp) (fun j hj => ?_) ?_
  · rw [e j hj]
    by_cases h7 : j = 7
    · subst h7
      simp only [show (7 : ℕ) + 1 = 8 from rfl, ite_true, show (7 : ℕ) ≠ 8 by decide, ite_false,
        true_and]
      have w := window_shr (j := 7) (s := s) (ha 7 hj)
      have hq : a 7 * 2 ^ (8 * 7) / 2 ^ s < 2 ^ (64 - s) :=
        w.2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      split_ifs
      · refine ⟨Nat.dvd_add w.1 (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega))
          (Nat.pow_dvd_pow 2 (by omega))), ?_⟩
        have : 2 ^ (64 - s) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · rw [add_zero]
        exact w.mono le_rfl (by omega)
    · simp only [show ¬ (j = 7 ∧ 128 ≤ a j) from fun h => h7 h.1, ite_false, add_zero,
        show j ≠ 8 by omega, show j + 1 ≠ 8 by omega]
      exact window_shr (ha j hj)
  -- the sum: the floors, and the fill if the value is negative
  rw [sum_congr rfl fun j hj => e j (mem_range.1 hj), sum_add_distrib, sum_shr ha]
  unfold sraBits
  rw [show 64 - 1 = 63 from rfl]
  have hs8 := bytesN_sign8 ha
  by_cases h : 128 ≤ a 7
  · rw [ite_eq_left (hs8.2 h)]; simp [Finset.sum_range_succ, h]
  · rw [ite_eq_right (mt hs8.1 h)]; simp [Finset.sum_range_succ, h]

/-! ## The 32-Bit Shifts -/

/-- **`SLL_W`.** The parts of a 32-bit shift left by `s < 64` make the low 32 bits shifted by
`s mod 32`, sign-extended. -/
lemma lane_sll_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SLL_W j (a j) s 0) (sext32 (bytesN a 4 * 2 ^ (s % 32) % 2 ^ 32)) := by
  have hb := lowBytes_lt ha
  have e : ∀ j < 8, extOut OP_SLL_W j (a j) s 0 % 2 ^ 64 =
      sextW (lowBytes a j * 2 ^ (8 * j) * 2 ^ (s % 32) % 2 ^ 32) := by
    intro j hj
    simp only [extOut, opcodes, Nat.shiftLeft_eq, and_ls5, and_mask32]
    simp only [show (0x24 : ℕ) ≠ 0x21 by decide, show (0x24 : ℕ) ≠ 0x22 by decide,
      show (0x24 : ℕ) ≠ 0x23 by decide, ite_false, ite_true, lowBytes]
    split_ifs with h h'
    · omega
    · simp [sextW]
    · rw [sextOut32_eq (Nat.mod_lt _ (by norm_num))]
      exact Nat.mod_eq_of_lt (by unfold sextW; split_ifs <;> omega)
    · omega
  have := laneOk_of_sext (t := fun j => min (8 * j + s % 32) 32) (shl_mono _ _) (by simp)
    (fun j hj => window_shl (hb j hj)) e
  rwa [sum_shl hb (by omega), bytesN_lowBytes] at this

/-- **`SRL_W`.** The parts of a 32-bit shift right by `s < 64` make the low 32 bits shifted by
`s mod 32`, sign-extended. -/
lemma lane_srl_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SRL_W j (a j) s 0) (sext32 (bytesN a 4 / 2 ^ (s % 32))) := by
  have hb := lowBytes_lt ha
  have hlt : ∀ j < 4, a j * 2 ^ (8 * j) / 2 ^ (s % 32) < 2 ^ 32 := fun j hj =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (show a j < 2 ^ 8 by have := ha j (by omega); omega)
        (Nat.two_pow_pos _))
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : ∀ j < 8, extOut OP_SRL_W j (a j) s 0 % 2 ^ 64 =
      sextW (lowBytes a j * 2 ^ (8 * j) / 2 ^ (s % 32)) := by
    intro j hj
    simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, and_ls5, and_mask32]
    simp only [show (0x25 : ℕ) ≠ 0x21 by decide, show (0x25 : ℕ) ≠ 0x22 by decide,
      show (0x25 : ℕ) ≠ 0x23 by decide, show (0x25 : ℕ) ≠ 0x24 by decide, ite_false, ite_true,
      lowBytes]
    by_cases h : j < 4
    · rw [ite_eq_right (by omega), ite_eq_left h, Nat.mod_eq_of_lt (hlt j h),
        sextOut32_eq (hlt j h)]
      exact Nat.mod_eq_of_lt (by have := hlt j h; unfold sextW; split_ifs <;> omega)
    · rw [ite_eq_left (by omega), ite_eq_right h]
      simp [sextW]
  have := laneOk_of_sext (t := fun j => min (8 * j - s % 32) 32)
    (fun j _ => min_le_min_right _ (by omega)) (by simp) (fun j hj => by
      by_cases h : j < 4
      · exact Window.mono (window_shr (j := j) (s := s % 32) (hb j hj)) (min_le_left _ _) (by
          rw [min_eq_left (by omega)])
      · simp only [lowBytes, h, ite_false, zero_mul, Nat.zero_div]; exact window_zero _ _) e
  rwa [sum_shr hb, bytesN_lowBytes] at this

/-- **`SRA_W`.** The parts of a 32-bit arithmetic shift right by `s < 64` make the low 32 bits
shifted by `s mod 32`, filled with their sign, and sign-extended. -/
lemma lane_sra_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SRA_W j (a j) s 0) (sext32 (sraBits 32 (bytesN a 4) (s % 32))) := by
  have hb := lowBytes_lt ha
  set s' := s % 32 with hs'
  have hs32 : s' < 32 := Nat.mod_lt _ (by norm_num)
  -- the parts of the 32-bit value: the bytes shifted, and the fill on byte 3 if negative
  let o : ℕ → ℕ := fun j => lowBytes a j * 2 ^ (8 * j) / 2 ^ s' +
    if j = 3 ∧ 128 ≤ a 3 then 2 ^ 32 - 2 ^ (32 - s') else 0
  have w3 := window_shr (j := 3) (s := s') (ha 3 (by norm_num))
  have hq3 : a 3 * 2 ^ (8 * 3) / 2 ^ s' < 2 ^ (32 - s') := w3.2
  have e : ∀ j < 8, extOut OP_SRA_W j (a j) s 0 % 2 ^ 64 = sextW (o j) := by
    intro j hj
    simp only [o, extOut, opcodes, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, and_ls5,
      and_sign_byte (ha j hj), ← hs']
    simp only [show (0x26 : ℕ) ≠ 0x21 by decide, show (0x26 : ℕ) ≠ 0x22 by decide,
      show (0x26 : ℕ) ≠ 0x23 by decide, show (0x26 : ℕ) ≠ 0x24 by decide,
      show (0x26 : ℕ) ≠ 0x25 by decide, ite_false, ite_true, lowBytes]
    by_cases h4 : 4 ≤ j
    · simp [h4, show ¬ j < 4 by omega, show j ≠ 3 by omega, sextW]
    · rw [ite_eq_right (by omega), ite_eq_left (show j < 4 by omega)]
      by_cases h3 : j = 3 ∧ 128 ≤ a j
      · obtain ⟨rfl, hn⟩ := h3
        rw [ite_eq_left ⟨rfl, hn⟩, ite_eq_left ⟨rfl, hn⟩, fill_eq (by omega) hq3]
        have hP : 2 ^ (32 - s') ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
        -- the value is negative: its top bit comes from the byte or from the fill
        have hge : 2 ^ 31 ≤ a 3 * 2 ^ (8 * 3) / 2 ^ s' + (2 ^ 32 - 2 ^ (32 - s')) := by
          rcases Nat.eq_zero_or_pos s' with h | h
          · have hx : 2 ^ 31 ≤ a 3 * 2 ^ (8 * 3) / 2 ^ s' := by
              rw [h, pow_zero, Nat.div_one]
              calc 2 ^ 31 = 128 * 2 ^ 24 := by norm_num
                _ ≤ a 3 * 2 ^ (8 * 3) := Nat.mul_le_mul_right _ hn
            omega
          · have : 2 ^ (32 - s') ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact le_add_left (by omega)
        unfold sextW
        rw [ite_eq_right (by omega)]
        omega
      · rw [ite_eq_right h3, ite_eq_right (fun h : j = 3 ∧ 128 ≤ a 3 => by obtain ⟨rfl, h2⟩ := h; exact h3 ⟨rfl, h2⟩),
          add_zero]
        have hq : a j * 2 ^ (8 * j) / 2 ^ s' < 2 ^ 31 := by
          refine lt_of_le_of_lt (Nat.div_le_self _ _) ?_
          by_cases hj3 : j = 3
          · subst hj3
            have : a 3 < 128 := by have := h3; omega
            calc a 3 * 2 ^ (8 * 3) < 128 * 2 ^ 24 := Nat.mul_lt_mul_of_pos_right this (by norm_num)
              _ = 2 ^ 31 := by norm_num
          · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show a j < 2 ^ 8 by
              have := ha j hj; omega) (Nat.two_pow_pos _))
              (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
        unfold sextW
        rw [ite_eq_left hq]
        exact Nat.mod_eq_of_lt (by omega)
  -- the windows: byte `j` at `[8j - s', 8j + 8 - s')`, byte 3 up to bit 32
  have := laneOk_of_sext (t := fun j => if 4 ≤ j then 32 else 8 * j - s')
    (fun j hj => by split_ifs <;> omega) (by simp) (fun j hj => by
      simp only [o]
      by_cases h4 : 4 ≤ j
      · simp [h4, lowBytes, show ¬ j < 4 by omega, show j ≠ 3 by omega, window_zero]
      · by_cases h3 : j = 3
        · subst h3
          simp only [show ¬ 4 ≤ 3 by decide, show 4 ≤ 3 + 1 from le_rfl, ite_true, ite_false,
            lowBytes, show 3 < 4 by decide, true_and]
          split_ifs
          · refine ⟨Nat.dvd_add w3.1 (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega))
              (Nat.pow_dvd_pow 2 (by omega))), ?_⟩
            have : 2 ^ (32 - s') ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · rw [add_zero]; exact w3.mono le_rfl (by omega)
        · simp only [h4, show ¬ 4 ≤ j + 1 by omega, ite_false, show ¬ (j = 3 ∧ 128 ≤ a 3) from
            fun h => h3 h.1, add_zero]
          exact window_shr (hb j hj)) e
  -- the sum: the floors of the low four bytes, and the fill if they are negative
  have hsum : ∑ j ∈ range 8, o j = sraBits 32 (bytesN a 4) s' := by
    simp only [o, sum_add_distrib, sum_shr hb, bytesN_lowBytes]
    unfold sraBits
    rw [show 32 - 1 = 31 from rfl]
    have hs4 := bytesN_sign4 ha
    by_cases h : 128 ≤ a 3
    · rw [ite_eq_left (hs4.2 h)]; simp [h]
    · rw [ite_eq_right (mt hs4.1 h)]; simp [h]
  rwa [hsum] at this

/-! ## The Sign Extensions -/

/-- Setting bits `k` to 63 of a value below `2^k`, with a mask `M` of those bits, adds them. -/
lemma or_fill {q k M : ℕ} (hk : k ≤ 64) (hq : q < 2 ^ k) (hM : M = 2 ^ 64 - 2 ^ k) :
    q ||| M = q + (2 ^ 64 - 2 ^ k) := by
  have e : M = 2 ^ k * (2 ^ (64 - k) - 1) := by
    rw [hM, Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hk, mul_one]
  rw [e, Nat.lor_comm, or_eq_add_of_lt hq, ← e, hM, Nat.add_comm]

/-- A byte at offset `j` lies in the window `[8j, 8j + 8)`. -/
lemma window_byte {a j : ℕ} (ha : a < 256) : Window (8 * j) (8 * (j + 1)) (a * 2 ^ (8 * j)) :=
  ⟨Dvd.intro_left _ rfl, by
    rw [show 8 * (j + 1) = 8 + 8 * j by ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega : a < 2 ^ 8) (Nat.two_pow_pos _)⟩

/-- The sign extension of a 32-bit value is that of its low 32 bits. -/
lemma sextBits32_eq (x : ℕ) : sextBits 32 x = sextW (x % 2 ^ 32) := rfl

/-- **`SIGNEXTEND_B`.** The parts of a sign extension of a byte make the low byte of the operand,
sign-extended. -/
lemma lane_sext_b {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SIGNEXTEND_B j (a j) s 0) (sextBits 8 (bytesN a 8)) := by
  have h0 := ha 0 (by norm_num)
  have hm : bytesN a 8 % 2 ^ 8 = a 0 := by
    have := ha 1 (by norm_num); have := ha 2 (by norm_num); have := ha 3 (by norm_num)
    have := ha 4 (by norm_num); have := ha 5 (by norm_num); have := ha 6 (by norm_num)
    have := ha 7 (by norm_num)
    simp only [bytesN]; omega
  -- byte 0 makes the result, sign-extended; the others nothing
  have e : ∀ j < 8, extOut OP_SIGNEXTEND_B j (a j) s 0 % 2 ^ 64 =
      if j = 0 then sextBits 8 (bytesN a 8) else 0 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.reduceEqDiff, ite_false, ite_true,
        sextBits, hm]
      by_cases hn : 128 ≤ a 0
      · rw [ite_eq_left ((and_sign_byte h0).2 hn), or_fill (M := SE_MASK_8) (by norm_num)
          (show a 0 < 2 ^ 8 by omega) (by norm_num [SE_MASK_8]), ite_eq_right (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [ite_eq_right (mt (and_sign_byte h0).1 hn), ite_eq_left (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
    · rw [ite_eq_right hj0]
      simp [extOut, opcodes, hj0]
  refine laneOk_of_windows (t := fun j => if j = 0 then 0 else 64)
    (fun j _ => by by_cases h : j = 0 <;> simp [h]) (by simp) (fun j hj => ?_) ?_
  · rw [e j hj]
    by_cases hj0 : j = 0
    · subst hj0
      have h := e 0 (by norm_num)
      rw [ite_eq_left rfl] at h
      show Window 0 64 (sextBits 8 (bytesN a 8))
      exact ⟨by simp, by rw [← h]; exact Nat.mod_lt _ (by norm_num)⟩
    · rw [ite_eq_right hj0, ite_eq_right hj0, ite_eq_right (by omega)]
      exact window_zero _ _
  · rw [sum_congr rfl fun j hj => e j (mem_range.1 hj)]
    simp

/-- **`SIGNEXTEND_H`.** The parts of a sign extension of a half-word make the low 16 bits of the
operand, sign-extended. -/
lemma lane_sext_h {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SIGNEXTEND_H j (a j) s 0) (sextBits 16 (bytesN a 8)) := by
  have h0 := ha 0 (by norm_num)
  have h1 := ha 1 (by norm_num)
  have hm : bytesN a 8 % 2 ^ 16 = a 0 + a 1 * 2 ^ 8 := by
    have := ha 2 (by norm_num); have := ha 3 (by norm_num)
    have := ha 4 (by norm_num); have := ha 5 (by norm_num); have := ha 6 (by norm_num)
    have := ha 7 (by norm_num)
    simp only [bytesN]; omega
  -- byte 0 makes the low byte, byte 1 the rest, sign-extended; the others nothing
  let o : ℕ → ℕ := fun j => if j = 0 then a 0 else if j = 1 then
    a 1 * 2 ^ 8 + (if 128 ≤ a 1 then 2 ^ 64 - 2 ^ 16 else 0) else 0
  have e : ∀ j < 8, extOut OP_SIGNEXTEND_H j (a j) s 0 % 2 ^ 64 = o j := by
    intro j hj
    simp only [o, extOut, opcodes, Nat.shiftLeft_eq, Nat.reduceEqDiff, ite_false, ite_true]
    by_cases hj0 : j = 0
    · subst hj0; simp; omega
    by_cases hj1 : j = 1
    · subst hj1
      simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true, mul_one]
      by_cases hn : 128 ≤ a 1
      · rw [ite_eq_left ((and_sign_byte h1).2 hn), ite_eq_left hn,
          or_fill (M := SE_MASK_16) (k := 16) (by norm_num) (by omega)
          (by norm_num [SE_MASK_16])]
        rw [Nat.mod_eq_of_lt (by omega)]
      · have hlt : a 1 * 2 ^ 8 < 2 ^ 64 := by omega
        rw [ite_eq_right (mt (and_sign_byte h1).1 hn), ite_eq_right hn, add_zero,
          Nat.mod_eq_of_lt hlt]
    · simp [hj0, hj1]
  refine laneOk_of_windows (t := fun j => if j = 0 then 0 else if j = 1 then 8 else 64)
    (fun j hj => by
      rcases Nat.lt_or_ge j 2 with h | h
      · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
      · simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, show j + 1 ≠ 0 by omega,
          show j + 1 ≠ 1 by omega, ite_false, le_refl])
    (by simp) (fun j hj => ?_) ?_
  · rw [e j hj]
    simp only [o]
    by_cases hj0 : j = 0
    · subst hj0
      show Window 0 8 (a 0)
      exact ⟨by simp, by omega⟩
    by_cases hj1 : j = 1
    · subst hj1
      show Window 8 64 (a 1 * 2 ^ 8 + if 128 ≤ a 1 then 2 ^ 64 - 2 ^ 16 else 0)
      refine ⟨Nat.dvd_add (Dvd.intro_left _ rfl) ?_, ?_⟩
      · split_ifs
        · exact Nat.dvd_sub (Nat.pow_dvd_pow 2 (by norm_num)) (Nat.pow_dvd_pow 2 (by norm_num))
        · exact Nat.dvd_zero _
      · split_ifs <;> omega
    · simp only [hj0, hj1, ite_false]; exact window_zero _ _
  · rw [sum_congr rfl fun j hj => e j (mem_range.1 hj)]
    simp only [o, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceEqDiff, ite_true,
      ite_false, add_zero, zero_add]
    rw [sextBits, hm, show 16 - 1 = 15 from rfl]
    by_cases hn : 128 ≤ a 1
    · rw [ite_eq_left hn, ite_eq_right (by omega)]; omega
    · rw [ite_eq_right hn, ite_eq_left (by omega), add_zero]

/-- **`SIGNEXTEND_W`.** The parts of a sign extension of a word make the low 32 bits of the
operand, sign-extended. -/
lemma lane_sext_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SIGNEXTEND_W j (a j) s 0) (sextBits 32 (bytesN a 8)) := by
  have hb := lowBytes_lt ha
  -- the parts: the low four bytes, byte 3 sign-extended
  have e : ∀ j < 8, extOut OP_SIGNEXTEND_W j (a j) s 0 % 2 ^ 64 =
      sextW (lowBytes a j * 2 ^ (8 * j)) := by
    intro j hj
    simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.reduceEqDiff, ite_false, ite_true, lowBytes]
    by_cases h4 : j < 4
    · rw [ite_eq_left (by omega), ite_eq_left h4]
      have hlt : a j * 2 ^ (8 * j) < 2 ^ 32 := (window_byte (j := j) (ha j hj)).2.trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      by_cases h3 : j = 3 ∧ 128 ≤ a j
      · obtain ⟨rfl, hn⟩ := h3
        rw [ite_eq_left ⟨rfl, (and_sign_byte (ha 3 hj)).2 hn⟩,
          or_fill (M := SE_MASK_32) (by norm_num) hlt
          (by norm_num [SE_MASK_32])]
        have : 2 ^ 31 ≤ a 3 * 2 ^ (8 * 3) := by
          calc 2 ^ 31 = 128 * 2 ^ 24 := by norm_num
            _ ≤ a 3 * 2 ^ (8 * 3) := Nat.mul_le_mul_right _ hn
        have hlt' : a 3 * 2 ^ (8 * 3) + (2 ^ 64 - 2 ^ 32) < 2 ^ 64 := by
          generalize a 3 * 2 ^ (8 * 3) = x at hlt ⊢
          omega
        unfold sextW
        rw [ite_eq_right (by omega), Nat.mod_eq_of_lt hlt']
      · rw [ite_eq_right (fun h => h3 ⟨h.1, (and_sign_byte (ha j hj)).1 h.2⟩)]
        have : a j * 2 ^ (8 * j) < 2 ^ 31 := by
          by_cases hj3 : j = 3
          · subst hj3
            have : a 3 < 128 := by omega
            calc a 3 * 2 ^ (8 * 3) < 128 * 2 ^ 24 := Nat.mul_lt_mul_of_pos_right this (by norm_num)
              _ = 2 ^ 31 := by norm_num
          · exact (window_byte (j := j) (ha j hj)).2.trans_le
              (Nat.pow_le_pow_right (by norm_num) (by omega))
        unfold sextW
        rw [ite_eq_left this]
        exact Nat.mod_eq_of_lt (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right h4]
      simp [sextW]
  have := laneOk_of_sext (t := fun j => min (8 * j) 32)
    (fun j _ => min_le_min_right _ (by omega)) (by simp) (fun j hj => by
      by_cases h : j < 4
      · rw [min_eq_left (by omega), min_eq_left (by omega)]
        exact window_byte (hb j hj)
      · simp only [lowBytes, h, ite_false, zero_mul]; exact window_zero _ _) e
  have hsum : ∑ j ∈ range 8, lowBytes a j * 2 ^ (8 * j) = bytesN a 8 % 2 ^ 32 := by
    rw [bytesN_mod32 ha, ← bytesN_lowBytes, bytesN_eq_sum]
    exact sum_congr rfl fun j _ => by rw [pow_mul]; rfl
  rwa [hsum, ← sextBits32_eq] at this

/-! ## Whole Bytes -/

/-- A lane whose parts are bytes `d j` at byte `j`: the result is their number. -/
lemma laneOk_bytes {outs d : ℕ → ℕ} (hd : ∀ j < 8, d j < 256)
    (h : ∀ j < 8, outs j % 2 ^ 64 = d j * 2 ^ (8 * j)) : LaneOk outs (bytesN d 8) := by
  refine laneOk_of_windows (t := fun j => 8 * j) (fun j _ => by omega) (by norm_num)
    (fun j hj => by rw [h j hj]; exact window_byte (hd j hj)) ?_
  rw [sum_congr rfl fun j hj => h j (mem_range.1 hj), bytesN_eq_sum]
  exact sum_congr rfl fun j _ => by rw [pow_mul]; rfl

/-- A sum over eight indices, read backwards. -/
lemma sum_reflect8 (f : ℕ → ℕ) : ∑ j ∈ range 8, f (7 - j) = ∑ j ∈ range 8, f j := by
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceSub]
  ring

/-- A lane read backwards is the same lane: its sums do not depend on the order of the parts. -/
lemma laneOk_reflect {outs : ℕ → ℕ} {r : ℕ} (h : LaneOk (fun j => outs (7 - j)) r) :
    LaneOk outs r := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [sum_reflect8 (fun j => outs j % 2 ^ 32)] at h1 h3
  rw [sum_reflect8 (fun j => outs j / 2 ^ 32 % 2 ^ 32)] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- The bytes of a number of eight bytes, in the opposite order. -/
lemma rev8_bytesN {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) :
    rev8 (bytesN a 8) = bytesN (fun j => a (7 - j)) 8 := by
  rw [rev8]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [bytesN_digit ha 0 (by norm_num), bytesN_digit ha 1 (by norm_num),
    bytesN_digit ha 2 (by norm_num), bytesN_digit ha 3 (by norm_num),
    bytesN_digit ha 4 (by norm_num), bytesN_digit ha 5 (by norm_num),
    bytesN_digit ha 6 (by norm_num), bytesN_digit ha 7 (by norm_num)]
  simp only [bytesN]
  ring

/-- **`REV8`.** The parts of a byte reversal make the operand's bytes in the opposite order. -/
lemma lane_rev8 {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_REV8 j (a j) s 0) (rev8 (bytesN a 8)) := by
  rw [rev8_bytesN ha]
  refine laneOk_reflect (laneOk_bytes (fun j hj => ha _ (by omega)) fun j hj => ?_)
  simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.reduceEqDiff, ite_false, ite_true]
  rw [Nat.mod_eq_of_lt (byte_lt64 (ha _ (by omega)) (by omega))]
  congr 3; omega

/-- **`ORC_B`.** The parts of `ORC_B` make each byte of the operand `0xFF` if it is not zero. -/
lemma lane_orc_b {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_ORC_B j (a j) s 0) (orcBytes (bytesN a 8)) := by
  have e : orcBytes (bytesN a 8) = bytesN (fun j => if a j = 0 then 0 else 255) 8 := by
    rw [orcBytes]
    conv_rhs => rw [bytesN_eq_sum]
    exact sum_congr rfl fun j hj => by rw [bytesN_digit ha _ (mem_range.1 hj)]
  rw [e]
  refine laneOk_bytes (fun j _ => by split_ifs <;> omega) fun j hj => ?_
  simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.reduceEqDiff, ite_false, ite_true]
  have : (if a j ≠ 0 then 0xFF else 0) * 2 ^ (8 * j) < 2 ^ 64 :=
    byte_lt64 (by split_ifs <;> omega) hj
  rw [Nat.mod_eq_of_lt this]
  by_cases h : a j = 0 <;> simp [h]

/-! ## Population Counts -/

/-- A population count over `n + m` bits: the low `n`, then the next `m`. -/
lemma popCount_add (n m x : ℕ) : popCount (n + m) x = popCount n x + popCount m (x / 2 ^ n) := by
  simp only [popCount, List.range_add, List.filter_append, List.length_append, List.filter_map,
    List.length_map]
  congr 2
  apply List.filter_congr
  intro k _
  simp [Nat.testBit_div_two_pow, Nat.add_comm]

/-- A population count over `n` bytes is the sum of those of the bytes. -/
lemma popCount_bytes (x : ℕ) : ∀ n, popCount (8 * n) x = ∑ j ∈ range n, popCount 8 (x / 256 ^ j % 256)
  | 0 => by simp [popCount]
  | n + 1 => by
    rw [show 8 * (n + 1) = 8 * n + 8 by ring, popCount_add, popCount_bytes x n, sum_range_succ,
      ← popCount_mod 8 (x / 2 ^ (8 * n)), pow_mul]
    rfl

set_option maxRecDepth 10000 in
/-- The generator's count of set bits of a byte is its population count. -/
lemma byteCpop_eq : ∀ a < 256, byteCpop a = popCount 8 a := by decide

/-- A lane of small parts: their sum, in the low half. -/
lemma laneOk_small {outs : ℕ → ℕ} (h : ∀ j < 8, outs j < 2 ^ 29) :
    LaneOk outs (∑ j ∈ range 8, outs j) := by
  have e1 : ∀ j ∈ range 8, outs j % 2 ^ 32 = outs j := fun j hj =>
    Nat.mod_eq_of_lt (by have := h j (mem_range.1 hj); omega)
  have e2 : ∀ j ∈ range 8, outs j / 2 ^ 32 % 2 ^ 32 = 0 := fun j hj => by
    rw [Nat.div_eq_of_lt (by have := h j (mem_range.1 hj); omega)]; rfl
  rw [LaneOk, sum_congr rfl e1, sum_congr rfl e2]
  have := h 0 (by norm_num); have := h 1 (by norm_num); have := h 2 (by norm_num)
  have := h 3 (by norm_num); have := h 4 (by norm_num); have := h 5 (by norm_num)
  have := h 6 (by norm_num); have := h 7 (by norm_num)
  simp only [sum_range_succ, sum_range_zero, sum_const_zero]
  omega

/-- **`CPOP`.** The parts of a population count make the number of set bits of the operand. -/
lemma lane_cpop {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_CPOP j (a j) s 0) (popCount 64 (bytesN a 8)) := by
  have e : ∀ j < 8, extOut OP_CPOP j (a j) s 0 = popCount 8 (a j) := fun j hj => by
    simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true]
    exact byteCpop_eq _ (ha j hj)
  have hle : ∀ j, popCount 8 j ≤ 8 := fun j => popCount_le 8 j
  rw [show 64 = 8 * 8 from rfl, popCount_bytes,
    sum_congr rfl fun j hj => by rw [bytesN_digit ha j (mem_range.1 hj), ← e j (mem_range.1 hj)]]
  exact laneOk_small fun j hj => by rw [e j hj]; have := hle (a j); omega

/-- **`CPOP_W`.** The parts of a 32-bit population count make the number of set bits of the low 32
bits of the operand. -/
lemma lane_cpop_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_CPOP_W j (a j) s 0) (popCount 32 (bytesN a 8)) := by
  have hle : ∀ j, popCount 8 j ≤ 8 := fun j => popCount_le 8 j
  have e : ∀ j < 8, extOut OP_CPOP_W j (a j) s 0 = if j < 4 then popCount 8 (a j) else 0 :=
    fun j hj => by
      simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true]
      by_cases h : j < 4
      · rw [ite_eq_right (by omega), ite_eq_left h]; exact byteCpop_eq _ (ha j hj)
      · rw [ite_eq_left (by omega), ite_eq_right h]
  have hsum : popCount 32 (bytesN a 8) = ∑ j ∈ range 8, extOut OP_CPOP_W j (a j) s 0 := by
    rw [show 32 = 8 * 4 from rfl, popCount_bytes, sum_congr rfl fun j hj => e j (mem_range.1 hj)]
    simp only [sum_range_succ, sum_range_zero, Nat.reduceLT, ite_true, ite_false]
    rw [bytesN_digit ha 0 (by norm_num), bytesN_digit ha 1 (by norm_num),
      bytesN_digit ha 2 (by norm_num), bytesN_digit ha 3 (by norm_num)]
    simp
  rw [hsum]
  exact laneOk_small fun j hj => by
    rw [e j hj]; have := hle (a j); split_ifs <;> omega

/-! ## Single Bits -/

/-- Flipping the low bit: `y ^^^ 1` is `y` with its low bit `y % 2` swapped. -/
lemma xor_one_eq (y : ℕ) : y ^^^ 1 = 2 * (y / 2) + (1 - y % 2) := by
  have h1 : (y ^^^ 1) / 2 = y / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : (y ^^^ 1) % 2 = 1 - y % 2 := by
    have := Nat.xor_mod_two_pow (a := y) (b := 1) (n := 1)
    simp only [pow_one] at this
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> rw [h] <;> rfl
  have := Nat.div_add_mod (y ^^^ 1) 2
  omega

/-- Setting the low bit: `y ||| 1`. -/
lemma or_one_eq (y : ℕ) : y ||| 1 = 2 * (y / 2) + 1 := by
  have h1 : (y ||| 1) / 2 = y / 2 := by
    have := Nat.or_div_two_pow (a := y) (b := 1) (n := 1)
    simpa using this
  have h2 : (y ||| 1) % 2 = 1 := by
    have := Nat.or_mod_two_pow (a := y) (b := 1) (n := 1)
    simp only [pow_one] at this
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> rw [h] <;> rfl
  have := Nat.div_add_mod (y ||| 1) 2
  omega

/-- A bit operation at bit `s` acts on the part of `x` from bit `s` up. -/
lemma xor_two_pow_split {s y L : ℕ} (hL : L < 2 ^ s) :
    (2 ^ s * y + L) ^^^ 2 ^ s = 2 ^ s * (y ^^^ 1) + L := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hL, Nat.testBit_two_pow_mul_add _ hL,
    Nat.testBit_two_pow, Nat.testBit_xor, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
  by_cases hj : j < s
  · simp [hj, show s ≠ j by omega]
  · simp only [hj, ite_false]
    congr 1
    simp only [decide_eq_decide]
    omega

/-- Setting bit `s`. -/
lemma or_two_pow_split {s y L : ℕ} (hL : L < 2 ^ s) :
    (2 ^ s * y + L) ||| 2 ^ s = 2 ^ s * (y ||| 1) + L := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ hL, Nat.testBit_two_pow_mul_add _ hL,
    Nat.testBit_two_pow, Nat.testBit_or, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
  by_cases hj : j < s
  · simp [hj, show s ≠ j by omega]
  · simp only [hj, ite_false]
    congr 1
    simp only [decide_eq_decide]
    omega

/-- Reading bit `s`. -/
lemma and_two_pow_split {s y L : ℕ} (hL : L < 2 ^ s) :
    (2 ^ s * y + L) &&& 2 ^ s = 2 ^ s * (y % 2) + 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hL,
    Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos s), Nat.testBit_two_pow,
    show (2 : ℕ) = 2 ^ 1 from rfl, Nat.testBit_mod_two_pow]
  by_cases hj : j < s
  · simp [hj, show s ≠ j by omega]
  · simp only [hj, ite_false, Nat.zero_testBit]
    by_cases hjs : j = s
    · subst hjs; simp
    · simp [show s ≠ j from fun h => hjs h.symm, show ¬ j - s < 1 by omega]

/-- Clearing bit `s` of an `n`-bit value. -/
lemma clear_two_pow_split {n s y L : ℕ} (hL : L < 2 ^ s) (hx : 2 ^ s * y + L < 2 ^ n) :
    (2 ^ s * y + L) &&& ((2 ^ n - 1) ^^^ 2 ^ s) = 2 ^ s * (2 * (y / 2)) + L := by
  rw [Nat.and_xor_distrib_left, Nat.and_two_pow_sub_one_of_lt_two_pow hx, and_two_pow_split hL,
    add_zero]
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [h, mul_zero, Nat.xor_zero]
    congr 2; omega
  · rw [h, mul_one, xor_two_pow_split hL, xor_one_eq, h]
    rfl

/-- A value split at bit `s`: the bits from `s` up, and those below. -/
lemma split_at (x s : ℕ) : x = 2 ^ s * (x / 2 ^ s) + x % 2 ^ s := (Nat.div_add_mod x (2 ^ s)).symm

/-- A byte shifted to byte `j`, split at bit `8j + i`: the byte split at bit `i`. -/
lemma split_byte {a j i : ℕ} :
    a * 2 ^ (8 * j) = 2 ^ (8 * j + i) * (a / 2 ^ i) + 2 ^ (8 * j) * (a % 2 ^ i) := by
  conv_lhs => rw [split_at a i]
  ring

/-- Bit `s < 64` of a number of eight bytes is bit `s mod 8` of byte `s / 8`. -/
lemma bit_bytesN {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) {s : ℕ} (hs : s < 64) :
    bytesN a 8 / 2 ^ s % 2 = a (s / 8) / 2 ^ (s % 8) % 2 := by
  rw [← bytesN_digit ha (s / 8) (by omega)]
  generalize hy : bytesN a 8 = x
  -- dividing by `2^s` is dividing by `256^(s / 8)`, then by `2^(s mod 8)`
  have e1 : x / 2 ^ s = x / 256 ^ (s / 8) / 2 ^ (s % 8) := by
    rw [Nat.div_div_eq_div_mul, pow256, ← pow_add]; congr 2; omega
  -- and bit `s mod 8 < 8` of a number is that of its low byte
  have e2 (z : ℕ) : z % 256 / 2 ^ (s % 8) % 2 = z / 2 ^ (s % 8) % 2 := by
    rw [show (256 : ℕ) = 2 ^ (s % 8) * 2 ^ (8 - s % 8) by
        rw [← pow_add, show s % 8 + (8 - s % 8) = 8 by omega]; rfl,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
  rw [e1, e2]

/-- A number of eight bytes with byte `k` changed to `e`. -/
lemma bytesN_update {a : ℕ → ℕ} {k e : ℕ} (hk : k < 8) :
    bytesN (fun j => if j = k then e else a j) 8 + a k * 256 ^ k = bytesN a 8 + e * 256 ^ k := by
  rw [bytesN_eq_sum, bytesN_eq_sum, ← add_sum_erase _ _ (mem_range.2 hk),
    ← add_sum_erase (range 8) (fun j => a j * 256 ^ j) (mem_range.2 hk), ite_eq_left rfl,
    sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)]]
  ring

/-- The bit `s` of byte `j` of a value, at its place: bit `s mod 8` of the byte if the byte is
`s / 8`, and 0 otherwise. -/
lemma bit_byte {a j s : ℕ} (ha : a < 256) :
    a * 2 ^ (8 * j) / 2 ^ s % 2 = if j = s / 8 then a / 2 ^ (s % 8) % 2 else 0 := by
  split_ifs with h
  · -- the byte holds bit `s`
    have hL : 2 ^ (8 * j) * (a % 2 ^ (s % 8)) < 2 ^ s :=
      calc 2 ^ (8 * j) * (a % 2 ^ (s % 8)) < 2 ^ (8 * j) * 2 ^ (s % 8) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
        _ = 2 ^ s := by rw [← pow_add]; congr 1; omega
    have e : a * 2 ^ (8 * j) / 2 ^ s = a / 2 ^ (s % 8) := by
      rw [split_byte (i := s % 8), show 8 * j + s % 8 = s by omega,
        Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hL, add_zero]
    rw [e]
  · rcases Nat.lt_or_ge s (8 * j) with hl | hl
    · -- the byte is above bit `s`: an even multiple of `2^s`
      rw [show a * 2 ^ (8 * j) = 2 ^ s * (2 * (a * 2 ^ (8 * j - s - 1))) by
          rw [show 8 * j = s + 1 + (8 * j - s - 1) by omega, pow_add, pow_add]
          rw [show s + 1 + (8 * j - s - 1) - s - 1 = 8 * j - s - 1 by omega]
          ring,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_mod_right]
    · -- the byte is below bit `s`
      rw [Nat.div_eq_of_lt]
      calc a * 2 ^ (8 * j) < 2 ^ 8 * 2 ^ (8 * j) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        _ ≤ 2 ^ s := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A bit operation `f` at bit `s` on byte `s / 8`, at its place, is the operation at bit
`s mod 8` on the byte. -/
lemma op_byte {f : ℕ → ℕ → ℕ} {F : ℕ → ℕ} {a j s : ℕ} (hj : j = s / 8)
    (hf : ∀ {t y L : ℕ}, L < 2 ^ t → f (2 ^ t * y + L) (2 ^ t) = 2 ^ t * F y + L) :
    f (a * 2 ^ (8 * j)) (2 ^ s) = f a (2 ^ (s % 8)) * 2 ^ (8 * j) := by
  have hs : 8 * j + s % 8 = s := by omega
  have hL : 2 ^ (8 * j) * (a % 2 ^ (s % 8)) < 2 ^ s := by
    calc 2 ^ (8 * j) * (a % 2 ^ (s % 8)) < 2 ^ (8 * j) * 2 ^ (s % 8) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      _ = 2 ^ s := by rw [← pow_add, hs]
  rw [split_byte (i := s % 8), hs, hf hL]
  conv_rhs => rw [split_at a (s % 8), hf (Nat.mod_lt _ (Nat.two_pow_pos _))]
  rw [show 2 ^ s = 2 ^ (8 * j) * 2 ^ (s % 8) by rw [← pow_add, hs]]
  ring

/-- The bits of a byte: `a = 2^i · (2 · (y / 2) + y % 2) + a mod 2^i`, with `y = a / 2^i`. -/
lemma byte_bits (a i : ℕ) :
    a = 2 ^ i * (2 * (a / 2 ^ i / 2)) + 2 ^ i * (a / 2 ^ i % 2) + a % 2 ^ i := by
  rw [← mul_add, Nat.div_add_mod (a / 2 ^ i) 2]
  exact (Nat.div_add_mod a (2 ^ i)).symm

/-- `2^s` as bit `s mod 8` of byte `s / 8`. -/
lemma two_pow_byte (s : ℕ) : 2 ^ s = 2 ^ (s % 8) * 256 ^ (s / 8) := by
  rw [pow256, ← pow_add]; congr 1; omega

/-- **`BCLR`.** The parts of a bit clear make the operand with bit `s` cleared. -/
lemma lane_bclr {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_BCLR j (a j) s 0)
      (if (bytesN a 8).testBit s then bytesN a 8 - 2 ^ s else bytesN a 8) := by
  set k := s / 8
  set bit := a k / 2 ^ (s % 8) % 2 with hbit
  -- each part is its byte, byte `k` with its bit cleared
  have e : ∀ j < 8, extOut OP_BCLR j (a j) s 0 % 2 ^ 64 =
      (if j = k then a k - 2 ^ (s % 8) * bit else a j) * 2 ^ (8 * j) := by
    intro j hj
    have hlt := byte_lt64 (ha j hj) hj
    simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, Nat.shiftLeft_eq, one_mul,
      and_ls6, Nat.mod_eq_of_lt hs, show MASK_64 = 2 ^ 64 - 1 from rfl]
    -- clearing bit `s` subtracts it
    have hx := split_at (a j * 2 ^ (8 * j)) s
    have hcl : a j * 2 ^ (8 * j) &&& ((2 ^ 64 - 1) ^^^ 2 ^ s) =
        2 ^ s * (2 * (a j * 2 ^ (8 * j) / 2 ^ s / 2)) + a j * 2 ^ (8 * j) % 2 ^ s := by
      conv_lhs => rw [hx]
      exact clear_two_pow_split (Nat.mod_lt _ (Nat.two_pow_pos _)) (by rw [← hx]; exact hlt)
    have hx' : a j * 2 ^ (8 * j) = 2 ^ s * (2 * (a j * 2 ^ (8 * j) / 2 ^ s / 2)) +
        2 ^ s * (a j * 2 ^ (8 * j) / 2 ^ s % 2) + a j * 2 ^ (8 * j) % 2 ^ s := by
      rw [← mul_add, Nat.div_add_mod]; exact hx
    have hB : a j * 2 ^ (8 * j) / 2 ^ s % 2 = if j = k then bit else 0 := by
      rw [bit_byte (ha j hj)]
      by_cases h : j = k
      · subst h; rw [ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right h]
    have h2s : 2 ^ (s % 8) * 2 ^ (8 * k) = 2 ^ s := by rw [← pow_add]; congr 1; omega
    rw [hcl, Nat.mod_eq_of_lt (by omega)]
    split_ifs at hB ⊢ with h
    · subst h
      rw [hB] at hx'
      rw [Nat.sub_mul, show 2 ^ (s % 8) * bit * 2 ^ (8 * k) = 2 ^ s * bit by rw [← h2s]; ring]
      omega
    · rw [hB, mul_zero, add_zero] at hx'
      omega
  -- the result: the operand, less bit `s` if it is set
  have hk : k < 8 := by omega
  have hak := ha k hk
  have hbit1 : bit ≤ 1 := by omega
  have hge : 2 ^ (s % 8) * bit ≤ a k := by
    have := byte_bits (a k) (s % 8)
    rw [← hbit] at this
    conv_rhs => rw [this]
    exact le_add_right (le_add_left le_rfl)
  have hd : ∀ j < 8, (if j = k then a k - 2 ^ (s % 8) * bit else a j) < 256 := fun j hj => by
    split_ifs <;> [omega; exact ha j hj]
  have hu := bytesN_update (a := a) (e := a k - 2 ^ (s % 8) * bit) hk
  have hT : (bytesN a 8).testBit s = decide (bit = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, bit_bytesN ha hs]
  have h2 : 2 ^ s = 2 ^ (s % 8) * 256 ^ k := two_pow_byte s
  have hmul : (a k - 2 ^ (s % 8) * bit) * 256 ^ k = a k * 256 ^ k - 2 ^ s * bit := by
    rw [Nat.sub_mul, h2]; ring_nf
  have hle : 2 ^ s * bit ≤ a k * 256 ^ k := by
    rw [h2, show 2 ^ (s % 8) * 256 ^ k * bit = 2 ^ (s % 8) * bit * 256 ^ k by ring]
    exact Nat.mul_le_mul_right _ hge
  have := laneOk_bytes hd e
  convert this using 1
  simp only [hT, decide_eq_true_eq]
  by_cases hb : bit = 1
  · rw [ite_eq_left hb]
    simp only [hb, mul_one] at hmul hle hu ⊢
    omega
  · rw [ite_eq_right hb]
    simp only [show bit = 0 by omega, mul_zero, Nat.sub_zero] at hmul hu ⊢
    omega

/-- Setting bit `i` of a byte adds it, if it is clear. -/
lemma byte_or (a i : ℕ) : a ||| 2 ^ i = a + 2 ^ i * (1 - a / 2 ^ i % 2) := by
  have hb := byte_bits a i
  conv_lhs => rw [split_at a i]
  rw [or_two_pow_split (Nat.mod_lt _ (Nat.two_pow_pos _)), or_one_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h | h <;> rw [h] at hb ⊢ <;>
    rw [mul_add] <;> omega

/-- Flipping bit `i` of a byte. -/
lemma byte_xor (a i : ℕ) :
    a ^^^ 2 ^ i = a + 2 ^ i * (1 - a / 2 ^ i % 2) - 2 ^ i * (a / 2 ^ i % 2) := by
  have hb := byte_bits a i
  conv_lhs => rw [split_at a i]
  rw [xor_two_pow_split (Nat.mod_lt _ (Nat.two_pow_pos _)), xor_one_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h | h <;> rw [h] at hb ⊢ <;>
    rw [mul_add] <;> omega

/-- The parts of a bit operation `f` that acts on byte `s / 8` only: that byte, operated on at bit
`s mod 8`, and the others unchanged. -/
lemma parts_bitop {f : ℕ → ℕ → ℕ} {F : ℕ → ℕ} {a : ℕ → ℕ} {s j : ℕ} (ha : ∀ j < 8, a j < 256)
    (hj : j < 8) (hf : ∀ {t y L : ℕ}, L < 2 ^ t → f (2 ^ t * y + L) (2 ^ t) = 2 ^ t * F y + L)
    (hf0 : ∀ x, f x 0 = x) (hlt : f (a (s / 8)) (2 ^ (s % 8)) < 256) :
    f (a j * 2 ^ (8 * j)) (if j = s / 8 then 2 ^ s else 0) % 2 ^ 64 =
      (if j = s / 8 then f (a (s / 8)) (2 ^ (s % 8)) else a j) * 2 ^ (8 * j) := by
  split_ifs with h
  · subst h
    rw [op_byte rfl hf, Nat.mod_eq_of_lt (byte_lt64 hlt hj)]
  · rw [hf0, Nat.mod_eq_of_lt (byte_lt64 (ha j hj) hj)]

/-- A lane of parts that change byte `k` to `e` only: the operand with byte `k` changed. -/
lemma lane_update {outs a : ℕ → ℕ} {k e : ℕ} (ha : ∀ j < 8, a j < 256) (hk : k < 8)
    (he : e < 256) (h : ∀ j < 8, outs j % 2 ^ 64 = (if j = k then e else a j) * 2 ^ (8 * j)) :
    LaneOk outs (bytesN a 8 + e * 256 ^ k - a k * 256 ^ k) := by
  have := laneOk_bytes (fun j hj => by split_ifs <;> [exact he; exact ha j hj]) h
  have hu := bytesN_update (a := a) (e := e) hk
  convert this using 1
  omega

/-- **`BSET`.** The parts of a bit set make the operand with bit `s` set. -/
lemma lane_bset {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_BSET j (a j) s 0)
      (if (bytesN a 8).testBit s then bytesN a 8 else bytesN a 8 + 2 ^ s) := by
  have hk : s / 8 < 8 := by omega
  have hlt : a (s / 8) ||| 2 ^ (s % 8) < 256 :=
    Nat.or_lt_two_pow (n := 8) (ha _ hk) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have := lane_update (outs := fun j => extOut OP_BSET j (a j) s 0) ha hk hlt fun j hj => by
    simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, Nat.shiftLeft_eq, one_mul,
      Nat.shiftRight_eq_div_pow, and_ls6, Nat.mod_eq_of_lt hs, Nat.reducePow]
    exact parts_bitop (f := (· ||| ·)) ha hj or_two_pow_split Nat.or_zero hlt
  convert this using 1
  rw [byte_or, Nat.testBit_eq_decide_div_mod_eq, bit_bytesN ha hs, two_pow_byte s]
  rcases Nat.mod_two_eq_zero_or_one (a (s / 8) / 2 ^ (s % 8)) with h | h
  · simp only [h, Nat.sub_zero, mul_one, zero_ne_one, decide_false, Bool.false_eq_true, ite_false,
      add_mul]
    omega
  · simp [h]

/-- **`BINV`.** The parts of a bit flip make the operand with bit `s` flipped. -/
lemma lane_binv {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_BINV j (a j) s 0)
      (if (bytesN a 8).testBit s then bytesN a 8 - 2 ^ s else bytesN a 8 + 2 ^ s) := by
  have hk : s / 8 < 8 := by omega
  have hlt : a (s / 8) ^^^ 2 ^ (s % 8) < 256 :=
    Nat.xor_lt_two_pow (n := 8) (ha _ hk) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have := lane_update (outs := fun j => extOut OP_BINV j (a j) s 0) ha hk hlt fun j hj => by
    simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, Nat.shiftLeft_eq, one_mul,
      Nat.shiftRight_eq_div_pow, and_ls6, Nat.mod_eq_of_lt hs, Nat.reducePow]
    exact parts_bitop (f := (· ^^^ ·)) ha hj xor_two_pow_split Nat.xor_zero hlt
  convert this using 1
  have hge := byte_bits (a (s / 8)) (s % 8)
  rw [byte_xor, Nat.testBit_eq_decide_div_mod_eq, bit_bytesN ha hs, two_pow_byte s]
  rcases Nat.mod_two_eq_zero_or_one (a (s / 8) / 2 ^ (s % 8)) with h | h <;> rw [h] at hge
  · simp only [h, Nat.sub_zero, mul_one, mul_zero, zero_ne_one, decide_false, Bool.false_eq_true,
      ite_false, add_mul]
    omega
  · have hle : 2 ^ (s % 8) * 256 ^ (s / 8) ≤ a (s / 8) * 256 ^ (s / 8) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [h, Nat.sub_self, mul_one, mul_zero, add_zero, decide_true, ite_true, Nat.sub_mul]
    omega

/-- **`BEXT`.** The parts of a bit extract make bit `s` of the operand. -/
lemma lane_bext {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_BEXT j (a j) s 0) (bytesN a 8 / 2 ^ s % 2) := by
  have e : ∀ j, extOut OP_BEXT j (a j) s 0 = if j = s / 8 then a (s / 8) / 2 ^ (s % 8) % 2 else 0 :=
    fun j => by
      simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, Nat.shiftRight_eq_div_pow,
        and_ls6, Nat.mod_eq_of_lt hs, Nat.reducePow, Nat.and_one_is_mod,
        show s &&& 0x07 = s % 8 from Nat.and_two_pow_sub_one_eq_mod s 3]
      split_ifs with h
      · subst h; rfl
      · rfl
  have := laneOk_small (outs := fun j => extOut OP_BEXT j (a j) s 0) fun j _ => by
    rw [e j]; split_ifs <;> omega
  rwa [sum_congr rfl fun j _ => e j, sum_ite_eq' (range 8) (s / 8), ite_eq_left (mem_range.2 (by omega)),
    ← bit_bytesN ha hs] at this

/-! ## Rotations -/

/-- **A lane of parts made of two pieces each.** If part `j` is `A j + B j`, and the halves of the
sixteen pieces add without carries to `r`, the lane gives `r`. -/
lemma laneOk_of_pairs {outs A B : ℕ → ℕ} {r : ℕ} (hA : ∀ j < 8, A j < 2 ^ 64)
    (hB : ∀ j < 8, B j < 2 ^ 64) (hout : ∀ j < 8, outs j % 2 ^ 64 = A j + B j)
    (hlo : ∑ j ∈ range 8, A j % 2 ^ 32 + ∑ j ∈ range 8, B j % 2 ^ 32 < 2 ^ 32)
    (hhi : ∑ j ∈ range 8, A j / 2 ^ 32 % 2 ^ 32 + ∑ j ∈ range 8, B j / 2 ^ 32 % 2 ^ 32 < 2 ^ 32)
    (hr : ∑ j ∈ range 8, A j + ∑ j ∈ range 8, B j = r) : LaneOk outs r := by
  -- the pieces of one part add without carries, each half below the sums of all of them
  have hsub (f : ℕ → ℕ) (j : ℕ) (hj : j < 8) : f j ≤ ∑ k ∈ range 8, f k :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
  have e1 : ∀ j ∈ range 8, outs j % 2 ^ 32 = A j % 2 ^ 32 + B j % 2 ^ 32 := fun j hj => by
    have := hsub (fun k => A k % 2 ^ 32) j (mem_range.1 hj)
    have := hsub (fun k => B k % 2 ^ 32) j (mem_range.1 hj)
    have := hout j (mem_range.1 hj)
    rw [← Nat.mod_mod_of_dvd (outs j) (show 2 ^ 32 ∣ 2 ^ 64 by norm_num), this]
    omega
  have e2 : ∀ j ∈ range 8, outs j / 2 ^ 32 % 2 ^ 32 = A j / 2 ^ 32 % 2 ^ 32 + B j / 2 ^ 32 % 2 ^ 32 :=
    fun j hj => by
      have := hsub (fun k => A k % 2 ^ 32) j (mem_range.1 hj)
      have := hsub (fun k => B k % 2 ^ 32) j (mem_range.1 hj)
      have := hsub (fun k => A k / 2 ^ 32 % 2 ^ 32) j (mem_range.1 hj)
      have := hsub (fun k => B k / 2 ^ 32 % 2 ^ 32) j (mem_range.1 hj)
      have := hA j (mem_range.1 hj)
      have := hB j (mem_range.1 hj)
      rw [div_mod_eq, hout j (mem_range.1 hj)]
      omega
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_congr rfl e1, sum_add_distrib]; exact hlo
  · rw [sum_congr rfl e2, sum_add_distrib]; exact hhi
  · rw [sum_congr rfl e1, sum_congr rfl e2, sum_add_distrib, sum_add_distrib, ← hr]
    have hA' : ∀ j ∈ range 8, A j % 2 ^ 32 + 2 ^ 32 * (A j / 2 ^ 32 % 2 ^ 32) = A j := fun j hj => by
      have := hA j (mem_range.1 hj); omega
    have hB' : ∀ j ∈ range 8, B j % 2 ^ 32 + 2 ^ 32 * (B j / 2 ^ 32 % 2 ^ 32) = B j := fun j hj => by
      have := hB j (mem_range.1 hj); omega
    rw [← sum_congr rfl hA', ← sum_congr rfl hB', sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← mul_sum]
    ring

/-- Sixteen pieces, the eight `u` then the eight `v`, summed. -/
lemma sum_pieces (u v : ℕ → ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ range 16, f (if k < 8 then u k else v (k - 8)) =
      ∑ j ∈ range 8, f (u j) + ∑ j ∈ range 8, f (v j) := by
  rw [show 16 = 8 + 8 from rfl, sum_range_add]
  congr 1

/-- **A lane of parts in two pieces, in windows.** If part `j` is `u j + v j`, with the pieces `u`,
then `v`, in consecutive windows, the lane gives the sum of the pieces. -/
lemma laneOk_of_pieces {outs u v t : ℕ → ℕ} (hmono : ∀ k < 16, t k ≤ t (k + 1))
    (htop : t 16 ≤ 64) (hu : ∀ j < 8, Window (t j) (t (j + 1)) (u j))
    (hv : ∀ j < 8, Window (t (8 + j)) (t (8 + j + 1)) (v j))
    (hout : ∀ j < 8, outs j % 2 ^ 64 = u j + v j) :
    LaneOk outs (∑ j ∈ range 8, u j + ∑ j ∈ range 8, v j) := by
  have hw : ∀ k < 16, Window (t k) (t (k + 1)) (if k < 8 then u k else v (k - 8)) := by
    intro k hk
    split_ifs with h
    · exact hu k h
    · have := hv (k - 8) (by omega)
      rwa [show 8 + (k - 8) = k by omega] at this
  have hlt : ∀ k < 16, t k ≤ 64 := fun k hk => by
    have hmono' : ∀ m, k ≤ m → m ≤ 16 → t k ≤ t m := by
      intro m hkm hm
      induction m, hkm using Nat.le_induction with
      | base => rfl
      | succ m _ ih => exact (ih (by omega)).trans (hmono m (by omega))
    exact (hmono' 16 (by omega) le_rfl).trans htop
  have hbelow : ∀ k < 16, (if k < 8 then u k else v (k - 8)) < 2 ^ 64 := fun k hk =>
    lt_of_lt_of_le (hw k hk).2 (Nat.pow_le_pow_right (by norm_num) (by
      rcases Nat.lt_or_ge (k + 1) 16 with h | h
      · exact hlt (k + 1) h
      · rw [show k + 1 = 16 by omega]; exact htop))
  obtain ⟨h1, h2, h3⟩ := halves_of_windows hmono htop hw
  have hd : ∀ k ∈ range 16, (if k < 8 then u k else v (k - 8)) / 2 ^ 32 % 2 ^ 32 =
      (if k < 8 then u k else v (k - 8)) / 2 ^ 32 := fun k hk =>
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by have := hbelow k (mem_range.1 hk); omega))
  rw [← sum_congr rfl hd] at h2 h3
  rw [sum_pieces u v (· % 2 ^ 32)] at h1 h3
  rw [sum_pieces u v (· / 2 ^ 32 % 2 ^ 32)] at h2 h3
  rw [sum_pieces u v (fun x => x)] at h3
  refine laneOk_of_pairs (fun j hj => by simpa [hj] using hbelow j (by omega))
    (fun j hj => by simpa [show ¬ 8 + j < 8 by omega] using hbelow (8 + j) (by omega)) hout h1 h2
    rfl

/-- A rotation left by `0 < s < w` of a `w`-bit value `x`, bitwise: the low bits shifted up, and the
top `s` bits wrapped to the bottom. -/
lemma rot_bits {w x s : ℕ} (hx : x < 2 ^ w) (hs : s ≤ w) :
    ((x * 2 ^ s) ||| (x / 2 ^ (w - s))) % 2 ^ w = x * 2 ^ s % 2 ^ w + x / 2 ^ (w - s) := by
  have h64 : 2 ^ s * 2 ^ (w - s) = 2 ^ w := by rw [← pow_add]; congr 1; omega
  have hQ : x / 2 ^ (w - s) < 2 ^ s := Nat.div_lt_of_lt_mul (by rw [mul_comm, h64]; exact hx)
  have hx' := Nat.div_add_mod x (2 ^ (w - s))
  have hr := Nat.mod_lt x (Nat.two_pow_pos (w - s))
  have e : x * 2 ^ s = 2 ^ w * (x / 2 ^ (w - s)) + 2 ^ s * (x % 2 ^ (w - s)) := by
    conv_lhs => rw [← hx']
    rw [← h64]; ring
  have hle : 2 ^ s * (x % 2 ^ (w - s) + 1) ≤ 2 ^ w := by
    rw [← h64]; exact Nat.mul_le_mul_left _ hr
  rw [mul_add, mul_one] at hle
  rw [mul_comm x (2 ^ s), or_eq_add_of_lt hQ]
  rw [mul_comm x (2 ^ s)] at e
  have e1 : (2 ^ s * x) % 2 ^ w = 2 ^ s * (x % 2 ^ (w - s)) := by
    rw [e, add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ((Nat.lt_add_of_pos_right (Nat.two_pow_pos s)).trans_le hle)]
  have e2 : (2 ^ s * x + x / 2 ^ (w - s)) % 2 ^ w =
      2 ^ s * (x % 2 ^ (w - s)) + x / 2 ^ (w - s) := by
    rw [e, show 2 ^ w * (x / 2 ^ (w - s)) + 2 ^ s * (x % 2 ^ (w - s)) + x / 2 ^ (w - s) =
      2 ^ s * (x % 2 ^ (w - s)) + x / 2 ^ (w - s) + 2 ^ w * (x / 2 ^ (w - s)) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((Nat.add_lt_add_left hQ _).trans_le hle)]
  rw [e1, e2]

/-- **`ROL`.** The parts of a rotation left by `s < 64` make the operand rotated. -/
lemma lane_rol {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_ROL j (a j) s 0) (rolBits 64 (bytesN a 8) s) := by
  have hX := bytesN_lt64 ha
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · -- no rotation: the bytes in place
    have : rolBits 64 (bytesN a 8) 0 = bytesN a 8 := by
      rw [rolBits, pow_zero, mul_one, Nat.sub_zero, Nat.mod_eq_of_lt hX, Nat.div_eq_of_lt hX,
        add_zero]
    rw [this]
    refine laneOk_bytes ha fun j hj => ?_
    simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, Nat.shiftLeft_eq, and_ls6,
      Nat.zero_mod]
    exact Nat.mod_eq_of_lt (byte_lt64 (ha j hj) hj)
  -- each byte: its high piece shifted up, its low piece wrapped to the bottom
  have e : ∀ j < 8, extOut OP_ROL j (a j) s 0 % 2 ^ 64 =
      a j * 2 ^ (8 * j) / 2 ^ (64 - s) + a j * 2 ^ (8 * j) * 2 ^ s % 2 ^ 64 := fun j hj => by
    simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, and_ls6, Nat.mod_eq_of_lt hs, and_mask64, Nat.mod_mod,
      show s ≠ 0 by omega]
    rw [rot_bits (byte_lt64 (ha j hj) hj) hs.le, add_comm]
  have := laneOk_of_pieces (t := fun k => if k ≤ 8 then 8 * k - (64 - s) else min (8 * (k - 8) + s) 64)
    (fun k hk => by split_ifs <;> omega) (by simp)
    (fun j hj => by
      rw [ite_eq_left (by omega : j ≤ 8), ite_eq_left (by omega : j + 1 ≤ 8)]
      exact window_shr (ha j hj))
    (fun j hj => by
      rw [ite_eq_right (by omega : ¬ 8 + j + 1 ≤ 8), show 8 + j + 1 - 8 = j + 1 by omega]
      have w := window_shl (j := j) (s := s) (c := 64) (ha j hj)
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [ite_eq_left le_rfl]
        convert w using 2
        omega
      · rw [ite_eq_right (by omega), show 8 + j - 8 = j by omega]
        exact w)
    e
  rwa [sum_shr ha, sum_shl ha (by omega), add_comm, ← rolBits] at this

/-- **`ROR`.** The parts of a rotation right by `s < 64` make the operand rotated: a rotation left
by `64 - s`. -/
lemma lane_ror {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_ROR j (a j) s 0) (rorBits 64 (bytesN a 8) s) := by
  have hX := bytesN_lt64 ha
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · have : rorBits 64 (bytesN a 8) 0 = bytesN a 8 := by
      simp [rorBits]
    rw [this]
    refine laneOk_bytes ha fun j hj => ?_
    simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, Nat.shiftLeft_eq, and_ls6,
      Nat.zero_mod]
    exact Nat.mod_eq_of_lt (byte_lt64 (ha j hj) hj)
  have := lane_rol ha (s := 64 - s) (by omega)
  rw [show rolBits 64 (bytesN a 8) (64 - s) = rorBits 64 (bytesN a 8) s by
    rw [rolBits, rorBits, show 64 - (64 - s) = s by omega, add_comm]] at this
  refine laneOk_congr (fun j hj => ?_) this
  simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, and_ls6, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (show 64 - s < 64 by omega),
    and_mask64, Nat.mod_mod, show s ≠ 0 by omega, show 64 - s ≠ 0 by omega,
    show 64 - (64 - s) = s by omega, Nat.lor_comm]

/-- The sign extension of two pieces of a 32-bit value, in windows one below the other, is the
sum of theirs. -/
lemma sextW_add_of_windows {lo mid hi top u v : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (h3 : hi ≤ top) (h4 : top ≤ 32) (hu : Window lo mid u) (hv : Window hi top v) :
    sextW (u + v) = sextW u + sextW v := by
  have := (sext_sum_of_windows (n := 2) (o := fun k => if k = 0 then u else v)
    (t := fun k => if k = 0 then lo else if k = 1 then hi else top)
    (fun k hk => by rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp <;> omega)
    (by simpa using h4)
    (fun k hk => by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · simpa using hu.mono le_rfl h2
      · simpa using hv)).1
  simpa [sum_range_succ] using this.symm

/-- `sextW` keeps a 32-bit value below `2⁶⁴`. -/
lemma sextW_lt {x : ℕ} (hx : x < 2 ^ 32) : sextW x < 2 ^ 64 := by
  unfold sextW; split_ifs <;> omega

/-- **A lane of sign-extended parts in two pieces, in windows.** If part `j` is the sign extension
of `u j + v j`, with the pieces `u`, then `v`, in consecutive windows of 32 bits, the lane gives the
sign extension of the sum of the pieces. -/
lemma laneOk_of_pieces_sext {outs u v t : ℕ → ℕ} (hmono : ∀ k < 16, t k ≤ t (k + 1))
    (htop : t 16 ≤ 32) (hu : ∀ j < 8, Window (t j) (t (j + 1)) (u j))
    (hv : ∀ j < 8, Window (t (8 + j)) (t (8 + j + 1)) (v j))
    (hout : ∀ j < 8, outs j % 2 ^ 64 = sextW (u j + v j)) :
    LaneOk outs (sextW (∑ j ∈ range 8, u j + ∑ j ∈ range 8, v j)) := by
  have hmono' : ∀ k m, k ≤ m → m ≤ 16 → t k ≤ t m := by
    intro k m hkm hm
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m _ ih => exact (ih (by omega)).trans (hmono m (by omega))
  have hw : ∀ k < 16, Window (t k) (t (k + 1)) (if k < 8 then u k else v (k - 8)) := by
    intro k hk
    split_ifs with h
    · exact hu k h
    · have := hv (k - 8) (by omega)
      rwa [show 8 + (k - 8) = k by omega] at this
  have h32 : ∀ k < 16, (if k < 8 then u k else v (k - 8)) < 2 ^ 32 := fun k hk =>
    lt_of_lt_of_le (hw k hk).2 (Nat.pow_le_pow_right (by norm_num)
      ((hmono' (k + 1) 16 (by omega) le_rfl).trans htop))
  have hu32 : ∀ j < 8, u j < 2 ^ 32 := fun j hj => by simpa [hj] using h32 j (by omega)
  have hv32 : ∀ j < 8, v j < 2 ^ 32 := fun j hj => by
    simpa [show ¬ 8 + j < 8 by omega] using h32 (8 + j) (by omega)
  obtain ⟨e, h1, h2⟩ := sext_sum_of_windows hmono htop hw
  rw [sum_pieces u v sextW, sum_pieces u v (fun x => x)] at e
  rw [sum_pieces u v (fun x => sextW x % 2 ^ 32)] at h1
  rw [sum_pieces u v (fun x => sextW x / 2 ^ 32 % 2 ^ 32)] at h2
  refine laneOk_of_pairs (A := fun j => sextW (u j)) (B := fun j => sextW (v j))
    (fun j hj => sextW_lt (hu32 j hj)) (fun j hj => sextW_lt (hv32 j hj)) (fun j hj => ?_) h1 h2 e
  rw [hout j hj]
  exact sextW_add_of_windows (hmono' j (j + 1) (by omega) (by omega))
    (hmono' (j + 1) (8 + j) (by omega) (by omega)) (hmono (8 + j) (by omega))
    ((hmono' (8 + j + 1) 16 (by omega) le_rfl).trans htop) (hu j hj) (hv j hj)

/-- **`ROL_W`.** The parts of a 32-bit rotation left make the low 32 bits of the operand rotated by
`s mod 32`, sign-extended. -/
lemma lane_rol_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_ROL_W j (a j) s 0) (sext32 (rolBits 32 (bytesN a 4) (s % 32))) := by
  have hb := lowBytes_lt ha
  set s' := s % 32 with hs'
  clear_value s'
  have hs32 : s' < 32 := by rw [hs']; exact Nat.mod_lt _ (by norm_num)
  -- each part: its two pieces, sign-extended
  have e : ∀ j < 8, extOut OP_ROL_W j (a j) s 0 % 2 ^ 64 =
      sextW (lowBytes a j * 2 ^ (8 * j) / 2 ^ (32 - s') +
        lowBytes a j * 2 ^ (8 * j) * 2 ^ s' % 2 ^ 32) := by
    intro j hj
    simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, and_ls5, and_mask32, ← hs', lowBytes]
    by_cases h4 : j < 4
    · have hx : a j * 2 ^ (8 * j) < 2 ^ 32 := (window_byte (j := j) (ha j hj)).2.trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [ite_eq_right (by omega), ite_eq_left h4, Nat.mod_eq_of_lt hx]
      have hin : (if s' = 0 then a j * 2 ^ (8 * j)
          else (a j * 2 ^ (8 * j) * 2 ^ s' ||| a j * 2 ^ (8 * j) / 2 ^ (32 - s')) % 2 ^ 32) =
          a j * 2 ^ (8 * j) / 2 ^ (32 - s') + a j * 2 ^ (8 * j) * 2 ^ s' % 2 ^ 32 := by
        split_ifs with h0
        · rw [h0, Nat.sub_zero, Nat.div_eq_of_lt hx, pow_zero, mul_one, Nat.mod_eq_of_lt hx,
            zero_add]
        · rw [rot_bits hx hs32.le, add_comm]
      have hlt : a j * 2 ^ (8 * j) / 2 ^ (32 - s') + a j * 2 ^ (8 * j) * 2 ^ s' % 2 ^ 32 <
          2 ^ 32 := by
        rw [← hin]; split_ifs
        · exact hx
        · exact Nat.mod_lt _ (by norm_num)
      rw [hin, sextOut32_eq hlt, Nat.mod_eq_of_lt (sextW_lt hlt)]
    · rw [ite_eq_left (by omega), ite_eq_right h4]
      simp [sextW]
  have := laneOk_of_pieces_sext
    (t := fun k => if k ≤ 8 then min (8 * k - (32 - s')) s' else min (8 * (k - 8) + s') 32)
    (fun k hk => by split_ifs <;> omega) (by simp)
    (fun j hj => by
      by_cases h4 : j < 4
      · rw [ite_eq_left (by omega : j ≤ 8), ite_eq_left (by omega : j + 1 ≤ 8),
          min_eq_left (by omega), min_eq_left (by omega)]
        exact window_shr (hb j hj)
      · simp only [lowBytes, h4, ite_false, zero_mul, Nat.zero_div]; exact window_zero _ _)
    (fun j hj => by
      rw [ite_eq_right (by omega : ¬ 8 + j + 1 ≤ 8), show 8 + j + 1 - 8 = j + 1 by omega]
      have w := window_shl (j := j) (s := s') (c := 32) (hb j hj)
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [ite_eq_left le_rfl]
        rw [show min (8 * (8 + 0) - (32 - s')) s' = min (8 * 0 + s') 32 by omega]
        exact w
      · rw [ite_eq_right (by omega), show 8 + j - 8 = j by omega]
        exact w)
    e
  rwa [sum_shr hb, sum_shl hb (by omega), bytesN_lowBytes, add_comm, ← rolBits,
    ← sext32_eq_sextW] at this

/-- **`ROR_W`.** The parts of a 32-bit rotation right make the low 32 bits of the operand rotated
by `s mod 32`, sign-extended: a rotation left by `32 - s mod 32`. -/
lemma lane_ror_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_ROR_W j (a j) s 0) (sext32 (rorBits 32 (bytesN a 4) (s % 32))) := by
  have hX : bytesN a 4 < 2 ^ 32 := by rw [← bytesN_mod32 ha]; exact Nat.mod_lt _ (by norm_num)
  have hs32 : s % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have := lane_rol_w ha (s := (32 - s % 32) % 32)
  rw [Nat.mod_mod] at this
  have hr : rolBits 32 (bytesN a 4) ((32 - s % 32) % 32) = rorBits 32 (bytesN a 4) (s % 32) := by
    rcases Nat.eq_zero_or_pos (s % 32) with h | h
    · rw [h, rolBits, rorBits]
      simp only [Nat.sub_zero, Nat.mod_self, pow_zero, mul_one, Nat.div_one]
      rw [Nat.mod_eq_of_lt hX, Nat.div_eq_of_lt hX]
      simp
    · rw [Nat.mod_eq_of_lt (by omega), rolBits, rorBits, show 32 - (32 - s % 32) = s % 32 by omega,
        add_comm]
  rw [hr] at this
  refine laneOk_congr (fun j hj => ?_) this
  simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, and_ls5, Nat.mod_mod]
  rcases Nat.eq_zero_or_pos (s % 32) with h | h
  · simp [h]
  · rw [Nat.mod_eq_of_lt (show 32 - s % 32 < 32 by omega), show 32 - (32 - s % 32) = s % 32 by omega,
      Nat.lor_comm]
    simp [show s % 32 ≠ 0 by omega, show 32 - s % 32 ≠ 0 by omega]

/-! ## Packs -/

/-- **`PACK`.** The parts of `PACK` make the bytes: the low half of `a` and the low half of `b`. -/
lemma lane_pack {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_PACK j (a j) s 0) (bytesN a 8) := by
  refine laneOk_bytes ha fun j hj => ?_
  simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (byte_lt64 (ha j hj) hj)

/-- **`PACK_H`.** The parts of `PACK_H` make the low byte of `a`, byte 0, and above it the low byte
of `b`, byte 4. -/
lemma lane_pack_h {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_PACK_H j (a j) s 0) (a 0 + a 4 * 2 ^ 8) := by
  have h0 := ha 0 (by norm_num)
  have h4 := ha 4 (by norm_num)
  simp only [LaneOk, sum_range_succ, sum_range_zero, extOut, opcodes, Nat.reduceEqDiff, ite_false,
    ite_true, Nat.shiftLeft_eq]
  omega

/-- **`PACK_W`.** The parts of `PACK_W` make the low 16 bits of `a`, bytes 0 and 1, and above them
the low 16 bits of `b`, bytes 4 and 5, sign-extended from bit 31. -/
lemma lane_pack_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_PACK_W j (a j) s 0)
      (sextBits 32 (a 0 + 256 * a 1 + (a 4 + 256 * a 5) * 2 ^ 16)) := by
  have h0 := ha 0 (by norm_num)
  have h1 := ha 1 (by norm_num)
  have h4 := ha 4 (by norm_num)
  have h5 := ha 5 (by norm_num)
  simp only [LaneOk, sum_range_succ, sum_range_zero, extOut, opcodes, Nat.reduceEqDiff, ite_false,
    ite_true, Nat.shiftLeft_eq, sextBits]
  by_cases hn : 128 ≤ a 5
  · rw [ite_eq_left ((and_sign_byte h5).2 hn),
      or_fill (M := SE_MASK_32) (k := 32) (by norm_num) (by omega) (by norm_num [SE_MASK_32])]
    split_ifs <;> omega
  · rw [ite_eq_right (mt (and_sign_byte h5).1 hn)]
    split_ifs <;> omega

/-- A number of eight bytes, in halves of four. -/
lemma bytesN_halves (a : ℕ → ℕ) :
    bytesN a 8 = bytesN a 4 + 2 ^ 32 * bytesN (fun j => a (j + 4)) 4 := by
  simp only [bytesN]; ring

/-- The low 8 and 16 bits of a number of four bytes: its bytes 0 and 1. -/
lemma bytesN4_low {a : ℕ → ℕ} (ha : ∀ j < 4, a j < 256) :
    bytesN a 4 % 2 ^ 8 = a 0 ∧ bytesN a 4 % 2 ^ 16 = a 0 + 256 * a 1 := by
  have := ha 0 (by norm_num); have := ha 1 (by norm_num); have := ha 2 (by norm_num)
  have := ha 3 (by norm_num)
  simp only [bytesN]
  omega

/-! ## Zero Counts -/

/-- Trailing zeros over `n + m` bits: those of the low `n` bits, and if they are all zero, those of
the next `m`. -/
lemma trailingZeros_add (n m x : ℕ) :
    trailingZeros (n + m) x =
      if trailingZeros n x = n then n + trailingZeros m (x / 2 ^ n) else trailingZeros n x := by
  simp only [trailingZeros, List.range_add, List.takeWhile_append, List.length_range,
    List.takeWhile_map]
  have e : (List.range m).takeWhile ((fun k => !x.testBit k) ∘ (n + ·)) =
      (List.range m).takeWhile (fun k => !(x / 2 ^ n).testBit k) :=
    takeWhile_congr fun k _ => by simp [Nat.testBit_div_two_pow, Nat.add_comm]
  rw [e]
  split_ifs with h <;> simp [h]

/-- Trailing zeros over `n` bits read those bits only. -/
lemma trailingZeros_congr {n x y : ℕ} (h : ∀ k < n, x.testBit k = y.testBit k) :
    trailingZeros n x = trailingZeros n y := by
  simp only [trailingZeros]
  rw [takeWhile_congr fun k hk => by rw [h k (List.mem_range.1 hk)]]

/-- Leading zeros over `n + m` bits: those of the high `m` bits, and if they are all zero, those of
the low `n`. -/
lemma leadingZeros_add (n m x : ℕ) :
    leadingZeros (n + m) x =
      if leadingZeros m (x / 2 ^ n) = m then m + leadingZeros n x
      else leadingZeros m (x / 2 ^ n) := by
  simp only [leadingZeros, List.range_add, List.reverse_append, List.takeWhile_append,
    List.length_reverse, List.length_map, List.length_range, ← List.map_reverse,
    List.takeWhile_map]
  have e : (List.range m).reverse.takeWhile ((fun k => !x.testBit k) ∘ (n + ·)) =
      (List.range m).reverse.takeWhile (fun k => !(x / 2 ^ n).testBit k) :=
    takeWhile_congr fun k _ => by simp [Nat.testBit_div_two_pow, Nat.add_comm]
  rw [e]
  split_ifs with h <;> simp [h]

/-- Leading zeros over `n` bits read those bits only. -/
lemma leadingZeros_congr {n x y : ℕ} (h : ∀ k < n, x.testBit k = y.testBit k) :
    leadingZeros n x = leadingZeros n y := by
  simp only [leadingZeros]
  rw [takeWhile_congr fun k hk => by rw [h k (by simpa using hk)]]

set_option maxRecDepth 10000 in
/-- The generator's count of trailing zeros of a byte. -/
lemma byteTz_eq : ∀ a < 256, byteTz a = trailingZeros 8 a := by decide

set_option maxRecDepth 10000 in
/-- The generator's count of leading zeros of a byte. -/
lemma byteLz_eq : ∀ a < 256, byteLz a = leadingZeros 8 a := by decide

/-- **A byte chain.** If the count entering byte `k` is `acc k`, from 0, and the byte adds `c k`
when it is active (`P k`) and every byte before has added all it could (`acc k = q k`), and `G`
grows the same way from 0, then the parts add up to `G 8`. -/
lemma chain_sum {acc inc G q c : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P] (hG0 : G 0 = 0)
    (h0 : acc 0 = 0) (hacc : ∀ k < 7, acc (k + 1) = acc k + inc k)
    (hinc : ∀ k < 8, inc k = if P k ∧ acc k = q k then c k else 0)
    (hG : ∀ k < 8, G (k + 1) = if P k ∧ G k = q k then q k + c k else G k) :
    ∑ k ∈ range 8, inc k = G 8 := by
  -- the count entering each byte is `G`, and the parts so far add up to it
  have key : ∀ k ≤ 7, acc k = G k ∧ ∑ i ∈ range k, inc i = acc k := by
    intro k hk
    induction k with
    | zero => simp [h0, hG0]
    | succ k ih =>
      obtain ⟨e1, e2⟩ := ih (by omega)
      refine ⟨?_, ?_⟩
      · rw [hacc k (by omega), hinc k (by omega), hG k (by omega), e1]
        split_ifs with h
        · rw [h.2]
        · rw [add_zero]
      · rw [sum_range_succ, e2, hacc k (by omega)]
  obtain ⟨e1, e2⟩ := key 7 le_rfl
  rw [sum_range_succ, e2, hinc 7 (by norm_num), hG 7 (by norm_num), e1]
  split_ifs with h
  · rw [h.2]
  · rw [add_zero]

/-- The bits of a number of eight bytes from byte `k` up, read on 8 bits: those of byte `k`. -/
lemma testBit_byte {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) {k : ℕ} (hk : k < 8) :
    ∀ i < 8, (bytesN a 8 / 2 ^ (8 * k)).testBit i = (a k).testBit i := by
  intro i hi
  rw [← bytesN_digit ha k hk, pow256, show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  simp [hi]

/-- The trailing zeros of a number of eight bytes, byte by byte. -/
lemma trailingZeros_step {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) {k : ℕ} (hk : k < 8) :
    trailingZeros (8 * (k + 1)) (bytesN a 8) =
      if trailingZeros (8 * k) (bytesN a 8) = 8 * k then 8 * k + byteTz (a k)
      else trailingZeros (8 * k) (bytesN a 8) := by
  rw [show 8 * (k + 1) = 8 * k + 8 by ring, trailingZeros_add, byteTz_eq _ (ha k hk),
    trailingZeros_congr (testBit_byte ha hk)]

/-- The leading zeros of the top `8k` bits of a number of eight bytes, byte by byte. -/
lemma leadingZeros_step {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) {k : ℕ} (hk : k < 8) :
    leadingZeros (8 * (k + 1)) (bytesN a 8 / 2 ^ (64 - 8 * (k + 1))) =
      if leadingZeros (8 * k) (bytesN a 8 / 2 ^ (64 - 8 * k)) = 8 * k then
        8 * k + byteLz (a (7 - k))
      else leadingZeros (8 * k) (bytesN a 8 / 2 ^ (64 - 8 * k)) := by
  rw [show 8 * (k + 1) = 8 + 8 * k by ring, leadingZeros_add, Nat.div_div_eq_div_mul, ← pow_add,
    show 64 - (8 + 8 * k) + 8 = 64 - 8 * k by omega, byteLz_eq _ (ha _ (by omega)),
    show 64 - (8 + 8 * k) = 8 * (7 - k) by omega,
    leadingZeros_congr (n := 8) (testBit_byte ha (k := 7 - k) (by omega))]

/-- A part of a zero count: the byte's count, in the low half, and the count entering it, in the
high half. -/
lemma zeroCount_part {inc acc : ℕ} (hinc : inc ≤ 8) : (inc + acc <<< 32) % 2 ^ 32 = inc := by
  rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- The generator's count of trailing zeros of a byte is at most 8. -/
lemma byteTz_le {a : ℕ} (ha : a < 256) : byteTz a ≤ 8 := by
  rw [byteTz_eq a ha]; exact trailingZeros_le 8 a

/-- The generator's count of leading zeros of a byte is at most 8. -/
lemma byteLz_le {a : ℕ} (ha : a < 256) : byteLz a ≤ 8 := by
  rw [byteLz_eq a ha]; exact leadingZeros_le 8 a

/-- **`CTZ`.** Along the forward chain, the parts of `CTZ` add up to the trailing zeros of the
operand. -/
lemma chain_ctz {a c0 c1 : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) (h0 : c1 0 = 0)
    (hstep : ∀ k < 7, c1 (k + 1) = c1 k + c0 k)
    (hc0 : ∀ k < 8, c0 k = extOut OP_CTZ k (a k) 0 (c1 k) % 2 ^ 32) :
    ∑ k ∈ range 8, c0 k = trailingZeros 64 (bytesN a 8) := by
  refine chain_sum (G := fun k => trailingZeros (8 * k) (bytesN a 8)) (P := fun _ => True)
    (q := fun k => 8 * k) (c := fun k => byteTz (a k)) (by simp [trailingZeros]) h0 hstep
    (fun k hk => ?_) (fun k hk => by simpa using trailingZeros_step ha hk)
  rw [hc0 k hk]
  simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, true_and]
  exact zeroCount_part (by split_ifs <;> [exact byteTz_le (ha k hk); omega])

/-- **`CTZ_W`.** Along the forward chain, the parts of `CTZ_W` add up to the trailing zeros of the
low 32 bits of the operand. -/
lemma chain_ctz_w {a c0 c1 : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) (h0 : c1 0 = 0)
    (hstep : ∀ k < 7, c1 (k + 1) = c1 k + c0 k)
    (hc0 : ∀ k < 8, c0 k = extOut OP_CTZ_W k (a k) 0 (c1 k) % 2 ^ 32) :
    ∑ k ∈ range 8, c0 k = trailingZeros 32 (bytesN a 8) := by
  refine chain_sum (G := fun k => trailingZeros (8 * min k 4) (bytesN a 8)) (P := fun k => k < 4)
    (q := fun k => 8 * k) (c := fun k => byteTz (a k)) (by simp [trailingZeros]) h0 hstep
    (fun k hk => ?_) (fun k hk => ?_)
  · rw [hc0 k hk]
    simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true]
    exact zeroCount_part (by split_ifs <;> [exact byteTz_le (ha k hk); omega])
  · by_cases h4 : k < 4
    · simp only [min_eq_left (show k + 1 ≤ 4 by omega), min_eq_left (show k ≤ 4 by omega), h4,
        true_and]
      exact trailingZeros_step ha hk
    · simp only [min_eq_right (show 4 ≤ k + 1 by omega), min_eq_right (show 4 ≤ k by omega), h4,
        false_and, ite_false]

/-- **`CLZ`.** Along the reverse chain, the parts of `CLZ` add up to the leading zeros of the
operand. -/
lemma chain_clz {a c0 c1 : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) (h7 : c1 7 = 0)
    (hstep : ∀ k < 7, c1 k = c1 (k + 1) + c0 (k + 1))
    (hc0 : ∀ k < 8, c0 k = extOut OP_CLZ k (a k) 0 (c1 k) % 2 ^ 32) :
    ∑ k ∈ range 8, c0 k = leadingZeros 64 (bytesN a 8) := by
  rw [← sum_reflect8]
  have := chain_sum (acc := fun k => c1 (7 - k)) (inc := fun k => c0 (7 - k))
    (G := fun k => leadingZeros (8 * k) (bytesN a 8 / 2 ^ (64 - 8 * k))) (P := fun _ => True)
    (q := fun k => 8 * k) (c := fun k => byteLz (a (7 - k))) (by simp [leadingZeros]) h7
    (fun k hk => by
      rw [show 7 - (k + 1) = 6 - k by omega, hstep (6 - k) (by omega), show 6 - k + 1 = 7 - k by omega])
    (fun k hk => by
      rw [hc0 (7 - k) (by omega)]
      simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true, true_and,
        show 7 - (7 - k) = k by omega]
      exact zeroCount_part (by split_ifs <;> [exact byteLz_le (ha _ (by omega)); omega]))
    (fun k hk => by simpa using leadingZeros_step ha hk)
  simpa using this

/-- **`CLZ_W`.** Along the reverse chain, the parts of `CLZ_W` add up to the leading zeros of the
low 32 bits of the operand: the high four bytes add nothing. -/
lemma chain_clz_w {a c0 c1 : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) (h7 : c1 7 = 0)
    (hstep : ∀ k < 7, c1 k = c1 (k + 1) + c0 (k + 1))
    (hc0 : ∀ k < 8, c0 k = extOut OP_CLZ_W k (a k) 0 (c1 k) % 2 ^ 32) :
    ∑ k ∈ range 8, c0 k = leadingZeros 32 (bytesN a 8) := by
  rw [← sum_reflect8]
  set Y := bytesN a 8 % 2 ^ 32
  have := chain_sum (acc := fun k => c1 (7 - k)) (inc := fun k => c0 (7 - k))
    (G := fun k => leadingZeros (8 * (k - 4)) (Y / 2 ^ (64 - 8 * k))) (P := fun k => 7 - k < 4)
    (q := fun k => 8 * (3 - (7 - k))) (c := fun k => byteLz (a (7 - k)))
    (by simp [leadingZeros]) h7
    (fun k hk => by
      rw [show 7 - (k + 1) = 6 - k by omega, hstep (6 - k) (by omega),
        show 6 - k + 1 = 7 - k by omega])
    (fun k hk => by
      rw [hc0 (7 - k) (by omega)]
      simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true]
      exact zeroCount_part (by split_ifs <;> [exact byteLz_le (ha _ (by omega)); omega]))
    (fun k hk => by
      by_cases h4 : 4 ≤ k
      · -- a byte of the low half: its leading zeros, if those above are all zero
        simp only [show 7 - k < 4 by omega, true_and]
        rw [show 8 * (k + 1 - 4) = 8 + 8 * (k - 4) by omega, leadingZeros_add,
          Nat.div_div_eq_div_mul, ← pow_add, show 64 - 8 * (k + 1) + 8 = 64 - 8 * k by omega,
          show 3 - (7 - k) = k - 4 by omega, show 64 - 8 * (k + 1) = 8 * (7 - k) by omega,
          byteLz_eq _ (ha _ (by omega))]
        congr 2
        refine leadingZeros_congr fun i hi => ?_
        rw [← testBit_byte ha (k := 7 - k) (by omega) i hi, Nat.testBit_div_two_pow,
          Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
        rw [decide_eq_true (by omega : i + 8 * (7 - k) < 32), Bool.true_and]
      · -- a byte of the high half: nothing
        simp only [show ¬ 7 - k < 4 by omega, false_and, ite_false,
          show k + 1 - 4 = 0 by omega, show k - 4 = 0 by omega]
        simp [leadingZeros])
  simp only [show 8 - 4 = 4 from rfl, Nat.sub_self, pow_zero, Nat.div_one] at this
  rw [this]
  exact leadingZeros_congr fun i hi => by rw [Nat.testBit_mod_two_pow]; simp [hi]

/-! ## Every Modelled Operation -/

/-- The operations whose result is the sum of their parts: all but the zero counts. -/
def laneOps : List ℕ :=
  [OP_SLL, OP_SRL, OP_SRA, OP_SLL_W, OP_SRL_W, OP_SRA_W, OP_SIGNEXTEND_B, OP_SIGNEXTEND_H,
    OP_SIGNEXTEND_W, OP_SLL_U_W, OP_REV8, OP_ORC_B, OP_CPOP, OP_CPOP_W, OP_ROL, OP_ROL_W, OP_ROR,
    OP_ROR_W, OP_BCLR, OP_BEXT, OP_BINV, OP_BSET, OP_PACK, OP_PACK_H, OP_PACK_W]

/-- The zero counts, whose parts run along a byte chain. -/
def chainOps : List ℕ := [OP_CTZ, OP_CTZ_W, OP_CLZ, OP_CLZ_W]

/-- An operation of the table is of family 1 (the shifts, the rotations and the bit operations), 8
(the packs) or 0 (the sign extensions, `REV8`, `ORC_B` and the population counts), or it is a zero
count, of family 2 (the forward chain) or 4 (the reverse chain). -/
lemma ext_cases {op : ℕ} (h : op ∈ extOps) :
    (op ∈ laneOps ∧ (extFlags op = 0 ∨ extFlags op = 1 ∨ extFlags op = 8)) ∨
      (op ∈ chainOps ∧ (extFlags op = 2 ∨ extFlags op = 4)) := by
  revert op
  decide

/-- **A lane of an operation.** The parts of an operation of `laneOps` make what it computes.
An operation of family 1 (the shifts, the rotations and the bit operations) acts on its operand `A`,
the bytes `a`, with the low 6 bits `s` of `B`; one of family 8 (the packs) on the low halves of
`A` and `B`, the low and the high four bytes; one of family 0 (the sign extensions, `REV8`, `ORC_B`
and the population counts) on its operand `B`, the bytes. -/
lemma lane_ext {op : ℕ} (hop : op ∈ laneOps) {a : ℕ → ℕ} {s A B : ℕ}
    (ha : ∀ j < 8, a j < 256) (hs : s < 64)
    (hAB : if extFlags op = 1 then A = bytesN a 8 ∧ B % 64 = s
      else if extFlags op = 8 then
        A % 2 ^ 32 = bytesN a 4 ∧ B % 2 ^ 32 = bytesN (fun j => a (j + 4)) 4
      else B = bytesN a 8) :
    LaneOk (fun j => extOut op j (a j) s 0) (extResult op A B) := by
  -- the 32-bit shifts read the low 5 bits of `B`
  have h32 {B s : ℕ} (h : B % 64 = s) : B % 32 = s % 32 := by
    rw [← h, Nat.mod_mod_of_dvd _ (by norm_num)]
  -- the packs read the low 8 or 16 bits of the halves
  have hlo := bytesN4_low (a := a) fun j hj => ha j (by omega)
  have hhi := bytesN4_low (a := fun j => a (j + 4)) fun j hj => ha (j + 4) (by omega)
  have m8 {A : ℕ} : A % 2 ^ 8 = A % 2 ^ 32 % 2 ^ 8 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have m16 {A : ℕ} : A % 2 ^ 16 = A % 2 ^ 32 % 2 ^ 16 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  simp only [laneOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [extFlags, opcodes, extResult] at hAB ⊢ <;>
    simp only [Nat.reduceEqDiff, or_self, or_false, or_true, ite_true, ite_false] at hAB ⊢
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_sll ha hs
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_srl ha hs
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_sra ha hs
  · obtain ⟨rfl, hB⟩ := hAB; rw [bytesN_mod32 ha, h32 hB]; exact lane_sll_w ha
  · obtain ⟨rfl, hB⟩ := hAB; rw [bytesN_mod32 ha, h32 hB]; exact lane_srl_w ha
  · obtain ⟨rfl, hB⟩ := hAB; rw [bytesN_mod32 ha, h32 hB]; exact lane_sra_w ha
  · subst hAB; exact lane_sext_b ha
  · subst hAB; exact lane_sext_h ha
  · subst hAB; exact lane_sext_w ha
  · obtain ⟨rfl, rfl⟩ := hAB; rw [bytesN_mod32 ha]; exact lane_sll_uw ha hs
  · subst hAB; exact lane_rev8 ha
  · subst hAB; exact lane_orc_b ha
  · subst hAB; exact lane_cpop ha
  · subst hAB; exact lane_cpop_w ha
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_rol ha hs
  · obtain ⟨rfl, hB⟩ := hAB; rw [bytesN_mod32 ha, h32 hB]; exact lane_rol_w ha
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_ror ha hs
  · obtain ⟨rfl, hB⟩ := hAB; rw [bytesN_mod32 ha, h32 hB]; exact lane_ror_w ha
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_bclr ha hs
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_bext ha hs
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_binv ha hs
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_bset ha hs
  · obtain ⟨hA, hB⟩ := hAB
    rw [hA, hB, mul_comm, ← bytesN_halves]; exact lane_pack ha
  · obtain ⟨hA, hB⟩ := hAB
    rw [m8, m8 (A := B), hA, hB, hlo.1, hhi.1]; exact lane_pack_h ha
  · obtain ⟨hA, hB⟩ := hAB
    rw [m16, m16 (A := B), hA, hB, hlo.2, hhi.2]; exact lane_pack_w ha

/-- A part of a zero count: the count entering the byte is its high half, and its low half is at
most 8. -/
lemma chain_part {op : ℕ} (hop : op ∈ chainOps) {j a b acc : ℕ} (ha : a < 256) (hacc : acc < 64) :
    extOut op j a b acc / 2 ^ 32 % 2 ^ 32 = acc ∧ extOut op j a b acc % 2 ^ 32 ≤ 8 := by
  -- the part is a count of at most 8, plus the count entering, shifted to the high half
  have key : ∀ inc ≤ 8, (inc + acc <<< 32) / 2 ^ 32 % 2 ^ 32 = acc ∧
      (inc + acc <<< 32) % 2 ^ 32 ≤ 8 := fun inc hinc => by
    rw [Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt (by omega),
      zero_add, Nat.mod_eq_of_lt (by omega), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, hinc⟩
  have hz := byteTz_le ha
  have hl := byteLz_le ha
  simp only [chainOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp only [extOut, opcodes, Nat.reduceEqDiff, ite_false, ite_true] <;>
    exact key _ (by split_ifs <;> omega)

/-- **A byte chain of a zero count.** Along the chain its family gives, the parts of a zero count
add up to what it computes on its operand `B`, the bytes. -/
lemma chain_ext {op : ℕ} (hop : op ∈ chainOps) {a c0 c1 : ℕ → ℕ} {A B : ℕ}
    (ha : ∀ j < 8, a j < 256) (hB : B = bytesN a 8)
    (hchain : if extFlags op = 2 then c1 0 = 0 ∧ ∀ k < 7, c1 (k + 1) = c1 k + c0 k
      else c1 7 = 0 ∧ ∀ k < 7, c1 k = c1 (k + 1) + c0 (k + 1))
    (hc0 : ∀ k < 8, c0 k = extOut op k (a k) 0 (c1 k) % 2 ^ 32) :
    ∑ k ∈ range 8, c0 k = extResult op A B := by
  subst hB
  simp only [chainOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp only [extFlags, opcodes, extResult, Nat.reduceEqDiff, or_self, or_false, or_true,
      ite_true, ite_false] at hchain ⊢
  · exact chain_ctz ha hchain.1 hchain.2 hc0
  · exact chain_ctz_w ha hchain.1 hchain.2 hc0
  · exact chain_clz ha hchain.1 hchain.2 hc0
  · exact chain_clz_w ha hchain.1 hchain.2 hc0

/-- A lane, with its halves spelled out: `c0 j`, `c1 j` are the halves of part `j`. -/
lemma laneOk_sums {outs : ℕ → ℕ} {r : ℕ} (h : LaneOk outs r) {c0 c1 : ℕ → ℕ}
    (h0 : ∀ j < 8, c0 j = outs j % 2 ^ 32) (h1 : ∀ j < 8, c1 j = outs j / 2 ^ 32 % 2 ^ 32) :
    c0 0 + c0 1 + c0 2 + c0 3 + c0 4 + c0 5 + c0 6 + c0 7 < 2 ^ 32 ∧
      c1 0 + c1 1 + c1 2 + c1 3 + c1 4 + c1 5 + c1 6 + c1 7 < 2 ^ 32 ∧
      c0 0 + c0 1 + c0 2 + c0 3 + c0 4 + c0 5 + c0 6 + c0 7 +
        2 ^ 32 * (c1 0 + c1 1 + c1 2 + c1 3 + c1 4 + c1 5 + c1 6 + c1 7) = r := by
  obtain ⟨e0, e1, e⟩ := h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at e0 e1 e
  simp only [h0 0 (by norm_num), h0 1 (by norm_num), h0 2 (by norm_num), h0 3 (by norm_num),
    h0 4 (by norm_num), h0 5 (by norm_num), h0 6 (by norm_num), h0 7 (by norm_num),
    h1 0 (by norm_num), h1 1 (by norm_num), h1 2 (by norm_num), h1 3 (by norm_num),
    h1 4 (by norm_num), h1 5 (by norm_num), h1 6 (by norm_num), h1 7 (by norm_num)]
  exact ⟨e0, e1, e⟩

end Zisk

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Arithmetic in `ZMod p`

Facts about natural-number representatives (`ZMod.val`) that AIR proofs use to move from field
equations to equations on numbers, when nothing wraps around `p`.
-/

namespace PilLean.Utils

variable {p : ℕ}

/-- A natural number below `p` is determined by its image in `ZMod p`. -/
lemma natCast_inj {m n : ℕ} (hm : m < p) (hn : n < p) (h : (m : ZMod p) = n) : m = n := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at h
  exact h

/-- Two integers less than `p` apart are determined by their images in `ZMod p`. -/
lemma intCast_inj_of_abs_lt {x y : ℤ} (h : |x - y| < p) (e : (x : ZMod p) = y) : x = y := by
  have hd : (p : ℤ) ∣ x - y := (ZMod.intCast_eq_intCast_iff_dvd_sub y x p).1 e.symm
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd h)

/-- The value of a natural number below `p`. -/
lemma val_natCast_of_lt {n : ℕ} (h : n < p) : (n : ZMod p).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-- Two 16-bit chunks recombine to a 32-bit value without wrapping. -/
lemma val_chunks [Fact p.Prime] [Fact (2 ^ 36 < p)] {l h : ZMod p} (rl : l.val < 2 ^ 16)
    (rh : h.val < 2 ^ 16) : (h * 2 ^ 16 + l).val = h.val * 2 ^ 16 + l.val := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have e : h * 2 ^ 16 + l = ((h.val * 2 ^ 16 + l.val : ℕ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    norm_num
  rw [e, val_natCast_of_lt (by omega)]

/-- Four bytes recombine to a 32-bit value without wrapping. -/
lemma val_bytes4 [Fact p.Prime] (hp : 2 ^ 32 < p) {x0 x1 x2 x3 : ZMod p}
    (h0 : x0.val < 2 ^ 8) (h1 : x1.val < 2 ^ 8) (h2 : x2.val < 2 ^ 8) (h3 : x3.val < 2 ^ 8) :
    (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3).val =
      x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val := by
  have e : x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 =
      ((x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val : ℕ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  rw [e, val_natCast_of_lt (by omega)]

/-- A value from a 16-bit low chunk and a high chunk below `B`, when it stays below `p`. -/
lemma val_lo_hi [Fact p.Prime] {B : ℕ} (hp : 2 ^ 16 * B ≤ p) {lo hi : ZMod p}
    (hlo : lo.val < 2 ^ 16) (hhi : hi.val < B) :
    (lo + 2 ^ 16 * hi).val = lo.val + 2 ^ 16 * hi.val := by
  have e : lo + 2 ^ 16 * hi = ((lo.val + 2 ^ 16 * hi.val : ℕ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    norm_num
  rw [e, val_natCast_of_lt (by omega)]

/-- Division with remainder in the field: if `m = r + d + 1` and `x = q * m + r`, with `r < R`,
`d < D` and `q < Q`, and the bounds keep `q * m + r` below `p`, then `r` is the remainder of `x`
modulo `m`. Both equations then hold on the values, since neither side reaches `p`. -/
lemma rem_of_bounds [Fact p.Prime] {x q r d m : ZMod p} {R D Q : ℕ}
    (hx : x = q * m + r) (hm : m = r + d + 1)
    (hr : r.val < R) (hd : d.val < D) (hq : q.val < Q)
    (hRD : R + D ≤ p) (hQ : (Q - 1) * (R + D - 1) + R ≤ p) :
    r.val < m.val ∧ r.val = x.val % m.val := by
  -- `m = r + d + 1` does not wrap around: `r < m < R + D`
  have hmv : m.val = r.val + d.val + 1 := by
    rw [hm, ZMod.val_add, ZMod.val_add, ZMod.val_one,
      Nat.mod_eq_of_lt (show r.val + d.val < p by omega),
      Nat.mod_eq_of_lt (show r.val + d.val + 1 < p by omega)]
  -- nor does `q * m + r`
  have hprod : q.val * m.val ≤ (Q - 1) * (R + D - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hxv : x.val = q.val * m.val + r.val := by
    rw [hx, ZMod.val_add, ZMod.val_mul, Nat.mod_eq_of_lt (show q.val * m.val < p by omega),
      Nat.mod_eq_of_lt (show q.val * m.val + r.val < p by omega)]
  -- so `x = q * m + r` with `r < m`: `r` is the remainder
  refine ⟨by omega, ?_⟩
  rw [hxv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- `1` and `-1` are different when `p > 2`. -/
lemma one_ne_neg_one [Fact p.Prime] (hp : 2 < p) : (1 : ZMod p) ≠ -1 := by
  intro h
  have h11 : (1 : ZMod p) + 1 = 0 := by
    nth_rewrite 2 [h]
    exact add_neg_cancel 1
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [← one_add_one_eq_two]
    exact h11
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-- A boolean field element is `0` or `1`. -/
lemma val_le_one_of_bool [Fact p.Prime] {x : ZMod p} (h : x * (1 - x) = 0) : x.val ≤ 1 := by
  rcases mul_eq_zero.1 h with h | h
  · simp [h]
  · rw [sub_eq_zero] at h
    rw [← h, ZMod.val_one]

/-- Two integers whose casts agree, and that are closer than `p`, are equal. -/
lemma intCast_inj {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) (hab : |a - b| < p) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨c, hc⟩ := h
  rcases lt_trichotomy c 0 with hc0 | rfl | hc0
  · have : (p : ℤ) * c ≤ -p := by nlinarith
    rw [abs_lt] at hab
    omega
  · omega
  · have : (p : ℤ) ≤ p * c := by nlinarith
    rw [abs_lt] at hab
    omega

end PilLean.Utils

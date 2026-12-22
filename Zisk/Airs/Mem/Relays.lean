import PilLean.Arguments.Relay
import Zisk.Airs.Mem.MemAlign
import Zisk.Airs.Mem.MemAlignByte

/-!
# MemAlign and MemAlignByte as Relays

On the memory bus, MemAlign and MemAlignByte relay: each op pushes one access and pulls the words
it reads and writes. Their word addresses are not range-checked, so the word an op pulls need not
be one Mem holds: another op may push it, and ops chain. Resolving the bus
(`PilLean.resolve`) turns each access Main pulls into a tree of ops whose leaves are messages Mem
pushes (`Tree`). This file says what such a tree means.

* A load is a tree of reads at its step: each byte it returns is a byte of a leaf, at the same
  address (`load_tree`).
* A store is either a leaf, or its leaves are reads at its step (and maybe the next) and writes
  one or two steps later (`store_tree`). A write lands two steps later when the word the op
  writes is not aligned and another op writes it in turn; it never lands later, because two
  unaligned words side by side cannot be written at all (`pair_absurd`): the ops that would write
  them write a common word at the same step, which Mem cannot hold twice.

Addresses and steps are field elements here. The leaves, Mem's messages, are at word addresses
`8 n` with `n < 2³⁰`, so the field is large enough that address arithmetic near them is integer
arithmetic.
-/

namespace Zisk

open PilLean

open PilLean.Utils

/-! ## Bytes of Numbers -/

/-- Byte `i` of `V`, for `i` below `n`, is byte `i` of `V` modulo `256ⁿ`. -/
lemma byte_mod {V n i : ℕ} (hi : i < n) : V % 256 ^ n / 256 ^ i % 256 = V / 256 ^ i % 256 := by
  rw [show (256 : ℕ) ^ n = 256 ^ i * 256 ^ (n - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self 256 (by omega))

/-- Byte `i` of `V / 256ⁿ` is byte `n + i` of `V`. -/
lemma byte_div {V n i : ℕ} : V / 256 ^ n / 256 ^ i % 256 = V / 256 ^ (n + i) % 256 := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- The bytes of `lo + 256ᵒ · Y`, with `lo` below `256ᵒ`: those of `lo`, then those of `Y`. -/
lemma byte_add_mul {lo Y o i : ℕ} (hlo : lo < 256 ^ o) :
    (lo + 256 ^ o * Y) / 256 ^ i % 256 = if i < o then lo / 256 ^ i % 256
      else Y / 256 ^ (i - o) % 256 := by
  split_ifs with h
  · rw [show (256 : ℕ) ^ o * Y = 256 ^ i * (256 * (256 ^ (o - i - 1) * Y)) by
      rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]; congr 2; omega,
      Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  · rw [show (256 : ℕ) ^ i = 256 ^ o * 256 ^ (i - o) by rw [← pow_add]; congr 1; omega,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlo, zero_add]

/-- **Reading a window.** Byte `j` of the `w` bytes of `V` from byte `o` is byte `o + j` of `V`,
and `0` past `w`. -/
lemma byte_window {V o w j : ℕ} :
    V / 256 ^ o % 256 ^ w / 256 ^ j % 256 = if j < w then V / 256 ^ (o + j) % 256 else 0 := by
  split_ifs with h
  · rw [byte_mod h, byte_div]
  · have : V / 256 ^ o % 256 ^ w < 256 ^ j :=
      (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt this, Nat.zero_mod]

/-- **Writing a window.** If `A` is `B` with its `w` bytes from byte `o` replaced by the low `w`
bytes of `x`, byte `i` of `A` is byte `i - o` of `x` inside the window, and byte `i` of `B`
outside. -/
lemma byte_replace {A B x o w i : ℕ}
    (h : A + B / 256 ^ o % 256 ^ w * 256 ^ o = B + x % 256 ^ w * 256 ^ o) :
    A / 256 ^ i % 256 = if o ≤ i ∧ i < o + w then x / 256 ^ (i - o) % 256
      else B / 256 ^ i % 256 := by
  -- `B` and `A` in three parts: below the window, the window, and above it
  have hB := Nat.div_add_mod B (256 ^ o)
  have hm := Nat.div_add_mod (B / 256 ^ o) (256 ^ w)
  rw [Nat.div_div_eq_div_mul, ← pow_add] at hm
  have hlo : B % 256 ^ o < 256 ^ o := Nat.mod_lt _ (by positivity)
  have hmid : B / 256 ^ o % 256 ^ w < 256 ^ w := Nat.mod_lt _ (by positivity)
  have hx : x % 256 ^ w < 256 ^ w := Nat.mod_lt _ (by positivity)
  set lo := B % 256 ^ o
  set mid := B / 256 ^ o % 256 ^ w
  set hi := B / 256 ^ (o + w)
  have eB : B = lo + 256 ^ o * (mid + 256 ^ w * hi) := by
    rw [← hm] at hB; linarith
  have eA : A = lo + 256 ^ o * (x % 256 ^ w + 256 ^ w * hi) := by
    have : A + mid * 256 ^ o = lo + 256 ^ o * (mid + 256 ^ w * hi) + x % 256 ^ w * 256 ^ o := by
      rw [← eB]; exact h
    nlinarith
  rw [eA, byte_add_mul hlo]
  conv_rhs => rw [eB, byte_add_mul hlo]
  by_cases h1 : i < o
  · simp [h1]
  · simp only [h1, ite_false, byte_add_mul hx, byte_add_mul hmid]
    by_cases h2 : i - o < w
    · simp [h2, show o ≤ i ∧ i < o + w by omega, byte_mod h2]
    · simp [h2, show ¬ (o ≤ i ∧ i < o + w) by omega]

/-! ## Messages and Ops -/

variable {p : ℕ}

/-- The value of a message on the memory bus, from its two limbs. -/
def msgNum (m : Array (ZMod p)) : ℕ := limbs m[4]! m[5]!

/-- Byte `i` of the value of a message. -/
def byteAt (m : Array (ZMod p)) (i : ℕ) : ℕ := msgNum m / 256 ^ i % 256

/-- A message whose limbs are 32-bit. -/
def Canon (m : Array (ZMod p)) : Prop := m[4]!.val < 2 ^ 32 ∧ m[5]!.val < 2 ^ 32

/-- A message Mem may push: a word access at a byte address `8 n`, with `n < 2³⁰`. -/
def LeafMsg (m : Array (ZMod p)) : Prop :=
  m.size = 6 ∧ (m[0]! = (MEMORY_LOAD_OP : ZMod p) ∨ m[0]! = (MEMORY_STORE_OP : ZMod p)) ∧
    m[3]! = 8 ∧ ∃ n : ℕ, n < 2 ^ 30 ∧ m[1]! = 8 * (n : ZMod p)

/-- An op of MemAlign or of MemAlignByte. -/
inductive MemOp (p : ℕ) where
  /-- An op of MemAlign. -/
  | align (op : AlignOp p)
  /-- An op of MemAlignByte. -/
  | byte (op : ByteOp p)

namespace MemOp

/-- The access an op pushes. -/
def push : MemOp p → Array (ZMod p)
  | .align op => op.msg
  | .byte op => op.msg

/-- The word accesses an op pulls. -/
def pulls : MemOp p → List (Array (ZMod p))
  | .align op => op.wordMsgs
  | .byte op => op.wordMsgs

/-- What an op means. -/
def Valid : MemOp p → Prop
  | .align op => op.Valid
  | .byte op => op.Valid

/-- Every op pulls something. -/
lemma pulls_ne_nil (o : MemOp p) : o.pulls ≠ [] := by
  cases o with
  | align op => simp only [pulls, AlignOp.wordMsgs]; split_ifs <;> simp
  | byte op => simp [pulls, ByteOp.wordMsgs]

end MemOp

/-- A tree of ops resolving a message down to leaf messages. -/
abbrev Tree (q : Array (ZMod p)) (L : List (Array (ZMod p))) : Prop :=
  Resolves MemOp.push MemOp.pulls MemOp.Valid q L

/-- A tree has leaves. -/
lemma Tree.ne_nil {q : Array (ZMod p)} {L : List (Array (ZMod p))} (h : Tree q L) : L ≠ [] := by
  induction h with
  | leaf m => simp
  | node o _ C hC hres ih =>
    obtain ⟨x, hx⟩ : ∃ x, x ∈ C := by
      cases C with
      | nil => exact absurd hC.symm (by simpa using MemOp.pulls_ne_nil o)
      | cons x _ => exact ⟨x, by simp⟩
    intro h
    exact ih x hx (List.flatMap_eq_nil_iff.1 h x hx)

/-- The children of a node, when its op pulls one message. -/
lemma children_one {C : List (Array (ZMod p) × List (Array (ZMod p)))} {a : Array (ZMod p)}
    (h : C.map Prod.fst = [a]) : ∃ La, C = [(a, La)] := by
  match C, h with
  | [(a', La)], h => simp at h; subst h; exact ⟨La, rfl⟩

/-- The children of a node, when its op pulls two messages. -/
lemma children_two {C : List (Array (ZMod p) × List (Array (ZMod p)))} {a b : Array (ZMod p)}
    (h : C.map Prod.fst = [a, b]) : ∃ La Lb, C = [(a, La), (b, Lb)] := by
  match C, h with
  | [(a', La), (b', Lb)], h => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨La, Lb, rfl⟩

/-- The children of a node, when its op pulls four messages. -/
lemma children_four {C : List (Array (ZMod p) × List (Array (ZMod p)))}
    {a b c d : Array (ZMod p)} (h : C.map Prod.fst = [a, b, c, d]) :
    ∃ La Lb Lc Ld, C = [(a, La), (b, Lb), (c, Lc), (d, Ld)] := by
  match C, h with
  | [(a', La), (b', Lb), (c', Lc), (d', Ld)], h =>
    simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨La, Lb, Lc, Ld, rfl⟩

/-! ## The Fields of the Messages of Ops -/

/-- The fields of the message of a MemAlign op: its op code, its byte address `addr * 8 + offset`,
its step, its width and its value, which is canonical exactly when both limbs are below `2³²`. -/
@[simp] lemma AlignOp.msg_get (op : AlignOp p) :
    op.msg[0]! = AlignOp.opCode op.write ∧ op.msg[1]! = op.addr * 8 + (op.offset : ZMod p) ∧
      op.msg[2]! = op.step ∧ op.msg[3]! = (op.width : ZMod p) ∧
      msgNum op.msg = limbs op.value.1 op.value.2 ∧
      (Canon op.msg ↔ op.value.1.val < 2 ^ 32 ∧ op.value.2.val < 2 ^ 32) := by
  simp [AlignOp.msg, msgNum, Canon]

/-- The fields of a word message of MemAlign: its op code, its byte address `a * 8`, its step and
its width 8. -/
@[simp] lemma AlignOp.wordMsg_get (w : Bool) (a s : ZMod p) (V : ℕ) :
    (AlignOp.wordMsg w a s V)[0]! = AlignOp.opCode w ∧ (AlignOp.wordMsg w a s V)[1]! = a * 8 ∧
      (AlignOp.wordMsg w a s V)[2]! = s ∧ (AlignOp.wordMsg w a s V)[3]! = 8 := by
  simp [AlignOp.wordMsg]

/-- The fields of the message of a MemAlignByte op: its op code, its byte address `addr * 8 +
offset`, its step, its width 1 and its value, the byte. -/
@[simp] lemma ByteOp.msg_get (op : ByteOp p) :
    op.msg[0]! = ByteOp.opCode op.write ∧ op.msg[1]! = op.addr * 8 + (op.offset : ZMod p) ∧
      op.msg[2]! = op.step ∧ op.msg[3]! = 1 ∧ msgNum op.msg = (op.byte : ZMod p).val := by
  simp [ByteOp.msg, msgNum, limbs]

/-- The fields of a word message of MemAlignByte: its op code, its byte address `a * 8`, its step,
its width 8 and its value, which is canonical exactly when both limbs are below `2³²`. -/
@[simp] lemma ByteOp.wordMsg_get (w : Bool) (a s : ZMod p) (v : ZMod p × ZMod p) :
    (ByteOp.wordMsg w a s v)[0]! = ByteOp.opCode w ∧ (ByteOp.wordMsg w a s v)[1]! = a * 8 ∧
      (ByteOp.wordMsg w a s v)[2]! = s ∧ (ByteOp.wordMsg w a s v)[3]! = 8 ∧
      msgNum (ByteOp.wordMsg w a s v) = limbs v.1 v.2 ∧
      (Canon (ByteOp.wordMsg w a s v) ↔ v.1.val < 2 ^ 32 ∧ v.2.val < 2 ^ 32) := by
  simp [ByteOp.wordMsg, msgNum, Canon]

/-! ## Facts in the Field -/

section
variable [Fact p.Prime]

/-- Loads and stores have different op codes. -/
lemma load_ne_store (hp : 2 < p) : (MEMORY_LOAD_OP : ZMod p) ≠ MEMORY_STORE_OP := fun h => by
  have := natCast_inj (p := p) (m := 1) (n := 2) (by omega) (by omega)
    (by simpa [MEMORY_LOAD_OP, MEMORY_STORE_OP] using h)
  omega

/-- An op's code is a load's exactly when it reads. -/
lemma AlignOp.opCode_load (hp : 2 < p) {w : Bool} :
    AlignOp.opCode (p := p) w = MEMORY_LOAD_OP ↔ w = false := by
  cases w <;> simp [AlignOp.opCode, (load_ne_store hp).symm]

/-- An op's code is a store's exactly when it writes. -/
lemma AlignOp.opCode_store (hp : 2 < p) {w : Bool} :
    AlignOp.opCode (p := p) w = MEMORY_STORE_OP ↔ w = true := by
  cases w <;> simp [AlignOp.opCode, load_ne_store hp]

/-- A byte op's code is a load's exactly when it reads. -/
lemma ByteOp.opCode_load (hp : 2 < p) {w : Bool} :
    ByteOp.opCode (p := p) w = MEMORY_LOAD_OP ↔ w = false := by
  cases w <;> simp [ByteOp.opCode, (load_ne_store hp).symm]

/-- A byte op's code is a store's exactly when it writes. -/
lemma ByteOp.opCode_store (hp : 2 < p) {w : Bool} :
    ByteOp.opCode (p := p) w = MEMORY_STORE_OP ↔ w = true := by
  cases w <;> simp [ByteOp.opCode, load_ne_store hp]

omit [Fact p.Prime] in
/-- The value of an aligned access of the word `V` below `2⁶⁴` is `V`, in 32-bit limbs. -/
lemma wordMsg_num (hp : 2 ^ 32 < p) {w : Bool} {a s : ZMod p} {V : ℕ} (hV : V < 2 ^ 64) :
    msgNum (AlignOp.wordMsg w a s V) = V ∧ Canon (AlignOp.wordMsg w a s V) := by
  obtain ⟨h1, h2, h3⟩ := limbs_limbsOf (p := p) hp hV
  simp only [msgNum, Canon, AlignOp.wordMsg]
  simpa using ⟨h1, h2, h3⟩

omit [Fact p.Prime] in
/-- A byte of a word in 32-bit limbs: of the low limb below 4, of the high one from 4. -/
lemma byteAt_limbs {a b : ZMod p} (ha : a.val < 2 ^ 32) (i : ℕ) :
    limbs a b / 256 ^ i % 256 =
      if i < 4 then a.val / 256 ^ i % 256 else b.val / 256 ^ (i - 4) % 256 := by
  rw [limbs, show (2 : ℕ) ^ 32 = 256 ^ 4 by norm_num]
  exact byte_add_mul (by simpa using ha)

/-- **A load is a tree of reads.** A load resolved by a tree whose leaves are canonical messages
Mem may push has only reads at its step for leaves; it is canonical, of width 1, 2, 4 or 8; its
bytes past its width are `0`, and each byte within it is a byte of a leaf, at the same address. -/
theorem load_tree (hp : 2 ^ 40 < p) {q : Array (ZMod p)} {L : List (Array (ZMod p))}
    (h : Tree q L) : q[0]! = (MEMORY_LOAD_OP : ZMod p) →
    (∀ ℓ ∈ L, LeafMsg ℓ ∧ (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) → Canon ℓ)) →
    (∀ ℓ ∈ L, ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ ℓ[2]! = q[2]!) ∧ Canon q ∧
      ∃ w : ℕ, (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) ∧ q[3]! = (w : ZMod p) ∧
        (∀ j, w ≤ j → byteAt q j = 0) ∧
        ∀ j < w, ∃ ℓ ∈ L, ∃ i : ℕ, i < 8 ∧ q[1]! + (j : ZMod p) = ℓ[1]! + (i : ZMod p) ∧
          byteAt q j = byteAt ℓ i := by
  have hp2 : 2 < p := by omega
  induction h with
  | leaf m =>
    intro hq hleaf
    obtain ⟨⟨-, -, h8, -⟩, hc⟩ := hleaf m (by simp)
    replace hc := hc hq
    refine ⟨by simp [hq], hc, 8, by omega, by simpa using h8, fun j hj => ?_,
      fun j hj => ⟨m, by simp, j, by omega, rfl, rfl⟩⟩
    have : msgNum m < 256 ^ j := by
      have : msgNum m < 2 ^ 64 := by
        have := hc.1; have := hc.2; simp only [msgNum, limbs]; omega
      exact this.trans_le (by rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num]
                              exact Nat.pow_le_pow_right (by norm_num) hj)
    simp [byteAt, Nat.div_eq_of_lt this]
  | node o ho C hC hres ih =>
    intro hq hleaf
    -- every child is a tree of reads
    have child (x : Array (ZMod p) × List (Array (ZMod p))) (hx : x ∈ C)
        (hl : x.1[0]! = (MEMORY_LOAD_OP : ZMod p)) := ih x hx hl fun ℓ hℓ =>
      hleaf ℓ (List.mem_flatMap.2 ⟨x, hx, hℓ⟩)
    have sub (x : Array (ZMod p) × List (Array (ZMod p))) (hx : x ∈ C) :
        ∀ ℓ ∈ x.2, ℓ ∈ C.flatMap Prod.snd := fun ℓ hℓ => List.mem_flatMap.2 ⟨x, hx, hℓ⟩
    cases o with
    | align op =>
      have hv : op.Valid := ho
      obtain ⟨g0, g1, g2, g3, gn, gc⟩ := AlignOp.msg_get op
      simp only [MemOp.push] at hq ⊢
      rw [g0] at hq
      have hw : op.write = false := (AlignOp.opCode_load hp2).1 hq
      have hb := hv.before
      have hread := (hv.read hw).1
      -- byte `j` of the access is byte `offset + j` of the bytes it reads
      have hbyte (j : ℕ) : byteAt op.msg j =
          if j < op.width then op.before / 256 ^ (op.offset + j) % 256 else 0 := by
        rw [byteAt, gn, hread, byte_window]
      -- a byte of a word it reads is a byte of a leaf, at the same address
      have word (W : ℕ) (hW : W < 2 ^ 64) (a : ZMod p)
          (hmem : AlignOp.wordMsg false a op.step W ∈ C.map Prod.fst) (k : ℕ) (hk : k < 8) :
          ∃ ℓ ∈ C.flatMap Prod.snd, ∃ i : ℕ, i < 8 ∧ a * 8 + (k : ZMod p) = ℓ[1]! + (i : ZMod p) ∧
            W / 256 ^ k % 256 = byteAt ℓ i := by
        obtain ⟨x, hx, hx1⟩ := List.mem_map.1 hmem
        obtain ⟨nW, -⟩ := wordMsg_num (p := p) (w := false) (a := a) (s := op.step) (by omega) hW
        obtain ⟨-, -, w1, hw1, e1, -, hb1⟩ := child x hx (by rw [hx1]; simp [AlignOp.opCode])
        have e8 : w1 = 8 := by
          rw [hx1, (AlignOp.wordMsg_get _ _ _ _).2.2.2] at e1
          exact (natCast_inj (p := p) (m := 8) (n := w1) (by omega) (by omega)
            (by exact_mod_cast e1)).symm
        obtain ⟨ℓ, hℓ, i, hi, ea, eb⟩ := hb1 k (by omega)
        refine ⟨ℓ, sub x hx ℓ hℓ, i, hi, ?_, ?_⟩
        · rw [← ea, hx1, (AlignOp.wordMsg_get _ _ _ _).2.1]; push_cast; ring
        · rw [← eb, hx1, byteAt, nW]
      simp only [MemOp.pulls, AlignOp.wordMsgs, hw, Bool.false_eq_true, ite_false] at hC
      refine ⟨?_, gc.2 hv.value, op.width, hv.width, g3, fun j hj => by simp [hbyte, hj.not_gt],
        fun j hj => ?_⟩
      · -- the leaves are reads at the step
        intro ℓ hℓ
        obtain ⟨x, hx, hℓ⟩ := List.mem_flatMap.1 hℓ
        have hx' : x.1 ∈ C.map Prod.fst := List.mem_map_of_mem hx
        rw [hC] at hx'
        have h0 : x.1[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ x.1[2]! = op.step := by
          split_ifs at hx' <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' <;>
            (try rcases hx' with hx' | hx') <;> rw [hx'] <;> simp [AlignOp.opCode]
        obtain ⟨e0, e2⟩ := (child x hx h0.1).1 ℓ hℓ
        exact ⟨e0, by rw [e2, h0.2, g2]⟩
      · simp only [hbyte, hj, ↓reduceIte, g1]
        by_cases h8 : op.offset + j < 8
        · -- a byte of the first word
          obtain ⟨ℓ, hℓ, i, hi, ea, eb⟩ := word (op.before % 2 ^ 64) (Nat.mod_lt _ (by norm_num))
            op.addr (by rw [hC]; split_ifs <;> simp) (op.offset + j) h8
          refine ⟨ℓ, hℓ, i, hi, by rw [← ea]; push_cast; ring, ?_⟩
          rw [← eb, show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num, byte_mod h8]
        · -- a byte of the second word
          have h2 : op.twoWords := by
            unfold AlignOp.twoWords; omega
          have hV2 : op.before / 2 ^ 64 < 2 ^ 64 := by
            have := hb; simp only [h2, ↓reduceIte] at this; omega
          obtain ⟨ℓ, hℓ, i, hi, ea, eb⟩ := word (op.before / 2 ^ 64) hV2 (op.addr + 1)
            (by rw [hC]; simp [h2]) (op.offset + j - 8) (by have := hv.offset; have := hv.width; omega)
          refine ⟨ℓ, hℓ, i, hi, ?_, ?_⟩
          · rw [← ea, Nat.cast_sub (by omega)]; push_cast; ring
          · rw [← eb, show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num, byte_div]
            congr 3; omega
    | byte op =>
      have hv : op.Valid := ho
      obtain ⟨g0, g1, g2, g3, gn⟩ := ByteOp.msg_get op
      simp only [MemOp.push] at hq ⊢
      rw [g0] at hq
      have hw : op.write = false := (ByteOp.opCode_load hp2).1 hq
      have hbv : (op.byte : ZMod p).val = op.byte := ZMod.val_natCast_of_lt (by have := hv.byte; omega)
      simp only [MemOp.pulls, ByteOp.wordMsgs, hw, Bool.false_eq_true, ite_false] at hC
      obtain ⟨Lr, rfl⟩ := children_one hC
      obtain ⟨hl, hc, w1, hw1, e1, -, hb1⟩ :=
        child (ByteOp.wordMsg false op.addr op.step op.before, Lr) (by simp)
          (by simp [ByteOp.opCode])
      have hcr' := (ByteOp.wordMsg_get false op.addr op.step op.before).2.2.2.2.2.1 hc
      have e8 : w1 = 8 := by
        rw [(ByteOp.wordMsg_get _ _ _ _).2.2.2.1] at e1
        exact (natCast_inj (p := p) (m := 8) (n := w1) (by omega) (by omega)
          (by exact_mod_cast e1)).symm
      have hlt : msgNum op.msg < 256 := by rw [gn, hbv]; exact hv.byte
      refine ⟨fun ℓ hℓ => ?_, ?_, 1, by omega, by rw [g3]; simp, fun j hj => ?_, fun j hj => ?_⟩
      · obtain ⟨e0, e2⟩ := hl ℓ (by simpa using hℓ)
        exact ⟨e0, by rw [e2, g2]; simp⟩
      · simp [ByteOp.msg, Canon, hbv]; have := hv.byte; omega
      · have : msgNum op.msg < 256 ^ j :=
          hlt.trans_le (by simpa using Nat.pow_le_pow_right (show 0 < 256 by norm_num) hj)
        rw [byteAt, Nat.div_eq_of_lt this, Nat.zero_mod]
      · obtain rfl : j = 0 := by omega
        obtain ⟨ℓ, hℓ, i, hi, ea, eb⟩ := hb1 op.offset (by have := hv.offset; omega)
        refine ⟨ℓ, by simpa using hℓ, i, hi, ?_, ?_⟩
        · rw [g1, ← ea, (ByteOp.wordMsg_get _ _ _ _).2.1]; push_cast; ring
        · rw [← eb, byteAt, byteAt, (ByteOp.wordMsg_get _ _ _ _).2.2.2.2.1, byteAt_limbs hcr'.1,
            gn, hbv, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hv.byte, hv.read hw]
          have := hv.offset
          simp only [ByteOp.half]
          by_cases h4 : op.offset < 4
          · simp only [show op.offset / 4 = 0 by omega, h4, ↓reduceIte, Nat.mod_eq_of_lt h4]
          · simp only [show ¬ op.offset / 4 = 0 by omega, h4, ↓reduceIte,
              show op.offset % 4 = op.offset - 4 by omega]

/-- **How a word store is resolved.** A store of 8 bytes is a leaf, or the push of a MemAlign
write of 8 bytes at a non-zero offset, which spans two words: it reads both at its step and writes
both one step later, each resolved by a tree in turn. -/
lemma store8_cases (hp : 2 ^ 40 < p) {q : Array (ZMod p)} {L : List (Array (ZMod p))}
    (h : Tree q L) (h0 : q[0]! = (MEMORY_STORE_OP : ZMod p)) (h3 : q[3]! = 8) :
    L = [q] ∨ ∃ op : AlignOp p, op.Valid ∧ op.write = true ∧ op.width = 8 ∧ 0 < op.offset ∧
      op.offset < 8 ∧ q = op.msg ∧ ∃ Lr1 Lw1 Lw2 Lr2,
        L = Lr1 ++ Lw1 ++ Lw2 ++ Lr2 ∧
        Tree (AlignOp.wordMsg false op.addr op.step (op.before % 2 ^ 64)) Lr1 ∧
        Tree (AlignOp.wordMsg true op.addr (op.step + 1) (op.after % 2 ^ 64)) Lw1 ∧
        Tree (AlignOp.wordMsg true (op.addr + 1) (op.step + 1) (op.after / 2 ^ 64)) Lw2 ∧
        Tree (AlignOp.wordMsg false (op.addr + 1) op.step (op.before / 2 ^ 64)) Lr2 := by
  have hp2 : 2 < p := by omega
  cases h with
  | leaf m => exact .inl rfl
  | node o ho C hC hres =>
    right
    cases o with
    | byte op =>
      exfalso
      simp only [MemOp.push, (ByteOp.msg_get op).2.2.2.1] at h3
      have := natCast_inj (p := p) (m := 1) (n := 8) (by omega) (by omega) (by simpa using h3)
      omega
    | align op =>
      have hv : op.Valid := ho
      simp only [MemOp.push, (AlignOp.msg_get op).1, (AlignOp.msg_get op).2.2.2.1] at h0 h3
      have hw : op.write = true := (AlignOp.opCode_store hp2).1 h0
      have hw8 : op.width = 8 := by
        have := hv.width
        exact natCast_inj (p := p) (by omega) (by omega) (by simpa using h3)
      have ho0 : 0 < op.offset := by have := hv.nonAligned; omega
      have h2 : op.twoWords := by unfold AlignOp.twoWords; omega
      simp only [MemOp.pulls, AlignOp.wordMsgs, h2, hw, ↓reduceIte] at hC
      obtain ⟨Lr1, Lw1, Lw2, Lr2, rfl⟩ := children_four hC
      refine ⟨op, hv, hw, hw8, ho0, hv.offset, rfl, Lr1, Lw1, Lw2, Lr2, by simp,
        hres (AlignOp.wordMsg false op.addr op.step (op.before % 2 ^ 64), Lr1) (by simp),
        hres (AlignOp.wordMsg true op.addr (op.step + 1) (op.after % 2 ^ 64), Lw1) (by simp),
        hres (AlignOp.wordMsg true (op.addr + 1) (op.step + 1) (op.after / 2 ^ 64), Lw2) (by simp),
        hres (AlignOp.wordMsg false (op.addr + 1) op.step (op.before / 2 ^ 64), Lr2) (by simp)⟩

/-- The key of a leaf: its address and step. Mem holds at most one access per key. -/
def leafKey (m : Array (ZMod p)) : ZMod p × ZMod p := (m[1]!, m[2]!)

/-- No two writes among the leaves `L` share a key. Mem holds at most one write per address and
step; reads may repeat, as a read-only memory's do. -/
def WriteKeys (L : List (Array (ZMod p))) : Prop :=
  ((L.filter fun ℓ => ℓ[0]! = (MEMORY_STORE_OP : ZMod p)).map leafKey).Nodup

/-- Fewer leaves keep the writes' keys distinct. -/
lemma WriteKeys.sublist {L L' : List (Array (ZMod p))} (h : WriteKeys L') (hs : L.Sublist L') :
    WriteKeys L :=
  List.Nodup.sublist ((hs.filter _).map _) h

/-- **Two unaligned words cannot be written side by side.** Two stores of 8 bytes at the same
step, at addresses `8` apart, resolved by trees whose leaves are messages Mem may push, no two
writes at the same key, are both leaves. If one were the push of a MemAlign write, its two words
would be written one step later: unless they are leaves, by induction they cannot; and if they
are, the words of the other store sit at the same offset from their leaves, so the two ops write a
common word at the same step. -/
theorem pair_absurd (hp : 2 ^ 40 < p) : ∀ n : ℕ, ∀ (q1 q2 : Array (ZMod p))
    (L1 L2 : List (Array (ZMod p))), (L1 ++ L2).length ≤ n → Tree q1 L1 → Tree q2 L2 →
    q1[0]! = (MEMORY_STORE_OP : ZMod p) → q2[0]! = (MEMORY_STORE_OP : ZMod p) →
    q1[3]! = 8 → q2[3]! = 8 → q2[1]! = q1[1]! + 8 → q2[2]! = q1[2]! →
    (∀ ℓ ∈ L1 ++ L2, LeafMsg ℓ) → WriteKeys (L1 ++ L2) →
    L1 = [q1] ∧ L2 = [q2] := by
  intro n
  induction n with
  | zero =>
    intro q1 q2 L1 L2 hn h1
    have := h1.ne_nil
    simp only [List.length_append] at hn
    exact absurd (List.length_eq_zero_iff.1 (by omega)) this
  | succ n ih =>
    intro q1 q2 L1 L2 hn h1 h2 e10 e20 e13 e23 ea es hleaf hnd
    -- a node's two words are leaves, at an address `8 m`, `m < 2³⁰`
    have pairLeaves (op : AlignOp p) (Lr1 Lw1 Lw2 Lr2 : List (Array (ZMod p)))
        (hsub : (Lr1 ++ Lw1 ++ Lw2 ++ Lr2).length ≤ (L1 ++ L2).length)
        (hsl : (Lw1 ++ Lw2).Sublist (L1 ++ L2)) (hr1 : Lr1 ≠ [])
        (t1 : Tree (AlignOp.wordMsg true op.addr (op.step + 1) (op.after % 2 ^ 64)) Lw1)
        (t2 : Tree (AlignOp.wordMsg true (op.addr + 1) (op.step + 1) (op.after / 2 ^ 64)) Lw2) :
        Lw1 = [AlignOp.wordMsg true op.addr (op.step + 1) (op.after % 2 ^ 64)] ∧
        Lw2 = [AlignOp.wordMsg true (op.addr + 1) (op.step + 1) (op.after / 2 ^ 64)] ∧
        ∃ m : ℕ, m < 2 ^ 30 ∧ op.addr * 8 = 8 * (m : ZMod p) := by
      have hlen : (Lw1 ++ Lw2).length ≤ n := by
        have := List.length_pos_of_ne_nil hr1
        simp only [List.length_append] at hsub hn ⊢; omega
      obtain ⟨rfl, rfl⟩ := ih _ _ Lw1 Lw2 hlen t1 t2 (by simp [AlignOp.opCode])
        (by simp [AlignOp.opCode]) (by simp) (by simp) (by simp; ring) (by simp)
        (fun ℓ hℓ => hleaf ℓ (hsl.subset hℓ)) (hnd.sublist hsl)
      obtain ⟨-, -, -, m, hm, e⟩ := hleaf _
        (hsl.subset (show AlignOp.wordMsg true op.addr (op.step + 1) (op.after % 2 ^ 64) ∈ _ by
          simp))
      exact ⟨rfl, rfl, m, hm, by rw [← e]; simp⟩
    -- address arithmetic near the leaves is integer arithmetic
    have cast_eq (a b : ℕ) (ha : a < 2 ^ 34) (hb : b < 2 ^ 34) (h : (a : ZMod p) = b) : a = b :=
      natCast_inj (p := p) (by omega) (by omega) h
    have hnd' : ((L1.filter fun ℓ => ℓ[0]! = (MEMORY_STORE_OP : ZMod p)).map leafKey ++
        (L2.filter fun ℓ => ℓ[0]! = (MEMORY_STORE_OP : ZMod p)).map leafKey).Nodup := by
      simpa only [WriteKeys, List.filter_append, List.map_append] using hnd
    have hdisj := (List.nodup_append.1 hnd').2.2
    rcases store8_cases hp h1 e10 e13 with hL1 | ⟨op1, -, -, -, ho1, ho1', rfl, Lr1, Lw1, Lw2, Lr2,
      rfl, t11, t12, t13, -⟩ <;>
    rcases store8_cases hp h2 e20 e23 with hL2 | ⟨op2, -, -, -, ho2, ho2', rfl, Lr1', Lw1', Lw2',
      Lr2', rfl, t21, t22, t23, -⟩
    · exact ⟨hL1, hL2⟩
    · -- a leaf beside a write: the write's words would be off by its offset
      subst hL1
      obtain ⟨-, -, -, m0, hm0, e0⟩ := hleaf q1 (by simp)
      obtain ⟨-, -, m3, hm3, e3⟩ := pairLeaves op2 Lr1' Lw1' Lw2' Lr2' (by simp)
        (by have := (List.infix_append Lr1' (Lw1' ++ Lw2') Lr2').sublist.trans
              (List.sublist_append_right [q1] (Lr1' ++ (Lw1' ++ Lw2') ++ Lr2'))
            simpa only [List.append_assoc] using this) t21.ne_nil t22 t23
      rw [(AlignOp.msg_get op2).2.1, e3, e0] at ea
      have := cast_eq (8 * m3 + op2.offset) (8 * m0 + 8) (by omega) (by omega)
        (by push_cast; exact ea)
      omega
    · -- a write beside a leaf
      subst hL2
      obtain ⟨-, -, -, m2, hm2, e2⟩ := hleaf q2 (by simp)
      obtain ⟨-, -, m1, hm1, e1⟩ := pairLeaves op1 Lr1 Lw1 Lw2 Lr2 (by simp)
        (by have := (List.infix_append Lr1 (Lw1 ++ Lw2) Lr2).sublist.trans
              (List.sublist_append_left (Lr1 ++ (Lw1 ++ Lw2) ++ Lr2) [q2])
            simpa only [List.append_assoc] using this) t11.ne_nil t12 t13
      rw [(AlignOp.msg_get op1).2.1, e1, e2] at ea
      have := cast_eq (8 * m2) (8 * m1 + op1.offset + 8) (by omega) (by omega)
        (by push_cast; exact ea)
      omega
    · -- two writes side by side: they write a common word at the same step
      obtain ⟨-, rfl, m1, hm1, e1⟩ := pairLeaves op1 Lr1 Lw1 Lw2 Lr2
        (by simp only [List.length_append]; omega)
        (by have := (List.infix_append Lr1 (Lw1 ++ Lw2) Lr2).sublist.trans
              (List.sublist_append_left (Lr1 ++ (Lw1 ++ Lw2) ++ Lr2) (Lr1' ++ Lw1' ++ Lw2' ++ Lr2'))
            simpa only [List.append_assoc] using this) t11.ne_nil t12 t13
      obtain ⟨rfl, -, m3, hm3, e3⟩ := pairLeaves op2 Lr1' Lw1' Lw2' Lr2'
        (by simp only [List.length_append]; omega)
        (by have := (List.infix_append Lr1' (Lw1' ++ Lw2') Lr2').sublist.trans
              (List.sublist_append_right (Lr1 ++ Lw1 ++ [AlignOp.wordMsg true (op1.addr + 1)
                (op1.step + 1) (op1.after / 2 ^ 64)] ++ Lr2) (Lr1' ++ (Lw1' ++ Lw2') ++ Lr2'))
            simpa only [List.append_assoc] using this) t21.ne_nil t22 t23
      rw [(AlignOp.msg_get op1).2.1, (AlignOp.msg_get op2).2.1, e1, e3] at ea
      have := cast_eq (8 * m3 + op2.offset) (8 * m1 + op1.offset + 8) (by omega) (by omega)
        (by push_cast; exact ea)
      have hs : op2.step = op1.step := by
        simpa [(AlignOp.msg_get op1).2.2.1, (AlignOp.msg_get op2).2.2.1] using es
      refine absurd ?_ (hdisj _ (List.mem_map_of_mem (f := leafKey) (List.mem_filter.2
        ⟨show AlignOp.wordMsg true (op1.addr + 1) (op1.step + 1) (op1.after / 2 ^ 64) ∈
          Lr1 ++ Lw1 ++ [_] ++ Lr2 by simp, by simp [AlignOp.opCode]⟩)) _
        (List.mem_map_of_mem (f := leafKey) (List.mem_filter.2
        ⟨show AlignOp.wordMsg true op2.addr (op2.step + 1) (op2.after % 2 ^ 64) ∈
          Lr1' ++ [_] ++ Lw2' ++ Lr2' by simp, by simp [AlignOp.opCode]⟩)))
      have h83 : op2.addr * 8 = op1.addr * 8 + 8 := by
        rw [e1, e3]
        have : m3 = m1 + 1 := by omega
        subst this; push_cast; ring
      simp only [leafKey, AlignOp.wordMsg_get, hs, Prod.mk.injEq, and_true]
      rw [h83]; ring

/-! ## Where the Bytes of a Write Come From -/

/-- The byte `b` at address `a` is a byte of a read among `S`, at that address. -/
def Sourced (S : List (Array (ZMod p))) (a : ZMod p) (b : ℕ) : Prop :=
  ∃ ℓ ∈ S, ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ ∃ i : ℕ, i < 8 ∧ ℓ[1]! + (i : ZMod p) = a ∧
    b = byteAt ℓ i

/-- A byte a read among `S` returned is one a read among a larger list returned. -/
lemma Sourced.mono {S S' : List (Array (ZMod p))} {a : ZMod p} {b : ℕ} (h : Sourced S a b)
    (hS : ∀ x ∈ S, x ∈ S') : Sourced S' a b := by
  obtain ⟨ℓ, hℓ, rest⟩ := h
  exact ⟨ℓ, hS ℓ hℓ, rest⟩

/-- **What a written word holds**, for a store `q` of `w` bytes: each of its bytes is, inside the
window of `q`, the byte of `q` at the same address, and outside it a byte some read among `S`
returned at the same address. -/
def WordFacts (q : Array (ZMod p)) (w : ℕ) (u : Array (ZMod p)) (S : List (Array (ZMod p))) :
    Prop :=
  Canon u ∧ ∀ i : ℕ, i < 8 →
    (∃ j : ℕ, j < w ∧ u[1]! + (i : ZMod p) = q[1]! + (j : ZMod p) ∧ byteAt u i = byteAt q j) ∨
    ((∀ j : ℕ, j < w → u[1]! + (i : ZMod p) ≠ q[1]! + (j : ZMod p)) ∧
      Sourced S (u[1]! + (i : ZMod p)) (byteAt u i))

/-- Small numbers are equal in the field only if they are equal. -/
lemma small_inj (hp : 2 ^ 40 < p) {a b : ℕ} (ha : a < 2 ^ 39) (hb : b < 2 ^ 39)
    (h : (a : ZMod p) = b) : a = b :=
  natCast_inj (p := p) (by omega) (by omega) h

/-- **A read word, byte by byte.** Every byte of a word read by a tree whose leaves are canonical
messages Mem may push is a byte of a leaf read, at the same address. -/
lemma load_word (hp : 2 ^ 40 < p) {r : Array (ZMod p)} {L : List (Array (ZMod p))}
    (h : Tree r L) (h0 : r[0]! = (MEMORY_LOAD_OP : ZMod p)) (h3 : r[3]! = 8)
    (hleaf : ∀ ℓ ∈ L, LeafMsg ℓ ∧ (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) → Canon ℓ)) :
    (∀ ℓ ∈ L, ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ ℓ[2]! = r[2]!) ∧ Canon r ∧
      ∀ i < 8, Sourced L (r[1]! + (i : ZMod p)) (byteAt r i) := by
  obtain ⟨hl, hc, w, hw, e3, -, hb⟩ := load_tree hp h h0 hleaf
  have : w = 8 := by
    rw [h3] at e3
    exact (natCast_inj (p := p) (m := 8) (n := w) (by omega) (by omega)
      (by exact_mod_cast e3)).symm
  subst this
  refine ⟨hl, hc, fun i hi => ?_⟩
  obtain ⟨ℓ, hℓ, i', hi', ea, eb⟩ := hb i hi
  exact ⟨ℓ, hℓ, (hl ℓ hℓ).1, i', hi', ea.symm, eb⟩

omit [Fact p.Prime] in
/-- The bytes a MemAlign write leaves: inside its window, those of its value; outside, those it
found. -/
lemma AlignOp.after_byte {op : AlignOp p} (hv : op.Valid) (hw : op.write = true) (k : ℕ) :
    op.after / 256 ^ k % 256 = if op.offset ≤ k ∧ k < op.offset + op.width
      then msgNum op.msg / 256 ^ (k - op.offset) % 256 else op.before / 256 ^ k % 256 := by
  rw [(AlignOp.msg_get op).2.2.2.2.1]
  exact byte_replace (hv.written hw)

omit [Fact p.Prime] in
/-- The bytes a byte op leaves, when it writes a canonical word: its byte at its offset, and
the bytes it found elsewhere; and the word it leaves is canonical. -/
lemma ByteOp.after_byte {op : ByteOp p} (hv : op.Valid) (hw : op.write = true)
    (hc : op.before.1.val < 2 ^ 32 ∧ op.before.2.val < 2 ^ 32) :
    (op.after.1.val < 2 ^ 32 ∧ op.after.2.val < 2 ^ 32) ∧ ∀ k, limbs op.after.1 op.after.2 /
      256 ^ k % 256 = if k = op.offset then op.byte else limbs op.before.1 op.before.2 /
        256 ^ k % 256 := by
  obtain ⟨hother, hlt, heq⟩ := hv.written hw
  have ho := hv.offset
  have hb := hv.byte
  simp only [ByteOp.half, ByteOp.other] at hother hlt heq
  by_cases h4 : op.offset < 4
  · simp only [show op.offset / 4 = 0 by omega, ↓reduceIte, Nat.mod_eq_of_lt h4] at hother hlt heq
    have hr := fun k => byte_replace (A := op.after.1.val) (B := op.before.1.val) (x := op.byte)
      (o := op.offset) (w := 1) (i := k) (by rw [pow_one, Nat.mod_eq_of_lt hb]; exact heq)
    refine ⟨⟨hlt, by rw [hother]; exact hc.2⟩, fun k => ?_⟩
    rw [byteAt_limbs hlt, byteAt_limbs hc.1, hother]
    by_cases hk : k < 4
    · simp only [hk, ↓reduceIte]; rw [hr k]
      by_cases he : k = op.offset
      · subst he; simp [Nat.mod_eq_of_lt hb]
      · simp only [he, ↓reduceIte, show ¬ (op.offset ≤ k ∧ k < op.offset + 1) by omega]
    · simp only [hk, ↓reduceIte, show ¬ k = op.offset by omega]
  · simp only [show ¬ op.offset / 4 = 0 by omega, ↓reduceIte,
      show op.offset % 4 = op.offset - 4 by omega] at hother hlt heq
    have hr := fun k => byte_replace (A := op.after.2.val) (B := op.before.2.val) (x := op.byte)
      (o := op.offset - 4) (w := 1) (i := k) (by rw [pow_one, Nat.mod_eq_of_lt hb]; exact heq)
    refine ⟨⟨by rw [hother]; exact hc.1, hlt⟩, fun k => ?_⟩
    rw [byteAt_limbs (by rw [hother]; exact hc.1), byteAt_limbs hc.1, hother]
    by_cases hk : k < 4
    · simp only [hk, ↓reduceIte, show ¬ k = op.offset by omega]
    · simp only [hk, ↓reduceIte]; rw [hr (k - 4)]
      by_cases he : k = op.offset
      · subst he; simp [Nat.mod_eq_of_lt hb]
      · simp only [he, ↓reduceIte, show ¬ (op.offset - 4 ≤ k - 4 ∧ k - 4 < op.offset - 4 + 1) by
          omega]

/-- Distinct small offsets from the same address are distinct addresses. -/
lemma add_ne_add (hp : 2 ^ 40 < p) (a : ZMod p) {i k : ℕ} (hi : i < 2 ^ 39) (hk : k < 2 ^ 39)
    (h : i ≠ k) : a + (i : ZMod p) ≠ a + (k : ZMod p) := fun e =>
  h (small_inj hp hi hk (add_left_cancel e))

/-- **A detour.** If the word `u` holds what a store `q` writes, and a word `ℓ` holds what `u`
writes, then `ℓ` holds what `q` writes, its other bytes found by the reads of either, provided the
window of `q` lies in `u`. -/
theorem WordFacts.compose {q u ℓ : Array (ZMod p)} {w : ℕ} {S1 S2 : List (Array (ZMod p))}
    (h1 : WordFacts u 8 ℓ S1) (h2 : WordFacts q w u S2)
    (hin : ∀ j < w, ∃ j0 : ℕ, j0 < 8 ∧ q[1]! + (j : ZMod p) = u[1]! + (j0 : ZMod p)) :
    WordFacts q w ℓ (S1 ++ S2) := by
  refine ⟨h1.1, fun i hi => ?_⟩
  rcases h1.2 i hi with ⟨j0, hj0, ea, eb⟩ | ⟨hne, hs⟩
  · rcases h2.2 j0 hj0 with ⟨j, hj, ea', eb'⟩ | ⟨hne', hs'⟩
    · exact .inl ⟨j, hj, ea.trans ea', eb.trans eb'⟩
    · refine .inr ⟨fun j hj e => hne' j hj (ea ▸ e), ?_⟩
      rw [ea, eb]
      exact hs'.mono fun x hx => List.mem_append_right _ hx
  · refine .inr ⟨fun j hj e => ?_, hs.mono fun x hx => List.mem_append_left _ hx⟩
    obtain ⟨j0, hj0, e'⟩ := hin j hj
    exact hne j0 hj0 (e.trans e')

/-- **What a MemAlign write writes**, word by word: each word it writes holds its value in its
window, and elsewhere the bytes it read. -/
lemma AlignOp.word_facts (hp : 2 ^ 40 < p) {op : AlignOp p} (hv : op.Valid)
    (hw : op.write = true) {S : List (Array (ZMod p))}
    (hr : ∀ k : ℕ, k < (if op.twoWords then 16 else 8) →
      Sourced S (op.addr * 8 + (k : ZMod p)) (op.before / 256 ^ k % 256)) :
    WordFacts op.msg op.width (AlignOp.wordMsg true op.addr (op.step + 1) (op.after % 2 ^ 64)) S ∧
    (op.twoWords → WordFacts op.msg op.width
      (AlignOp.wordMsg true (op.addr + 1) (op.step + 1) (op.after / 2 ^ 64)) S) := by
  have ho := hv.offset
  have hwd := hv.width
  have ha := hv.after
  -- byte `k` of what it leaves, at `addr * 8 + k`
  have hbyte (k : ℕ) (hk : k < (if op.twoWords then 16 else 8)) (b : ℕ) (hb : b = op.after / 256 ^ k % 256) :
      (∃ j : ℕ, j < op.width ∧ op.addr * 8 + (k : ZMod p) = op.msg[1]! + (j : ZMod p) ∧
        b = byteAt op.msg j) ∨
      ((∀ j : ℕ, j < op.width → op.addr * 8 + (k : ZMod p) ≠ op.msg[1]! + (j : ZMod p)) ∧
        Sourced S (op.addr * 8 + (k : ZMod p)) b) := by
    have hk16 : k < 16 := by split_ifs at hk <;> omega
    rw [hb, AlignOp.after_byte hv hw]
    rw [(AlignOp.msg_get op).2.1]
    split_ifs with hwin
    · left
      refine ⟨k - op.offset, by omega, ?_, rfl⟩
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hwin.1]; norm_num
    · right
      refine ⟨fun j hj => ?_, hr k hk⟩
      rw [add_assoc, ← Nat.cast_add]
      exact add_ne_add hp _ (by omega) (by omega) (by omega)
  refine ⟨⟨(wordMsg_num (by omega) (Nat.mod_lt _ (by norm_num))).2, fun i hi => ?_⟩,
    fun h2 => ⟨(wordMsg_num (by omega) ?_).2, fun i hi => ?_⟩⟩
  · rw [(AlignOp.wordMsg_get _ _ _ _).2.1, byteAt, (wordMsg_num (by omega)
      (Nat.mod_lt _ (by norm_num))).1, show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num, byte_mod hi]
    exact hbyte i (by split_ifs <;> omega) _ rfl
  · simp only [h2, ↓reduceIte] at ha; omega
  · have h64 : op.after / 2 ^ 64 < 2 ^ 64 := by simp only [h2, ↓reduceIte] at ha; omega
    rw [(AlignOp.wordMsg_get _ _ _ _).2.1, byteAt, (wordMsg_num (by omega) h64).1,
      show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num, byte_div,
      show (op.addr + 1) * 8 + (i : ZMod p) = op.addr * 8 + ((8 + i : ℕ) : ZMod p) by
        push_cast; ring]
    exact hbyte (8 + i) (by simp only [h2, ↓reduceIte]; omega) _ rfl

/-- **What a byte op writes**: the word it writes holds its byte at its offset, and elsewhere the
bytes it read. -/
lemma ByteOp.word_facts (hp : 2 ^ 40 < p) {op : ByteOp p} (hv : op.Valid)
    (hw : op.write = true) (hc : op.before.1.val < 2 ^ 32 ∧ op.before.2.val < 2 ^ 32)
    {S : List (Array (ZMod p))}
    (hr : ∀ k : ℕ, k < 8 → Sourced S (op.addr * 8 + (k : ZMod p))
      (limbs op.before.1 op.before.2 / 256 ^ k % 256)) :
    WordFacts op.msg 1 (ByteOp.wordMsg true op.addr (op.step + 1) op.after) S := by
  obtain ⟨hca, hb⟩ := ByteOp.after_byte hv hw hc
  have ho := hv.offset
  refine ⟨(ByteOp.wordMsg_get _ _ _ _).2.2.2.2.2.2 hca, fun i hi => ?_⟩
  rw [(ByteOp.wordMsg_get _ _ _ _).2.1, byteAt, (ByteOp.wordMsg_get _ _ _ _).2.2.2.2.1, hb i,
    (ByteOp.msg_get op).2.1]
  by_cases he : i = op.offset
  · subst he
    left
    refine ⟨0, by omega, by simp, ?_⟩
    simp only [↓reduceIte]
    rw [byteAt, (ByteOp.msg_get op).2.2.2.2,
      ZMod.val_natCast_of_lt (show op.byte < p by have := hv.byte; omega), pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt hv.byte]
  · right
    refine ⟨fun j hj => ?_, by simp only [he, ↓reduceIte]; exact hr i hi⟩
    obtain rfl : j = 0 := by omega
    rw [Nat.cast_zero, add_zero]
    exact add_ne_add hp _ (by omega) (by omega) he

/-- The bytes a MemAlign op read, by the trees of the words it read. -/
lemma AlignOp.read_sources (hp : 2 ^ 40 < p) {op : AlignOp p} (hv : op.Valid)
    {Lr1 Lr2 : List (Array (ZMod p))}
    (t1 : Tree (AlignOp.wordMsg false op.addr op.step (op.before % 2 ^ 64)) Lr1)
    (t2 : op.twoWords → Tree (AlignOp.wordMsg false (op.addr + 1) op.step (op.before / 2 ^ 64)) Lr2)
    (hleaf : ∀ ℓ ∈ Lr1 ++ Lr2, LeafMsg ℓ ∧ (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) → Canon ℓ)) :
    (∀ ℓ ∈ Lr1, ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ ℓ[2]! = op.step) ∧
    (op.twoWords → ∀ ℓ ∈ Lr2, ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ ℓ[2]! = op.step) ∧
    ∀ k : ℕ, k < (if op.twoWords then 16 else 8) →
      Sourced (Lr1 ++ Lr2) (op.addr * 8 + (k : ZMod p)) (op.before / 256 ^ k % 256) := by
  obtain ⟨l1, -, s1⟩ := load_word hp t1 (by simp [AlignOp.opCode]) (by simp)
    (fun ℓ hℓ => hleaf ℓ (List.mem_append_left _ hℓ))
  obtain ⟨n1, -⟩ := wordMsg_num (p := p) (w := false) (a := op.addr) (s := op.step) (by omega)
    (Nat.mod_lt op.before (by norm_num : 0 < 2 ^ 64))
  refine ⟨fun ℓ hℓ => by simpa using l1 ℓ hℓ, fun h2 ℓ hℓ => ?_, fun k hk => ?_⟩
  · obtain ⟨l2, -, -⟩ := load_word hp (t2 h2) (by simp [AlignOp.opCode]) (by simp)
      (fun ℓ hℓ => hleaf ℓ (List.mem_append_right _ hℓ))
    simpa using l2 ℓ hℓ
  · by_cases h8 : k < 8
    · have := (s1 k h8).mono fun x hx => List.mem_append_left Lr2 hx
      rwa [(AlignOp.wordMsg_get _ _ _ _).2.1, byteAt, n1,
        show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num, byte_mod h8] at this
    · have h2 : op.twoWords := by by_contra h; simp only [h, ↓reduceIte] at hk; omega
      have hb : op.before / 2 ^ 64 < 2 ^ 64 := by
        have := hv.before; simp only [h2, ↓reduceIte] at this; omega
      obtain ⟨-, -, s2⟩ := load_word hp (t2 h2) (by simp [AlignOp.opCode]) (by simp)
        (fun ℓ hℓ => hleaf ℓ (List.mem_append_right _ hℓ))
      obtain ⟨n2, -⟩ := wordMsg_num (p := p) (w := false) (a := op.addr + 1) (s := op.step)
        (by omega) hb
      have hk16 : k < 16 := by simp only [h2, ↓reduceIte] at hk; exact hk
      have := (s2 (k - 8) (by omega)).mono fun x hx => List.mem_append_right Lr1 hx
      rw [(AlignOp.wordMsg_get _ _ _ _).2.1, byteAt, n2,
        show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num, byte_div, Nat.add_sub_cancel' (by omega),
        show (op.addr + 1) * 8 + ((k - 8 : ℕ) : ZMod p) = op.addr * 8 + (k : ZMod p) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring] at this
      exact this

/-- **A word written through one more op.** A store of 8 bytes, resolved by a tree whose leaves
are messages Mem may push, no two writes at the same key, is a leaf, or the push of a MemAlign
write whose leaves are reads at its step and writes one step later, each holding what it
writes. -/
lemma word_detour (hp : 2 ^ 40 < p) {u : Array (ZMod p)} {Lu : List (Array (ZMod p))}
    (h : Tree u Lu) (h0 : u[0]! = (MEMORY_STORE_OP : ZMod p)) (h3 : u[3]! = 8)
    (hleaf : ∀ ℓ ∈ Lu, LeafMsg ℓ ∧ (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) → Canon ℓ))
    (hnd : WriteKeys Lu) :
    Lu = [u] ∨
      (∀ ℓ ∈ Lu, (ℓ[0]! = (MEMORY_STORE_OP : ZMod p) ∧ ℓ[2]! = u[2]! + 1) ∨
        (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ ℓ[2]! = u[2]!)) ∧
      (∀ j : ℕ, j < 8 → ∃ ℓ ∈ Lu, ℓ[0]! = (MEMORY_STORE_OP : ZMod p) ∧ ∃ i : ℕ, i < 8 ∧
        ℓ[1]! + (i : ZMod p) = u[1]! + (j : ZMod p)) ∧
      (∀ ℓ ∈ Lu, ℓ[0]! = (MEMORY_STORE_OP : ZMod p) → WordFacts u 8 ℓ Lu) := by
  rcases store8_cases hp h h0 h3 with hL | ⟨op, hv, hw, hw8, ho0, ho8, rfl, Lr1, Lw1, Lw2, Lr2,
    rfl, t1, t2, t3, t4⟩
  · exact .inl hL
  right
  have h2 : op.twoWords := by unfold AlignOp.twoWords; omega
  -- the two words it writes are leaves
  obtain ⟨rfl, rfl⟩ := pair_absurd hp _ _ _ Lw1 Lw2 le_rfl t2 t3 (by simp [AlignOp.opCode])
    (by simp [AlignOp.opCode]) (by simp) (by simp) (by simp; ring) (by simp)
    (fun ℓ hℓ => (hleaf ℓ (by simp at hℓ ⊢; tauto)).1)
    (hnd.sublist ((by simp)))
  obtain ⟨l1, l2, src⟩ := AlignOp.read_sources hp hv t1 (fun _ => t4)
    (fun ℓ hℓ => hleaf ℓ (by simp at hℓ ⊢; tauto))
  obtain ⟨f1, f2⟩ := AlignOp.word_facts hp hv hw src
  obtain ⟨g0, g1, g2, -⟩ := AlignOp.msg_get op
  refine ⟨fun ℓ hℓ => ?_, fun j hj => ?_, fun ℓ hℓ hs => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hℓ
    rcases hℓ with ((hℓ | rfl) | rfl) | hℓ
    · exact .inr ((l1 ℓ hℓ).imp_right fun e => by rw [e, g2])
    · exact .inl ⟨by simp [AlignOp.opCode], by simp [g2]⟩
    · exact .inl ⟨by simp [AlignOp.opCode], by simp [g2]⟩
    · exact .inr ((l2 h2 ℓ hℓ).imp_right fun e => by rw [e, g2])
  · -- byte `j` of the word is byte `offset + j` of the two it writes
    rw [g1]
    by_cases h8 : op.offset + j < 8
    · refine ⟨AlignOp.wordMsg true op.addr (op.step + 1) (op.after % 2 ^ 64), by simp,
        by simp [AlignOp.opCode], op.offset + j, h8, ?_⟩
      simp; ring
    · refine ⟨AlignOp.wordMsg true (op.addr + 1) (op.step + 1) (op.after / 2 ^ 64), by simp,
        by simp [AlignOp.opCode], op.offset + j - 8, by omega, ?_⟩
      rw [(AlignOp.wordMsg_get _ _ _ _).2.1, Nat.cast_sub (by omega)]; push_cast; ring
  · have hmono : ∀ x ∈ Lr1 ++ Lr2, x ∈ Lr1 ++ [AlignOp.wordMsg true op.addr (op.step + 1)
        (op.after % 2 ^ 64)] ++ [AlignOp.wordMsg true (op.addr + 1) (op.step + 1)
        (op.after / 2 ^ 64)] ++ Lr2 := by intro x hx; simp at hx ⊢; tauto
    simp only [List.mem_append, List.mem_singleton] at hℓ
    rcases hℓ with ((hℓ | rfl) | rfl) | hℓ
    · exact absurd hs (by rw [(l1 ℓ hℓ).1]; exact load_ne_store (by omega))
    · rw [hw8] at f1; exact ⟨f1.1, fun i hi => (f1.2 i hi).imp_right fun h => ⟨h.1, h.2.mono hmono⟩⟩
    · have f2 := f2 h2
      rw [hw8] at f2; exact ⟨f2.1, fun i hi => (f2.2 i hi).imp_right fun h => ⟨h.1, h.2.mono hmono⟩⟩
    · exact absurd hs (by rw [(l2 h2 ℓ hℓ).1]; exact load_ne_store (by omega))

/-- **What a store resolved by ops writes.** For some width `w` and delay `d` of one or two
steps: the leaves are writes `d` steps after the store, or reads at its step (or, if `d = 2`, the
next); every byte of its window is in a word written; and every word written holds what the store
writes, its other bytes found by the reads. -/
def Written (q : Array (ZMod p)) (L : List (Array (ZMod p))) : Prop :=
  ∃ w : ℕ, (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) ∧ q[3]! = (w : ZMod p) ∧ Canon q ∧
  ∃ d : ℕ, (d = 1 ∨ d = 2) ∧
  (∀ ℓ ∈ L, (ℓ[0]! = (MEMORY_STORE_OP : ZMod p) ∧ ℓ[2]! = q[2]! + (d : ZMod p)) ∨
    (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ (ℓ[2]! = q[2]! ∨ (d = 2 ∧ ℓ[2]! = q[2]! + 1)))) ∧
  (∀ j : ℕ, j < w → ∃ ℓ ∈ L, ℓ[0]! = (MEMORY_STORE_OP : ZMod p) ∧ ∃ i : ℕ, i < 8 ∧
    ℓ[1]! + (i : ZMod p) = q[1]! + (j : ZMod p)) ∧
  (∀ ℓ ∈ L, ℓ[0]! = (MEMORY_STORE_OP : ZMod p) → WordFacts q w ℓ L)

/-- **An op writing one word.** A store of `w` bytes whose op reads, at its step, the leaves
`Lr`, and writes one word `u` one step later holding what it writes, resolved by a tree, writes
its bytes one or two steps later. -/
lemma single_word (hp : 2 ^ 40 < p) {q u : Array (ZMod p)} {w : ℕ}
    {Lr Lu : List (Array (ZMod p))} (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8)
    (h3 : q[3]! = (w : ZMod p)) (hcq : Canon q)
    (hLr : ∀ ℓ ∈ Lr, ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ ℓ[2]! = q[2]!)
    (hu0 : u[0]! = (MEMORY_STORE_OP : ZMod p)) (hu3 : u[3]! = 8) (hu2 : u[2]! = q[2]! + 1)
    (hfacts : WordFacts q w u Lr)
    (hin : ∀ j < w, ∃ j0 : ℕ, j0 < 8 ∧ q[1]! + (j : ZMod p) = u[1]! + (j0 : ZMod p))
    (ht : Tree u Lu) (hleaf : ∀ ℓ ∈ Lu, LeafMsg ℓ ∧ (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) → Canon ℓ))
    (hnd : WriteKeys Lu) : Written q (Lr ++ Lu) := by
  have mono (S : List (Array (ZMod p))) (hS : ∀ x ∈ S, x ∈ Lr ++ Lu) {ℓ : Array (ZMod p)}
      (h : WordFacts q w ℓ S) : WordFacts q w ℓ (Lr ++ Lu) :=
    ⟨h.1, fun i hi => (h.2 i hi).imp_right fun h => ⟨h.1, h.2.mono hS⟩⟩
  refine ⟨w, hw, h3, hcq, ?_⟩
  rcases word_detour hp ht hu0 hu3 hleaf hnd with rfl | ⟨hl, hcov, hf⟩
  · -- the word is a leaf: written one step later
    refine ⟨1, .inl rfl, fun ℓ hℓ => ?_, fun j hj => ?_, fun ℓ hℓ hs => ?_⟩
    · rcases List.mem_append.1 hℓ with hℓ | hℓ
      · exact .inr ⟨(hLr ℓ hℓ).1, .inl (hLr ℓ hℓ).2⟩
      · obtain rfl := List.mem_singleton.1 hℓ
        exact .inl ⟨hu0, by rw [hu2]; simp⟩
    · obtain ⟨j0, hj0, e⟩ := hin j hj
      exact ⟨u, by simp, hu0, j0, hj0, e.symm⟩
    · rcases List.mem_append.1 hℓ with hℓ | hℓ
      · exact absurd hs (by rw [(hLr ℓ hℓ).1]; exact load_ne_store (by omega))
      · obtain rfl := List.mem_singleton.1 hℓ
        exact mono Lr (fun x hx => List.mem_append_left _ hx) hfacts
  · -- the word is written by one more op: two steps later
    refine ⟨2, .inr rfl, fun ℓ hℓ => ?_, fun j hj => ?_, fun ℓ hℓ hs => ?_⟩
    · rcases List.mem_append.1 hℓ with hℓ | hℓ
      · exact .inr ⟨(hLr ℓ hℓ).1, .inl (hLr ℓ hℓ).2⟩
      · rcases hl ℓ hℓ with ⟨e0, e2⟩ | ⟨e0, e2⟩
        · exact .inl ⟨e0, by rw [e2, hu2]; push_cast; ring⟩
        · exact .inr ⟨e0, .inr ⟨rfl, by rw [e2, hu2]⟩⟩
    · obtain ⟨j0, hj0, e⟩ := hin j hj
      obtain ⟨ℓ, hℓ, hs, i, hi, e'⟩ := hcov j0 hj0
      exact ⟨ℓ, List.mem_append_right _ hℓ, hs, i, hi, e'.trans e.symm⟩
    · rcases List.mem_append.1 hℓ with hℓ | hℓ
      · exact absurd hs (by rw [(hLr ℓ hℓ).1]; exact load_ne_store (by omega))
      · exact mono _ (fun x hx => by
          rcases List.mem_append.1 hx with hx | hx
          · exact List.mem_append_right _ hx
          · exact List.mem_append_left _ hx) ((hf ℓ hℓ hs).compose hfacts hin)

/-- **A store is a tree of one write, or two.** A store resolved by a tree whose leaves are
messages Mem may push, no two writes at the same key, its reads canonical, is a leaf, or it writes
its bytes one or two steps later (`Written`). -/
theorem store_tree (hp : 2 ^ 40 < p) {q : Array (ZMod p)} {L : List (Array (ZMod p))}
    (h : Tree q L) (h0 : q[0]! = (MEMORY_STORE_OP : ZMod p))
    (hleaf : ∀ ℓ ∈ L, LeafMsg ℓ ∧ (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) → Canon ℓ))
    (hnd : WriteKeys L) : L = [q] ∨ Written q L := by
  have hp2 : 2 < p := by omega
  cases h with
  | leaf m => exact .inl rfl
  | node o ho C hC hres =>
    right
    cases o with
    | align op =>
      have hv : op.Valid := ho
      obtain ⟨g0, g1, g2, g3, -, gc⟩ := AlignOp.msg_get op
      simp only [MemOp.push] at h0 hleaf hnd ⊢
      rw [g0] at h0
      have hw : op.write = true := (AlignOp.opCode_store hp2).1 h0
      have hcq : Canon op.msg := gc.2 hv.value
      simp only [MemOp.pulls, AlignOp.wordMsgs, hw, ↓reduceIte] at hC
      by_cases h2 : op.twoWords
      · -- two words: both leaves, written one step later
        simp only [h2, ↓reduceIte] at hC
        obtain ⟨Lr1, Lw1, Lw2, Lr2, rfl⟩ := children_four hC
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hleaf hnd ⊢
        have t1 := hres _ (List.mem_cons_self ..)
        have t2 := hres _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have t3 := hres _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have t4 := hres _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        simp only at t1 t2 t3 t4
        obtain ⟨rfl, rfl⟩ := pair_absurd hp _ _ _ Lw1 Lw2 le_rfl t2 t3
          (by simp [AlignOp.opCode]) (by simp [AlignOp.opCode]) (by simp) (by simp)
          (by simp; ring) (by simp) (fun ℓ hℓ => (hleaf ℓ (by simp at hℓ ⊢; tauto)).1)
          (hnd.sublist ((by
            have := (List.infix_append Lr1 (Lw1 ++ Lw2) (Lr2)).sublist
            simpa only [List.append_assoc] using this)))
        obtain ⟨l1, l2, src⟩ := AlignOp.read_sources hp hv t1 (fun _ => t4)
          (fun ℓ hℓ => hleaf ℓ (by simp at hℓ ⊢; tauto))
        obtain ⟨f1, f2⟩ := AlignOp.word_facts hp hv hw src
        have hmono : ∀ x ∈ Lr1 ++ Lr2, x ∈ Lr1 ++ ([AlignOp.wordMsg true op.addr (op.step + 1)
            (op.after % 2 ^ 64)] ++ ([AlignOp.wordMsg true (op.addr + 1) (op.step + 1)
            (op.after / 2 ^ 64)] ++ Lr2)) := by intro x hx; simp at hx ⊢; tauto
        refine ⟨op.width, hv.width, g3, hcq, 1, .inl rfl, fun ℓ hℓ => ?_, fun j hj => ?_,
          fun ℓ hℓ hs => ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hℓ
          rcases hℓ with hℓ | rfl | rfl | hℓ
          · exact .inr ⟨(l1 ℓ hℓ).1, .inl (by rw [(l1 ℓ hℓ).2, g2])⟩
          · exact .inl ⟨by simp [AlignOp.opCode], by simp [g2]⟩
          · exact .inl ⟨by simp [AlignOp.opCode], by simp [g2]⟩
          · exact .inr ⟨(l2 h2 ℓ hℓ).1, .inl (by rw [(l2 h2 ℓ hℓ).2, g2])⟩
        · have := hv.reach
          rw [g1]
          by_cases h8 : op.offset + j < 8
          · refine ⟨AlignOp.wordMsg true op.addr (op.step + 1) (op.after % 2 ^ 64), by simp,
              by simp [AlignOp.opCode], op.offset + j, h8, ?_⟩
            simp; ring
          · refine ⟨AlignOp.wordMsg true (op.addr + 1) (op.step + 1) (op.after / 2 ^ 64), by simp,
              by simp [AlignOp.opCode], op.offset + j - 8, by omega, ?_⟩
            rw [(AlignOp.wordMsg_get _ _ _ _).2.1, Nat.cast_sub (by omega)]; push_cast; ring
        · simp only [List.mem_append, List.mem_singleton] at hℓ
          rcases hℓ with hℓ | rfl | rfl | hℓ
          · exact absurd hs (by rw [(l1 ℓ hℓ).1]; exact load_ne_store hp2)
          · exact ⟨f1.1, fun i hi => (f1.2 i hi).imp_right fun h => ⟨h.1, h.2.mono hmono⟩⟩
          · exact ⟨(f2 h2).1, fun i hi => ((f2 h2).2 i hi).imp_right fun h =>
              ⟨h.1, h.2.mono hmono⟩⟩
          · exact absurd hs (by rw [(l2 h2 ℓ hℓ).1]; exact load_ne_store hp2)
      · -- one word: written through at most one more op
        simp only [h2, ↓reduceIte] at hC
        obtain ⟨Lr1, Lw1, rfl⟩ := children_two hC
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hleaf hnd ⊢
        have t1 := hres _ (List.mem_cons_self ..)
        have t2 := hres _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only at t1 t2
        obtain ⟨l1, -, src⟩ := AlignOp.read_sources (Lr2 := []) hp hv t1 (fun h => absurd h h2)
          (fun ℓ hℓ => hleaf ℓ (by simp at hℓ ⊢; tauto))
        obtain ⟨f1, -⟩ := AlignOp.word_facts hp hv hw src
        simp only [List.append_nil] at f1
        have := hv.reach
        have hsingle : op.offset + op.width ≤ 8 := by unfold AlignOp.twoWords at h2; omega
        exact single_word hp hv.width g3 hcq (fun ℓ hℓ => ⟨(l1 ℓ hℓ).1, by rw [(l1 ℓ hℓ).2, g2]⟩)
          (by simp [AlignOp.opCode]) (by simp) (by simp [g2]) f1
          (fun j hj => ⟨op.offset + j, by omega, by rw [g1]; simp; ring⟩) t2
          (fun ℓ hℓ => hleaf ℓ (List.mem_append_right _ hℓ))
          (hnd.sublist ((List.sublist_append_right _ _)))
    | byte op =>
      have hv : op.Valid := ho
      obtain ⟨g0, g1, g2, g3, gn⟩ := ByteOp.msg_get op
      simp only [MemOp.push] at h0 hleaf hnd ⊢
      rw [g0] at h0
      have hw : op.write = true := (ByteOp.opCode_store hp2).1 h0
      have hbv : (op.byte : ZMod p).val = op.byte :=
        ZMod.val_natCast_of_lt (by have := hv.byte; omega)
      have hcq : Canon op.msg := by
        simp [ByteOp.msg, Canon, hbv]; have := hv.byte; omega
      simp only [MemOp.pulls, ByteOp.wordMsgs, hw, ↓reduceIte] at hC
      obtain ⟨Lr, Lw, rfl⟩ := children_two hC
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hleaf hnd ⊢
      have t1 := hres _ (List.mem_cons_self ..)
      have t2 := hres _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at t1 t2
      obtain ⟨l1, hc, src⟩ := load_word hp t1 (by simp [ByteOp.opCode]) (by simp)
        (fun ℓ hℓ => hleaf ℓ (List.mem_append_left _ hℓ))
      have hcb := (ByteOp.wordMsg_get false op.addr op.step op.before).2.2.2.2.2.1 hc
      have f1 := ByteOp.word_facts hp hv hw hcb (S := Lr) (fun k hk => by
        have := src k hk
        rwa [(ByteOp.wordMsg_get _ _ _ _).2.1, byteAt,
          (ByteOp.wordMsg_get _ _ _ _).2.2.2.2.1] at this)
      have := hv.offset
      exact single_word hp (w := 1) (by omega) (by rw [g3]; simp) hcq
        (fun ℓ hℓ => ⟨(l1 ℓ hℓ).1, by rw [(l1 ℓ hℓ).2, g2]; simp⟩)
        (by simp [ByteOp.opCode]) (by simp) (by simp [g2]) f1
        (fun j hj => ⟨op.offset, this, by
          obtain rfl : j = 0 := by omega
          rw [g1]; simp⟩) t2
        (fun ℓ hℓ => hleaf ℓ (List.mem_append_right _ hℓ))
        (hnd.sublist ((List.sublist_append_right _ _)))

/-! ## Where the Leaves Are, before Their Values -/

/-- **The leaves of a load are reads at its step**, whatever their values. -/
theorem load_shape (hp : 2 ^ 40 < p) {q : Array (ZMod p)} {L : List (Array (ZMod p))}
    (h : Tree q L) : q[0]! = (MEMORY_LOAD_OP : ZMod p) → (∀ ℓ ∈ L, LeafMsg ℓ) →
    ∀ ℓ ∈ L, ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ ℓ[2]! = q[2]! := by
  have hp2 : 2 < p := by omega
  induction h with
  | leaf m => intro hq _ ℓ hℓ; simp at hℓ; subst hℓ; exact ⟨hq, rfl⟩
  | node o ho C hC hres ih =>
    intro hq hleaf ℓ hℓ
    obtain ⟨x, hx, hℓ⟩ := List.mem_flatMap.1 hℓ
    have hx' : x.1 ∈ C.map Prod.fst := List.mem_map_of_mem hx
    rw [hC] at hx'
    -- every child is a read at the op's step
    have h0 : x.1[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ x.1[2]! = (MemOp.push o)[2]! := by
      cases o with
      | align op =>
        simp only [MemOp.push, (AlignOp.msg_get op).1] at hq
        have hw : op.write = false := (AlignOp.opCode_load hp2).1 hq
        simp only [MemOp.pulls, AlignOp.wordMsgs, hw, Bool.false_eq_true, ite_false] at hx'
        simp only [MemOp.push, (AlignOp.msg_get op).2.2.1]
        split_ifs at hx' <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' <;>
          (try rcases hx' with hx' | hx') <;> rw [hx'] <;> simp [AlignOp.opCode]
      | byte op =>
        simp only [MemOp.push, (ByteOp.msg_get op).1] at hq
        have hw : op.write = false := (ByteOp.opCode_load hp2).1 hq
        simp only [MemOp.pulls, ByteOp.wordMsgs, hw, Bool.false_eq_true, ite_false,
          List.mem_singleton] at hx'
        simp only [MemOp.push, (ByteOp.msg_get op).2.2.1]
        rw [hx']; simp [ByteOp.opCode]
    obtain ⟨e0, e2⟩ := ih x hx h0.1 (fun ℓ hℓ => hleaf ℓ (List.mem_flatMap.2 ⟨x, hx, hℓ⟩)) ℓ hℓ
    exact ⟨e0, e2.trans h0.2⟩

/-- **The leaves of a written word**, whatever their values: the word itself, or reads at its step
and writes one step later. -/
lemma word_shape (hp : 2 ^ 40 < p) {u : Array (ZMod p)} {Lu : List (Array (ZMod p))}
    (h : Tree u Lu) (h0 : u[0]! = (MEMORY_STORE_OP : ZMod p)) (h3 : u[3]! = 8)
    (hleaf : ∀ ℓ ∈ Lu, LeafMsg ℓ) (hnd : WriteKeys Lu) :
    Lu = [u] ∨ ∀ ℓ ∈ Lu, (ℓ[0]! = (MEMORY_STORE_OP : ZMod p) ∧ ℓ[2]! = u[2]! + 1) ∨
      (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ ℓ[2]! = u[2]!) := by
  rcases store8_cases hp h h0 h3 with hL | ⟨op, hv, hw, hw8, ho0, ho8, rfl, Lr1, Lw1, Lw2, Lr2,
    rfl, t1, t2, t3, t4⟩
  · exact .inl hL
  right
  obtain ⟨rfl, rfl⟩ := pair_absurd hp _ _ _ Lw1 Lw2 le_rfl t2 t3 (by simp [AlignOp.opCode])
    (by simp [AlignOp.opCode]) (by simp) (by simp) (by simp; ring) (by simp)
    (fun ℓ hℓ => hleaf ℓ (by simp at hℓ ⊢; tauto))
    (hnd.sublist ((by simp)))
  have l1 := load_shape hp t1 (by simp [AlignOp.opCode]) fun ℓ hℓ => hleaf ℓ (by simp [hℓ])
  have l2 := load_shape hp t4 (by simp [AlignOp.opCode]) fun ℓ hℓ => hleaf ℓ (by simp [hℓ])
  obtain ⟨-, -, g2, -⟩ := AlignOp.msg_get op
  intro ℓ hℓ
  simp only [List.mem_append, List.mem_singleton] at hℓ
  rcases hℓ with ((hℓ | rfl) | rfl) | hℓ
  · exact .inr ⟨(l1 ℓ hℓ).1, by rw [(l1 ℓ hℓ).2, g2]; simp⟩
  · exact .inl ⟨by simp [AlignOp.opCode], by simp [g2]⟩
  · exact .inl ⟨by simp [AlignOp.opCode], by simp [g2]⟩
  · exact .inr ⟨(l2 ℓ hℓ).1, by rw [(l2 ℓ hℓ).2, g2]; simp⟩

/-- **The leaves of a store**, whatever their values: the store itself, or, for a delay `d` of one
or two steps, writes `d` steps later and reads at its step (or, if `d = 2`, the next). -/
theorem store_shape (hp : 2 ^ 40 < p) {q : Array (ZMod p)} {L : List (Array (ZMod p))}
    (h : Tree q L) (h0 : q[0]! = (MEMORY_STORE_OP : ZMod p)) (hleaf : ∀ ℓ ∈ L, LeafMsg ℓ)
    (hnd : WriteKeys L) :
    L = [q] ∨ ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ ∀ ℓ ∈ L,
      (ℓ[0]! = (MEMORY_STORE_OP : ZMod p) ∧ ℓ[2]! = q[2]! + (d : ZMod p)) ∨
      (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ (ℓ[2]! = q[2]! ∨ (d = 2 ∧ ℓ[2]! = q[2]! + 1))) := by
  have hp2 : 2 < p := by omega
  cases h with
  | leaf m => exact .inl rfl
  | node o ho C hC hres =>
    right
    -- a written word, through at most one more op
    have single (Lr Lw : List (Array (ZMod p))) (u : Array (ZMod p))
        (hLr : ∀ ℓ ∈ Lr, ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ ℓ[2]! = (MemOp.push o)[2]!)
        (hu0 : u[0]! = (MEMORY_STORE_OP : ZMod p)) (hu3 : u[3]! = 8)
        (hu2 : u[2]! = (MemOp.push o)[2]! + 1) (tu : Tree u Lw)
        (hl : ∀ ℓ ∈ Lw, LeafMsg ℓ) (hn : WriteKeys Lw) :
        ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ ∀ ℓ ∈ Lr ++ Lw,
          (ℓ[0]! = (MEMORY_STORE_OP : ZMod p) ∧ ℓ[2]! = (MemOp.push o)[2]! + (d : ZMod p)) ∨
          (ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∧ (ℓ[2]! = (MemOp.push o)[2]! ∨
            (d = 2 ∧ ℓ[2]! = (MemOp.push o)[2]! + 1))) := by
      rcases word_shape hp tu hu0 hu3 hl hn with rfl | hw
      · refine ⟨1, .inl rfl, fun ℓ hℓ => ?_⟩
        rcases List.mem_append.1 hℓ with hℓ | hℓ
        · exact .inr ⟨(hLr ℓ hℓ).1, .inl (hLr ℓ hℓ).2⟩
        · simp only [List.mem_singleton] at hℓ; subst hℓ
          exact .inl ⟨hu0, by rw [hu2]; simp⟩
      · refine ⟨2, .inr rfl, fun ℓ hℓ => ?_⟩
        rcases List.mem_append.1 hℓ with hℓ | hℓ
        · exact .inr ⟨(hLr ℓ hℓ).1, .inl (hLr ℓ hℓ).2⟩
        · rcases hw ℓ hℓ with ⟨e0, e2⟩ | ⟨e0, e2⟩
          · exact .inl ⟨e0, by rw [e2, hu2]; push_cast; ring⟩
          · exact .inr ⟨e0, .inr ⟨rfl, by rw [e2, hu2]⟩⟩
    cases o with
    | align op =>
      obtain ⟨g0, g1, g2, g3, -, -⟩ := AlignOp.msg_get op
      simp only [MemOp.push] at h0 hleaf hnd ⊢
      rw [g0] at h0
      have hw : op.write = true := (AlignOp.opCode_store hp2).1 h0
      simp only [MemOp.pulls, AlignOp.wordMsgs, hw, ↓reduceIte] at hC
      by_cases h2 : op.twoWords
      · simp only [h2, ↓reduceIte] at hC
        obtain ⟨Lr1, Lw1, Lw2, Lr2, rfl⟩ := children_four hC
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hleaf hnd ⊢
        have t1 := hres _ (List.mem_cons_self ..)
        have t2 := hres _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have t3 := hres _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have t4 := hres _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        simp only at t1 t2 t3 t4
        obtain ⟨rfl, rfl⟩ := pair_absurd hp _ _ _ Lw1 Lw2 le_rfl t2 t3
          (by simp [AlignOp.opCode]) (by simp [AlignOp.opCode]) (by simp) (by simp)
          (by simp; ring) (by simp) (fun ℓ hℓ => hleaf ℓ (by simp at hℓ ⊢; tauto))
          (hnd.sublist ((by
            have := (List.infix_append Lr1 (Lw1 ++ Lw2) (Lr2)).sublist
            simpa only [List.append_assoc] using this)))
        have l1 := load_shape hp t1 (by simp [AlignOp.opCode]) fun ℓ hℓ => hleaf ℓ (by simp [hℓ])
        have l2 := load_shape hp t4 (by simp [AlignOp.opCode]) fun ℓ hℓ => hleaf ℓ (by simp [hℓ])
        refine ⟨1, .inl rfl, fun ℓ hℓ => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hℓ
        rcases hℓ with hℓ | rfl | rfl | hℓ
        · exact .inr ⟨(l1 ℓ hℓ).1, .inl (by rw [(l1 ℓ hℓ).2, g2]; simp)⟩
        · exact .inl ⟨by simp [AlignOp.opCode], by simp [g2]⟩
        · exact .inl ⟨by simp [AlignOp.opCode], by simp [g2]⟩
        · exact .inr ⟨(l2 ℓ hℓ).1, .inl (by rw [(l2 ℓ hℓ).2, g2]; simp)⟩
      · simp only [h2, ↓reduceIte] at hC
        obtain ⟨Lr1, Lw1, rfl⟩ := children_two hC
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hleaf hnd ⊢
        have t1 := hres _ (List.mem_cons_self ..)
        have t2 := hres _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only at t1 t2
        have l1 := load_shape hp t1 (by simp [AlignOp.opCode]) fun ℓ hℓ => hleaf ℓ (by simp [hℓ])
        exact single Lr1 Lw1 _ (fun ℓ hℓ => ⟨(l1 ℓ hℓ).1, by
            rw [(l1 ℓ hℓ).2]; simp [MemOp.push, g2]⟩)
          (by simp [AlignOp.opCode]) (by simp) (by simp [MemOp.push, g2]) t2
          (fun ℓ hℓ => hleaf ℓ (List.mem_append_right _ hℓ))
          (hnd.sublist ((List.sublist_append_right _ _)))
    | byte op =>
      obtain ⟨g0, g1, g2, g3, -⟩ := ByteOp.msg_get op
      simp only [MemOp.push] at h0 hleaf hnd ⊢
      rw [g0] at h0
      have hw : op.write = true := (ByteOp.opCode_store hp2).1 h0
      simp only [MemOp.pulls, ByteOp.wordMsgs, hw, ↓reduceIte] at hC
      obtain ⟨Lr, Lw, rfl⟩ := children_two hC
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hleaf hnd ⊢
      have t1 := hres _ (List.mem_cons_self ..)
      have t2 := hres _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at t1 t2
      have l1 := load_shape hp t1 (by simp [ByteOp.opCode]) fun ℓ hℓ => hleaf ℓ (by simp [hℓ])
      exact single Lr Lw _ (fun ℓ hℓ => ⟨(l1 ℓ hℓ).1, by
          rw [(l1 ℓ hℓ).2]; simp [MemOp.push, g2]⟩)
        (by simp [ByteOp.opCode]) (by simp) (by simp [MemOp.push, g2]) t2
        (fun ℓ hℓ => hleaf ℓ (List.mem_append_right _ hℓ))
        (hnd.sublist ((List.sublist_append_right _ _)))

end

/-! ## The Operations of a Tree -/

variable [Fact p.Prime] in
/-- **Where the bytes of an access are**, whatever their values. A tree resolves an access of 1, 2,
4 or 8 bytes, each of which is a byte of one of its leaves, at the same address; each byte of a
write, of a leaf that writes. -/
theorem Tree.covers (hp : 2 ^ 40 < p) {q : Array (ZMod p)} {L : List (Array (ZMod p))}
    (h : Tree q L) : (∀ ℓ ∈ L, LeafMsg ℓ) →
    ∃ w : ℕ, (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) ∧ q[3]! = (w : ZMod p) ∧
      ∀ j < w, ∃ ℓ ∈ L, ∃ i : ℕ, i < 8 ∧ q[1]! + (j : ZMod p) = ℓ[1]! + (i : ZMod p) ∧
        (q[0]! = (MEMORY_STORE_OP : ZMod p) → ℓ[0]! = (MEMORY_STORE_OP : ZMod p)) := by
  have hp2 : 2 < p := by omega
  induction h with
  | leaf m =>
    intro hleaf
    obtain ⟨-, -, h8, -⟩ := hleaf m (by simp)
    exact ⟨8, by omega, by simpa using h8, fun j hj => ⟨m, by simp, j, hj, rfl, id⟩⟩
  | node o ho C hC hres ih =>
    intro hleaf
    have sub (x : Array (ZMod p) × List (Array (ZMod p))) (hx : x ∈ C) :
        ∀ ℓ ∈ x.2, ℓ ∈ C.flatMap Prod.snd := fun ℓ hℓ => List.mem_flatMap.2 ⟨x, hx, hℓ⟩
    -- a byte of a word the op pulls is a byte of a leaf, at the same address; of a written word,
    -- of a leaf that writes
    have word (u : Array (ZMod p)) (hu : u ∈ C.map Prod.fst) (a : ZMod p) (hu1 : u[1]! = a * 8)
        (hu3 : u[3]! = 8) (k : ℕ) (hk : k < 8) :
        ∃ ℓ ∈ C.flatMap Prod.snd, ∃ i : ℕ, i < 8 ∧ a * 8 + (k : ZMod p) = ℓ[1]! + (i : ZMod p) ∧
          (u[0]! = (MEMORY_STORE_OP : ZMod p) → ℓ[0]! = (MEMORY_STORE_OP : ZMod p)) := by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      obtain ⟨w1, hw1, e1, hb1⟩ := ih x hx fun ℓ hℓ => hleaf ℓ (sub x hx ℓ hℓ)
      have e8 : w1 = 8 := by
        rw [hu3] at e1
        exact (natCast_inj (p := p) (m := 8) (n := w1) (by omega) (by omega)
          (by exact_mod_cast e1)).symm
      obtain ⟨ℓ, hℓ, i, hi, ea, es⟩ := hb1 k (by omega)
      exact ⟨ℓ, sub x hx ℓ hℓ, i, hi, by rw [← ea, hu1]; norm_num, es⟩
    have hne : (MEMORY_LOAD_OP : ZMod p) ≠ MEMORY_STORE_OP := load_ne_store hp2
    cases o with
    | align op =>
      have hv : op.Valid := ho
      obtain ⟨g0, g1, -, g3, -⟩ := AlignOp.msg_get op
      simp only [MemOp.push, MemOp.pulls] at hC ⊢
      refine ⟨op.width, hv.width, g3, fun j hj => ?_⟩
      rw [g1, g0]
      have hreach := hv.reach
      have hoff := hv.offset
      -- the word of the byte: the first, or else the second
      have pick (wr : Bool) (s : ZMod p) (V1 V2 : ℕ)
          (h1 : AlignOp.wordMsg wr op.addr s V1 ∈ C.map Prod.fst)
          (h2 : op.twoWords → AlignOp.wordMsg wr (op.addr + 1) s V2 ∈ C.map Prod.fst) :
          ∃ ℓ ∈ C.flatMap Prod.snd, ∃ i : ℕ, i < 8 ∧
            op.addr * 8 + (op.offset : ZMod p) + (j : ZMod p) = ℓ[1]! + (i : ZMod p) ∧
            (AlignOp.opCode wr = (MEMORY_STORE_OP : ZMod p) →
              ℓ[0]! = (MEMORY_STORE_OP : ZMod p)) := by
        by_cases h8 : op.offset + j < 8
        · obtain ⟨ℓ, hℓ, i, hi, ea, es⟩ := word _ h1 op.addr (AlignOp.wordMsg_get _ _ _ _).2.1
            (AlignOp.wordMsg_get _ _ _ _).2.2.2 (op.offset + j) h8
          refine ⟨ℓ, hℓ, i, hi, by rw [← ea]; push_cast; ring, fun h => es ?_⟩
          rw [(AlignOp.wordMsg_get _ _ _ _).1]; exact h
        · have htw : op.twoWords := by unfold AlignOp.twoWords; omega
          obtain ⟨ℓ, hℓ, i, hi, ea, es⟩ := word _ (h2 htw) (op.addr + 1)
            (AlignOp.wordMsg_get _ _ _ _).2.1 (AlignOp.wordMsg_get _ _ _ _).2.2.2
            (op.offset + j - 8) (by omega)
          refine ⟨ℓ, hℓ, i, hi, ?_, fun h => es ?_⟩
          · rw [← ea, Nat.cast_sub (by omega)]; push_cast; ring
          · rw [(AlignOp.wordMsg_get _ _ _ _).1]; exact h
      cases hw : op.write
      · -- a read: the words it reads; no byte of a leaf need be written
        obtain ⟨ℓ, hℓ, i, hi, ea, -⟩ := pick false op.step (op.before % 2 ^ 64)
          (op.before / 2 ^ 64) (by rw [hC]; simp only [AlignOp.wordMsgs, hw]; split_ifs <;> simp)
          (fun htw => by rw [hC]; simp [AlignOp.wordMsgs, hw, htw])
        refine ⟨ℓ, hℓ, i, hi, ea, fun h => absurd ?_ hne⟩
        simpa [AlignOp.opCode] using h
      · -- a write: the words it writes
        obtain ⟨ℓ, hℓ, i, hi, ea, es⟩ := pick true (op.step + 1) (op.after % 2 ^ 64)
          (op.after / 2 ^ 64) (by rw [hC]; simp only [AlignOp.wordMsgs, hw]; split_ifs <;> simp)
          (fun htw => by rw [hC]; simp [AlignOp.wordMsgs, hw, htw])
        exact ⟨ℓ, hℓ, i, hi, ea, fun _ => es (by simp [AlignOp.opCode])⟩
    | byte op =>
      have hv : op.Valid := ho
      obtain ⟨g0, g1, -, g3, -⟩ := ByteOp.msg_get op
      simp only [MemOp.push, MemOp.pulls] at hC ⊢
      refine ⟨1, by omega, by rw [g3]; simp, fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      rw [g1, g0]
      have hoff := hv.offset
      cases hw : op.write
      · -- a read: the word it reads
        obtain ⟨ℓ, hℓ, i, hi, ea, -⟩ := word _ (by rw [hC]; simp [ByteOp.wordMsgs, hw]) op.addr
          (ByteOp.wordMsg_get false op.addr op.step op.before).2.1
          (ByteOp.wordMsg_get false op.addr op.step op.before).2.2.2.1 op.offset hoff
        refine ⟨ℓ, hℓ, i, hi, by rw [← ea]; simp, fun h => absurd ?_ hne⟩
        simpa [ByteOp.opCode] using h
      · -- a write: the word it writes
        obtain ⟨ℓ, hℓ, i, hi, ea, es⟩ := word _ (by rw [hC]; simp [ByteOp.wordMsgs, hw]) op.addr
          (ByteOp.wordMsg_get true op.addr (op.step + 1) op.after).2.1
          (ByteOp.wordMsg_get true op.addr (op.step + 1) op.after).2.2.2.1 op.offset hoff
        exact ⟨ℓ, hℓ, i, hi, by rw [← ea]; simp, fun _ => es (by simp [ByteOp.opCode])⟩

/-- An op pushes a load or a store. -/
lemma MemOp.push_op (o : MemOp p) :
    (o.push)[0]! = (MEMORY_LOAD_OP : ZMod p) ∨ (o.push)[0]! = (MEMORY_STORE_OP : ZMod p) := by
  cases o with
  | align op =>
    simp only [MemOp.push, (AlignOp.msg_get op).1, AlignOp.opCode]
    split_ifs <;> simp
  | byte op =>
    simp only [MemOp.push, (ByteOp.msg_get op).1, ByteOp.opCode]
    split_ifs <;> simp

/-- An op pulls loads and stores. -/
lemma MemOp.pulls_op (o : MemOp p) :
    ∀ m ∈ o.pulls, m[0]! = (MEMORY_LOAD_OP : ZMod p) ∨ m[0]! = (MEMORY_STORE_OP : ZMod p) := by
  intro m hm
  cases o with
  | align op =>
    simp only [MemOp.pulls, AlignOp.wordMsgs] at hm
    split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with rfl | rfl | rfl | rfl <;> simp [AlignOp.opCode]
  | byte op =>
    simp only [MemOp.pulls, ByteOp.wordMsgs] at hm
    split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with rfl | rfl <;> simp [ByteOp.opCode]

/-- The leaves of a tree whose root is a load or a store are loads and stores. -/
lemma Tree.leaf_ops {q : Array (ZMod p)} {L : List (Array (ZMod p))} (h : Tree q L)
    (hq : q[0]! = (MEMORY_LOAD_OP : ZMod p) ∨ q[0]! = (MEMORY_STORE_OP : ZMod p)) :
    ∀ ℓ ∈ L, ℓ[0]! = (MEMORY_LOAD_OP : ZMod p) ∨ ℓ[0]! = (MEMORY_STORE_OP : ZMod p) := by
  induction h with
  | leaf m =>
    intro ℓ hℓ
    rw [List.mem_singleton.1 hℓ]; exact hq
  | node o _ C hC _ ih =>
    intro ℓ hℓ
    obtain ⟨x, hx, hℓx⟩ := List.mem_flatMap.1 hℓ
    exact ih x hx (MemOp.pulls_op o x.1 (hC ▸ List.mem_map_of_mem hx)) ℓ hℓx

/-- A tree whose root is neither a load nor a store is its root alone: no op pushes it. -/
lemma Tree.eq_leaf {q : Array (ZMod p)} {L : List (Array (ZMod p))} (h : Tree q L)
    (h1 : q[0]! ≠ (MEMORY_LOAD_OP : ZMod p)) (h2 : q[0]! ≠ (MEMORY_STORE_OP : ZMod p)) : L = [q] := by
  cases h with
  | leaf m => rfl
  | node o _ C _ _ => rcases MemOp.push_op o with h | h <;> contradiction

variable [Fact p.Prime] in
/-- **An aligned word is written by itself.** A store of 8 bytes at the byte address of a word
`8 k`, `k < 2³⁰`, resolved by a tree whose leaves are messages Mem may push, no two writes at the
same key, is a leaf: a MemAlign op would write it at a byte address `8 n + offset`, with the offset
between 1 and 7. -/
lemma aligned_store_leaf (hp : 2 ^ 40 < p) {q : Array (ZMod p)} {L : List (Array (ZMod p))}
    (h : Tree q L) (h0 : q[0]! = (MEMORY_STORE_OP : ZMod p)) (h3 : q[3]! = 8)
    (hleaf : ∀ ℓ ∈ L, LeafMsg ℓ) (hnd : WriteKeys L) {k : ℕ} (hk : k < 2 ^ 30)
    (h1 : q[1]! = 8 * (k : ZMod p)) : L = [q] := by
  rcases store8_cases hp h h0 h3 with hL | ⟨op, -, -, -, ho0, ho8, rfl, Lr1, Lw1, Lw2, Lr2, rfl,
    -, t2, t3, -⟩
  · exact hL
  · exfalso
    -- the two words the op writes are leaves, at a byte address `8 n`
    obtain ⟨rfl, -⟩ := pair_absurd hp _ _ _ Lw1 Lw2 le_rfl t2 t3 (by simp [AlignOp.opCode])
      (by simp [AlignOp.opCode]) (by simp) (by simp) (by simp; ring) (by simp)
      (fun ℓ hℓ => hleaf ℓ (by simp at hℓ ⊢; tauto)) (hnd.sublist (by simp))
    obtain ⟨-, -, -, n, hn, e⟩ := hleaf (AlignOp.wordMsg true op.addr (op.step + 1)
      (op.after % 2 ^ 64)) (by simp)
    rw [(AlignOp.wordMsg_get _ _ _ _).2.1] at e
    rw [(AlignOp.msg_get op).2.1, e] at h1
    -- so the store is at `8 n + offset`, not a multiple of 8
    have := natCast_inj (p := p) (m := 8 * n + op.offset) (n := 8 * k) (by omega) (by omega)
      (by push_cast; exact h1)
    omega

end Zisk

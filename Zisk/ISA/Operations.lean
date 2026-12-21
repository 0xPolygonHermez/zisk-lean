import Mathlib.Algebra.Field.ZMod
import PilLean.Utils.Bytes
import Zisk.ISA.Opcodes

/-!
# Operations

What each operation computes, what the flag it returns (`opResult`, `opFlag`),
and what `PUBOUT` says about the public outputs (`OpPublic`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

variable {p : ℕ}

/-! ## Values in Limbs

A 64-bit value is often given as two 32-bit limbs, as the public outputs are. A 32-bit result is
sign-extended to 64 bits. -/

/-- The number a pair of 32-bit limbs stands for. -/
def limbs (lo hi : ZMod p) : ℕ := lo.val + 2 ^ 32 * hi.val

/-- A 32-bit value sign-extended to 64 bits. -/
def sext32 (x : ℕ) : ℕ := if x < 2 ^ 31 then x else x + (2 ^ 64 - 2 ^ 32)

/-! ## Public Outputs -/

/-- The number of public outputs. -/
def NUM_PUBLIC_OUTPUTS : ℕ := 32

/-- The `i`-th public output. -/
def publicOutput (publics : ℕ → ZMod p) (i : ℕ) : ℕ := limbs (publics (2 * i)) (publics (2 * i + 1))

/-- What operation `op` on `a`, `b` says about the public outputs -/
def OpPublic (publics : ℕ → ZMod p) (op a b : ℕ) : Prop :=
  op = OP_PUBOUT → a < NUM_PUBLIC_OUTPUTS ∧ b = publicOutput publics a

/-- Operations other than `PUBOUT` say nothing about the public outputs. -/
lemma opPublic_of_ne {publics : ℕ → ZMod p} {op a b : ℕ} (h : op ≠ OP_PUBOUT) :
    OpPublic publics op a b :=
  fun h' => absurd h' h

/-! ## Comparisons, Additions and Bitwise Operations

The 64-bit operations, and the 32-bit variants. A variant reads the low 32 bits of its operands and sign-extends its
result, unless it is a comparison, whose result is 0 or 1. -/

/-- Reverses the bits of a byte: `x.reverse_bits()`. -/
def revByte (x : ℕ) : ℕ := ∑ j ∈ Finset.range 8, x / 2 ^ j % 2 * 2 ^ (7 - j)

/-- Reverses the bits of each of the `n` low bytes of `x`. -/
def brevBytes (n x : ℕ) : ℕ := ∑ k ∈ Finset.range n, revByte (x / 256 ^ k % 256) * 256 ^ k

/-- What binary operation `op` computes on `w`-bit values `a` and `b`. Signed operations read
their operands in two's complement (`toSignedW`). -/
def aluResult (w op a b : ℕ) : ℕ :=
  if op = OP_MINU then (if a < b then a else b)
  else if op = OP_MIN then (if toSignedW w a < toSignedW w b then a else b)
  else if op = OP_MAXU then (if b < a then a else b)
  else if op = OP_MAX then (if toSignedW w b < toSignedW w a then a else b)
  else if op = OP_LTU then (if a < b then 1 else 0)
  else if op = OP_LT then (if toSignedW w a < toSignedW w b then 1 else 0)
  else if op = OP_GT then (if toSignedW w b < toSignedW w a then 1 else 0)
  else if op = OP_EQ then (if a = b then 1 else 0)
  else if op = OP_ADD then (a + b) % 2 ^ w
  else if op = OP_SUB then (a + 2 ^ w - b) % 2 ^ w
  else if op = OP_LEU then (if a ≤ b then 1 else 0)
  else if op = OP_LE then (if toSignedW w a ≤ toSignedW w b then 1 else 0)
  else if op = OP_AND then a &&& b
  else if op = OP_OR then a ||| b
  else if op = OP_XOR then a ^^^ b
  else if op = OP_LT_ABS_NP then (if 2 ^ w - a < b then 1 else 0)
  else if op = OP_LT_ABS_PN then (if a < 2 ^ w - b then 1 else 0)
  else if op = OP_BREV8 then brevBytes (w / 8) b
  else if op = OP_ANDN then a &&& (b ^^^ (2 ^ w - 1))
  else if op = OP_ORN then a ||| (b ^^^ (2 ^ w - 1))
  else if op = OP_XNOR then (a ^^^ b) ^^^ (2 ^ w - 1)
  else if op = OP_SH1ADD then (a * 2 + b) % 2 ^ w
  else if op = OP_SH2ADD then (a * 4 + b) % 2 ^ w
  else if op = OP_SH3ADD then (a * 8 + b) % 2 ^ w
  else if op = OP_UNAL8 then (if (a ||| b) % 8 = 0 then 0 else 1)
  else 0

/-- The binary operations on 64-bit values. -/
def aluOps : List ℕ :=
  [OP_MINU, OP_MIN, OP_MAXU, OP_MAX, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_ADD, OP_SUB, OP_LEU, OP_LE,
    OP_AND, OP_OR, OP_XOR, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_BREV8, OP_ANDN, OP_ORN, OP_XNOR,
    OP_SH1ADD, OP_SH2ADD, OP_SH3ADD, OP_UNAL8]

/-- The binary operations with a 32-bit variant, by their 64-bit op codes. -/
def wBaseOps : List ℕ :=
  [OP_MINU, OP_MIN, OP_MAXU, OP_MAX, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_ADD, OP_SUB, OP_LEU, OP_LE]

/-- The 32-bit variants of the binary operations. -/
def wOps : List ℕ :=
  [OP_MINU_W, OP_MIN_W, OP_MAXU_W, OP_MAX_W, OP_LTU_W, OP_LT_W, OP_GT_W, OP_EQ_W, OP_ADD_W,
    OP_SUB_W, OP_LEU_W, OP_LE_W]

/-- The 64-bit operation of the 32-bit variant `op`. -/
def wBase (op : ℕ) : ℕ := op - 0x10

/-- The 32-bit variants are the operations of `wBaseOps`, each `0x10` above. -/
lemma wOps_eq_map : wOps = wBaseOps.map (· + 0x10) := by decide

/-- The 64-bit operation of the 32-bit variant of `op`, `0x10` above it, is `op`. -/
@[simp] lemma wBase_add (op : ℕ) : wBase (op + 0x10) = op := by simp [wBase]

/-- The 32-bit variant of an operation of `wBaseOps` is one of `wOps`. -/
lemma add_mem_wOps {op : ℕ} (h : op ∈ wBaseOps) : op + 0x10 ∈ wOps := by
  rw [wOps_eq_map]; exact List.mem_map_of_mem h

/-- The binary operations whose result is a comparison, 0 or 1, returned as their flag too. -/
def cmpOps : List ℕ :=
  [OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LEU, OP_LE, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_UNAL8]

/-- What the 32-bit variant of `op` computes. -/
def wResult (op a b : ℕ) : ℕ :=
  if op ∈ cmpOps then aluResult 32 op (a % 2 ^ 32) (b % 2 ^ 32)
  else sext32 (aluResult 32 op (a % 2 ^ 32) (b % 2 ^ 32))

/-! ## Shifts, Sign Extensions and Bit Manipulation

The shifts and the single-bit operations read the low 6 bits of `b` (5 for the 32-bit
shifts); the single-input operations read `b`. -/

/-- The low `n` bits of `x`, sign-extended to 64 bits. -/
def sextBits (n x : ℕ) : ℕ :=
  if x % 2 ^ n < 2 ^ (n - 1) then x % 2 ^ n else x % 2 ^ n + (2 ^ 64 - 2 ^ n)

/-- The arithmetic shift right of a `w`-bit value `x` by `s`: the logical one, with the top `s`
bits set if `x` is negative. -/
def sraBits (w x s : ℕ) : ℕ := x / 2 ^ s + if 2 ^ (w - 1) ≤ x then 2 ^ w - 2 ^ (w - s) else 0

/-- The rotation left of a `w`-bit value `x` by `s < w`. -/
def rolBits (w x s : ℕ) : ℕ := x * 2 ^ s % 2 ^ w + x / 2 ^ (w - s)

/-- The rotation right of a `w`-bit value `x` by `s < w`. -/
def rorBits (w x s : ℕ) : ℕ := x / 2 ^ s + x * 2 ^ (w - s) % 2 ^ w

/-- The number of zero bits of `x` below its lowest set bit, among its low `w` bits. -/
def trailingZeros (w x : ℕ) : ℕ := ((List.range w).takeWhile fun k => !x.testBit k).length

/-- The number of zero bits of `x` above its highest set bit, among its low `w` bits. -/
def leadingZeros (w x : ℕ) : ℕ := ((List.range w).reverse.takeWhile fun k => !x.testBit k).length

/-- The number of set bits among the low `w` bits of `x`. -/
def popCount (w x : ℕ) : ℕ := ((List.range w).filter fun k => x.testBit k).length

/-- The bytes of `x` in the opposite order, on 8 bytes. -/
def rev8 (x : ℕ) : ℕ := ∑ j ∈ Finset.range 8, x / 256 ^ j % 256 * 256 ^ (7 - j)

/-- Each byte of `x` made `0xFF` if it is not zero, on 8 bytes. -/
def orcBytes (x : ℕ) : ℕ := ∑ j ∈ Finset.range 8, (if x / 256 ^ j % 256 = 0 then 0 else 255) * 256 ^ j

/-- What a shift, sign extension or bit manipulation computes on 64-bit values. -/
def extResult (op a b : ℕ) : ℕ :=
  if op = OP_SLL then a * 2 ^ (b % 64) % 2 ^ 64
  else if op = OP_SRL then a / 2 ^ (b % 64)
  else if op = OP_SRA then sraBits 64 a (b % 64)
  else if op = OP_SLL_W then sext32 (a % 2 ^ 32 * 2 ^ (b % 32) % 2 ^ 32)
  else if op = OP_SRL_W then sext32 (a % 2 ^ 32 / 2 ^ (b % 32))
  else if op = OP_SRA_W then sext32 (sraBits 32 (a % 2 ^ 32) (b % 32))
  else if op = OP_SIGNEXTEND_B then sextBits 8 b
  else if op = OP_SIGNEXTEND_H then sextBits 16 b
  else if op = OP_SIGNEXTEND_W then sextBits 32 b
  else if op = OP_REV8 then rev8 b
  else if op = OP_PACK then a % 2 ^ 32 + b % 2 ^ 32 * 2 ^ 32
  else if op = OP_PACK_H then a % 2 ^ 8 + b % 2 ^ 8 * 2 ^ 8
  else if op = OP_PACK_W then sextBits 32 (a % 2 ^ 16 + b % 2 ^ 16 * 2 ^ 16)
  else if op = OP_ROL then rolBits 64 a (b % 64)
  else if op = OP_ROL_W then sext32 (rolBits 32 (a % 2 ^ 32) (b % 32))
  else if op = OP_ROR then rorBits 64 a (b % 64)
  else if op = OP_ROR_W then sext32 (rorBits 32 (a % 2 ^ 32) (b % 32))
  else if op = OP_CLZ then leadingZeros 64 b
  else if op = OP_CLZ_W then leadingZeros 32 b
  else if op = OP_CTZ then trailingZeros 64 b
  else if op = OP_CTZ_W then trailingZeros 32 b
  else if op = OP_CPOP then popCount 64 b
  else if op = OP_CPOP_W then popCount 32 b
  else if op = OP_ORC_B then orcBytes b
  else if op = OP_BCLR then (if a.testBit (b % 64) then a - 2 ^ (b % 64) else a)
  else if op = OP_BEXT then a / 2 ^ (b % 64) % 2
  else if op = OP_BINV then (if a.testBit (b % 64) then a - 2 ^ (b % 64) else a + 2 ^ (b % 64))
  else if op = OP_BSET then (if a.testBit (b % 64) then a else a + 2 ^ (b % 64))
  else (a % 2 ^ 32) * 2 ^ (b % 64) % 2 ^ 64

/-- The shifts, sign extensions and bit manipulations. -/
def extOps : List ℕ :=
  [OP_SLL, OP_SRL, OP_SRA, OP_SLL_W, OP_SRL_W, OP_SRA_W, OP_SIGNEXTEND_B, OP_SIGNEXTEND_H,
    OP_SIGNEXTEND_W, OP_REV8, OP_PACK, OP_PACK_H, OP_PACK_W, OP_ROL, OP_ROL_W, OP_ROR, OP_ROR_W,
    OP_CLZ, OP_CLZ_W, OP_CTZ, OP_CTZ_W, OP_CPOP, OP_CPOP_W, OP_ORC_B, OP_BCLR, OP_BEXT, OP_BINV,
    OP_BSET, OP_SLL_U_W]

/-! ## Multiplications and Divisions

`MUL_W` and the 32-bit divisions read
the low 32 bits of their operands and sign-extend their result. -/

/-! ### Multiplications -/

/-- The high 64 bits of a 128-bit integer, as an unsigned value: the integer shifted right by 64
bits, arithmetically, and taken modulo `2⁶⁴`. -/
def high64 (x : ℤ) : ℕ := (x / 2 ^ 64 % 2 ^ 64).toNat

/-- What multiplication `op` computes on 64-bit values. The low 64 bits of a product are the same,
signed or unsigned. -/
def mulResult (op a b : ℕ) : ℕ :=
  if op = OP_MULU then a * b % 2 ^ 64
  else if op = OP_MULUH then a * b / 2 ^ 64
  else if op = OP_MULSUH then high64 (toSigned64 a * b)
  else if op = OP_MUL then a * b % 2 ^ 64
  else if op = OP_MULH then high64 (toSigned64 a * toSigned64 b)
  else if op = OP_MUL_W then sext32 (a * b % 2 ^ 32)
  else 0

/-- The multiplications. -/
def mulOps : List ℕ := [OP_MULU, OP_MULUH, OP_MULSUH, OP_MUL, OP_MULH, OP_MUL_W]

/-! ### Divisions -/

/-- An integer as a `w`-bit unsigned number, in two's complement. -/
def toUnsignedW (w : ℕ) (x : ℤ) : ℕ := (x % 2 ^ w).toNat

/-- What division `op` computes on 64-bit values. Signed divisions
truncate (`Int.tdiv`, `Int.tmod`), so `MIN / -1` is `MIN` and `MIN % -1` is 0, wrapping around as
in two's complement. By zero, a quotient is all ones and a remainder the dividend. The 32-bit
variants divide the low 32 bits and sign-extend their result. -/
def divResult (op a b : ℕ) : ℕ :=
  if op = OP_DIVU then (if b = 0 then 2 ^ 64 - 1 else a / b)
  else if op = OP_REMU then (if b = 0 then a else a % b)
  else if op = OP_DIV then
    (if b = 0 then 2 ^ 64 - 1 else toUnsignedW 64 ((toSigned64 a).tdiv (toSigned64 b)))
  else if op = OP_REM then
    (if b = 0 then a else toUnsignedW 64 ((toSigned64 a).tmod (toSigned64 b)))
  else if op = OP_DIVU_W then
    (if b % 2 ^ 32 = 0 then 2 ^ 64 - 1 else sext32 (a % 2 ^ 32 / (b % 2 ^ 32)))
  else if op = OP_REMU_W then
    (if b % 2 ^ 32 = 0 then sext32 (a % 2 ^ 32) else sext32 (a % 2 ^ 32 % (b % 2 ^ 32)))
  else if op = OP_DIV_W then
    (if b % 2 ^ 32 = 0 then 2 ^ 64 - 1 else
      sext32 (toUnsignedW 32 ((toSignedW 32 (a % 2 ^ 32)).tdiv (toSignedW 32 (b % 2 ^ 32)))))
  else if op = OP_REM_W then
    (if b % 2 ^ 32 = 0 then sext32 (a % 2 ^ 32) else
      sext32 (toUnsignedW 32 ((toSignedW 32 (a % 2 ^ 32)).tmod (toSignedW 32 (b % 2 ^ 32)))))
  else 0

/-- The divisions. -/
def divOps : List ℕ :=
  [OP_DIVU, OP_REMU, OP_DIV, OP_REM, OP_DIVU_W, OP_REMU_W, OP_DIV_W, OP_REM_W]

/-- The flag of a division: 1 if it divides by zero, the low 32 bits of the divisor for the 32-bit
variants. -/
def divFlag (op b : ℕ) : ℕ :=
  if op = OP_DIVU ∨ op = OP_REMU ∨ op = OP_DIV ∨ op = OP_REM then (if b = 0 then 1 else 0)
  else if b % 2 ^ 32 = 0 then 1 else 0

/-! ## Every Supported Operation -/

/-- The external supported operations. -/
def supportedOps : List ℕ :=
  aluOps ++ wOps ++ [OP_PUBOUT] ++ mulOps ++ divOps ++ extOps

/-- The op codes ZisK reserves for internal operations. -/
def internalOps : List ℕ := [OP_GT, OP_GT_W, OP_LT_ABS_NP, OP_LT_ABS_PN]

/-- The operations an instruction may run. -/
def instructionOps : List ℕ := supportedOps.filter (· ∉ internalOps)

/-- An operation an instruction may run is supported. -/
lemma mem_supportedOps_of_instructionOps {op : ℕ} (h : op ∈ instructionOps) : op ∈ supportedOps :=
  (List.mem_filter.1 h).1

/-- What operation `op` computes on 64-bit values, for the supported operations. -/
def opResult (op a b : ℕ) : ℕ :=
  if op = OP_PUBOUT then b
  else if op ∈ aluOps then aluResult 64 op a b
  else if op ∈ wOps then wResult (wBase op) a b
  else if op ∈ divOps then divResult op a b
  else if op ∈ extOps then extResult op a b
  else mulResult op a b

/-- The flag operation `op` returns: its result for a comparison, or the 32-bit variant of one,
whether it divides by zero for a division, and 0 otherwise. -/
def opFlag (op a b : ℕ) : ℕ :=
  if op ∈ cmpOps ∨ (op ∈ wOps ∧ wBase op ∈ cmpOps) then opResult op a b
  else if op ∈ divOps then divFlag op b
  else 0

/-- On a multiplication, the operation computes `mulResult` and returns flag 0. -/
lemma opResult_of_mul {op a b : ℕ} (h : op ∈ mulOps) :
    opResult op a b = mulResult op a b ∧ opFlag op a b = 0 := by
  simp only [mulOps, List.mem_cons, List.not_mem_nil, or_false] at h
  have h1 : ¬ op = OP_PUBOUT := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2 : ¬ op ∈ aluOps := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h3 : ¬ op ∈ wOps := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h4 : ¬ (op ∈ cmpOps ∨ (op ∈ wOps ∧ wBase op ∈ cmpOps)) := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h5 : ¬ op ∈ divOps := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h6 : ¬ op ∈ extOps := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [opResult, opFlag, h1, h2, h3, (not_or.1 h4).1, false_and, or_false, h5, h6, ite_false, and_self]

/-- On a division, the operation computes `divResult` and returns `divFlag`. -/
lemma opResult_of_div {op a b : ℕ} (h : op ∈ divOps) :
    opResult op a b = divResult op a b ∧ opFlag op a b = divFlag op b := by
  have h' := h
  simp only [divOps, List.mem_cons, List.not_mem_nil, or_false] at h'
  have h1 : ¬ op = OP_PUBOUT := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2 : ¬ op ∈ aluOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h3 : ¬ op ∈ wOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h4 : ¬ (op ∈ cmpOps ∨ (op ∈ wOps ∧ wBase op ∈ cmpOps)) := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [opResult, opFlag, h1, h2, h3, (not_or.1 h4).1, false_and, or_false, h, ite_false, ite_true, and_self]

/-- On a shift, sign extension or bit manipulation, the operation computes `extResult` and returns flag 0. -/
lemma opResult_of_ext {op a b : ℕ} (h : op ∈ extOps) :
    opResult op a b = extResult op a b ∧ opFlag op a b = 0 := by
  have h' := h
  simp only [extOps, List.mem_cons, List.not_mem_nil, or_false] at h'
  have h1 : ¬ op = OP_PUBOUT := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide
  have h2 : ¬ op ∈ aluOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide
  have h3 : ¬ op ∈ wOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide
  have h4 : ¬ (op ∈ cmpOps ∨ (op ∈ wOps ∧ wBase op ∈ cmpOps)) := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide
  have h5 : ¬ op ∈ divOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide
  simp only [opResult, opFlag, h1, h2, h3, (not_or.1 h4).1, false_and, or_false, h5, h, ite_false, ite_true, and_self]

/-- On a 64-bit binary operation, the operation computes `aluResult 64`, and returns it as its
flag if it is a comparison. -/
lemma opResult_of_alu {op a b : ℕ} (h : op ∈ aluOps) :
    opResult op a b = aluResult 64 op a b ∧
      opFlag op a b = if op ∈ cmpOps then aluResult 64 op a b else 0 := by
  have h' := h
  simp only [aluOps, List.mem_cons, List.not_mem_nil, or_false] at h'
  have h1 : ¬ op = OP_PUBOUT := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h3 : ¬ (op ∈ wOps ∧ wBase op ∈ cmpOps) := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hd : ¬ op ∈ divOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have e : opResult op a b = aluResult 64 op a b := by simp only [opResult, h1, h, ite_false, ite_true]
  refine ⟨e, ?_⟩
  by_cases hc : op ∈ cmpOps <;> simp only [opFlag, h3, hc, hd, or_false, e, ite_true, ite_false]

/-- On the 32-bit variant of a binary operation, the operation computes `wResult`, and returns
it as its flag if it is a comparison. -/
lemma opResult_of_w {op a b : ℕ} (h : op ∈ wBaseOps) :
    opResult (op + 0x10) a b = wResult op a b ∧
      opFlag (op + 0x10) a b = if op ∈ cmpOps then wResult op a b else 0 := by
  have h' := h
  simp only [wBaseOps, List.mem_cons, List.not_mem_nil, or_false] at h'
  have h1 : ¬ op + 0x10 = OP_PUBOUT := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2 : ¬ op + 0x10 ∈ aluOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h4 : ¬ op + 0x10 ∈ cmpOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h3 : op + 0x10 ∈ wOps := add_mem_wOps h
  have e : opResult (op + 0x10) a b = wResult op a b := by
    simp only [opResult, h1, h2, ite_false, h3, ite_true, wBase_add]
  have hd : ¬ op + 0x10 ∈ divOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨e, ?_⟩
  by_cases hc : op ∈ cmpOps <;>
    simp only [opFlag, h4, hd, hc, false_or, wBase_add, e, h3, true_and, ite_true, ite_false]

/-- A comparison gives 0 or 1, at any width. -/
lemma aluResult_cmp_le_one {w op a b : ℕ} (h : op ∈ cmpOps) : aluResult w op a b ≤ 1 := by
  simp only [cmpOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [aluResult, ↓reduceIte] <;> split_ifs <;> omega

/-- The flag an operation returns is 0 or 1. -/
lemma opFlag_le_one (op a b : ℕ) : opFlag op a b ≤ 1 := by
  by_cases ha : op ∈ aluOps
  · rw [(opResult_of_alu (a := a) (b := b) ha).2]
    split_ifs with hc
    · exact aluResult_cmp_le_one hc
    · omega
  by_cases hw : op ∈ wOps
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (wOps_eq_map ▸ hw)
    rw [(opResult_of_w (a := a) (b := b) ho).2]
    split_ifs with hc
    · simp only [wResult, hc, ite_true]
      exact aluResult_cmp_le_one hc
    · omega
  by_cases hd : op ∈ divOps
  · rw [(opResult_of_div (a := a) (b := b) hd).2]
    unfold divFlag; split_ifs <;> omega
  have hc : op ∉ cmpOps := fun h => ha ((by decide : ∀ x ∈ cmpOps, x ∈ aluOps) op h)
  simp [opFlag, hc, hw, hd]

/-- The 64-bit comparisons, additions and bitwise operations are supported. -/
lemma mem_supportedOps_of_alu {op : ℕ} (h : op ∈ aluOps) : op ∈ supportedOps := by
  simp [supportedOps, h]

/-! ## 32-Bit Operations

The 32-bit operations, those whose name ends in `_w`, read only the low 32 bits of `a` and `b`. -/

/-- The operations ZisK marks `m32`: those whose name ends in `_w`. -/
def m32Ops : List ℕ :=
  wOps ++ [OP_SLL_W, OP_SRL_W, OP_SRA_W, OP_SIGNEXTEND_W, OP_PACK_W, OP_ROL_W, OP_ROR_W, OP_CLZ_W,
    OP_CTZ_W, OP_CPOP_W, OP_SLL_U_W, OP_MUL_W, OP_DIVU_W, OP_REMU_W, OP_DIV_W, OP_REM_W]

/-- A list cut where a predicate fails is the same for predicates that agree on it. -/
lemma takeWhile_congr {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.takeWhile f = l.takeWhile g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.takeWhile_cons, h x (List.mem_cons_self ..)]
    split
    · rw [takeWhile_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]
    · rfl

/-- The trailing zeros among the low `w` bits read only those bits. -/
lemma trailingZeros_mod (w x : ℕ) : trailingZeros w (x % 2 ^ w) = trailingZeros w x := by
  unfold trailingZeros
  rw [takeWhile_congr (g := fun k => !x.testBit k) fun k hk => by
    simp [Nat.testBit_mod_two_pow, List.mem_range.1 hk]]

/-- The leading zeros among the low `w` bits read only those bits. -/
lemma leadingZeros_mod (w x : ℕ) : leadingZeros w (x % 2 ^ w) = leadingZeros w x := by
  unfold leadingZeros
  rw [takeWhile_congr (g := fun k => !x.testBit k) fun k hk => by
    simp [Nat.testBit_mod_two_pow, List.mem_range.1 (List.mem_reverse.1 hk)]]

/-- The set bits among the low `w` bits read only those bits. -/
lemma popCount_mod (w x : ℕ) : popCount w (x % 2 ^ w) = popCount w x := by
  unfold popCount
  rw [List.filter_congr (q := fun k => x.testBit k) fun k hk => by
    simp [Nat.testBit_mod_two_pow, List.mem_range.1 hk]]

/-- **The 32-bit operations read the low halves.** On an operation marked `m32`, the result and
the flag are the same with the high 32 bits of `a` and `b` cleared. -/
lemma opResult_m32 {op : ℕ} (h : op ∈ m32Ops) (a b : ℕ) :
    opResult op (a % 2 ^ 32) (b % 2 ^ 32) = opResult op a b ∧
      opFlag op (a % 2 ^ 32) (b % 2 ^ 32) = opFlag op a b := by
  -- the facts the cases need, with `2³²` as simp writes it
  have m32 (x : ℕ) : x % 4294967296 % 32 = x % 32 := Nat.mod_mod_of_dvd x (by norm_num)
  have m64 (x : ℕ) : x % 4294967296 % 64 = x % 64 := Nat.mod_mod_of_dvd x (by norm_num)
  have m16 (x : ℕ) : x % 4294967296 % 65536 = x % 65536 := Nat.mod_mod_of_dvd x (by norm_num)
  have mul (x y : ℕ) : x % 4294967296 * (y % 4294967296) % 4294967296 = x * y % 4294967296 :=
    (Nat.mul_mod x y _).symm
  have sx (x : ℕ) : sextBits 32 (x % 4294967296) = sextBits 32 x := by simp [sextBits]
  have tz (x : ℕ) : trailingZeros 32 (x % 4294967296) = trailingZeros 32 x := trailingZeros_mod 32 x
  have lz (x : ℕ) : leadingZeros 32 (x % 4294967296) = leadingZeros 32 x := leadingZeros_mod 32 x
  have pc (x : ℕ) : popCount 32 (x % 4294967296) = popCount 32 x := popCount_mod 32 x
  simp only [m32Ops, wOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (h | h | h | h | h | h | h | h | h | h | h | h) |
      (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> subst h <;>
    simp (config := { decide := true }) [opResult, opFlag, wResult, extResult, mulResult,
      divResult, divFlag, wBase, m32, m64, m16, mul, sx, tz, lz, pc]

/-- Every supported op code fits in a byte. -/
lemma lt_of_mem_supportedOps {o : ℕ} (ho : o ∈ supportedOps) : o < 2 ^ 8 := by
  revert o
  decide

end Zisk

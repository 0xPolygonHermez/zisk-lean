import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity.Basic
import PilLean.Utils.ByteRuns
import Zisk.ISA.Opcodes

/-!
# Operations

What each operation computes (`opResult`) and what the flag it returns (`opFlag`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

/-! ## Sign Extension

A 32-bit result is sign-extended to 64 bits. -/

/-- A 32-bit value sign-extended to 64 bits. -/
def sext32 (x : ℕ) : ℕ := if x < 2 ^ 31 then x else x + (2 ^ 64 - 2 ^ 32)

/-! ## Public Outputs -/

/-- The number of public outputs. -/
def NUM_PUBLIC_OUTPUTS : ℕ := 32

/-- What operation `op` on `a`, `b` says about the public outputs `out`, 64-bit words. -/
def OpPublic (out : ℕ → ℕ) (op a b : ℕ) : Prop :=
  op = OP_PUBOUT → a < NUM_PUBLIC_OUTPUTS ∧ b = out a

/-- Operations other than `PUBOUT` say nothing about the public outputs. -/
lemma opPublic_of_ne {out : ℕ → ℕ} {op a b : ℕ} (h : op ≠ OP_PUBOUT) : OpPublic out op a b :=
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

/-! ## Every Result Is a Word

On 64-bit operands, every operation computes a 64-bit value: the machine's values stay words. -/

/-- A choice of two values below `n` is below `n`. -/
lemma ite_lt_of {c : Prop} [Decidable c] {x y n : ℕ} (hx : c → x < n) (hy : ¬ c → y < n) :
    (if c then x else y) < n := by
  split_ifs with h
  · exact hx h
  · exact hy h

/-- A sum of `n` bytes, the `k`-th weighted `256ᵏ`, is below `256ⁿ`. -/
lemma sum_bytes_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, f k < 256) :
    ∑ k ∈ Finset.range n, f k * 256 ^ k < 256 ^ n := by
  rw [← bytesN_eq_sum]; exact bytesN_lt h

/-- A byte with its bits reversed is a byte. -/
lemma revByte_lt (x : ℕ) : revByte x < 256 := by
  unfold revByte
  calc ∑ j ∈ Finset.range 8, x / 2 ^ j % 2 * 2 ^ (7 - j)
      ≤ ∑ j ∈ Finset.range 8, 1 * 2 ^ (7 - j) :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))
    _ < 256 := by simp [Finset.sum_range_succ]

/-- `n` bytes with their bits reversed are below `256ⁿ`. -/
lemma brevBytes_lt (n x : ℕ) : brevBytes n x < 256 ^ n :=
  sum_bytes_lt fun _ _ => revByte_lt _

/-- 8 bytes in the opposite order are below `2⁶⁴`. -/
lemma rev8_lt (x : ℕ) : rev8 x < 2 ^ 64 := by
  unfold rev8
  calc ∑ j ∈ Finset.range 8, x / 256 ^ j % 256 * 256 ^ (7 - j)
      ≤ ∑ j ∈ Finset.range 8, 255 * 256 ^ (7 - j) :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))
    _ < 2 ^ 64 := by simp [Finset.sum_range_succ]

/-- 8 bytes each made `0` or `0xFF` are below `2⁶⁴`. -/
lemma orcBytes_lt (x : ℕ) : orcBytes x < 2 ^ 64 :=
  (sum_bytes_lt fun _ _ => by split_ifs <;> norm_num).trans_le (by norm_num)

/-- A 32-bit value sign-extended is below `2⁶⁴`. -/
lemma sext32_lt {x : ℕ} (h : x < 2 ^ 32) : sext32 x < 2 ^ 64 := by
  unfold sext32; split_ifs <;> omega

/-- The low `n ≤ 64` bits of a number, sign-extended, are below `2⁶⁴`. -/
lemma sextBits_lt {n : ℕ} (hn : n ≤ 64) (x : ℕ) : sextBits n x < 2 ^ 64 := by
  have h1 : x % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
  have h2 : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hn
  unfold sextBits; split_ifs <;> omega

/-- An integer as a `w`-bit unsigned number is below `2ʷ`. -/
lemma toUnsignedW_lt (w : ℕ) (x : ℤ) : toUnsignedW w x < 2 ^ w := by
  have h0 := Int.emod_nonneg x (show (2 : ℤ) ^ w ≠ 0 by positivity)
  have h1 := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 ^ w by positivity)
  exact (Int.toNat_lt h0).2 (by exact_mod_cast h1)

/-- The high 64 bits of an integer, unsigned, are below `2⁶⁴`. -/
lemma high64_lt (x : ℤ) : high64 x < 2 ^ 64 := toUnsignedW_lt 64 (x / 2 ^ 64)

/-- An arithmetic shift right of a `w`-bit value, by at most `w`, is a `w`-bit value. -/
lemma sraBits_lt {w x s : ℕ} (hx : x < 2 ^ w) (hs : s ≤ w) : sraBits w x s < 2 ^ w := by
  have h1 : x / 2 ^ s < 2 ^ (w - s) :=
    Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' hs]; exact hx)
  have h2 : 2 ^ (w - s) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold sraBits; split_ifs <;> omega

/-- Of a `w`-bit value `x`, the bits below `t` moved up by `s`, with `t + s = w`, plus the bits
above, moved down: a `w`-bit value. -/
lemma rot_lt {x s t : ℕ} (hx : x < 2 ^ t * 2 ^ s) :
    x % 2 ^ t * 2 ^ s + x / 2 ^ t < 2 ^ t * 2 ^ s := by
  have h1 : x % 2 ^ t + 1 ≤ 2 ^ t := Nat.mod_lt _ (by positivity)
  have h2 : x / 2 ^ t < 2 ^ s := Nat.div_lt_of_lt_mul hx
  have h3 := Nat.mul_le_mul_right (2 ^ s) h1
  rw [Nat.add_mul, one_mul] at h3
  omega

/-- A rotation left of a `w`-bit value is a `w`-bit value. -/
lemma rolBits_lt {w x s : ℕ} (hx : x < 2 ^ w) (hs : s ≤ w) : rolBits w x s < 2 ^ w := by
  have e : (2 : ℕ) ^ w = 2 ^ (w - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
  unfold rolBits
  rw [e] at hx ⊢
  rw [Nat.mul_mod_mul_right]
  exact rot_lt hx

/-- A rotation right of a `w`-bit value is a `w`-bit value. -/
lemma rorBits_lt {w x s : ℕ} (hx : x < 2 ^ w) (hs : s ≤ w) : rorBits w x s < 2 ^ w := by
  have e : (2 : ℕ) ^ w = 2 ^ s * 2 ^ (w - s) := by rw [← pow_add, Nat.add_sub_cancel' hs]
  unfold rorBits
  rw [e] at hx ⊢
  rw [Nat.mul_mod_mul_right, Nat.add_comm]
  exact rot_lt hx

/-- Setting a clear bit `k < 64` of a 64-bit value gives a 64-bit value. -/
lemma add_two_pow_lt {a k : ℕ} (ha : a < 2 ^ 64) (hk : k < 64) (hbit : a.testBit k = false) :
    a + 2 ^ k < 2 ^ 64 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hbit
  have hb : a / 2 ^ k % 2 = 0 := by omega
  -- the bits of `a` up to `k`: those below `k`, bit `k` clear
  have hlow : a % 2 ^ (k + 1) < 2 ^ k := by
    rw [Nat.mod_pow_succ, hb, mul_zero, add_zero]; exact Nat.mod_lt _ (by positivity)
  have e64 : (2 : ℕ) ^ 64 = 2 ^ (63 - k) * 2 ^ (k + 1) := by rw [← pow_add]; congr 1; omega
  have hsplit := Nat.div_add_mod a (2 ^ (k + 1))
  have hm : a / 2 ^ (k + 1) < 2 ^ (63 - k) :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← e64]; exact ha)
  have h3 := Nat.mul_le_mul_right (2 ^ (k + 1)) (show a / 2 ^ (k + 1) + 1 ≤ 2 ^ (63 - k) by omega)
  rw [Nat.add_mul, one_mul, ← e64] at h3
  have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  rw [Nat.mul_comm] at hsplit
  omega

/-- The number of leading zeros among `w` bits is at most `w`. -/
lemma leadingZeros_le (w x : ℕ) : leadingZeros w x ≤ w :=
  (List.takeWhile_sublist _).length_le.trans (by simp)

/-- The number of trailing zeros among `w` bits is at most `w`. -/
lemma trailingZeros_le (w x : ℕ) : trailingZeros w x ≤ w :=
  (List.takeWhile_sublist _).length_le.trans (by simp)

/-- The number of set bits among `w` bits is at most `w`. -/
lemma popCount_le (w x : ℕ) : popCount w x ≤ w :=
  (List.filter_sublist).length_le.trans (by simp)

/-- What a binary operation computes on `w`-bit values is a `w`-bit value. -/
lemma aluResult_lt {w op a b : ℕ} (hw : 1 ≤ w) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    aluResult w op a b < 2 ^ w := by
  have h2 : 2 ≤ 2 ^ w := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hw
  have hm : 2 ^ w - 1 < 2 ^ w := by omega
  have hpos : 0 < 2 ^ w := by positivity
  have hbrev : brevBytes (w / 8) b < 2 ^ w := (brevBytes_lt _ _).trans_le (by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le w 8))
  -- the results reduced modulo `2ʷ`, and the bitwise ones
  have := Nat.mod_lt (a + b) hpos
  have := Nat.mod_lt (a + 2 ^ w - b) hpos
  have := Nat.mod_lt (a * 2 + b) hpos
  have := Nat.mod_lt (a * 4 + b) hpos
  have := Nat.mod_lt (a * 8 + b) hpos
  have := Nat.and_lt_two_pow a hb
  have := Nat.or_lt_two_pow ha hb
  have := Nat.xor_lt_two_pow ha hb
  have := Nat.and_lt_two_pow a (Nat.xor_lt_two_pow hb hm)
  have := Nat.or_lt_two_pow ha (Nat.xor_lt_two_pow hb hm)
  have := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ha hb) hm
  unfold aluResult
  repeat' with_reducible refine ite_lt_of (fun _ => ?_) (fun _ => ?_)
  all_goals omega

/-- What a 32-bit variant computes is a 64-bit value. -/
lemma wResult_lt (op a b : ℕ) : wResult op a b < 2 ^ 64 := by
  have h := aluResult_lt (w := 32) (op := op) (a := a % 2 ^ 32) (b := b % 2 ^ 32) (by norm_num)
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  unfold wResult
  split_ifs
  · omega
  · exact sext32_lt h

/-- What a division computes on a 64-bit dividend is a 64-bit value. -/
lemma divResult_lt {op a : ℕ} (b : ℕ) (ha : a < 2 ^ 64) : divResult op a b < 2 ^ 64 := by
  have ha32 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  -- the quotients and remainders, and their 32-bit variants sign-extended
  have := Nat.div_le_self a b
  have := Nat.mod_le a b
  have := toUnsignedW_lt 64 ((toSigned64 a).tdiv (toSigned64 b))
  have := toUnsignedW_lt 64 ((toSigned64 a).tmod (toSigned64 b))
  have := sext32_lt ha32
  have := sext32_lt (lt_of_le_of_lt (Nat.div_le_self _ (b % 2 ^ 32)) ha32)
  have := sext32_lt (lt_of_le_of_lt (Nat.mod_le _ (b % 2 ^ 32)) ha32)
  have := sext32_lt
    (toUnsignedW_lt 32 ((toSignedW 32 (a % 2 ^ 32)).tdiv (toSignedW 32 (b % 2 ^ 32))))
  have := sext32_lt
    (toUnsignedW_lt 32 ((toSignedW 32 (a % 2 ^ 32)).tmod (toSignedW 32 (b % 2 ^ 32))))
  unfold divResult
  repeat' with_reducible refine ite_lt_of (fun _ => ?_) (fun _ => ?_)
  all_goals omega

/-- What a multiplication computes on 64-bit values is a 64-bit value. -/
lemma mulResult_lt {op a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    mulResult op a b < 2 ^ 64 := by
  have := Nat.mod_lt (a * b) (show 0 < 2 ^ 64 by norm_num)
  have := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb)
  have := high64_lt (toSigned64 a * b)
  have := high64_lt (toSigned64 a * toSigned64 b)
  have := sext32_lt (Nat.mod_lt (a * b) (show 0 < 2 ^ 32 by norm_num))
  unfold mulResult
  repeat' with_reducible refine ite_lt_of (fun _ => ?_) (fun _ => ?_)
  all_goals omega

/-- What a shift, sign extension or bit manipulation computes on a 64-bit `a` is a 64-bit value. -/
lemma extResult_lt {op a : ℕ} (b : ℕ) (ha : a < 2 ^ 64) : extResult op a b < 2 ^ 64 := by
  have ha32 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hs64 : b % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hs32 : b % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hset : a.testBit (b % 64) = false → a + 2 ^ (b % 64) < 2 ^ 64 := add_two_pow_lt ha hs64
  -- the shifts
  have := Nat.mod_lt (a * 2 ^ (b % 64)) (show 0 < 2 ^ 64 by norm_num)
  have := Nat.div_le_self a (2 ^ (b % 64))
  have := sraBits_lt ha hs64.le
  have := sext32_lt (Nat.mod_lt (a % 2 ^ 32 * 2 ^ (b % 32)) (show 0 < 2 ^ 32 by norm_num))
  have := sext32_lt (lt_of_le_of_lt (Nat.div_le_self _ (2 ^ (b % 32))) ha32)
  have := sext32_lt (sraBits_lt ha32 hs32.le)
  have := Nat.mod_lt (a % 2 ^ 32 * 2 ^ (b % 64)) (show 0 < 2 ^ 64 by norm_num)
  -- the sign extensions and the packs
  have := sextBits_lt (n := 8) (by norm_num) b
  have := sextBits_lt (n := 16) (by norm_num) b
  have := sextBits_lt (n := 32) (by norm_num) b
  have := sextBits_lt (n := 32) (by norm_num) (a % 2 ^ 16 + b % 2 ^ 16 * 2 ^ 16)
  -- the rotations
  have := rolBits_lt ha hs64.le
  have := rorBits_lt ha hs64.le
  have := sext32_lt (rolBits_lt ha32 hs32.le)
  have := sext32_lt (rorBits_lt ha32 hs32.le)
  -- the bit manipulations
  have := rev8_lt b
  have := orcBytes_lt b
  have := leadingZeros_le 64 b
  have := leadingZeros_le 32 b
  have := trailingZeros_le 64 b
  have := trailingZeros_le 32 b
  have := popCount_le 64 b
  have := popCount_le 32 b
  have := Nat.sub_le a (2 ^ (b % 64))
  unfold extResult
  repeat' with_reducible refine ite_lt_of (fun h => ?_) (fun h => ?_)
  all_goals first
    | omega
    | exact hset (by simpa using h)

/-- **What an operation computes on 64-bit values is a 64-bit value**, whatever the operation. -/
theorem opResult_lt (op : ℕ) {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    opResult op a b < 2 ^ 64 := by
  unfold opResult
  split_ifs
  · exact hb
  · exact aluResult_lt (by norm_num) ha hb
  · exact wResult_lt _ _ _
  · exact divResult_lt _ ha
  · exact extResult_lt _ ha
  · exact mulResult_lt ha hb

end Zisk

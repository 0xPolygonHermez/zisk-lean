import Mathlib.Data.Nat.Bitwise
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import Zisk.OperationBus
import PilLean.Utils.Bytes
import PilLean.Utils.ByteRuns
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ClearExcept
import PilLean.Utils.ZMod

/-!
# The Binary Table

The table of byte operations that the Binary AIR looks up, with rows `[POS_IND, OP, A, B, CIN, C, FLAGS]`.

`rowOut` transcribes its generator, operation by operation, and `TableRow` says which rows there
are: for each operation, every byte `A` and `B`, at the positions (`PosOk`), input carries
(`maxCin`) and values of `result_is_a` (`maxR`) that its fixed columns give it.

Position 3 marks the last byte of a 32-bit operation, byte 3 of Binary's lookups in 32-bit mode.
Only the operations with a 32-bit variant (`wBaseOps`) have rows there, the same as at the last byte
(`lastPos`), so Binary can only prove the 32-bit variant of those.

## Differences from ZisK

Neither changes the set of rows:

* The rows are laid out in their own order, on `2²⁸` rows: 32 blocks of `2²³`, one per operation
  (the last blocks repeat the first operation), indexed by `A`, `B`, a position, a carry and a
  value of `result_is_a`, each clamped to the operation's largest, the fourth position being 3 for
  the operations with a 32-bit variant.
* The complement of a byte is written `255 - a` where the generator writes `a ^ 0xFF`, the same on
  bytes (`xor_255`), and `(a << s) & 0xFF`, `a >> (8 - s)` are written with `·` and `/`.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

/-- The table's sign extension with zeros: not a ZisK operation, but the high bytes of a 32-bit
one. -/
@[opcodes] def OP_SEXT_00 : ℕ := 0x200

/-- The table's sign extension with ones. -/
@[opcodes] def OP_SEXT_FF : ℕ := 0x201

/-- The operations of the table, in ZisK's order. -/
def tableOps : List ℕ :=
  [OP_MINU, OP_MIN, OP_MAXU, OP_MAX, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_LTU, OP_LT, OP_GT, OP_EQ,
    OP_ADD, OP_SUB, OP_LEU, OP_LE, OP_AND, OP_OR, OP_XOR, OP_SEXT_00, OP_SEXT_FF, OP_ANDN, OP_ORN,
    OP_XNOR, OP_BREV8, OP_SH1ADD, OP_SH2ADD, OP_SH3ADD, OP_UNAL8]

/-- `use_first_byte` of an operation: 1 for the comparisons of absolute values, whose first byte
starts their chain differently, 0 for the others. -/
def usesFirstByte (op : ℕ) : ℕ := if op = OP_LT_ABS_NP ∨ op = OP_LT_ABS_PN then 1 else 0

/-- Whether `op` is one of `MINU`, `MIN`, `MAXU`, `MAX`, whose result is one of the operands. -/
def isMinMax (op : ℕ) : Prop := op = OP_MINU ∨ op = OP_MIN ∨ op = OP_MAXU ∨ op = OP_MAX

/-- Whether an operation is one of `MINU`, `MIN`, `MAXU`, `MAX` is decidable. -/
instance (op : ℕ) : Decidable (isMinMax op) := by unfold isMinMax; infer_instance

/-- Whether `op` is one of the sign extensions. -/
def isSext (op : ℕ) : Prop := op = OP_SEXT_00 ∨ op = OP_SEXT_FF

/-- Whether an operation is a sign extension is decidable. -/
instance (op : ℕ) : Decidable (isSext op) := by unfold isSext; infer_instance

/-- The largest position indicator of an operation's rows: 0 for the sign extensions, 2 (the first
byte) for those that use the first byte, 1 (the last byte) for the others. -/
def maxPos (op : ℕ) : ℕ := if isSext op then 0 else 1 + usesFirstByte op

/-- The position a row's output is read at: 3, the last byte of a 32-bit operation, is the last
byte, 1, as the generator's `plast` says. -/
def lastPos (pos : ℕ) : ℕ := if pos = 3 then 1 else pos

/-- The positions an operation has rows at: up to `maxPos`, and 3 for the operations with a 32-bit
variant. -/
def PosOk (op pos : ℕ) : Prop := pos ≤ maxPos op ∨ (pos = 3 ∧ op ∈ wBaseOps)

/-- The largest input carry of an operation's rows. -/
def maxCin (op : ℕ) : ℕ :=
  if op = OP_LT_ABS_NP then 3
  else if op = OP_SH1ADD ∨ op = OP_UNAL8 then 2
  else if op = OP_SH2ADD then 4
  else if op = OP_SH3ADD then 8
  else if op = OP_AND ∨ op = OP_OR ∨ op = OP_XOR ∨ op = OP_ANDN ∨ op = OP_ORN ∨ op = OP_XNOR ∨
    op = OP_BREV8 then 0
  else 1

/-- The largest `result_is_a` of an operation's rows at a position and input carry: 1 on the
middle bytes of `MIN`/`MAX` and on the sign extensions with no input carry, 0 otherwise. -/
def maxR (op pos cin : ℕ) : ℕ :=
  if isMinMax op ∧ pos = 0 then 1 else if isSext op ∧ cin = 0 then 1 else 0

/-- What a row gives: the result byte, the carry out, `result_is_a` and `c_is_signed`. -/
structure ByteOut where
  /-- The result byte `C`. -/
  c : ℕ
  /-- The carry out. -/
  cout : ℕ
  /-- `result_is_a`: whether the result byte is `a`'s. -/
  resultIsA : ℕ := 0
  /-- `c_is_signed`: the sign bit of the result, on the last byte of the operations that have one. -/
  cIsSigned : ℕ := 0

/-- A row of `MINU`, `MIN`, `MAXU` or `MAX`. The middle bytes chain the comparison (`a < b` for the
minimums, `a > b` for the maximums) and give `a` or `b` as `r` says; the last byte decides, signed
for `MIN` and `MAX` if the signs differ, gives the operand it picks, and drops the carry. -/
def minMaxOut (op pos a b cin r : ℕ) : ByteOut :=
  if pos = 1 then
    let res := if op = OP_MINU then ltStep a b cin
      else if op = OP_MIN then ltSignedStep a b cin
      else if op = OP_MAXU then ltStep b a cin
      else ltSignedStep b a cin
    ⟨if res = 1 then a else b, 0, res, signBit (if res = 1 then a else b)⟩
  else ⟨if r = 1 then a else b, if op = OP_MINU ∨ op = OP_MIN then ltStep a b cin else ltStep b a cin,
    r, 0⟩

/-- A row of `ADD` (`s = 0`) or `SHsADD`: `(a << s) + b + cin`, carrying out the overflow and the
bits shifted up. The last byte drops them, and `ADD` gives the sign of its result there. -/
def shAddOut (s : ℕ) (signed : Bool) (pos a b cin : ℕ) : ByteOut :=
  if pos = 1 then
    ⟨(a * 2 ^ s % 256 + b + cin) % 256, 0, 0,
      if signed then signBit ((a * 2 ^ s % 256 + b + cin) % 256) else 0⟩
  else ⟨(a * 2 ^ s % 256 + b + cin) % 256, (a * 2 ^ s % 256 + b + cin) / 256 + a / 2 ^ (8 - s), 0, 0⟩

/-- A row of `SUB`: `a - cin - b`, plus 256 if it borrows. The last byte drops the borrow and gives
the sign of its result. -/
def subOut (pos a b cin : ℕ) : ByteOut :=
  if pos = 1 then ⟨256 * borrow a b cin + a - (cin + b), 0, 0, signBit (256 * borrow a b cin + a - (cin + b))⟩
  else ⟨256 * borrow a b cin + a - (cin + b), borrow a b cin, 0, 0⟩

/-- A row of `UNAL8`: the first byte (no input carry) decides, 2 if `a` or `b` is misaligned and 1
if not; the others pass it on; the last turns it into the result. -/
def unalOut (pos a b cin : ℕ) : ByteOut :=
  if cin = 0 then
    (if pos = 1 then ⟨0, (if (a ||| b) % 8 = 0 then 1 else 2) - 1, 0, 0⟩
      else ⟨0, if (a ||| b) % 8 = 0 then 1 else 2, 0, 0⟩)
  else ⟨0, if pos = 1 then cin - 1 else cin, 0, 0⟩

/-- What operation `op` gives on bytes `a`, `b` and carry `cin`, at position `pos` (2 the first
byte, 1 the last, 0 one in the middle), with `result_is_a = r` where the row leaves it free. -/
def rowOut (op pos a b cin r : ℕ) : ByteOut :=
  if isMinMax op then minMaxOut op pos a b cin r
  else if op = OP_LT_ABS_NP then ⟨0, npStep a b (if pos = 2 then 2 else cin), 0, 0⟩
  else if op = OP_LT_ABS_PN then ⟨0, ltStep a (255 - b + if pos = 2 then 1 else 0) cin, 0, 0⟩
  else if op = OP_LTU then ⟨0, ltStep a b cin, 0, 0⟩
  else if op = OP_LT then ⟨0, if pos = 1 then ltSignedStep a b cin else ltStep a b cin, 0, 0⟩
  else if op = OP_GT then ⟨0, if pos = 1 then ltSignedStep b a cin else ltStep b a cin, 0, 0⟩
  else if op = OP_EQ then ⟨0, if pos = 1 then 1 - neStep a b cin else neStep a b cin, 0, 0⟩
  else if op = OP_ADD then shAddOut 0 true pos a b cin
  else if op = OP_SUB then subOut pos a b cin
  else if op = OP_LEU then ⟨0, if pos = 1 then 1 - ltStep b a cin else ltStep b a cin, 0, 0⟩
  else if op = OP_LE then
    ⟨0, if pos = 1 then (if signBit a ≠ signBit b then signBit a else 1 - ltStep b a cin)
      else ltStep b a cin, 0, 0⟩
  else if op = OP_AND then ⟨a &&& b, 0, 0, 0⟩
  else if op = OP_OR then ⟨a ||| b, 0, 0, 0⟩
  else if op = OP_XOR then ⟨a ^^^ b, 0, 0, 0⟩
  else if op = OP_SEXT_00 then ⟨0, cin, r, 0⟩
  else if op = OP_SEXT_FF then ⟨255, cin, r, 1⟩
  else if op = OP_ANDN then ⟨a &&& (b ^^^ 255), 0, 0, 0⟩
  else if op = OP_ORN then ⟨a ||| (b ^^^ 255), 0, 0, 0⟩
  else if op = OP_XNOR then ⟨(a ^^^ b) ^^^ 255, 0, 0, 0⟩
  else if op = OP_BREV8 then ⟨revByte b, 0, 0, 0⟩
  else if op = OP_SH1ADD then shAddOut 1 false pos a b cin
  else if op = OP_SH2ADD then shAddOut 2 false pos a b cin
  else if op = OP_SH3ADD then shAddOut 3 false pos a b cin
  else unalOut pos a b cin

/-- The flags column of a row: `cout + 16·result_is_a + 32·use_first_byte + 64·c_is_signed`. -/
def rowFlags (op : ℕ) (o : ByteOut) : ℕ :=
  o.cout + 16 * o.resultIsA + 32 * usesFirstByte op + 64 * o.cIsSigned

/-- The steps of the comparison chains give at most their input carry, or 1. -/
lemma step_bounds {x y c : ℕ} :
    ltStep x y c ≤ max c 1 ∧ ltSignedStep x y c ≤ max c 1 ∧ neStep x y c ≤ 1 ∧ signBit x ≤ 1 := by
  unfold ltSignedStep ltStep neStep signBit
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- The bound of a `MIN`/`MAX` row, from an input carry and `r` of at most 1. -/
lemma minMaxOut_bound {op pos a b cin r : ℕ} (ha : a < 256) (hb : b < 256) (hcin : cin ≤ 1)
    (hr : r ≤ 1) :
    (minMaxOut op pos a b cin r).c < 256 ∧ (minMaxOut op pos a b cin r).cout < 16 ∧
      (minMaxOut op pos a b cin r).resultIsA ≤ 1 ∧ (minMaxOut op pos a b cin r).cIsSigned ≤ 1 := by
  have h1 := @step_bounds a b cin
  have h2 := @step_bounds b a cin
  unfold minMaxOut
  split_ifs <;> simp only <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> first | omega | (split_ifs <;> omega)

/-- The bound of an `ADD` or `SHsADD` row. -/
lemma shAddOut_bound {s : ℕ} {signed : Bool} {pos a b cin : ℕ} (hs : s ≤ 3) (ha : a < 256)
    (hb : b < 256) (hcin : cin ≤ 8) :
    (shAddOut s signed pos a b cin).c < 256 ∧ (shAddOut s signed pos a b cin).cout < 16 ∧
      (shAddOut s signed pos a b cin).resultIsA ≤ 1 ∧
      (shAddOut s signed pos a b cin).cIsSigned ≤ 1 := by
  have hsh : a / 2 ^ (8 - s) ≤ 255 / 2 ^ 5 := by
    calc a / 2 ^ (8 - s) ≤ 255 / 2 ^ (8 - s) := Nat.div_le_div_right (by omega)
      _ ≤ 255 / 2 ^ 5 := Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega))
        (by positivity)
  have := (step_bounds (x := (a * 2 ^ s % 256 + b + cin) % 256) (y := 0) (c := 0)).2.2.2
  unfold shAddOut
  split_ifs <;> simp only <;> refine ⟨Nat.mod_lt _ (by norm_num), ?_, by norm_num, ?_⟩ <;> omega

/-- The bound of a `SUB` row, from an input carry of at most 1. -/
lemma subOut_bound {pos a b cin : ℕ} (ha : a < 256) (hb : b < 256) (hcin : cin ≤ 1) :
    (subOut pos a b cin).c < 256 ∧ (subOut pos a b cin).cout < 16 ∧
      (subOut pos a b cin).resultIsA ≤ 1 ∧ (subOut pos a b cin).cIsSigned ≤ 1 := by
  have sb (x : ℕ) := (step_bounds (x := x) (y := 0) (c := 0)).2.2.2
  have hc : 256 * borrow a b cin + a - (cin + b) < 256 := by unfold borrow; split_ifs <;> omega
  have hbw : borrow a b cin ≤ 1 := by unfold borrow; split_ifs <;> omega
  unfold subOut
  split_ifs <;> simp only <;> refine ⟨hc, ?_, by norm_num, ?_⟩ <;> first | omega | exact sb _

/-- The bound of an `UNAL8` row, from an input carry of at most 8. -/
lemma unalOut_bound {pos a b cin : ℕ} (hcin : cin ≤ 8) :
    (unalOut pos a b cin).c < 256 ∧ (unalOut pos a b cin).cout < 16 ∧
      (unalOut pos a b cin).resultIsA ≤ 1 ∧ (unalOut pos a b cin).cIsSigned ≤ 1 := by
  unfold unalOut
  split_ifs <;> simp only <;> omega

/-- On bytes, and an input carry and `result_is_a` that the operation's rows allow, a row gives a
byte, a carry below 16, and flags that are bits. -/
lemma rowOut_bound {op pos a b cin r : ℕ} (hop : op ∈ tableOps) (ha : a < 256) (hb : b < 256)
    (hcin : cin ≤ maxCin op) (hr : r ≤ maxR op pos cin) :
    (rowOut op pos a b cin r).c < 256 ∧ (rowOut op pos a b cin r).cout < 16 ∧
      (rowOut op pos a b cin r).resultIsA ≤ 1 ∧ (rowOut op pos a b cin r).cIsSigned ≤ 1 := by
  have hr1 : r ≤ 1 := by unfold maxR at hr; split_ifs at hr <;> omega
  have hcin8 : cin ≤ 8 := by unfold maxCin at hcin; split_ifs at hcin <;> omega
  have hs := @step_bounds a b cin
  have hs' := @step_bounds b a cin
  have hsa := (step_bounds (x := a) (y := 0) (c := 0)).2.2.2
  have hsb := (step_bounds (x := b) (y := 0) (c := 0)).2.2.2
  have hnp : ∀ c ≤ 3, npStep a b c ≤ 3 := fun c hc => by
    unfold npStep
    have : ltStep ((255 - a + c / 2) % 2 ^ 8) b (c % 2) ≤ 1 := by unfold ltStep; split_ifs <;> omega
    have : (255 - a + c / 2) / 2 ^ 8 ≤ 1 := by omega
    omega
  have hx : a ^^^ b < 256 := Nat.xor_lt_two_pow (n := 8) ha hb
  have hx' : (a ^^^ b) ^^^ 255 < 256 := Nat.xor_lt_two_pow (n := 8) hx (by norm_num)
  have hn : b ^^^ 255 < 256 := Nat.xor_lt_two_pow (n := 8) hb (by norm_num)
  have hand : a &&& b < 256 := Nat.and_lt_two_pow _ (n := 8) hb
  have handn : a &&& (b ^^^ 255) < 256 := Nat.and_lt_two_pow _ (n := 8) hn
  have hor : a ||| b < 256 := Nat.or_lt_two_pow (n := 8) ha hb
  have horn : a ||| (b ^^^ 255) < 256 := Nat.or_lt_two_pow (n := 8) ha hn
  have hrev := revByte_lt b
  have hlt : ∀ x y, ltStep x y cin ≤ max cin 1 := fun x y => (@step_bounds x y cin).1
  -- each operation's row, with its input carries
  simp only [tableOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [maxCin, opcodes, Nat.reduceEqDiff, ite_true, ite_false, or_false,
    or_true] at hcin
  all_goals simp only [rowOut, isMinMax, opcodes, Nat.reduceEqDiff, ite_true, ite_false,
    or_false, or_true]
  -- the operations whose bound has its own lemma; the others are left for the next step
  all_goals try first
    | exact minMaxOut_bound ha hb hcin hr1
    | exact shAddOut_bound (by norm_num) ha hb hcin8
    | exact subOut_bound ha hb hcin
    | exact unalOut_bound hcin8
  all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> (try split_ifs) <;> first
    | (clear * - ha hb hcin hcin8 hr1 hs hs' hsa hsb hx hx' hn hand handn hor horn hrev hlt; omega)
    | (have := hlt a (255 - b + 1); clear * - hcin this; omega)
    | (have := hlt a (255 - b + 0); clear * - hcin this; omega)
    | exact lt_of_le_of_lt (hnp _ (by omega)) (by norm_num)

/-- A row of the table: `op` is one of its operations, at one of its positions and with one of its
input carries, `a` and `b` are bytes, and `c`, `flags` are what the operation gives on them, for
some value of `result_is_a` the row allows. -/
def TableRow (pos op a b cin c flags : ℕ) : Prop :=
  op ∈ tableOps ∧ PosOk op pos ∧ cin ≤ maxCin op ∧ a < 2 ^ 8 ∧ b < 2 ^ 8 ∧
    ∃ r ≤ maxR op (lastPos pos) cin, c = (rowOut op (lastPos pos) a b cin r).c ∧
      flags = rowFlags op (rowOut op (lastPos pos) a b cin r)

/-- Messages `[pos_ind, op, a, b, cin, c, flags]` of the binary table: the rows of the table. -/
def binaryTable : Channel (ZMod p) where
  name := "binary table"
  arity := 7
  Predicate _ v := TableRow v[0].val v[1].val v[2].val v[3].val v[4].val v[5].val v[6].val

/-! ## Looking Up the Table -/

/-- `lookup_assumes(BINARY_TABLE_ID, [pos_ind, op, a, b, cin, c, flags])` -/
@[simp] def binaryLookup (pos op a b cin c flags : Expr) : BusTerm :=
  lookupAssumes BINARY_TABLE_BUS_ID [pos, op, a, b, cin, c, flags]

/-- What a lookup lets its AIR assume: the message is a row of the table. -/
lemma binaryLookup_guarantees {channels : Channels (ZMod p)}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw)
    {pos op x y cin z flags : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((binaryLookup pos op x y cin z flags).eval env i).Guarantees
      (channels BINARY_TABLE_BUS_ID) publics) :
    TableRow (pos.eval env i).val (op.eval env i).val (x.eval env i).val (y.eval env i).val
      (cin.eval env i).val (z.eval env i).val (flags.eval env i).val := by
  simpa [binaryTable] using
    BusTerm.assumes_guarantees (t := binaryLookup ..) h_table rfl (by simp) rfl g

/-- A lookup is a pull: it adds no requirement. -/
lemma binaryLookup_requirements {channels : Channels (ZMod p)}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw)
    (pos op x y cin z flags : Expr) (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p} :
    ((binaryLookup pos op x y cin z flags).eval env i).Requirements
      (channels BINARY_TABLE_BUS_ID) publics :=
  BusTerm.assumes_requirements (t := binaryLookup ..) h_table rfl (by simp)

/-! ## The Table -/

/-- Column `OP` on row `i`: one block of `2²³` rows per operation. -/
def tableOp (i : ℕ) : ℕ := tableOps.getD (i / 2 ^ 23) OP_MINU
/-- Column `A` on row `i`. -/
def tableA (i : ℕ) : ℕ := i % 2 ^ 8
/-- Column `B` on row `i`. -/
def tableB (i : ℕ) : ℕ := i / 2 ^ 8 % 2 ^ 8
/-- Column `POS_IND` on row `i`, clamped to the operation's largest; the last of the four slots is
position 3 for the operations with a 32-bit variant. -/
def tablePos (i : ℕ) : ℕ :=
  if tableOp i ∈ wBaseOps ∧ i / 2 ^ 16 % 4 = 3 then 3 else min (i / 2 ^ 16 % 4) (maxPos (tableOp i))
/-- Column `CIN` on row `i`, clamped to the operation's largest. -/
def tableCin (i : ℕ) : ℕ := min (i / 2 ^ 18 % 16) (maxCin (tableOp i))
/-- The row's `result_is_a`, where the row leaves it free, clamped to the largest allowed. -/
def tableR (i : ℕ) : ℕ :=
  min (i / 2 ^ 22 % 2) (maxR (tableOp i) (lastPos (tablePos i)) (tableCin i))
/-- What row `i` gives. -/
def tableOut (i : ℕ) : ByteOut :=
  rowOut (tableOp i) (lastPos (tablePos i)) (tableA i) (tableB i) (tableCin i) (tableR i)

/-- The binary table, as data: one witness column, `multiplicity`, and the fixed columns `POS_IND`,
`OP`, `A`, `B`, `CIN`, `C` and `FLAGS` that it proves on the binary table bus, row `i` once per
lookup of it. -/
def binaryTableAir : Air where
  name := "BinaryTable"
  N := 2 ^ 28
  witness := ["multiplicity"]
  fixed := [{ name := "POS_IND", value := fun i => (tablePos i : ℤ) },
    { name := "OP", value := fun i => (tableOp i : ℤ) },
    { name := "A", value := fun i => (tableA i : ℤ) },
    { name := "B", value := fun i => (tableB i : ℤ) },
    { name := "CIN", value := fun i => (tableCin i : ℤ) },
    { name := "C", value := fun i => ((tableOut i).c : ℤ) },
    { name := "FLAGS", value := fun i => (rowFlags (tableOp i) (tableOut i) : ℤ) }]
  busTerms := [lookupProves BINARY_TABLE_BUS_ID [.fixed 0 0, .fixed 1 0, .fixed 2 0, .fixed 3 0,
    .fixed 4 0, .fixed 5 0, .fixed 6 0] (.witness 0 0)]

/-- Every operation of the table is below `2¹⁰`, and uses the first byte or not. -/
lemma tableOps_facts {op : ℕ} (h : op ∈ tableOps) : op < 2 ^ 10 ∧ usesFirstByte op ≤ 1 := by
  refine ⟨?_, by unfold usesFirstByte; split_ifs <;> omega⟩
  simp only [tableOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h <;> subst h <;> decide

/-- An input carry of the table is at most 8. -/
lemma le_eight_of_maxCin {op cin : ℕ} (h : cin ≤ maxCin op) : cin ≤ 8 := by
  unfold maxCin at h; split_ifs at h <;> omega

/-- The table is sound in every system that gives its bus the meaning `binaryTable`: row `i`
pushes `[POS_IND, OP, A, B, CIN, C, FLAGS]`, a row of the table by construction, whatever its
multiplicity. The columns are natural numbers read back from the field, which needs every value
below `p`: they are below `2¹⁰`, so `2¹⁰ < p` suffices. -/
theorem binaryTableAir_soundness (channels : Channels (ZMod p)) (rank : Rank (ZMod p))
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 10 < p) :
    binaryTableAir.Soundness channels rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro _ inst _ i hi x hx _
    simp [Air.rowInteractions, Air.rowTerms, binaryTableAir] at hx
    subst hx
    apply BusTerm.proves_requirements h_table rfl rfl
    intro _
    have hi : i < 2 ^ 28 := hi
    -- every column is below `2¹⁰`
    have hOp : tableOp i ∈ tableOps := by
      unfold tableOp
      rw [List.getD_eq_getElem?_getD]
      rcases h : tableOps[i / 2 ^ 23]? with _ | o
      · simp [tableOps]
      · exact List.mem_of_getElem? h
    obtain ⟨hOp', -⟩ := tableOps_facts hOp
    have hA : tableA i < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
    have hB : tableB i < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
    have hPos : PosOk (tableOp i) (tablePos i) := by
      unfold tablePos PosOk
      split_ifs with h
      · exact .inr ⟨rfl, h.1⟩
      · exact .inl (min_le_right _ _)
    have hCin : tableCin i ≤ maxCin (tableOp i) := min_le_right _ _
    have hR : tableR i ≤ maxR (tableOp i) (lastPos (tablePos i)) (tableCin i) := min_le_right _ _
    have hPos' : tablePos i ≤ 3 := by unfold tablePos; split_ifs <;> omega
    have hCin' := le_eight_of_maxCin hCin
    have hR' : tableR i ≤ 1 := by unfold tableR; omega
    obtain ⟨hC, hCout, hRA, hCS⟩ := rowOut_bound hOp hA hB hCin hR
    have hFlags : rowFlags (tableOp i) (tableOut i) < 2 ^ 8 := by
      have : usesFirstByte (tableOp i) ≤ 1 := (tableOps_facts hOp).2
      unfold rowFlags tableOut; omega
    -- so reading them back from the field gives the columns
    have r : rowAt 268435456 i 0 = i := rowAt_zero hi
    simp [binaryTable, Air.env, r, Nat.mod_eq_of_lt (show tableA i < p by omega),
      Nat.mod_eq_of_lt (show tableB i < p by omega), Nat.mod_eq_of_lt (show tablePos i < p by omega),
      Nat.mod_eq_of_lt (show tableCin i < p by omega), Nat.mod_eq_of_lt (show tableOp i < p by omega),
      Nat.mod_eq_of_lt (show (tableOut i).c < p by unfold tableOut; omega),
      Nat.mod_eq_of_lt (show rowFlags (tableOp i) (tableOut i) < p by omega)]
    exact ⟨hOp, hPos, hCin, hA, hB, tableR i, hR, rfl, rfl⟩
  · intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, binaryTableAir] at hx
  · intros
    trivial

/-- The table as a formal AIR of any system that gives its bus the meaning `binaryTable`. -/
def binaryTableFormal (channels : Channels (ZMod p)) {commitment : Commitment}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 10 < p) :
    FormalAir (ZMod p) channels commitment where
  air := binaryTableAir
  soundness rank _ := Air.soundness_of_cached_nil rfl <|
    binaryTableAir_soundness channels rank h_table hp

end Zisk

import Mathlib.Algebra.Field.ZMod
import PilLean.Security.Channel
import PilLean.Std.Lookup
import PilLean.Std.Direct
import PilLean.Utils.ZMod
import Zisk.Buses
import Zisk.ISA.Operations

/-!
# The Operation Bus

How AIRs put operations on `OPERATION_BUS_ID`, and what a message there means.
Every ZisK AIR that proves or assumes operations (Main, Binary, BinaryAdd, Arith, …) is
checked against this one channel.

A message means something only for the supported operations (`supportedOps`): on 32-bit operand
limbs, such an operation has 32-bit result limbs, and `OpSpec` says what it computes and the flag
it returns. A message of any other operation promises nothing, so an AIR that may push one has
nothing to prove about it until it is supported.
-/

namespace Zisk

open PilLean

open PilLean.Std

open PilLean.Utils

/-! ## Writing on the Bus -/

/-- `[op, ...a, ...b, ...c, flag]`: with two-limb operands, 8 fields. -/
@[simp] def operationMsg (op : Expr) (a b c : List Expr) (flag : Expr) : List Expr :=
  [op] ++ a ++ b ++ c ++ [flag]

/-- `proves_operation(op, a, b, c, flag)` -/
@[simp] def provesOperation (op : Expr) (a b c : List Expr) (flag : Expr := .const 0) : BusTerm :=
  lookupProves OPERATION_BUS_ID (operationMsg op a b c flag)

/-- `assumes_operation(op, a, b, c, flag, sel)` -/
@[simp] def assumesOperation (op : Expr) (a b c : List Expr) (flag : Expr := .const 0)
    (sel : Expr := 1) : BusTerm :=
  lookupAssumes OPERATION_BUS_ID (operationMsg op a b c flag) sel

/-- `assumes_padding_operation(op, padding_size)`: `padding_size` copies of `op(0, 0) = 0` with
flag 0, once per instance. -/
@[simp] def assumesPaddingOperation (op : Expr) (paddingSize : Expr) : BusTerm :=
  directUpdateAssumes OPERATION_BUS_ID
    (operationMsg op [.const 0, .const 0] [.const 0, .const 0] [.const 0, .const 0] (.const 0))
    paddingSize

variable {p : ℕ}

/-! ## Values in Limbs

The AIRs hold a 64-bit value as two 32-bit limbs, field elements; so do the public inputs, which
hold each public output, a 64-bit word of the machine, in two. -/

/-- The number a pair of 32-bit limbs stands for. -/
def limbs (lo hi : ZMod p) : ℕ := lo.val + 2 ^ 32 * hi.val

/-- The `i`-th public output, as the public inputs hold it: in their limbs `2 i` and `2 i + 1`. -/
def publicOutput (publics : ℕ → ZMod p) (i : ℕ) : ℕ := limbs (publics (2 * i)) (publics (2 * i + 1))

/-! ## The Channel -/

/-- What the operation computes, the flag it returns, and what it says about the public outputs. -/
def OpSpec (publics : ℕ → ZMod p) (op : ZMod p) (a b c : ℕ) (flag : ZMod p) : Prop :=
  c = opResult op.val a b ∧ flag = (opFlag op.val a b : ZMod p) ∧
    OpPublic (publicOutput publics) op.val a b

/-- What a supported operation computes, read off its op code. -/
lemma opSpec_iff (hp : 2 ^ 8 < p) {publics : ℕ → ZMod p} {o : ℕ} (ho : o ∈ supportedOps)
    {a b c : ℕ} {flag : ZMod p} :
    OpSpec publics (o : ZMod p) a b c flag ↔
      c = opResult o a b ∧ flag = (opFlag o a b : ZMod p) ∧ OpPublic (publicOutput publics) o a b := by
  have := lt_of_mem_supportedOps ho
  simp [OpSpec, val_natCast_of_lt (show o < p by omega)]

/-- Operation messages `[op, a0, a1, b0, b1, c0, c1, flag]`: if the operation is supported and its
operands are 32-bit limbs, so is its result, and it is what the operation computes. -/
def operation : Channel (ZMod p) where
  name := "operation"
  arity := 8
  Predicate publics v :=
    v[0].val ∈ supportedOps →
      v[1].val < 2 ^ 32 → v[2].val < 2 ^ 32 → v[3].val < 2 ^ 32 → v[4].val < 2 ^ 32 →
        v[5].val < 2 ^ 32 ∧ v[6].val < 2 ^ 32 ∧
          OpSpec publics v[0] (limbs v[1] v[2]) (limbs v[3] v[4]) (limbs v[5] v[6]) v[7]

end Zisk

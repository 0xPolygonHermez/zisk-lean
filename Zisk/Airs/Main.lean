import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.RangeTable
import PilLean.Std.Permutation
import PilLean.Std.Fixed
import Zisk.OperationBus
import Zisk.Airs.Rom
import Zisk.ISA.Machine
import Zisk.Airs.Mem.Mem
import PilLean.Utils.ZMod
import PilLean.Utils.ByteRuns
import PilLean.Utils.List

/-!
# Main

A simplified ZisK Main: row `i` runs one instruction of a program, and moves to the next one. Its
operands `a` and `b` are immediates of the instruction, words read from memory, registers, or the
result `c` of the previous row; `b` may also be loaded indirectly, `ind_width` bytes from
`a + offset`. The value stored, the result or, with `store_pc`, the return address `pc + jmp2`, may
be stored to memory, as a word at an address of the instruction, or indirectly, as its low
`ind_width` bytes from `a + offset`, or to a register. Its operation is either external, proved on
the operation bus, or one Main runs itself.

Registers `r1` to `r39` live on the memory bus, as in ZisK (`Zisk.Registers`): every access pulls
the register at its step, and pushes it at the step of the access before, which a range check makes
strictly earlier; the flush at the end of a segment pushes every register's last access and reloads
it for the next segment.

```pil
const int BOOT_ADDR = 0x1000;
const int END_PC_ADDR = 0x1004;
const int MAX_RANGE = (1 << 24) - 1;

// Main: Main(N: 2**22, RC: 2, stack_enabled: 0, REGS_IN_MAIN_FROM: 1, REGS_IN_MAIN_TO: 39,
//     lanes_x_row: 1)
airtemplate Main(const int N = 2**22, int RC = 2, int stack_enabled = 0,
                 const int REGS_IN_MAIN_FROM = 1, const int REGS_IN_MAIN_TO = 39,
                 const int lanes_x_row = 1) {
    const int REGS_IN_MAIN = REGS_IN_MAIN_TO - REGS_IN_MAIN_FROM + 1;

    col fixed SEGMENT_STEP = [0..(N-1)];
    const expr SEGMENT_L1 = get_L1();
    const expr SEGMENT_LAST = SEGMENT_L1';

    airval is_last_segment;        // whether this is the last segment
    airval segment_number;         // the number of this segment
    airval segment_initial_pc;     // the `pc` this segment starts at
    airval segment_previous_c[2];  // the last `c` of the previous segment
    airval segment_next_pc;        // the `pc` the next segment starts at
    airval segment_last_c[2];      // the last `c` of this segment
    airval segment_initial_step;   // the step this segment starts at

    const expr segment_next_step = (segment_initial_step + N) * (1 - is_last_segment);

    is_last_segment * (1 - is_last_segment) === 0;

    // The segment number induces the order, so it must be ranged-checked to avoid wrap-around issues.
    // It also keeps the run within MAX_STEPS = 2**MAIN_STEP_BITS steps
    range_check(segment_number, 0, (2**MAIN_STEP_BITS) / N - 1);
    const expr STEP = segment_initial_step + SEGMENT_STEP;

    col witness a[2], b[2], c[2];
    col witness flag, pc;
    col witness a_src_imm, a_src_reg, a_src_mem, a_offset_imm0, a_imm1;
    col witness b_src_imm, b_src_reg, b_src_mem, b_offset_imm0, b_imm1;
    col witness b_src_ind, ind_width;
    col witness store_mem, store_ind, store_offset, store_reg, store_pc;
    col witness is_external_op, op, m32;
    col witness is_precompiled;        // 1 on a precompile, which also sends its step on the
                                       // operation bus
    col witness set_pc, jmp_offset1, jmp_offset2;

    col witness a_reg_prev_mem_step, b_reg_prev_mem_step, store_reg_prev_mem_step;
    col witness store_reg_prev_value[2];

    const expr a_src_c = 1 - a_src_imm - a_src_reg - a_src_mem;
    const expr b_src_c = 1 - b_src_imm - b_src_reg - b_src_mem - b_src_ind;
    const expr a_imm[2] = [a_offset_imm0, a_imm1];
    const expr b_imm[2] = [b_offset_imm0, b_imm1];

    for (int index = 0; index < 2; ++index) {
        const expr previous_c = SEGMENT_L1 * (segment_previous_c[index] - 'c[index]) + 'c[index];

        // If source is c, value must be same as previous_c
        a_src_c * (a[index] - previous_c) === 0;
        b_src_c * (b[index] - previous_c) === 0;

        // If source is immediate, value must be the immediate value
        a_src_imm * (a[index] - a_imm[index]) === 0;
        b_src_imm * (b[index] - b_imm[index]) === 0;

        // If is not an external op and op = 0, set c = 0
        (1 - is_external_op) * (1 - op) * c[index] === 0;

        // If is not an external op and op = 1, set c = b
        (1 - is_external_op) * op * (b[index] - c[index]) === 0;
    }

    // If is not an external op and op = 0, set flag = 1
    (1 - is_external_op) * (1 - op) * (1 - flag) === 0;

    // If is not an external op and op = 1, set flag = 0
    (1 - is_external_op) * op * flag === 0;

    // Mutually exclusive: either a branch is taken, or a computed jump is performed, or neither
    flag * set_pc === 0;

    // A computed jump reads only the low limb of `c`
    set_pc * c[1] === 0;

    // Three possible ways the program counter can be updated:
    //    - A computed jump is performed (`set_pc = 1`, `flag = 0`) ==> pc = c[0] + jmp_offset1
    //    - A sequential jump is performed (`set_pc = 0`, `flag = 0`) ==> pc = pc + jmp_offset2
    //    - A branch is taken (`flag = 1`, `set_pc = 0`) ==> pc = pc + jmp_offset1
    const expr expected_current_pc = 'set_pc * ('c[0] + 'jmp_offset1) +
        (1 - 'set_pc) * ('pc + 'jmp_offset2) + 'flag * ('jmp_offset1 - 'jmp_offset2);
    (1 - SEGMENT_L1) * (pc - expected_current_pc) === 0;
    const expr next_pc = expected_current_pc';

    flag * (1 - flag) === 0;
    a_src_imm * (1 - a_src_imm) === 0;
    a_src_mem * (1 - a_src_mem) === 0;
    b_src_imm * (1 - b_src_imm) === 0;
    b_src_mem * (1 - b_src_mem) === 0;
    is_external_op * (1 - is_external_op) === 0;
    store_mem * (1 - store_mem) === 0;
    set_pc * (1 - set_pc) === 0;
    b_src_ind * (1 - b_src_ind) === 0;
    store_ind * (1 - store_ind) === 0;
    a_src_reg * (1 - a_src_reg) === 0;
    b_src_reg * (1 - b_src_reg) === 0;
    store_reg * (1 - store_reg) === 0;
    store_pc * (1 - store_pc) === 0;
    m32 * (1 - m32) === 0;
    is_precompiled * (1 - is_precompiled) === 0;

    // Main follows the program
    const expr rom_flags = 1 + 2 * a_src_imm + 2**2 * a_src_mem + 2**3 * is_precompiled
        + 2**4 * b_src_imm + 2**5 * b_src_mem + 2**6 * is_external_op + 2**7 * store_pc
        + 2**8 * store_mem + 2**9 * store_ind + 2**10 * set_pc + 2**11 * m32 + 2**12 * b_src_ind
        + 2**13 * a_src_reg + 2**14 * b_src_reg + 2**15 * store_reg;
    lookup_assumes(ROM_BUS_ID, [pc, a_offset_imm0, a_imm1, b_offset_imm0, b_imm1, ind_width, op,
        store_offset, jmp_offset1, jmp_offset2, rom_flags]);

    // If the instruction is an external operation, delegate it to its operation handler.
    // A 32-bit operation reads only the low halves of `a` and `b`.
    assumes_operation(op, a: [a[0], (1 - m32) * a[1]], b: [b[0], (1 - m32) * b[1]], c, flag,
        sel: is_external_op);

    // Memory: the loads of `a` and `b`, and the store, at their slots within the main step.
    const expr a_mem_step = main_step_to_mem_step(STEP, 0);
    const expr b_mem_step = main_step_to_mem_step(STEP, 1);
    const expr store_mem_step = main_step_to_mem_step(STEP, 2);

    // An indirect access is at the pointer `a` plus the instruction's signed offset, of `ind_width`
    // bytes. The pointer has 33 bits: its high limb is 0 or 1.
    const expr ind_ptr = a[0] + 2**32 * a[1];
    (store_ind + b_src_ind) * a[1] * (1 - a[1]) === 0;
    const expr addr1 = b_offset_imm0 + b_src_ind * ind_ptr;
    const expr addr2 = store_offset + store_ind * ind_ptr;

    // The value to be stored is either the return address or the computed result `c`.
    const expr store_value[2];
    store_value[0] = store_pc * (pc + jmp_offset2 - c[0]) + c[0];
    store_value[1] = (1 - store_pc) * c[1];
    mem_load(addr: a_offset_imm0, mem_step: a_mem_step, value: a,
        sel: a_src_mem);
    mem_load(addr: addr1, mem_step: b_mem_step,
        bytes: b_src_ind * (ind_width - 8) + 8, value: b, sel: b_src_mem + b_src_ind);
    mem_store(addr: addr2, mem_step: store_mem_step,
        bytes: store_ind * (ind_width - 8) + 8, value: store_value, sel: store_mem + store_ind);

    // Registers: each access pushes the register at the step of the access before, and pulls it
    // now; the range checks make the access before strictly earlier.
    mem_op_proves(op: MEMORY_REG_OP, addr: a_offset_imm0, mem_step: a_reg_prev_mem_step,
        value: a, sel: a_src_reg);
    mem_op_assumes(op: MEMORY_REG_OP, addr: a_offset_imm0, mem_step: a_mem_step,
        value: a, sel: a_src_reg);

    mem_op_proves(op: MEMORY_REG_OP, addr: b_offset_imm0, mem_step: b_reg_prev_mem_step,
        value: b, sel: b_src_reg);
    mem_op_assumes(op: MEMORY_REG_OP, addr: b_offset_imm0, mem_step: b_mem_step,
        value: b, sel: b_src_reg);

    mem_op_proves(op: MEMORY_REG_OP, addr: store_offset, mem_step: store_reg_prev_mem_step,
        value: store_reg_prev_value, sel: store_reg);
    mem_op_assumes(op: MEMORY_REG_OP, addr: store_offset, mem_step: store_mem_step,
        value: store_value, sel: store_reg);

    range_check(a_mem_step - a_reg_prev_mem_step - 1, 0, MAX_RANGE, a_src_reg);
    range_check(b_mem_step - b_reg_prev_mem_step - 1, 0, MAX_RANGE, b_src_reg);
    range_check(store_mem_step - store_reg_prev_mem_step - 1, 0, MAX_RANGE, store_reg);

    // The flush at the end of the segment: it pushes every register's last access, and reloads it,
    // but in the last segment, at a special step the next segment's first access follows on from.
    airval last_reg_value[REGS_IN_MAIN][2], last_reg_mem_step[REGS_IN_MAIN];
    const expr flush_reg_mem_step = main_step_to_special_mem_step(segment_initial_step + N - 1);
    for (int i = 0; i < REGS_IN_MAIN; ++i) {
        range_check(flush_reg_mem_step - last_reg_mem_step[i] - 1, 0, MAX_RANGE);
        mem_op_proves(op: MEMORY_REG_OP, addr: i + REGS_IN_MAIN_FROM,
            mem_step: last_reg_mem_step[i], value: last_reg_value[i]);
        mem_op_assumes(op: MEMORY_REG_OP, addr: i + REGS_IN_MAIN_FROM,
            mem_step: flush_reg_mem_step, value: last_reg_value[i], sel: 1 - is_last_segment);
    }

    // The segment starts at `segment_initial_pc`, and ends in `segment_next_pc`, `segment_last_c`
    SEGMENT_L1 * (segment_initial_pc - pc) === 0;
    SEGMENT_LAST * (segment_next_pc - next_pc) === 0;
    for (int index = 0; index < 2; ++index) {
        SEGMENT_LAST * (segment_last_c[index] - c[index]) === 0;
    }

    // Continuations: the segment assumes the state it starts from, and proves the state the next
    // segment starts from. The last segment closes the cycle at segment 0, step 0, marked as last.
    const expr next_segment_number = (segment_number + 1) * (1 - is_last_segment);
    direct_update_assumes(MAIN_CONTINUATION_ID,
        [segment_number, 0, segment_initial_step, segment_initial_pc, ...segment_previous_c]);
    direct_update_proves(MAIN_CONTINUATION_ID,
        [next_segment_number, is_last_segment, segment_next_step, segment_next_pc, ...segment_last_c]);

    // The run starts at BOOT_ADDR with c = 0, in segment 0 at step 0, and ends at END_PC_ADDR with
    // c = 0, where the last segment closes the cycle.
    direct_global_update_proves(MAIN_CONTINUATION_ID, [0, 0, 0, BOOT_ADDR, 0, 0]);
    direct_global_update_assumes(MAIN_CONTINUATION_ID, [0, 1, 0, END_PC_ADDR, 0, 0]);

    // Every register starts with 0
    for (int i = 0; i < REGS_IN_MAIN; ++i) {
        direct_global_update_assumes(MEMORY_ID, [MEMORY_REG_OP, i + REGS_IN_MAIN_FROM, 0, 8, 0, 0]);
    }
}
```

## Differences from ZisK

* No lanes: one instruction per row (`lanes_x_row: 1`).
* ZisK sends a register access and a memory access as one `mem_op`, whose op is
  `MEMORY_LOAD_OP * a_src_mem + MEMORY_REG_OP * a_src_reg`; here they are two terms, with the same
  messages, since the ROM never sets both.
* No precompiles: the ROM sets `is_precompiled` to 0 (`Instr.flags`), so the operation message's
  `main_step: STEP * is_precompiled` and `extended_arg: jmp_offset1 * is_precompiled` are 0, and
  are left out, as on the whole operation bus (`Zisk.OperationBus`).
* ZisK flushes the registers every `2²²` steps, so its segments of `2²⁴` steps (`2²²` rows of 4
  lanes) have four flushes. Here a segment has `N` steps and one flush, at its end. The proof does
  not need `N ≤ 2²²`: what it needs is that no range check wraps around, which the balance of the
  register points gives.

The operands are not range-checked: an immediate is a 64-bit value of the program, a
result of the operation bus is 32-bit limbs if its operands are, and so is a result Main computes
itself, or a word of memory, which some row stored. So every row's limbs are 32-bit, by induction
along the run.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

section
variable {p : ℕ}

/-- Main's continuation bus, `[segment_number, is_last_segment, step, pc, c[0], c[1]]`, carries no
predicate: that the segments form one chain comes from counting its messages, over the whole system
(`Zisk.Segments`). -/
def mainContinuation : Channel (ZMod p) := Channel.counted "main continuation" 6

end

namespace Main

/-! AIR elements -/
/-- Witness column `a[k]`: the `k`-th 32-bit limb of the first operand. -/
def a (k : ℕ) : Expr := .witness k 0
/-- Witness column `b[k]`: the `k`-th 32-bit limb of the second operand. -/
def b (k : ℕ) : Expr := .witness (2 + k) 0
/-- Witness column `c[k]`: the `k`-th 32-bit limb of the result. -/
def c (k : ℕ) : Expr := .witness (4 + k) 0
/-- Witness column `flag`: the flag the operation returns with its result; when it is `1`, the
branch is taken. -/
def flag : Expr := .witness 6 0
/-- Witness column `pc`: the program counter, the address of the instruction the row runs. -/
def pc : Expr := .witness 7 0
/-- Witness column `a_src_imm`: `1` when `a` is the immediate of the instruction. -/
def aSrcImm : Expr := .witness 8 0
/-- Witness columns `a_imm[k]`, that is `a_offset_imm0` and `a_imm1`: the `k`-th limb of the
immediate of `a`. `a_offset_imm0` is also the address `a` is loaded from. -/
def aImm (k : ℕ) : Expr := .witness (9 + k) 0
/-- Witness column `b_src_imm`: `1` when `b` is the immediate of the instruction. -/
def bSrcImm : Expr := .witness 11 0
/-- Witness columns `b_imm[k]`, that is `b_offset_imm0` and `b_imm1`: the `k`-th limb of the
immediate of `b`. `b_offset_imm0` is also the address `b` is loaded from, or its offset from `a[0]`
when `b` is loaded indirectly. -/
def bImm (k : ℕ) : Expr := .witness (12 + k) 0
/-- Witness column `is_external_op`: `1` when the operation is external, proved on the operation
bus. -/
def isExternalOp : Expr := .witness 14 0
/-- Witness column `op`: the op code of the operation. -/
def op : Expr := .witness 15 0
/-- Witness column `set_pc`: `1` when the instruction makes a computed jump, to `c[0] +
jmp_offset1`. -/
def setPc : Expr := .witness 16 0
/-- Witness column `jmp_offset1`: the offset the next `pc` adds to `pc` when the branch is taken, or
to `c[0]` on a computed jump. -/
def jmp1 : Expr := .witness 17 0
/-- Witness column `jmp_offset2`: the offset the next `pc` adds to `pc` when there is neither a
branch taken nor a computed jump. -/
def jmp2 : Expr := .witness 18 0
/-- Witness column `a_src_mem`: `1` when `a` is loaded from memory, at the address `a_offset_imm0`.
-/
def aSrcMem : Expr := .witness 19 0
/-- Witness column `b_src_mem`: `1` when `b` is loaded from memory, at the address `b_offset_imm0`.
-/
def bSrcMem : Expr := .witness 20 0
/-- Witness column `store_mem`: `1` when `c` is stored to memory, at the address `store_offset`. -/
def storeMem : Expr := .witness 21 0
/-- Witness column `store_offset`: the address `c` is stored to, or its offset from `a[0]` when `c`
is stored indirectly. -/
def storeOffset : Expr := .witness 22 0
/-- Witness column `b_src_ind`: `1` when `b` is loaded indirectly, `ind_width` bytes from `a[0] +
b_offset_imm0`. -/
def bSrcInd : Expr := .witness 23 0
/-- Witness column `store_ind`: `1` when `c` is stored indirectly, its low `ind_width` bytes from
`a[0] + store_offset`. -/
def storeInd : Expr := .witness 24 0
/-- Witness column `ind_width`: the number of bytes of an indirect load or store. -/
def indWidth : Expr := .witness 25 0
/-- Witness column `a_src_reg`: `1` when `a` is read from the register `a_offset_imm0` names. -/
def aSrcReg : Expr := .witness 26 0
/-- Witness column `b_src_reg`: `1` when `b` is read from the register `b_offset_imm0` names. -/
def bSrcReg : Expr := .witness 27 0
/-- Witness column `store_reg`: `1` when the value is stored to the register `store_offset`
names. -/
def storeReg : Expr := .witness 28 0
/-- Witness column `store_pc`: `1` when the value stored is the return address `pc + jmp_offset2`,
rather than `c`. -/
def storePc : Expr := .witness 29 0
/-- Witness column `a_reg_prev_mem_step`: the step of the previous access to `a`'s register. -/
def aRegPrev : Expr := .witness 30 0
/-- Witness column `b_reg_prev_mem_step`: the step of the previous access to `b`'s register. -/
def bRegPrev : Expr := .witness 31 0
/-- Witness column `store_reg_prev_mem_step`: the step of the previous access to the register
stored to. -/
def storeRegPrev : Expr := .witness 32 0
/-- Witness columns `store_reg_prev_value[k]`: the `k`-th limb of the value the register stored to
held before. -/
def storeRegPrevValue (k : ℕ) : Expr := .witness (33 + k) 0
/-- Witness column `m32`: `1` on a 32-bit operation, whose `a` and `b` Main sends to the operation
bus with their high limbs zeroed. -/
def m32 : Expr := .witness 35 0
/-- Witness column `is_precompiled`: `1` on a precompile. -/
def isPrecompiled : Expr := .witness 36 0

/-- `'c[k]`: the previous row. -/
def cPrev (k : ℕ) : Expr := .witness (4 + k) (-1)
/-- `'flag` -/
def flagPrev : Expr := .witness 6 (-1)
/-- `'pc` -/
def pcPrev : Expr := .witness 7 (-1)
/-- `'set_pc` -/
def setPcPrev : Expr := .witness 16 (-1)
/-- `'jmp_offset1` -/
def jmp1Prev : Expr := .witness 17 (-1)
/-- `'jmp_offset2` -/
def jmp2Prev : Expr := .witness 18 (-1)

/-- `SEGMENT_L1 = [1, 0...]`: 1 on the first row only. -/
def L1 : Expr := .fixed 0 0
/-- `SEGMENT_LAST = SEGMENT_L1'`: 1 on the last row only. -/
def LN : Expr := .fixed 0 1
/-- `SEGMENT_STEP = [0..(N-1)]`: the row. -/
def segStep : Expr := .fixed 1 0

/-- `is_last_segment` -/
def isLastSegment : Expr := .airval 0
/-- `segment_number` -/
def segmentNumber : Expr := .airval 1
/-- `segment_initial_pc` -/
def segmentInitialPc : Expr := .airval 2
/-- `segment_previous_c[k]` -/
def segmentPreviousC (k : ℕ) : Expr := .airval (3 + k)
/-- `segment_next_pc` -/
def segmentNextPc : Expr := .airval 5
/-- `segment_last_c[k]` -/
def segmentLastC (k : ℕ) : Expr := .airval (6 + k)
/-- `last_reg_value[r][k]`: the `k`-th limb of the value the register `r + 1` holds at the end of
the segment. -/
def lastRegValue (r k : ℕ) : Expr := .airval (8 + 3 * r + k)
/-- `last_reg_mem_step[r]`: the step of the last access to the register `r + 1` in the segment. -/
def lastRegStep (r : ℕ) : Expr := .airval (10 + 3 * r)
/-- `segment_initial_step`: the step this segment starts at; after the registers' air values. -/
def segmentInitialStep : Expr := .airval 125

/-- `STEP = segment_initial_step + SEGMENT_STEP`: the step of the whole run. -/
def step : Expr := .add segmentInitialStep segStep

/-- `segment_next_step = (segment_initial_step + N) * (1 - is_last_segment)`: the step the next
segment starts at, or 0 after the last. -/
def segmentNextStep (N : ℕ) : Expr :=
  .mul (.add segmentInitialStep (.const N)) (.sub (.const 1) isLastSegment)

/-- `next_segment_number = (segment_number + 1) * (1 - is_last_segment)` -/
def nextSegmentNumber : Expr :=
  .mul (.add segmentNumber (.const 1)) (.sub (.const 1) isLastSegment)

/-- `a_src_c = 1 - a_src_mem - a_src_imm - a_src_reg` -/
def aSrcC : Expr := .sub (.sub (.sub (.const 1) aSrcImm) aSrcMem) aSrcReg
/-- `b_src_c = 1 - b_src_mem - b_src_imm - b_src_ind - b_src_reg` -/
def bSrcC : Expr := .sub (.sub (.sub (.sub (.const 1) bSrcImm) bSrcMem) bSrcInd) bSrcReg

/-- `previous_c = SEGMENT_L1 * (segment_previous_c[k] - 'c[k]) + 'c[k]`: the result of the previous
row, or of the previous segment on the first row. -/
def previousC (k : ℕ) : Expr := .add (.mul L1 (.sub (segmentPreviousC k) (cPrev k))) (cPrev k)

/-- `next_pc = set_pc * (c[0] + jmp_offset1) + (1 - set_pc) * (pc + jmp_offset2) +
flag * (jmp_offset1 - jmp_offset2)` -/
def nextPc : Expr :=
  .add (.add (.mul setPc (.add (c 0) jmp1)) (.mul (.sub (.const 1) setPc) (.add pc jmp2)))
    (.mul flag (.sub jmp1 jmp2))

/-- `expected_current_pc`: `next_pc` on the previous row. -/
def expectedPc : Expr :=
  .add (.add (.mul setPcPrev (.add (cPrev 0) jmp1Prev))
      (.mul (.sub (.const 1) setPcPrev) (.add pcPrev jmp2Prev)))
    (.mul flagPrev (.sub jmp1Prev jmp2Prev))

/-- `rom_flags = 1 + 2 * a_src_imm + 2**2 * a_src_mem + 2**3 * is_precompiled + 2**4 * b_src_imm +
2**5 * b_src_mem + 2**6 * is_external_op + 2**7 * store_pc + 2**8 * store_mem + 2**9 * store_ind +
2**10 * set_pc + 2**11 * m32 + 2**12 * b_src_ind + 2**13 * a_src_reg + 2**14 * b_src_reg +
2**15 * store_reg` -/
def romFlags : Expr :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.const 1) (.mul (.const 2) aSrcImm)) (.mul (.const 4) aSrcMem)) (.mul (.const 8) isPrecompiled))
    (.mul (.const 16) bSrcImm)) (.mul (.const 32) bSrcMem)) (.mul (.const 64) isExternalOp))
    (.mul (.const 128) storePc)) (.mul (.const 256) storeMem)) (.mul (.const 512) storeInd))
    (.mul (.const 1024) setPc)) (.mul (.const 2048) m32)) (.mul (.const 4096) bSrcInd))
    (.mul (.const 8192) aSrcReg)) (.mul (.const 16384) bSrcReg)) (.mul (.const 32768) storeReg)

/-- `store_value[0] = store_pc * (pc + jmp_offset2 - c[0]) + c[0]` and
`store_value[1] = (1 - store_pc) * c[1]`: the value stored, the return address `pc + jmp_offset2`,
as one limb, or `c`. -/
def storeValue (k : ℕ) : Expr :=
  if k = 0 then .add (.mul storePc (.sub (.add pc jmp2) (c 0))) (c 0)
  else .mul (.sub (.const 1) storePc) (c 1)

/-- `a_mem_step`, `b_mem_step` and `store_mem_step`, for `k = 0, 1, 2`:
`main_step_to_mem_step(STEP, k)`, the memory step of the `k`-th access of the row. -/
def memStep (k : ℕ) : Expr := Mem.mainStepToMemStep step k

/-- `flush_reg_mem_step = main_step_to_special_mem_step(segment_initial_step + N - 1)`:
the step at the end of the segment, after the store of its last
row and before the next segment's first access. -/
def flushStep (N : ℕ) : Expr :=
  .add (Mem.mainStepToMemStep (.sub (.add segmentInitialStep (.const N)) (.const 1)) 0)
    (.const (MAX_MEM_STEPS_PER_MAIN_STEP - 1))

/-- `ind_ptr = a[0] + 2**32 * a[1]`: the pointer of an indirect access. -/
def indPtr : Expr := .add (a 0) (.mul (.const (2 ^ 32)) (a 1))
/-- `addr1 = b_offset_imm0 + b_src_ind * ind_ptr`: the byte address `b` is loaded from. -/
def addr1 : Expr := .add (bImm 0) (.mul bSrcInd indPtr)
/-- `addr2 = store_offset + store_ind * ind_ptr`: the byte address `c` is stored to. -/
def addr2 : Expr := .add storeOffset (.mul storeInd indPtr)
/-- `sel * (ind_width - 8) + 8`: the bytes of an access, `ind_width` if it is indirect. -/
def bytes (sel : Expr) : Expr := .add (.mul sel (.sub indWidth (.const 8))) (.const 8)

/-- `(store_ind + b_src_ind) * a[1] * (1 - a[1]) === 0`: the pointer of an indirect access has 33
bits, its high limb 0 or 1. -/
def indHigh : Expr :=
  .sub (.mul (.mul (.add storeInd bSrcInd) (a 1)) (.sub (.const 1) (a 1))) (.const 0)

/-- `a_src_c * (a[k] - previous_c) === 0` -/
def srcA (k : ℕ) : Expr := .sub (.mul aSrcC (.sub (a k) (previousC k))) (.const 0)
/-- `b_src_c * (b[k] - previous_c) === 0` -/
def srcB (k : ℕ) : Expr := .sub (.mul bSrcC (.sub (b k) (previousC k))) (.const 0)
/-- `a_src_imm * (a[k] - a_imm[k]) === 0`, with `a_imm = [a_offset_imm0, a_imm1]` -/
def immA (k : ℕ) : Expr := .sub (.mul aSrcImm (.sub (a k) (aImm k))) (.const 0)
/-- `b_src_imm * (b[k] - b_imm[k]) === 0`, with `b_imm = [b_offset_imm0, b_imm1]` -/
def immB (k : ℕ) : Expr := .sub (.mul bSrcImm (.sub (b k) (bImm k))) (.const 0)
/-- `(1 - is_external_op) * (1 - op) * c[k] === 0` -/
def flagC (k : ℕ) : Expr :=
  .sub (.mul (.mul (.sub (.const 1) isExternalOp) (.sub (.const 1) op)) (c k)) (.const 0)
/-- `(1 - is_external_op) * op * (b[k] - c[k]) === 0` -/
def copybC (k : ℕ) : Expr :=
  .sub (.mul (.mul (.sub (.const 1) isExternalOp) op) (.sub (b k) (c k))) (.const 0)
/-- `(1 - is_external_op) * (1 - op) * (1 - flag) === 0` -/
def flagFlag : Expr :=
  .sub (.mul (.mul (.sub (.const 1) isExternalOp) (.sub (.const 1) op)) (.sub (.const 1) flag))
    (.const 0)
/-- `(1 - is_external_op) * op * flag === 0` -/
def copybFlag : Expr := .sub (.mul (.mul (.sub (.const 1) isExternalOp) op) flag) (.const 0)
/-- `flag * set_pc === 0` -/
def flagSetPc : Expr := .sub (.mul flag setPc) (.const 0)
/-- `set_pc * c[1] === 0` -/
def setPcC1 : Expr := .sub (.mul setPc (c 1)) (.const 0)
/-- `(1 - SEGMENT_L1) * (pc - expected_current_pc) === 0` -/
def pcExpected : Expr := .sub (.mul (.sub (.const 1) L1) (.sub pc expectedPc)) (.const 0)
/-- `SEGMENT_L1 * (segment_initial_pc - pc) === 0` -/
def initialPc : Expr := .sub (.mul L1 (.sub segmentInitialPc pc)) (.const 0)
/-- `SEGMENT_LAST * (segment_next_pc - next_pc) === 0` -/
def lastPc : Expr := .sub (.mul LN (.sub segmentNextPc nextPc)) (.const 0)
/-- `SEGMENT_LAST * (segment_last_c[k] - c[k]) === 0` -/
def lastC (k : ℕ) : Expr := .sub (.mul LN (.sub (segmentLastC k) (c k))) (.const 0)
/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := .sub (.mul x (.sub (.const 1) x)) (.const 0)

/-- `lookup_assumes(ROM_BUS_ID, [pc, a_offset_imm0, a_imm1, b_offset_imm0, b_imm1, ind_width, op,
store_offset, jmp_offset1, jmp_offset2, rom_flags])` -/
def readRom : BusTerm :=
  romLookup pc (aImm 0) (aImm 1) (bImm 0) (bImm 1) indWidth op storeOffset jmp1 jmp2 romFlags

/-- `assumes_operation(op, a: [a[0], (1 - m32) * a[1]], b: [b[0], (1 - m32) * b[1]], c, flag,
sel: is_external_op)`. -/
def assumeOp : BusTerm :=
  assumesOperation op [a 0, .mul (.sub (.const 1) m32) (a 1)] [b 0, .mul (.sub (.const 1) m32) (b 1)]
    [c 0, c 1] flag isExternalOp

/-- `mem_load(addr: a_offset_imm0, mem_step: a_mem_step, value: a,
sel: a_src_mem)` -/
def loadA : BusTerm :=
  Mem.memLoad (aImm 0) (memStep 0) (.const 8) [a 0, a 1] aSrcMem

/-- `mem_load(addr: addr1, mem_step: b_mem_step,
bytes: b_src_ind * (ind_width - 8) + 8, value: b, sel: b_src_mem + b_src_ind)` -/
def loadB : BusTerm :=
  Mem.memLoad addr1 (memStep 1) (bytes bSrcInd) [b 0, b 1]
    (.add bSrcMem bSrcInd)

/-- `mem_store(addr: addr2, mem_step: store_mem_step,
bytes: store_ind * (ind_width - 8) + 8, value: store_value, sel: store_mem + store_ind)` -/
def storeC : BusTerm :=
  Mem.memStore addr2 (memStep 2) (bytes storeInd)
    [storeValue 0, storeValue 1]
    (.add storeMem storeInd)

/-- `mem_op_proves(op: MEMORY_REG_OP, addr: a_offset_imm0, mem_step: a_reg_prev_mem_step, value: a,
sel: a_src_reg)`: the previous access to `a`'s register left `a`; a push. -/
def regPreA : BusTerm :=
  Mem.memOpProves (.const MEMORY_REG_OP) (aImm 0) aRegPrev (.const 8) [a 0, a 1] aSrcReg

/-- `mem_op_assumes(op: MEMORY_REG_OP, addr: a_offset_imm0, mem_step: a_mem_step, value: a,
sel: a_src_reg)`: the access to `a`'s register now; a pull. -/
def regA : BusTerm :=
  Mem.memOpAssumes (.const MEMORY_REG_OP) (aImm 0) (memStep 0) (.const 8) [a 0, a 1] aSrcReg

/-- `mem_op_proves(op: MEMORY_REG_OP, addr: b_offset_imm0, mem_step: b_reg_prev_mem_step, value: b,
sel: b_src_reg)` -/
def regPreB : BusTerm :=
  Mem.memOpProves (.const MEMORY_REG_OP) (bImm 0) bRegPrev (.const 8) [b 0, b 1] bSrcReg

/-- `mem_op_assumes(op: MEMORY_REG_OP, addr: b_offset_imm0, mem_step: b_mem_step, value: b,
sel: b_src_reg)` -/
def regB : BusTerm :=
  Mem.memOpAssumes (.const MEMORY_REG_OP) (bImm 0) (memStep 1) (.const 8) [b 0, b 1] bSrcReg

/-- `mem_op_proves(op: MEMORY_REG_OP, addr: store_offset, mem_step: store_reg_prev_mem_step,
value: store_reg_prev_value, sel: store_reg)`: the previous access to the register stored to left
what it held. -/
def regPreStore : BusTerm :=
  Mem.memOpProves (.const MEMORY_REG_OP) storeOffset storeRegPrev (.const 8)
    [storeRegPrevValue 0, storeRegPrevValue 1] storeReg

/-- `mem_op_assumes(op: MEMORY_REG_OP, addr: store_offset, mem_step: store_mem_step,
value: store_value, sel: store_reg)`: the register stored to holds the value stored. -/
def regStore : BusTerm :=
  Mem.memOpAssumes (.const MEMORY_REG_OP) storeOffset (memStep 2) (.const 8)
    [storeValue 0, storeValue 1] storeReg

/-- `range_check(mem_step - prev_mem_step - 1, 0, MAX_RANGE, sel)`, for `mem_step` the `k`-th of
`a_mem_step`, `b_mem_step` and `store_mem_step`: the previous access to a register is strictly
earlier, by less than `2²⁴`. -/
def regRange (k : ℕ) (prev sel : Expr) : BusTerm :=
  rangeCheck (.sub (.sub (memStep k) prev) (.const 1)) 0 (2 ^ 24 - 1) sel

/-- `range_check(flush_reg_mem_step - last_reg_mem_step[r] - 1, 0, MAX_RANGE)`: the last access to
the register `r + 1` in the segment is before the flush. -/
def flushRange (N r : ℕ) : BusTerm :=
  rangeCheckOnce (.sub (.sub (flushStep N) (lastRegStep r)) (.const 1)) 0 (2 ^ 24 - 1)

/-- `mem_op_proves(op: MEMORY_REG_OP, addr: r + 1, mem_step: last_reg_mem_step[r],
value: last_reg_value[r])`: the last access to the register `r + 1` in the segment left its last
value; a push. It reads only air values, so PIL2 sends it once per instance. -/
def flushPush (r : ℕ) : BusTerm :=
  { Mem.memOpProves (.const MEMORY_REG_OP) (.const (r + 1)) (lastRegStep r) (.const 8)
      [lastRegValue r 0, lastRegValue r 1] 1 with scope := .instance }

/-- `mem_op_assumes(op: MEMORY_REG_OP, addr: r + 1, mem_step: flush_reg_mem_step,
value: last_reg_value[r], sel: 1 - is_last_segment)`: the register `r + 1` reloaded with its last
value at the flush, which the next segment's first access to it follows on from; a pull, but in the
last segment. It reads only air values, so PIL2 sends it once per instance. -/
def flushReload (N r : ℕ) : BusTerm :=
  { Mem.memOpAssumes (.const MEMORY_REG_OP) (.const (r + 1)) (flushStep N) (.const 8)
      [lastRegValue r 0, lastRegValue r 1] (.sub (.const 1) isLastSegment) with
    scope := .instance }

/-- The flush of the registers `r1` to `r39` at the end of the segment. -/
def flushTerms (N : ℕ) : List BusTerm :=
  (List.range 39).flatMap fun r => [flushRange N r, flushPush r, flushReload N r]

/-- `direct_global_update_assumes(MEMORY_ID, [MEMORY_REG_OP, r + 1, 0, 8, 0, 0])`: a pull of the
register `r + 1` holding 0 at step 0, where its chain of accesses starts; a global term of the
system. -/
def regInit (r : ℕ) : BusTerm :=
  { kind := .assumes, busId := MEMORY_BUS_ID,
    msg := [.const MEMORY_REG_OP, .const (r + 1), .const 0, .const 8, .const 0, .const 0] }

/-- `direct_update_assumes(MAIN_CONTINUATION_ID,
[segment_number, 0, segment_initial_step, segment_initial_pc, ...segment_previous_c])` -/
def pullStart : BusTerm :=
  directUpdateAssumes MAIN_CONTINUATION_BUS_ID
    [segmentNumber, .const 0, segmentInitialStep, segmentInitialPc, segmentPreviousC 0,
      segmentPreviousC 1]

/-- `direct_update_proves(MAIN_CONTINUATION_ID,
[next_segment_number, is_last_segment, segment_next_step, segment_next_pc, ...segment_last_c])` -/
def pushEnd (N : ℕ) : BusTerm :=
  directUpdateProves MAIN_CONTINUATION_BUS_ID
    [nextSegmentNumber, isLastSegment, segmentNextStep N, segmentNextPc, segmentLastC 0,
      segmentLastC 1]

/-- `direct_global_update_proves(MAIN_CONTINUATION_ID, [0, 0, 0, BOOT_ADDR, 0, 0])`: the push of
the initial state, a global term of the system. -/
def initialState : BusTerm :=
  { kind := .proves, busId := MAIN_CONTINUATION_BUS_ID,
    msg := [.const 0, .const 0, .const 0, .const BOOT_ADDR, .const 0, .const 0] }

/-- `direct_global_update_assumes(MAIN_CONTINUATION_ID, [0, 1, 0, END_PC_ADDR, 0, 0])`: the pull of
the final state, a global term of the system. -/
def finalState : BusTerm :=
  { kind := .assumes, busId := MAIN_CONTINUATION_BUS_ID,
    msg := [.const 0, .const 1, .const 0, .const END_PC_ADDR, .const 0, .const 0] }

/-! Values on a row of an instance. -/

variable {F : Type} [CommRing F]

/-- The program counter on row `i`. -/
def pcVal (inst : Instance F) (i : ℕ) : F := inst.witness 7 i
/-- The flag on row `i`. -/
def flagVal (inst : Instance F) (i : ℕ) : F := inst.witness 6 i
/-- `set_pc` on row `i`. -/
def setPcVal (inst : Instance F) (i : ℕ) : F := inst.witness 16 i
/-- `jmp_offset1` on row `i`. -/
def jmp1Val (inst : Instance F) (i : ℕ) : F := inst.witness 17 i
/-- `jmp_offset2` on row `i`. -/
def jmp2Val (inst : Instance F) (i : ℕ) : F := inst.witness 18 i
/-- Result limb `c[k]` on row `i`. -/
def cVal (inst : Instance F) (i k : ℕ) : F := inst.witness (4 + k) i
/-- `previous_c[k]` on row `i`: the result of the previous row, or `segment_previous_c[k]` on the
first row. -/
def prevCVal (inst : Instance F) (i k : ℕ) : F :=
  if i = 0 then inst.airval (3 + k) else cVal inst (i - 1) k
/-- `next_pc` on row `i`. -/
def nextPcVal (inst : Instance F) (i : ℕ) : F :=
  setPcVal inst i * (cVal inst i 0 + jmp1Val inst i) +
    (1 - setPcVal inst i) * (pcVal inst i + jmp2Val inst i) +
    flagVal inst i * (jmp1Val inst i - jmp2Val inst i)
/-- Operand limb `a[k]` on row `i`. -/
def aVal (inst : Instance F) (i k : ℕ) : F := inst.witness k i
/-- Operand limb `b[k]` on row `i`. -/
def bVal (inst : Instance F) (i k : ℕ) : F := inst.witness (2 + k) i
/-- `is_external_op` on row `i`. -/
def extVal (inst : Instance F) (i : ℕ) : F := inst.witness 14 i
/-- `op` on row `i`. -/
def opVal (inst : Instance F) (i : ℕ) : F := inst.witness 15 i
/-- `a_offset_imm0` on row `i`: the low limb of the immediate `a`, or the address `a` is loaded
from. -/
def aOffsetVal (inst : Instance F) (i : ℕ) : F := inst.witness 9 i
/-- `b_offset_imm0` on row `i`. -/
def bOffsetVal (inst : Instance F) (i : ℕ) : F := inst.witness 12 i
/-- `a_src_mem` on row `i`. -/
def aSrcMemVal (inst : Instance F) (i : ℕ) : F := inst.witness 19 i
/-- `b_src_mem` on row `i`. -/
def bSrcMemVal (inst : Instance F) (i : ℕ) : F := inst.witness 20 i
/-- `store_mem` on row `i`. -/
def storeMemVal (inst : Instance F) (i : ℕ) : F := inst.witness 21 i
/-- `store_offset` on row `i`. -/
def storeOffsetVal (inst : Instance F) (i : ℕ) : F := inst.witness 22 i
/-- `b_src_ind` on row `i`. -/
def bSrcIndVal (inst : Instance F) (i : ℕ) : F := inst.witness 23 i
/-- `store_ind` on row `i`. -/
def storeIndVal (inst : Instance F) (i : ℕ) : F := inst.witness 24 i
/-- `ind_width` on row `i`. -/
def indWidthVal (inst : Instance F) (i : ℕ) : F := inst.witness 25 i
/-- `ind_ptr` on row `i`: the pointer of an indirect access. -/
def indPtrVal (inst : Instance F) (i : ℕ) : F := aVal inst i 0 + 2 ^ 32 * aVal inst i 1
/-- `addr1` on row `i`: the byte address `b` is loaded from. -/
def addr1Val (inst : Instance F) (i : ℕ) : F := bOffsetVal inst i + bSrcIndVal inst i * indPtrVal inst i
/-- `addr2` on row `i`: the byte address `c` is stored to. -/
def addr2Val (inst : Instance F) (i : ℕ) : F :=
  storeOffsetVal inst i + storeIndVal inst i * indPtrVal inst i
/-- The bytes of the load of `b` on row `i`. -/
def bytesBVal (inst : Instance F) (i : ℕ) : F := bSrcIndVal inst i * (indWidthVal inst i - 8) + 8
/-- The bytes of the store of `c` on row `i`. -/
def bytesCVal (inst : Instance F) (i : ℕ) : F := storeIndVal inst i * (indWidthVal inst i - 8) + 8
/-- `STEP` on row `i`. -/
def stepVal (inst : Instance F) (i : ℕ) : F := inst.airval 125 + i
/-- `a_src_reg` on row `i`. -/
def aSrcRegVal (inst : Instance F) (i : ℕ) : F := inst.witness 26 i
/-- `b_src_reg` on row `i`. -/
def bSrcRegVal (inst : Instance F) (i : ℕ) : F := inst.witness 27 i
/-- `store_reg` on row `i`. -/
def storeRegVal (inst : Instance F) (i : ℕ) : F := inst.witness 28 i
/-- `store_pc` on row `i`. -/
def storePcVal (inst : Instance F) (i : ℕ) : F := inst.witness 29 i
/-- `a_reg_prev_mem_step` on row `i`. -/
def aRegPrevVal (inst : Instance F) (i : ℕ) : F := inst.witness 30 i
/-- `b_reg_prev_mem_step` on row `i`. -/
def bRegPrevVal (inst : Instance F) (i : ℕ) : F := inst.witness 31 i
/-- `store_reg_prev_mem_step` on row `i`. -/
def storeRegPrevVal (inst : Instance F) (i : ℕ) : F := inst.witness 32 i
/-- `store_reg_prev_value[k]` on row `i`. -/
def storeRegPrevValueVal (inst : Instance F) (i k : ℕ) : F := inst.witness (33 + k) i
/-- `m32` on row `i`. -/
def m32Val (inst : Instance F) (i : ℕ) : F := inst.witness 35 i
/-- `store_value[k]` on row `i`: the value stored, the return address or `c`. -/
def storeValueVal (inst : Instance F) (i k : ℕ) : F :=
  if k = 0 then storePcVal inst i * (pcVal inst i + jmp2Val inst i - cVal inst i 0) + cVal inst i 0
  else (1 - storePcVal inst i) * cVal inst i 1

/-- The previous access `prev` is strictly before the access at `s`, by less than `2²⁴`, in the
field: what a register's range check gives. -/
def Before (s prev : F) : Prop := ∃ d : ℕ, d < 2 ^ 24 ∧ s = prev + d + 1

/-- `[MEMORY_REG_OP, r, step, 8, v0, v1]`: the message of the register `r` holding `v0, v1` at
`step`, on the memory bus. -/
def regPoint (r step v0 v1 : F) : Array F := #[(MEMORY_REG_OP : F), r, step, 8, v0, v1]

/-- The memory step of the `k`-th access of row `i`, `main_step_to_mem_step(STEP, k)`, as a
number: `RESERVED_MEM_STEPS + MAX_MEM_STEPS_PER_MAIN_STEP * STEP + k`. -/
def memStepVal {p : ℕ} (inst : Instance (ZMod p)) (i k : ℕ) : ℕ :=
  1 + 4 * ((inst.airval 125).val + i) + k

/-- The memory step of the flush at the end of the segment, `flush_reg_mem_step`, as a number:
`4 · (segment_initial_step + N)`, after the accesses of the segment's last row and before those of
the next segment's first. -/
def flushStepVal {p : ℕ} (N : ℕ) (inst : Instance (ZMod p)) : ℕ :=
  4 * ((inst.airval 125).val + N)

/-- Row `i` runs the instruction at its program counter, a valid one: its `is_external_op`, `op`,
memory flags and addresses are the instruction's. -/
def RowReads {p : ℕ} (prog : Program) (inst : Instance (ZMod p)) (i : ℕ) : Prop :=
  (prog.at (pcVal inst i)).Valid ∧
    extVal inst i = ((prog.at (pcVal inst i)).external.toNat : ZMod p) ∧
    opVal inst i = ((prog.at (pcVal inst i)).romOp : ZMod p) ∧
    aSrcMemVal inst i = ((prog.at (pcVal inst i)).aSrcMem.toNat : ZMod p) ∧
    bSrcMemVal inst i = ((prog.at (pcVal inst i)).bSrcMem.toNat : ZMod p) ∧
    storeMemVal inst i = ((prog.at (pcVal inst i)).storeMem.toNat : ZMod p) ∧
    aOffsetVal inst i = ((prog.at (pcVal inst i)).aOffset0 : ZMod p) ∧
    bOffsetVal inst i = ((prog.at (pcVal inst i)).bOffset0 : ZMod p) ∧
    storeOffsetVal inst i = ((prog.at (pcVal inst i)).storeOffset0 : ZMod p) ∧
    bSrcIndVal inst i = ((prog.at (pcVal inst i)).bSrcInd.toNat : ZMod p) ∧
    storeIndVal inst i = ((prog.at (pcVal inst i)).storeInd.toNat : ZMod p) ∧
    indWidthVal inst i = ((prog.at (pcVal inst i)).indWidth : ZMod p) ∧
    ((prog.at (pcVal inst i)).bSrcInd = true ∨ (prog.at (pcVal inst i)).storeInd = true →
      aVal inst i 1 = 0 ∨ aVal inst i 1 = 1) ∧
    aSrcRegVal inst i = ((prog.at (pcVal inst i)).aSrcReg.toNat : ZMod p) ∧
    bSrcRegVal inst i = ((prog.at (pcVal inst i)).bSrcReg.toNat : ZMod p) ∧
    storeRegVal inst i = ((prog.at (pcVal inst i)).storeReg.toNat : ZMod p) ∧
    storePcVal inst i = ((prog.at (pcVal inst i)).storePc.toNat : ZMod p) ∧
    m32Val inst i = ((prog.at (pcVal inst i)).m32.toNat : ZMod p)

/-- Row `i` loads what the memories and the registers hold, `memA` for `a` and `memB` for `b`: if it
loads `a`, its limbs are 32-bit and stand for the word of the 8 bytes at its byte address in `memA`,
and the same for `b` in `memB`; if it loads `b` indirectly, its address is a number below `2³³`, and
`b` stands for the `ind_width` bytes there; and if it reads `a` or `b` from a register, its limbs
are 32-bit and stand for the register's value in `regs`. -/
def LoadsFrom {p : ℕ} (memA memB regs : ℕ → ℕ) (inst : Instance (ZMod p)) (i : ℕ) : Prop :=
  (aSrcMemVal inst i = 1 → (aVal inst i 0).val < 2 ^ 32 ∧ (aVal inst i 1).val < 2 ^ 32 ∧
    limbs (aVal inst i 0) (aVal inst i 1) = load8 memA (aOffsetVal inst i).val) ∧
  (bSrcMemVal inst i = 1 → (bVal inst i 0).val < 2 ^ 32 ∧ (bVal inst i 1).val < 2 ^ 32 ∧
    limbs (bVal inst i 0) (bVal inst i 1) = load8 memB (bOffsetVal inst i).val) ∧
  (bSrcIndVal inst i = 1 → (bVal inst i 0).val < 2 ^ 32 ∧ (bVal inst i 1).val < 2 ^ 32 ∧
    (addr1Val inst i).val < 2 ^ 33 ∧
    limbs (bVal inst i 0) (bVal inst i 1) =
      loadN memB (addr1Val inst i).val (indWidthVal inst i).val) ∧
  (aSrcRegVal inst i = 1 → (aVal inst i 0).val < 2 ^ 32 ∧ (aVal inst i 1).val < 2 ^ 32 ∧
    limbs (aVal inst i 0) (aVal inst i 1) = regs (aOffsetVal inst i).val) ∧
  (bSrcRegVal inst i = 1 → (bVal inst i 0).val < 2 ^ 32 ∧ (bVal inst i 1).val < 2 ^ 32 ∧
    limbs (bVal inst i 0) (bVal inst i 1) = regs (bOffsetVal inst i).val)

end Main

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-- No two instructions of a valid program share an address in the field either: the addresses are
below `2³²`, and `p` above. -/
lemma Program.Valid.addrField {prog : Program} (hprog : prog.Valid) :
    ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s := by
  have hp := (Fact.out : 2 ^ 36 < p)
  intro r hr s hs h
  have := hprog.addrs r hr
  have := hprog.addrs s hs
  exact hprog.addr r hr s hs (natCast_inj (by omega) (by omega) h)

/-- An integer in `[0, 2³²)` whose image in the field is the address of instruction `r` is that
address. -/
lemma Program.Valid.eq_addr {prog : Program} (hprog : prog.Valid) {r : ℕ} (hr : r < prog.size)
    {pc : ℤ} (h0 : 0 ≤ pc) (h1 : pc < 2 ^ 32) (h : (pc : ZMod p) = prog.addr r) :
    pc = prog.addr r := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have := hprog.addrs r hr
  have e : ((pc.toNat : ℕ) : ZMod p) = prog.addr r := by
    rw [← h, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have := natCast_inj (p := p) (by omega) (by omega) e
  omega

/-- The instruction a valid program has at an integer address is the one the field holds at its
image, for an address in `[0, 2³²)`. -/
lemma Program.Valid.at_intCast {prog : Program} (hprog : prog.Valid) {pc : ℤ} (h0 : 0 ≤ pc)
    (h1 : pc < 2 ^ 32) : prog.at (pc : ZMod p) = prog.at pc := by
  rcases Program.at_cases' prog pc with ⟨r, hr, e, he⟩ | ⟨hno, he⟩
  · rw [he, prog.at_eq hprog.addrField hr (by rw [← e]; push_cast; rfl)]
  · rcases Program.at_cases' prog (pc : ZMod p) with ⟨r, hr, e, he'⟩ | ⟨-, he'⟩
    · exact absurd (hprog.eq_addr hr h0 h1 e.symm).symm (hno r hr)
    · rw [he, he']

open Main in
/-- Main on `N` rows, as data: its witness columns, its fixed columns `SEGMENT_L1` and
`SEGMENT_STEP`, its air values, its constraints and its bus terms, transcribed from the PIL in
the module docstring. -/
def mainAir (N : ℕ) : Air where
  name := "Main"
  N := N
  witness := ["a[0]", "a[1]", "b[0]", "b[1]", "c[0]", "c[1]", "flag", "pc", "a_src_imm",
    "a_offset_imm0", "a_imm1", "b_src_imm", "b_offset_imm0", "b_imm1", "is_external_op", "op",
    "set_pc", "jmp_offset1", "jmp_offset2", "a_src_mem", "b_src_mem", "store_mem", "store_offset",
    "b_src_ind", "store_ind", "ind_width", "a_src_reg", "b_src_reg", "store_reg", "store_pc",
    "a_reg_prev_mem_step", "b_reg_prev_mem_step", "store_reg_prev_mem_step",
    "store_reg_prev_value[0]", "store_reg_prev_value[1]", "m32", "is_precompiled"]
  fixed := [firstRow, { name := "SEGMENT_STEP", value := fun r => r }]
  airvals := ["is_last_segment", "segment_number", "segment_initial_pc", "segment_previous_c[0]",
    "segment_previous_c[1]", "segment_next_pc", "segment_last_c[0]", "segment_last_c[1]"] ++
    ((List.range 39).flatMap fun r => [s!"last_reg_value[{r}][0]", s!"last_reg_value[{r}][1]",
      s!"last_reg_mem_step[{r}]"]) ++ ["segment_initial_step"]
  constraints := [
    srcA 0, srcB 0, immA 0, immB 0, flagC 0, copybC 0,
    srcA 1, srcB 1, immA 1, immB 1, flagC 1, copybC 1,
    flagFlag, copybFlag, flagSetPc, setPcC1, pcExpected,
    boolean flag, boolean aSrcImm, boolean bSrcImm, boolean isExternalOp, boolean setPc,
    initialPc, lastPc, lastC 0, lastC 1, boolean isLastSegment,
    boolean aSrcMem, boolean bSrcMem, boolean storeMem, boolean bSrcInd, boolean storeInd, indHigh,
    boolean aSrcReg, boolean bSrcReg, boolean storeReg, boolean storePc, boolean m32,
    boolean isPrecompiled]
  busTerms := [rangeCheck segmentNumber 0 (MAX_STEPS / N - 1), assumeOp, readRom, loadA, loadB,
    storeC, regPreA, regA, regPreB, regB, regPreStore, regStore,
    regRange 0 aRegPrev aSrcReg, regRange 1 bRegPrev bSrcReg,
    regRange 2 storeRegPrev storeReg,
    pullStart, pushEnd N] ++ flushTerms N

/-! ## Reading a Row -/

namespace Main

variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {i : ℕ}

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The first fixed column of Main is `SEGMENT_L1`, `1` on the first row only. -/
lemma hL1 : (mainAir N).fixed[0]? = some firstRow := rfl

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- What `previous_c` reads on row `i`. -/
lemma eval_previousC {k : ℕ} (hi : i < N) :
    (previousC k).eval ((mainAir N).env publics inst) i = prevCVal inst i k := by
  cases i with
  | zero =>
    simp [previousC, L1, segmentPreviousC, prevCVal,
      eval_firstRow hL1 (show 0 < (mainAir N).N from hi)]
  | succ j =>
    simp [previousC, L1, cPrev, prevCVal, cVal,
      eval_firstRow hL1 (show j + 1 < (mainAir N).N from hi),
      Air.eval_witness_prev _ _ (show j + 1 < (mainAir N).N from hi)]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- What `expected_current_pc` reads on row `i + 1`: `next_pc` on row `i`. -/
lemma eval_expectedPc (hi : i + 1 < N) :
    expectedPc.eval ((mainAir N).env publics inst) (i + 1) = nextPcVal inst i := by
  simp [expectedPc, setPcPrev, cPrev, jmp1Prev, jmp2Prev, pcPrev, flagPrev, nextPcVal, setPcVal,
    cVal, jmp1Val, jmp2Val, pcVal, flagVal,
    Air.eval_witness_prev _ _ (show i + 1 < (mainAir N).N from hi)]

omit [Fact (2 ^ 36 < p)] in
/-- `SEGMENT_L1` on the first row. -/
lemma eval_L1_first (hN : 0 < N) : L1.eval ((mainAir N).env publics inst) 0 = 1 := by
  rw [L1, eval_firstRow hL1 (show 0 < (mainAir N).N from hN)]
  simp

omit [Fact (2 ^ 36 < p)] in
/-- `SEGMENT_LAST` on the last row. -/
lemma eval_LN_last (hN : 0 < N) : LN.eval ((mainAir N).env publics inst) (N - 1) = 1 := by
  rw [LN, eval_firstRow_next hL1 (show N - 1 < (mainAir N).N by simp [mainAir]; omega)]
  simp [mainAir]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- What `next_pc` reads on row `i`. -/
lemma eval_nextPc
    (hi : i < N) : nextPc.eval ((mainAir N).env publics inst) i = nextPcVal inst i := by
  simp [nextPc, nextPcVal, c, pc, flag, setPc, jmp1, jmp2, cVal, pcVal, flagVal, setPcVal,
    jmp1Val, jmp2Val, Air.eval_witness_cur _ _ (show i < (mainAir N).N from hi)]

omit [Fact (2 ^ 36 < p)] in
/-- A boolean column is 0 or 1. -/
lemma eval_bool {x : Expr} (hc : (mainAir N).ConstraintsHold publics inst)
    (hx : boolean x ∈ (mainAir N).constraints) (hi : i < N) :
    x.eval ((mainAir N).env publics inst) i = 0 ∨ x.eval ((mainAir N).env publics inst) i = 1 := by
  have e := hc _ hx i hi
  simp only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero,
    sub_zero] at e
  rcases mul_eq_zero.1 e with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.1 h).symm

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- What `STEP` reads on row `i`. -/
lemma eval_step
    (hi : i < N) : step.eval ((mainAir N).env publics inst) i = stepVal inst i := by
  simp [step, segmentInitialStep, segStep, stepVal, Air.env, mainAir, rowAt_zero hi]

omit [Fact (2 ^ 36 < p)] in
/-- The operation is pulled with selector `is_external_op`: 0 or 1. -/
lemma assumeOp_sel (hc : (mainAir N).ConstraintsHold publics inst) (hi : i < N) :
    assumeOp.mult.eval ((mainAir N).env publics inst) i = 0 ∨
      assumeOp.mult.eval ((mainAir N).env publics inst) i = 1 :=
  eval_bool hc (x := isExternalOp) (by simp [mainAir]) hi

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The row terms of Main. -/
lemma mainAir_rowTerms :
    (mainAir N).rowTerms = [rangeCheck segmentNumber 0 (MAX_STEPS / N - 1), assumeOp, readRom,
      loadA, loadB, storeC, regPreA, regA, regPreB, regB, regPreStore, regStore,
      regRange 0 aRegPrev aSrcReg, regRange 1 bRegPrev bSrcReg,
      regRange 2 storeRegPrev storeReg] := by
  simp [Air.rowTerms, mainAir, assumeOp, readRom, loadA, loadB, storeC, regPreA, regA, regPreB,
    regB, regPreStore, regStore, regRange, pullStart, pushEnd, flushTerms, flushRange, flushPush,
    flushReload, List.filter_flatMap]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The terms Main sends once per instance: where its segment starts and ends, and the flush of
the registers. -/
lemma mainAir_instanceTerms :
    (mainAir N).instanceTerms = [pullStart, pushEnd N] ++ flushTerms N := by
  simp [Air.instanceTerms, mainAir, assumeOp, readRom, loadA, loadB, storeC, regPreA, regA, regPreB,
    regB, regPreStore, regStore, regRange, pullStart, pushEnd, flushTerms, flushRange, flushPush,
    flushReload, List.filter_flatMap]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The flush terms are, for each register, its range check, its push and its reload. -/
lemma mem_flushTerms {t : BusTerm} :
    t ∈ flushTerms N ↔ ∃ r < 39, t = flushRange N r ∨ t = flushPush r ∨ t = flushReload N r := by
  simp [flushTerms]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- Every flush term is on the memory bus, with a message of 6 values, or on the range bus of the
register steps, with one. -/
lemma flushTerms_bus {t : BusTerm} (ht : t ∈ flushTerms N) :
    (t.busId = MEMORY_BUS_ID ∧ t.msg.length = 6) ∨
      (t.busId = rangeBusId 0 (2 ^ 24 - 1) ∧ t.msg.length = 1) := by
  obtain ⟨r, -, rfl | rfl | rfl⟩ := mem_flushTerms.1 ht <;>
    simp [flushRange, flushPush, flushReload]

omit [Fact (2 ^ 36 < p)] in
/-- What the `k`-th memory step reads on row `i`. -/
lemma eval_memStep (hi : i < N) (k : ℕ) :
    (memStep k).eval ((mainAir N).env publics inst) i =
      (memStepVal inst i k : ZMod p) := by
  rw [memStep, Mem.mainStepToMemStep, Expr.eval_add', Expr.eval_add', Expr.eval_mul', eval_step hi]
  simp [memStepVal, stepVal, RESERVED_MEM_STEPS, MAX_MEM_STEPS_PER_MAIN_STEP]

omit [Fact (2 ^ 36 < p)] in
/-- What the step of the flush reads. -/
lemma eval_flushStep (j : ℕ) :
    (flushStep N).eval ((mainAir N).env publics inst) j = (flushStepVal N inst : ZMod p) := by
  simp [flushStep, flushStepVal, segmentInitialStep, Mem.mainStepToMemStep, RESERVED_MEM_STEPS,
    MAX_MEM_STEPS_PER_MAIN_STEP]
  ring

end Main

/-! ## One Row Is One Step -/

omit [Fact (2 ^ 36 < p)] in
/-- An operand is read from where the instruction says: its 64-bit immediate, a word of memory, a
register, or the previous result. Either way it is 32-bit limbs, if the previous result, the word
and the register are. -/
lemma operand_src {srcImm srcMem srcReg : Bool} {imm m rv : ℕ} (hp : 2 ^ 32 < p)
    (himm : imm < 2 ^ 64) (hexcl : srcImm = true → srcMem = false)
    (hexclR : srcReg = true → srcImm = false ∧ srcMem = false)
    {sI sM sR x0 x1 i0 i1 c0 c1 : ZMod p} (hsI : sI = (srcImm.toNat : ZMod p))
    (hsM : sM = (srcMem.toNat : ZMod p)) (hsR : sR = (srcReg.toNat : ZMod p))
    (hi0 : srcImm = true → i0 = ((imm % 2 ^ 32 : ℕ) : ZMod p))
    (hi1 : srcImm = true → i1 = ((imm / 2 ^ 32 : ℕ) : ZMod p))
    (hsrc0 : (1 - sI - sM - sR) * (x0 - c0) = 0) (hsrc1 : (1 - sI - sM - sR) * (x1 - c1) = 0)
    (himm0 : sI * (x0 - i0) = 0) (himm1 : sI * (x1 - i1) = 0)
    (hc0 : c0.val < 2 ^ 32) (hc1 : c1.val < 2 ^ 32)
    (hmem : srcMem = true → x0.val < 2 ^ 32 ∧ x1.val < 2 ^ 32 ∧ limbs x0 x1 = m)
    (hreg : srcReg = true → x0.val < 2 ^ 32 ∧ x1.val < 2 ^ 32 ∧ limbs x0 x1 = rv) :
    x0.val < 2 ^ 32 ∧ x1.val < 2 ^ 32 ∧
      limbs x0 x1 = if srcImm then imm else if srcMem then m else if srcReg then rv
        else limbs c0 c1 := by
  cases srcReg
  · simp only [Bool.toNat_false, Nat.cast_zero] at hsR
    subst hsR
    simp only [sub_zero] at hsrc0 hsrc1
    cases srcImm <;> cases srcMem
    · simp only [Bool.toNat_false, Nat.cast_zero] at hsI hsM
      subst hsI hsM
      simp only [sub_zero, one_mul, sub_eq_zero] at hsrc0 hsrc1
      subst hsrc0 hsrc1
      exact ⟨hc0, hc1, by simp⟩
    · obtain ⟨h0, h1, h⟩ := hmem rfl
      exact ⟨h0, h1, by simpa using h⟩
    · simp only [Bool.toNat_true, Nat.cast_one] at hsI
      subst hsI
      simp only [one_mul, sub_eq_zero] at himm0 himm1
      have hi0 := hi0 rfl
      have hi1 := hi1 rfl
      subst himm0 himm1 hi0 hi1
      obtain ⟨h, b0, b1⟩ := limbs_split hp himm
      exact ⟨b0, b1, by simpa using h⟩
    · exact absurd (hexcl rfl) (by decide)
  · obtain ⟨hI, hM⟩ := hexclR rfl
    obtain ⟨h0, h1, h⟩ := hreg rfl
    exact ⟨h0, h1, by simpa [hI, hM] using h⟩

omit [Fact (2 ^ 36 < p)] in
/-- A pointer of a 32-bit low limb and a high limb 0 or 1 is a number below `2³³`: in the field,
`lo + 2³² · hi`. -/
lemma indPtr_limbs {lo hi : ZMod p} (hlo : lo.val < 2 ^ 32) (hhi : hi = 0 ∨ hi = 1) :
    limbs lo hi < 2 ^ 33 ∧ ((limbs lo hi : ℕ) : ZMod p) = lo + 2 ^ 32 * hi := by
  have hp := (Fact.out : p.Prime).two_le
  have : Fact (1 < p) := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · rcases hhi with rfl | rfl <;> simp [limbs, ZMod.val_one] <;> omega
  · simp only [limbs]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    norm_num

omit [Fact (2 ^ 36 < p)] in
/-- An indirect address read as a number: if `offset + a` is, in the field, a number below `2³³`,
then it is that number, `a + offset` without wrapping. -/
lemma indAddr_of_field (hp : 2 ^ 34 < p) {a X : ℕ} {off : ℤ} (ha : a < 2 ^ 33)
    (hoff : off.natAbs < 2 ^ 32) (hX : X < 2 ^ 33)
    (h : (off : ZMod p) + (a : ZMod p) = (X : ZMod p)) : indAddr a off = X := by
  have e := intCast_inj (p := p) (a := (a : ℤ) + off) (b := X) (by push_cast; linear_combination h)
    (by rw [abs_lt]; constructor <;> omega)
  simp only [indAddr, e, Int.toNat_natCast]

/-- No row runs the machine's own `HALT`. -/
lemma halt_absurd {f : ZMod p} (h1 : (1 - (OP_HALT : ZMod p)) * (1 - f) = 0)
    (h2 : (OP_HALT : ZMod p) * f = 0) : False := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hne (n : ℕ) (hn : n < 2 ^ 36) (hn' : n ≠ OP_HALT) : (OP_HALT : ZMod p) ≠ n := fun h =>
    hn' (natCast_inj (p := p) (by simp [OP_HALT]; omega) (by omega) h).symm
  have hf : f = 0 := (mul_eq_zero.1 h2).resolve_left (by
    simpa using hne 0 (by norm_num) (by simp [OP_HALT]))
  rw [hf, sub_zero, mul_one, sub_eq_zero] at h1
  exact hne 1 (by norm_num) (by simp [OP_HALT]) (by simpa using h1.symm)

open Main in
/-- On row `i` of an instance, a computed jump has `c[1] = 0`: the constraint `set_pc * c[1] = 0`,
with `set_pc` the flag of the instruction the row reads from the ROM. -/
lemma mainAir_narrow (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) (hprog : prog.Valid)
    (publics : ℕ → ZMod p) (inst : Instance (ZMod p))
    (hc : (mainAir N).ConstraintsHold publics inst)
    (hg : (mainAir N).Guarantees channels publics inst) {i : ℕ} (hi : i < N) :
    (prog.at (pcVal inst i)).setPc = true → cVal inst i 1 = 0 := by
  intro hset
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < (mainAir N).N := hi
  -- the row reads the ROM row `r`
  obtain ⟨r, hr, hpc, -, -, -, -, -, -, -, -, -, hfl⟩ := romLookup_guarantees h_rom
    (Air.guarantees_of_rowTerm hg (t := readRom) (by simp [Air.rowTerms, mainAir, readRom])
      hi' trivial)
  simp only [Main.pc, Air.eval_witness_cur _ _ hi'] at hpc
  have hat : prog.at (pcVal inst i) = prog.instr r := prog.at_eq hprog.addrField hr hpc.symm
  -- its flag `set_pc`, unpacked
  have bool (x : Expr) (hx : boolean x ∈ (mainAir N).constraints) :
      x.eval ((mainAir N).env publics inst) i *
        (1 - x.eval ((mainAir N).env publics inst) i) = 0 := by
    have e := hc _ hx i hi'
    simpa only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero,
      sub_zero] using e
  simp only [romFlags, Expr.eval_add', Expr.eval_mul', Expr.eval_const, Int.cast_one,
    Int.cast_ofNat] at hfl
  obtain ⟨-, -, -, -, -, -, dS, -⟩ :=
    (prog.instr r).flags_decode (by omega)
    (bool aSrcImm (by simp [mainAir])) (bool aSrcMem (by simp [mainAir]))
    (bool bSrcImm (by simp [mainAir])) (bool bSrcMem (by simp [mainAir]))
    (bool isExternalOp (by simp [mainAir])) (bool storeMem (by simp [mainAir]))
    (bool setPc (by simp [mainAir])) (bool storeInd (by simp [mainAir]))
    (bool bSrcInd (by simp [mainAir])) (bool aSrcReg (by simp [mainAir]))
    (bool bSrcReg (by simp [mainAir])) (bool storeReg (by simp [mainAir]))
    (bool storePc (by simp [mainAir])) (bool m32 (by simp [mainAir]))
    (bool isPrecompiled (by simp [mainAir])) hfl
  rw [← hat, hset, Bool.toNat_true, Nat.cast_one] at dS
  -- `set_pc * c[1] = 0`
  have e := hc setPcC1 (by simp [mainAir]) i hi'
  simp only [setPcC1, setPc, Main.c, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
    Int.cast_zero, sub_zero, Air.eval_witness_cur _ _ hi'] at e dS
  rw [dS, one_mul] at e
  exact e

open Main in
/-- Row `i` of an instance is one step of the machine, from any memory its loads agree with: from
its program counter, the previous result in 32-bit limbs and that memory, a step reaches `next_pc`,
the row's result, also in 32-bit limbs, and the memory with the result stored, if it is; and its
operands are the step's. It needs the row's constraints and its guarantees on the operation bus
and the ROM bus. -/
theorem mainAir_step (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) (hprog : prog.Valid)
    (publics : ℕ → ZMod p) (inst : Instance (ZMod p))
    (hc : (mainAir N).ConstraintsHold publics inst)
    (hg : (mainAir N).Guarantees channels publics inst)
    {i : ℕ} (hi : i < N) (h0 : (prevCVal inst i 0).val < 2 ^ 32)
    (h1 : (prevCVal inst i 1).val < 2 ^ 32) {pcZ : ℤ} (hz0 : 0 ≤ pcZ) (hz1 : pcZ < 2 ^ 32)
    (hzE : (pcZ : ZMod p) = pcVal inst i) (f : ℕ × ℕ) (mem regs : ℕ → ℕ)
    (hload : LoadsFrom (withFree mem f.1) (withFree mem f.2) regs inst i) :
    (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      ((State.step prog f ⟨pcZ, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem, regs⟩).pc :
        ZMod p) = nextPcVal inst i ∧
      State.step prog f ⟨pcZ, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem, regs⟩ =
        ⟨(State.step prog f ⟨pcZ, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem, regs⟩).pc,
          limbs (cVal inst i 0) (cVal inst i 1),
          (prog.at (pcVal inst i)).store (limbs (aVal inst i 0) (aVal inst i 1)) mem
            (limbs (storeValueVal inst i 0) (storeValueVal inst i 1)),
          (prog.at (pcVal inst i)).storeRegs regs
            (limbs (storeValueVal inst i 0) (storeValueVal inst i 1))⟩ ∧
      (⟨pcZ, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem, regs⟩ :
        State).OutputAgrees prog f (publicOutput publics) ∧
      limbs (aVal inst i 0) (aVal inst i 1) =
        (prog.at (pcVal inst i)).srcA (limbs (prevCVal inst i 0) (prevCVal inst i 1))
          (withFree mem f.1) regs ∧
      limbs (bVal inst i 0) (bVal inst i 1) =
        (prog.at (pcVal inst i)).srcB (limbs (aVal inst i 0) (aVal inst i 1))
          (limbs (prevCVal inst i 0) (prevCVal inst i 1)) (withFree mem f.2) regs ∧
      (aVal inst i 0).val < 2 ^ 32 ∧ (aVal inst i 1).val < 2 ^ 32 ∧
      (storeValueVal inst i 0).val < 2 ^ 32 ∧ (storeValueVal inst i 1).val < 2 ^ 32 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < (mainAir N).N := hi
  have holds (e : Expr) (he : e ∈ (mainAir N).constraints) :
      e.eval ((mainAir N).env publics inst) i = 0 := hc e he i hi'
  -- the row runs the instruction of the ROM row `r`
  obtain ⟨r, hr, hpc, ha0, ha1, hb0, hb1, hw, hop, hst, hj1, hj2, hfl⟩ := romLookup_guarantees h_rom
    (Air.guarantees_of_rowTerm hg (t := readRom) (by simp [Air.rowTerms, mainAir, readRom])
      hi' trivial)
  simp only [Main.pc, aImm, bImm, Main.op, storeOffset, jmp1, jmp2, indWidth,
    Air.eval_witness_cur _ _ hi'] at hpc ha0 ha1 hb0 hb1 hw hop hst hj1 hj2
  have hv := hprog.instr r hr
  have hat : prog.at (pcVal inst i) = prog.instr r := prog.at_eq hprog.addrField hr hpc.symm
  -- the machine's program counter is the ROM row's address
  have hpcZ : pcZ = prog.addr r := hprog.eq_addr hr hz0 hz1 (hzE.trans hpc)
  have hatZ : prog.at pcZ = prog.instr r := by
    rw [← hprog.at_intCast (p := p) hz0 hz1, hzE, hat]
  have hval : pcZ.toNat = (pcVal inst i).val := by
    rw [pcVal, hpc, val_natCast_of_lt (by have := hprog.addrs r hr; omega), hpcZ, Int.toNat_natCast]
  -- its flags, unpacked
  have bool (x : Expr) (hx : boolean x ∈ (mainAir N).constraints) :
      x.eval ((mainAir N).env publics inst) i *
        (1 - x.eval ((mainAir N).env publics inst) i) = 0 := by
    have e := holds _ hx
    simpa only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero,
      sub_zero] using e
  have b1 := bool aSrcImm (by simp [mainAir])
  have b2 := bool aSrcMem (by simp [mainAir])
  have b3 := bool bSrcImm (by simp [mainAir])
  have b4 := bool bSrcMem (by simp [mainAir])
  have b5 := bool isExternalOp (by simp [mainAir])
  have b6 := bool storeMem (by simp [mainAir])
  have b7 := bool setPc (by simp [mainAir])
  have b8 := bool storeInd (by simp [mainAir])
  have b9 := bool bSrcInd (by simp [mainAir])
  have b10 := bool aSrcReg (by simp [mainAir])
  have b11 := bool bSrcReg (by simp [mainAir])
  have b12 := bool storeReg (by simp [mainAir])
  have b13 := bool storePc (by simp [mainAir])
  have b14 := bool m32 (by simp [mainAir])
  have b15 := bool isPrecompiled (by simp [mainAir])
  simp only [romFlags, Expr.eval_add', Expr.eval_mul', Expr.eval_const, Int.cast_one,
    Int.cast_ofNat] at hfl
  obtain ⟨dA, dAM, dB, dBM, dE, dSM, dS, dSI, dBI, dAR, dBR, dSR, dSP, dM, -⟩ :=
    (prog.instr r).flags_decode (by omega) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      hfl
  simp only [aSrcImm, aSrcMem, bSrcImm, bSrcMem, isExternalOp, storeMem, setPc, storeInd, bSrcInd,
    Air.eval_witness_cur _ _ hi'] at dA dAM dB dBM dE dSM dS dSI dBI
  simp only [aSrcReg, bSrcReg, storeReg, storePc, Air.eval_witness_cur _ _ hi'] at dAR dBR dSR dSP
  simp only [m32, Air.eval_witness_cur _ _ hi'] at dM
  -- the operands
  have row (e : Expr) (he : e ∈ (mainAir N).constraints) := holds e he
  have sa0 := row (srcA 0) (by simp [mainAir])
  have sa1 := row (srcA 1) (by simp [mainAir])
  have sb0 := row (srcB 0) (by simp [mainAir])
  have sb1 := row (srcB 1) (by simp [mainAir])
  have ia0 := row (immA 0) (by simp [mainAir])
  have ia1 := row (immA 1) (by simp [mainAir])
  have ib0 := row (immB 0) (by simp [mainAir])
  have ib1 := row (immB 1) (by simp [mainAir])
  have ih := row indHigh (by simp [mainAir])
  simp only [srcA, srcB, immA, immB, aSrcC, bSrcC, indHigh, Main.a, Main.b, aImm, bImm, aSrcImm,
    bSrcImm, aSrcMem, bSrcMem, bSrcInd, storeInd, aSrcReg, bSrcReg, Expr.eval_sub', Expr.eval_mul',
    Expr.eval_add', Expr.eval_const, Int.cast_one, Int.cast_zero, sub_zero,
    Air.eval_witness_cur _ _ hi', eval_previousC hi] at sa0 sa1 sb0 sb1 ia0 ia1 ib0 ib1 ih
  -- `a_offset_imm0` is the instruction's address or register, unless `a` is an immediate
  have hoffA : (prog.instr r).aSrcImm = false → (prog.instr r).aImm < 2 ^ 33 →
      (aOffsetVal inst i).val = (prog.instr r).aImm := by
    intro hI hlt
    rw [aOffsetVal, show inst.witness 9 i = _ from ha0]
    simp only [Instr.aOffset0, hI, Bool.false_eq_true, ite_false]
    exact val_natCast_of_lt (by omega)
  -- a load reads the word at the instruction's address
  have loadA : (prog.instr r).aSrcMem = true → (inst.witness 0 i).val < 2 ^ 32 ∧
      (inst.witness 1 i).val < 2 ^ 32 ∧ limbs (inst.witness 0 i) (inst.witness 1 i) =
        load8 (withFree mem f.1) (prog.instr r).aImm := by
    intro h
    have hI : (prog.instr r).aSrcImm = false := by
      cases h' : (prog.instr r).aSrcImm
      · rfl
      · simp [hv.aSrc h'] at h
    rw [← hoffA hI (hv.aMem h)]
    exact hload.1 (by rw [aSrcMemVal, dAM, h]; simp)
  -- a register holds the operand
  have regA : (prog.instr r).aSrcReg = true → (inst.witness 0 i).val < 2 ^ 32 ∧
      (inst.witness 1 i).val < 2 ^ 32 ∧ limbs (inst.witness 0 i) (inst.witness 1 i) =
        regs (prog.instr r).aImm := by
    intro h
    obtain ⟨hI, -, -, hr39⟩ := hv.aReg h
    rw [← hoffA hI (by omega)]
    exact hload.2.2.2.1 (by rw [aSrcRegVal, dAR, h]; simp)
  obtain ⟨xa0, xa1, hA⟩ := operand_src (by omega) hv.aImm hv.aSrc
    (fun h => ⟨(hv.aReg h).1, (hv.aReg h).2.1⟩) dA dAM dAR
    (fun h => by rw [ha0]; simp [Instr.aOffset0, h]) (fun h => by rw [ha1]; simp [Instr.aImm1, h])
    sa0 sa1 ia0 ia1 h0 h1 loadA regA
  -- operand `b`: as `a`, or loaded indirectly from `a + offset`
  have hB : (inst.witness (2 + 0) i).val < 2 ^ 32 ∧ (inst.witness (2 + 1) i).val < 2 ^ 32 ∧
      limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i) =
        (prog.instr r).srcB (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (prevCVal inst i 0) (prevCVal inst i 1)) (withFree mem f.2) regs := by
    cases hind : (prog.instr r).bSrcInd
    · -- not indirect: an immediate, a word of memory or the previous result
      rw [hind, Bool.toNat_false, Nat.cast_zero] at dBI
      rw [dBI, sub_zero] at sb0 sb1
      have hoffB : (prog.instr r).bSrcImm = false → (prog.instr r).bImm < 2 ^ 33 →
          (bOffsetVal inst i).val = (prog.instr r).bImm := by
        intro hI hlt
        rw [bOffsetVal, hb0]
        simp only [Instr.bOffset0, hind, hI, Bool.false_eq_true, ite_false, Int.cast_natCast]
        exact val_natCast_of_lt (by omega)
      have loadB : (prog.instr r).bSrcMem = true → (inst.witness (2 + 0) i).val < 2 ^ 32 ∧
          (inst.witness (2 + 1) i).val < 2 ^ 32 ∧
          limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i) =
            load8 (withFree mem f.2) (prog.instr r).bImm := by
        intro h
        have hI : (prog.instr r).bSrcImm = false := by
          cases h' : (prog.instr r).bSrcImm
          · rfl
          · simp [hv.bSrc h'] at h
        rw [← hoffB hI (hv.bMem h)]
        exact hload.2.1 (by rw [bSrcMemVal, dBM, h]; simp)
      have regB : (prog.instr r).bSrcReg = true → (inst.witness (2 + 0) i).val < 2 ^ 32 ∧
          (inst.witness (2 + 1) i).val < 2 ^ 32 ∧
          limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i) = regs (prog.instr r).bImm := by
        intro h
        obtain ⟨hI, -, -, -, hr39⟩ := hv.bReg h
        rw [← hoffB hI (by omega)]
        exact hload.2.2.2.2 (by rw [bSrcRegVal, dBR, h]; simp)
      obtain ⟨xb0, xb1, hB⟩ := operand_src (by omega) hv.bImm hv.bSrc
        (fun h => ⟨(hv.bReg h).1, (hv.bReg h).2.1⟩) dB dBM dBR
        (fun h => by
          rw [hb0]
          simp only [Instr.bOffset0, hind, h, Bool.false_eq_true, ite_false, ite_true,
            Int.cast_natCast])
        (fun h => by rw [hb1]; simp [Instr.bImm1, h]) sb0 sb1 ib0 ib1 h0 h1 loadB regB
      refine ⟨xb0, xb1, ?_⟩
      rw [hB]
      simp only [Instr.srcB, hind, Bool.false_eq_true, ite_false]
    · -- indirect: the `ind_width` bytes at `a + offset`, with `a` the 33-bit pointer
      obtain ⟨hI, hM⟩ := hv.bInd hind
      rw [hind, Bool.toNat_true, Nat.cast_one] at dBI
      obtain ⟨xb0, xb1, haddr, hload⟩ := hload.2.2.1 (by rw [bSrcIndVal, dBI])
      -- the pointer's high limb is 0 or 1
      have ha1b : inst.witness 1 i = 0 ∨ inst.witness 1 i = 1 := by
        rw [dBI] at ih
        have hS : inst.witness 24 i = 0 ∨ inst.witness 24 i = 1 := by
          have h := b8
          simp only [storeInd, Air.eval_witness_cur _ _ hi'] at h
          rcases mul_eq_zero.1 h with h' | h'
          · exact .inl h'
          · exact .inr (sub_eq_zero.1 h').symm
        have h2 : (2 : ZMod p) ≠ 0 := fun h => by
          have := natCast_inj (p := p) (m := 2) (n := 0) (by omega) (by omega) (by simpa using h)
          omega
        rcases mul_eq_zero.1 ih with h | h
        · rcases mul_eq_zero.1 h with h | h
          · rcases hS with h' | h' <;> rw [h'] at h
            · simp at h
            · exact absurd (by linear_combination h) h2
          · exact .inl h
        · exact .inr (sub_eq_zero.1 h).symm
      obtain ⟨hlt, hcast⟩ := indPtr_limbs xa0 ha1b
      have eaddr : (addr1Val inst i).val =
          indAddr (limbs (inst.witness 0 i) (inst.witness 1 i)) (prog.instr r).bIndOffset := by
        refine (indAddr_of_field (lt_trans (by norm_num) hp) hlt hv.bIndOffset haddr ?_).symm
        rw [ZMod.natCast_zmod_val, hcast]
        simp only [addr1Val, indPtrVal, bOffsetVal, bSrcIndVal, aVal, hb0, Instr.bOffset0, hind,
          ite_true, dBI, one_mul]
      have ewidth : (indWidthVal inst i).val = (prog.instr r).indWidth := by
        rw [indWidthVal, hw, val_natCast_of_lt]
        have := hv.indWidth (.inl hind); omega
      refine ⟨xb0, xb1, ?_⟩
      simp only [bVal] at hload
      -- an indirect load of `b` is not a read from a register
      have hR : (prog.instr r).bSrcReg = false := by
        cases h : (prog.instr r).bSrcReg
        · rfl
        · simp [(hv.bReg h).2.2.1] at hind
      rw [hload, eaddr, ewidth]
      simp only [Instr.srcB, hind, hI, hM, hR, Bool.false_eq_true, ite_false, ite_true]
  obtain ⟨xb0, xb1, hB⟩ := hB
  -- an external operation: the operation bus's guarantee
  have opg (hext : (prog.instr r).external = true) :
      (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
        limbs (cVal inst i 0) (cVal inst i 1) = opResult (prog.instr r).op
          (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) ∧
        flagVal inst i = (opFlag (prog.instr r).op (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) : ZMod p) ∧
        OpPublic (publicOutput publics) (prog.instr r).op (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) := by
    have dE' : isExternalOp.eval ((mainAir N).env publics inst) i = 1 := by
      simp only [isExternalOp, Air.eval_witness_cur _ _ hi']
      rw [dE, hext, Bool.toNat_true, Nat.cast_one]
    have g := BusTerm.assumes_guarantees (t := assumeOp) h_op rfl
      (by simpa [assumeOp] using dE') rfl
      (Air.guarantees_of_rowTerm hg (t := assumeOp) (by simp [Air.rowTerms, mainAir, assumeOp])
        hi' trivial)
    have hmod := mem_supportedOps_of_instructionOps (hv.external hext)
    rw [Instr.romOp_of_mem (hv.external hext)] at hop
    have hop' : (inst.witness 15 i).val ∈ supportedOps := by
      rw [hop, val_natCast_of_lt (by have := lt_of_mem_supportedOps hmod; omega)]; exact hmod
    cases hm : (prog.instr r).m32
    · -- a 64-bit operation: Main sends `a` and `b` as they are
      rw [hm, Bool.toNat_false, Nat.cast_zero] at dM
      simp [operation, assumeOp, Main.op, Main.a, Main.b, Main.c, flag, m32, dM,
        Air.eval_witness_cur _ _ hi'] at g
      obtain ⟨gc0, gc1, gspec⟩ := g hop' xa0 xa1 xb0 xb1
      rw [hop] at gspec
      exact ⟨gc0, gc1, (opSpec_iff (by omega) hmod).1 gspec⟩
    · -- a 32-bit operation: Main sends the low halves of `a` and `b`, all the operation reads
      rw [hm, Bool.toNat_true, Nat.cast_one] at dM
      simp [operation, assumeOp, Main.op, Main.a, Main.b, Main.c, flag, m32, dM,
        Air.eval_witness_cur _ _ hi'] at g
      obtain ⟨-, hmop⟩ := hv.m32 hm
      obtain ⟨gc0, gc1, gspec⟩ := g hop' xa0 xb0
      rw [hop] at gspec
      obtain ⟨e1, e2, -⟩ := (opSpec_iff (by omega) hmod).1 gspec
      have low (x0 x1 : ZMod p) (h0 : x0.val < 2 ^ 32) : limbs x0 0 = limbs x0 x1 % 2 ^ 32 := by
        simp only [limbs, ZMod.val_zero, mul_zero, add_zero]
        omega
      rw [low _ (inst.witness 1 i) xa0, low _ (inst.witness (2 + 1) i) xb0] at e1 e2
      rw [(opResult_m32 hmop _ _).1] at e1
      rw [(opResult_m32 hmop _ _).2] at e2
      refine ⟨gc0, gc1, e1, e2, opPublic_of_ne fun h => ?_⟩
      rw [h] at hmop
      revert hmop
      decide
  -- the result and the flag
  have hres : (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      (prog.instr r).result (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) =
        limbs (cVal inst i 0) (cVal inst i 1) ∧
      (((prog.instr r).flag (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) : ℕ) : ZMod p) =
        flagVal inst i := by
    cases hext : (prog.instr r).external
    · -- an operation of the machine: `FLAG`, `COPYB` (the free-input calls too), or `HALT`
      rw [hext, Bool.toNat_false, Nat.cast_zero] at dE
      have fc0 := row (flagC 0) (by simp [mainAir])
      have fc1 := row (flagC 1) (by simp [mainAir])
      have cc0 := row (copybC 0) (by simp [mainAir])
      have cc1 := row (copybC 1) (by simp [mainAir])
      have ff := row flagFlag (by simp [mainAir])
      have cf := row copybFlag (by simp [mainAir])
      simp only [flagC, copybC, flagFlag, copybFlag, isExternalOp, Main.op, Main.b, Main.c, flag,
        Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero, sub_zero,
        Air.eval_witness_cur _ _ hi', dE, hop] at fc0 fc1 cc0 cc1 ff cf
      simp only [Instr.result, Instr.flag, hext, Bool.false_eq_true, ite_false, cVal, flagVal]
      rcases Instr.romOp_main (hv.internal hext) with ⟨hr, ho⟩ | ⟨hr, ho⟩ | ⟨hr, -⟩ <;>
        rw [hr] at fc0 fc1 cc0 cc1 ff cf
      · -- `FLAG`: `c = 0`, `flag = 1`
        rw [ho]
        simp only [OP_FLAG, Nat.cast_zero, sub_zero, one_mul, ite_true] at fc0 fc1 ff ⊢
        rw [sub_eq_zero] at ff
        simp [fc0, fc1, limbs, ← ff]
      · -- `COPYB`: `c = b`, `flag = 0`
        simp only [OP_COPYB, Nat.cast_one, one_mul, sub_eq_zero] at cc0 cc1 cf
        simp only [ho, ite_false, Nat.cast_zero]
        rw [← cc0, ← cc1]
        exact ⟨xb0, xb1, rfl, cf.symm⟩
      · -- `HALT`: no row runs it
        simp only [one_mul] at ff cf
        exact (halt_absurd ff cf).elim
    · -- an external operation: the operation bus's guarantee
      obtain ⟨gc0, gc1, hres, hfl, -⟩ := opg hext
      refine ⟨gc0, gc1, ?_, ?_⟩
      · simp only [Instr.result, hext, ite_true]
        exact hres.symm
      · simp only [Instr.flag, hext, ite_true]
        exact hfl.symm
  obtain ⟨c0, c1, hC, hF⟩ := hres
  have hA' : (prog.instr r).srcA (limbs (prevCVal inst i 0) (prevCVal inst i 1))
      (withFree mem f.1) regs =
      limbs (inst.witness 0 i) (inst.witness 1 i) := by rw [hA]; rfl
  -- the value stored: the return address `pc + jmp2`, one limb below `2³²`, or `c`
  have hV : (storeValueVal inst i 0).val < 2 ^ 32 ∧ (storeValueVal inst i 1).val < 2 ^ 32 ∧
      (prog.instr r).storeValue (pcVal inst i).val (limbs (cVal inst i 0) (cVal inst i 1)) =
        limbs (storeValueVal inst i 0) (storeValueVal inst i 1) := by
    cases hsp : (prog.instr r).storePc
    · rw [hsp, Bool.toNat_false, Nat.cast_zero] at dSP
      have e0 : storeValueVal inst i 0 = cVal inst i 0 := by simp [storeValueVal, storePcVal, dSP]
      have e1 : storeValueVal inst i 1 = cVal inst i 1 := by simp [storeValueVal, storePcVal, dSP]
      rw [e0, e1]
      exact ⟨c0, c1, by simp [Instr.storeValue, hsp]⟩
    · rw [hsp, Bool.toNat_true, Nat.cast_one] at dSP
      obtain ⟨hlo, hhi⟩ := hprog.storePc r hr hsp
      have hA32 := hprog.addrs r hr
      have hn := Int.toNat_of_nonneg hlo
      set n := ((prog.addr r : ℤ) + (prog.instr r).jmp2).toNat with hndef
      have e0 : storeValueVal inst i 0 = (n : ZMod p) := by
        have : ((n : ℤ) : ZMod p) = (prog.addr r : ZMod p) + ((prog.instr r).jmp2 : ZMod p) := by
          rw [hn]; push_cast; ring
        simp only [storeValueVal, storePcVal, dSP, ↓reduceIte, pcVal, jmp2Val, hpc, hj2]
        rw [Int.cast_natCast] at this
        rw [this]; ring
      have e1 : storeValueVal inst i 1 = 0 := by simp [storeValueVal, storePcVal, dSP]
      have hpcv : (pcVal inst i).val = prog.addr r := by
        rw [pcVal, hpc, val_natCast_of_lt (by omega)]
      rw [e0, e1, val_natCast_of_lt (by omega)]
      refine ⟨by omega, by simp, ?_⟩
      simp only [Instr.storeValue, hsp, ↓reduceIte, hpcv, limbs, ZMod.val_zero, mul_zero, add_zero,
        val_natCast_of_lt (show n < p by omega)]
      exact hndef.symm
  refine ⟨c0, c1, ?_, ?_, ?_, ?_, ?_⟩
  · -- the next program counter is `next_pc`, in the field, with `c` its `c[0]`
    -- where the jump is computed, as `c[1]` is then 0
    have hlow : ((prog.instr r).setPc.toNat : ZMod p) *
        ((limbs (cVal inst i 0) (cVal inst i 1) : ℕ) : ZMod p) =
        ((prog.instr r).setPc.toNat : ZMod p) * cVal inst i 0 := by
      cases hset : (prog.instr r).setPc with
      | false => simp
      | true =>
        have h1 := mainAir_narrow N prog channels h_rom hprog publics inst hc hg hi (by rw [hat, hset])
        rw [limbs, h1, ZMod.val_zero, mul_zero, add_zero, ZMod.natCast_zmod_val]
    simp only [State.step, hatZ]
    rw [hA', ← hB, hC]
    simp only [← dS] at hlow
    simp only [nextPc, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast,
      hzE, nextPcVal, ← hF, setPcVal, jmp1Val, jmp2Val, ← dS, ← hj1, ← hj2]
    linear_combination hlow
  · simp only [State.step, hatZ, hat]
    rw [hA', ← hB, hC]
    ext
    · rfl
    · rfl
    · simp only [hval, hV.2.2, aVal]
    · simp only [hval, hV.2.2]
  · -- a `PUBOUT` writes the public output of its index
    simp only [State.OutputAgrees, hatZ]
    rw [hA', ← hB]
    exact fun hext => (opg hext).2.2.2.2
  · -- the operands
    rw [hat]
    exact hA
  · rw [hat]
    exact ⟨hB, xa0, xa1, hV.1, hV.2.1⟩

open Main in
/-- Row `i` of an instance reads the instruction at its program counter, a valid one, from its
constraints and its guarantee on the ROM bus. -/
lemma mainAir_reads (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) (hprog : prog.Valid)
    (publics : ℕ → ZMod p) (inst : Instance (ZMod p))
    (hc : (mainAir N).ConstraintsHold publics inst)
    (hg : (mainAir N).Guarantees channels publics inst) {i : ℕ} (hi : i < N) :
    RowReads prog inst i := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < (mainAir N).N := hi
  -- the row reads the ROM row `r`
  obtain ⟨r, hr, hpc, ha0, -, hb0, -, hw, hop, hst, -, -, hfl⟩ := romLookup_guarantees h_rom
    (Air.guarantees_of_rowTerm hg (t := readRom) (by simp [Air.rowTerms, mainAir, readRom])
      hi' trivial)
  simp only [Main.pc, aImm, bImm, Main.op, storeOffset, indWidth, Air.eval_witness_cur _ _ hi']
    at hpc ha0 hb0 hw hop hst
  have hat : prog.at (pcVal inst i) = prog.instr r := prog.at_eq hprog.addrField hr hpc.symm
  -- its flags, unpacked
  have bool (x : Expr) (hx : boolean x ∈ (mainAir N).constraints) :
      x.eval ((mainAir N).env publics inst) i *
        (1 - x.eval ((mainAir N).env publics inst) i) = 0 := by
    have e := hc _ hx i hi'
    simpa only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero,
      sub_zero] using e
  simp only [romFlags, Expr.eval_add', Expr.eval_mul', Expr.eval_const, Int.cast_one,
    Int.cast_ofNat] at hfl
  obtain ⟨-, dAM, -, dBM, dE, dSM, -, dSI, dBI, dAR, dBR, dSR, dSP, dM, -⟩ :=
    (prog.instr r).flags_decode (by omega)
    (bool aSrcImm (by simp [mainAir])) (bool aSrcMem (by simp [mainAir]))
    (bool bSrcImm (by simp [mainAir])) (bool bSrcMem (by simp [mainAir]))
    (bool isExternalOp (by simp [mainAir])) (bool storeMem (by simp [mainAir]))
    (bool setPc (by simp [mainAir])) (bool storeInd (by simp [mainAir]))
    (bool bSrcInd (by simp [mainAir])) (bool aSrcReg (by simp [mainAir]))
    (bool bSrcReg (by simp [mainAir])) (bool storeReg (by simp [mainAir]))
    (bool storePc (by simp [mainAir])) (bool m32 (by simp [mainAir]))
    (bool isPrecompiled (by simp [mainAir])) hfl
  simp only [aSrcMem, bSrcMem, isExternalOp, storeMem, storeInd, bSrcInd,
    Air.eval_witness_cur _ _ hi'] at dAM dBM dE dSM dSI dBI
  simp only [aSrcReg, bSrcReg, storeReg, storePc, Air.eval_witness_cur _ _ hi'] at dAR dBR dSR dSP
  simp only [m32, Air.eval_witness_cur _ _ hi'] at dM
  -- an indirect access has `a[1]` 0 or 1
  have ih := hc indHigh (by simp [mainAir]) i hi'
  simp only [indHigh, Main.a, storeInd, bSrcInd, Expr.eval_sub', Expr.eval_mul', Expr.eval_add',
    Expr.eval_const, Int.cast_zero, sub_zero, Air.eval_witness_cur _ _ hi', dSI, dBI] at ih
  have hind : (prog.instr r).bSrcInd = true ∨ (prog.instr r).storeInd = true →
      aVal inst i 1 = 0 ∨ aVal inst i 1 = 1 := by
    intro h
    have hv := hprog.instr r hr
    have hpos : ((prog.instr r).storeInd.toNat : ZMod p) + ((prog.instr r).bSrcInd.toNat : ZMod p) ≠
        0 := by
      rw [← Nat.cast_add]
      intro h0
      have t1 := Bool.toNat_le (prog.instr r).storeInd
      have t2 := Bool.toNat_le (prog.instr r).bSrcInd
      have := natCast_inj (p := p) (m := (prog.instr r).storeInd.toNat + (prog.instr r).bSrcInd.toNat)
        (n := 0) (by omega) (by omega) (by rw [Nat.cast_zero]; exact h0)
      rcases h with h | h <;> simp [h] at this
    rcases mul_eq_zero.1 ih with h | h
    · exact .inl ((mul_eq_zero.1 h).resolve_left hpos)
    · exact .inr (by simpa [aVal] using (sub_eq_zero.1 h).symm)
  rw [RowReads, hat]
  exact ⟨hprog.instr r hr, dE, hop, dAM, dBM, dSM, ha0, hb0, hst, dBI, dSI, hw, hind, dAR, dBR,
    dSR, dSP, dM⟩

/-- A row that runs `PUBOUT` is not a 32-bit one. -/
lemma Main.m32_of_pubout {prog : Program} {inst : Instance (ZMod p)} {i : ℕ}
    (hr : Main.RowReads prog inst i) (hop : Main.opVal inst i = (OP_PUBOUT : ZMod p)) :
    Main.m32Val inst i = 0 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  obtain ⟨hv, -, hop', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hM⟩ := hr
  cases hm : (prog.at (Main.pcVal inst i)).m32
  · rw [hM, hm, Bool.toNat_false, Nat.cast_zero]
  · exfalso
    obtain ⟨hext, hmop⟩ := hv.m32 hm
    have hins := hv.external hext
    rw [Instr.romOp_of_mem hins, hop] at hop'
    have hlt := lt_of_mem_supportedOps (mem_supportedOps_of_instructionOps hins)
    have e := natCast_inj (p := p) (by simp [OP_PUBOUT]; omega) (by omega) hop'
    rw [← e] at hmop
    revert hmop
    decide

/-! ## What an Instance Establishes -/

open Main in
/-- What an instance of Main establishes about its rows when the ROM bus means the ROM of `prog`. -/
structure MainSpec (N : ℕ) (prog : Program) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    Prop where
  /-- Every row is one step of the machine, from any memory and free values its loads agree with:
  from a program counter in `[0, 2³²)` that is its `pc` in the field, the previous result in 32-bit
  limbs and the memory, a step reaches a program counter that is `next_pc` in the field, the row's
  result in 32-bit limbs, and the memory with it stored, if it is; it writes only the public
  outputs the public inputs hold; and its operands are the step's. -/
  step : ∀ i < N, (prevCVal inst i 0).val < 2 ^ 32 → (prevCVal inst i 1).val < 2 ^ 32 →
    ∀ pcZ : ℤ, 0 ≤ pcZ → pcZ < 2 ^ 32 → (pcZ : ZMod p) = pcVal inst i →
    ∀ f mem regs, LoadsFrom (withFree mem f.1) (withFree mem f.2) regs inst i →
    (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      ((State.step prog f ⟨pcZ, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem, regs⟩).pc :
        ZMod p) = nextPcVal inst i ∧
      State.step prog f ⟨pcZ, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem, regs⟩ =
        ⟨(State.step prog f ⟨pcZ, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem, regs⟩).pc,
          limbs (cVal inst i 0) (cVal inst i 1),
          (prog.at (pcVal inst i)).store (limbs (aVal inst i 0) (aVal inst i 1)) mem
            (limbs (storeValueVal inst i 0) (storeValueVal inst i 1)),
          (prog.at (pcVal inst i)).storeRegs regs
            (limbs (storeValueVal inst i 0) (storeValueVal inst i 1))⟩ ∧
      (⟨pcZ, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem, regs⟩ :
        State).OutputAgrees prog f (publicOutput publics) ∧
      limbs (aVal inst i 0) (aVal inst i 1) =
        (prog.at (pcVal inst i)).srcA (limbs (prevCVal inst i 0) (prevCVal inst i 1))
          (withFree mem f.1) regs ∧
      limbs (bVal inst i 0) (bVal inst i 1) =
        (prog.at (pcVal inst i)).srcB (limbs (aVal inst i 0) (aVal inst i 1))
          (limbs (prevCVal inst i 0) (prevCVal inst i 1)) (withFree mem f.2) regs ∧
      (aVal inst i 0).val < 2 ^ 32 ∧ (aVal inst i 1).val < 2 ^ 32 ∧
      (storeValueVal inst i 0).val < 2 ^ 32 ∧ (storeValueVal inst i 1).val < 2 ^ 32
  /-- Every row but the last moves to the next `pc`. -/
  pcNext : ∀ i, i + 1 < N → pcVal inst (i + 1) = nextPcVal inst i
  /-- The segment starts at `segment_initial_pc`. -/
  initialPc : 0 < N → pcVal inst 0 = inst.airval 2
  /-- The next segment starts at `segment_next_pc`: `next_pc` on the last row. -/
  nextPc : 0 < N → inst.airval 5 = nextPcVal inst (N - 1)
  /-- `segment_last_c` is the result of the last row. -/
  lastC : 0 < N → ∀ k < 2, inst.airval (6 + k) = cVal inst (N - 1) k
  /-- The segment number is at most `MAX_STEPS / N - 1`. -/
  segment : 0 < N → (inst.airval 1).val ≤ MAX_STEPS / N - 1
  /-- Every row reads the instruction at its program counter. -/
  reads : ∀ i < N, RowReads prog inst i
  /-- No row runs a `HALT`. -/
  noHalt : ∀ i < N, (prog.at (pcVal inst i)).halts = false
  /-- Each access of a row to a register points back to a strictly earlier step, by less than
  `2²⁴`: its range check. -/
  regBefore : ∀ i < N,
    (aSrcRegVal inst i = 1 → Before (memStepVal inst i 0 : ZMod p) (aRegPrevVal inst i)) ∧
    (bSrcRegVal inst i = 1 → Before (memStepVal inst i 1 : ZMod p) (bRegPrevVal inst i)) ∧
    (storeRegVal inst i = 1 → Before (memStepVal inst i 2 : ZMod p) (storeRegPrevVal inst i))
  /-- The last access to each register in the segment, `last_reg_mem_step`, is strictly before
  the flush, by less than `2²⁴`. -/
  flushBefore : ∀ r < 39, Before (flushStepVal N inst : ZMod p) (inst.airval (10 + 3 * r))
  /-- A row that makes a computed jump has `c[1] = 0`: it jumps from a result below `2³²`. -/
  narrow : ∀ i < N, (prog.at (pcVal inst i)).setPc = true → cVal inst i 1 = 0

open Main in
/-- The rows of an instance, from its constraints and its guarantees on the operation bus, the
segment number's range bus and the ROM bus. -/
lemma mainSpec_of (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_seg : channels (rangeBusId 0 (MAX_STEPS / N - 1)) =
      (rangeChannel 0 (MAX_STEPS / N - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h24 : channels (rangeBusId 0 (2 ^ 24 - 1)) = (rangeChannel 0 (2 ^ 24 - 1)).toRaw)
    (hprog : prog.Valid) (publics : ℕ → ZMod p) (inst : Instance (ZMod p))
    (hc : (mainAir N).ConstraintsHold publics inst)
    (hg : (mainAir N).Guarantees channels publics inst) :
    MainSpec N prog publics inst := by
  constructor
  · intro i hi h0 h1 pcZ hz0 hz1 hzE f mem regs hload
    exact mainAir_step N prog channels h_op h_rom hprog publics inst hc hg hi
      h0 h1 hz0 hz1 hzE f mem regs hload
  · -- consecutive rows: the program counter moves to the next instruction
    intro i hi
    have hi' : i + 1 < (mainAir N).N := hi
    have e := hc pcExpected (by simp [mainAir]) (i + 1) hi'
    simp only [pcExpected, L1, Main.pc, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
      Int.cast_one, Int.cast_zero, sub_zero, eval_firstRow hL1 hi', Air.eval_witness_cur _ _ hi',
      eval_expectedPc hi, Nat.add_one_ne_zero, ite_false, one_mul, sub_eq_zero] at e
    exact e
  · -- the first row: the segment starts at `segment_initial_pc`
    intro hN
    have h0 : 0 < (mainAir N).N := hN
    have e := hc initialPc (by simp [mainAir]) 0 h0
    simp only [initialPc, segmentInitialPc, Main.pc, Expr.eval_sub', Expr.eval_mul',
      Expr.eval_const, Expr.eval_airval, Air.env_airval, Int.cast_zero, sub_zero,
      eval_L1_first hN, one_mul, Air.eval_witness_cur _ _ h0] at e
    simp only [pcVal]
    linear_combination -e
  · -- the last row: the next segment starts at its `next_pc`
    intro hN
    have hl : N - 1 < (mainAir N).N := by simp [mainAir]; omega
    have e := hc lastPc (by simp [mainAir]) (N - 1) hl
    simp only [lastPc, segmentNextPc, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
      Expr.eval_airval, Air.env_airval, Int.cast_zero, sub_zero, eval_LN_last hN, one_mul,
      eval_nextPc (show N - 1 < N by omega)] at e
    linear_combination e
  · -- the last row: `segment_last_c` is its `c`
    intro hN k hk
    have hl : N - 1 < (mainAir N).N := by simp [mainAir]; omega
    have e := hc (lastC k) (by interval_cases k <;> simp [mainAir]) (N - 1) hl
    simp only [lastC, segmentLastC, Main.c, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
      Expr.eval_airval, Air.env_airval, Int.cast_zero, sub_zero, eval_LN_last hN, one_mul,
      Air.eval_witness_cur _ _ hl] at e
    simp only [cVal]
    linear_combination e
  · -- the segment number is range-checked
    intro hN
    have g := rangeCheck_guarantees h_seg (Air.guarantees_of_rowTerm hg
      (t := rangeCheck segmentNumber 0 (MAX_STEPS / N - 1)) (by simp [Air.rowTerms, mainAir])
      (i := 0) hN trivial)
    simpa [segmentNumber, Air.env] using g
  · -- every row: what it reads, whatever the memory and the previous result
    intro i hi
    exact mainAir_reads N prog channels h_rom hprog publics inst hc hg hi
  · -- no row runs a `HALT`: the ROM holds it as `HALT`, and its flag would be both 1 and 0
    intro i hi
    have hi' : i < (mainAir N).N := hi
    obtain ⟨-, dE, hop, -⟩ := mainAir_reads N prog channels h_rom hprog publics inst hc hg hi
    cases hh : (prog.at (pcVal inst i)).halts
    · rfl
    · exfalso
      simp only [Instr.halts, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_true_eq] at hh
      obtain ⟨hext, hH⟩ := hh
      have hr : (prog.at (pcVal inst i)).romOp = OP_HALT := by
        unfold Instr.romOp; simp [hH, opcodes]
      rw [hext, Bool.toNat_false, Nat.cast_zero] at dE
      rw [hr] at hop
      have ff := hc flagFlag (by simp [mainAir]) i hi'
      have cf := hc copybFlag (by simp [mainAir]) i hi'
      simp only [flagFlag, copybFlag, isExternalOp, Main.op, flag, Expr.eval_sub', Expr.eval_mul',
        Expr.eval_const, Int.cast_one, Int.cast_zero, sub_zero,
        Air.eval_witness_cur _ _ hi'] at ff cf
      simp only [extVal, opVal] at dE hop
      rw [dE, hop, sub_zero, one_mul] at ff cf
      exact halt_absurd ff cf
  · -- every access to a register: its range check against the access before
    intro i hi
    have hi' : i < (mainAir N).N := hi
    have before (k : ℕ) (prev sel : Expr) (hmem : regRange k prev sel ∈ (mainAir N).rowTerms)
        (hsel : sel.eval ((mainAir N).env publics inst) i = 1) :
        Before (memStepVal inst i k : ZMod p) (prev.eval ((mainAir N).env publics inst) i) := by
      have g := rangeCheck_guarantees_sel h24 hsel (Air.guarantees_of_rowTerm hg hmem hi' trivial)
      refine ⟨_, Nat.lt_of_le_of_lt g.2 (by norm_num), ?_⟩
      rw [ZMod.natCast_zmod_val, Expr.eval_sub', Expr.eval_sub', eval_memStep hi, Expr.eval_const,
        Int.cast_one]
      ring
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simpa [aRegPrev, aRegPrevVal, Air.eval_witness_cur _ _ hi'] using
        before 0 aRegPrev aSrcReg (by rw [mainAir_rowTerms]; simp)
          (by simpa [aSrcReg, aSrcRegVal, Air.eval_witness_cur _ _ hi'] using h)
    · simpa [bRegPrev, bRegPrevVal, Air.eval_witness_cur _ _ hi'] using
        before 1 bRegPrev bSrcReg (by rw [mainAir_rowTerms]; simp)
          (by simpa [bSrcReg, bSrcRegVal, Air.eval_witness_cur _ _ hi'] using h)
    · simpa [storeRegPrev, storeRegPrevVal, Air.eval_witness_cur _ _ hi'] using
        before 2 storeRegPrev storeReg (by rw [mainAir_rowTerms]; simp)
          (by simpa [storeReg, storeRegVal, Air.eval_witness_cur _ _ hi'] using h)
  · -- the last access to every register: its range check against the flush
    intro r hr
    have g := rangeCheckOnce_guarantees h24 (Air.guarantees_of_instanceTerm hg (t := flushRange N r)
      (by rw [mainAir_instanceTerms]
          exact List.mem_append_right _ (mem_flushTerms.2 ⟨r, hr, .inl rfl⟩))
      trivial)
    refine ⟨_, Nat.lt_of_le_of_lt g.2 (by norm_num), ?_⟩
    rw [ZMod.natCast_zmod_val, Expr.eval_sub', Expr.eval_sub', eval_flushStep, Expr.eval_const,
      Int.cast_one]
    simp only [lastRegStep, Expr.eval_airval, Air.env_airval]
    ring
  · -- every computed jump: `c[1] = 0`
    intro i hi
    exact mainAir_narrow N prog channels h_rom hprog publics inst hc hg hi

/-! ## Bounds -/

section
open Main
variable {N : ℕ}

/-- The segment number after one below `MAX_STEPS` does not wrap around. -/
lemma val_segment_succ {s : ZMod p} (hs : s.val < MAX_STEPS) : (s + 1).val = s.val + 1 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  simp only [MAX_STEPS, MAX_STEP_BITS] at hs
  have e : s + 1 = ((s.val + 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [e, val_natCast_of_lt (by omega)]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A segment number in range is below `MAX_STEPS`. -/
lemma segment_lt_max {s : ℕ} (hs : s ≤ MAX_STEPS / N - 1) : s < MAX_STEPS := by
  have := Nat.div_le_self MAX_STEPS N
  have : 0 < MAX_STEPS := by simp [MAX_STEPS]
  omega

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A segment whose number is in range ends after at most `MAX_STEPS` steps. -/
lemma steps_le_max (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) {s : ℕ}
    (hs : s ≤ MAX_STEPS / N - 1) : s * N + N ≤ MAX_STEPS := by
  have h1 : 1 ≤ MAX_STEPS / N := (Nat.one_le_div_iff hN).2 hN_max
  calc s * N + N = (s + 1) * N := by ring
    _ ≤ MAX_STEPS / N * N := Nat.mul_le_mul_right N (by omega)
    _ ≤ MAX_STEPS := Nat.div_mul_le_self _ _

end

/-! ## Soundness -/

section
open Main
variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {x : Interaction (ZMod p)}

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- Every interaction of an instance is that of a row term, on some row, or of a term sent once per
instance. -/
lemma mainAir_mem_interactions (hx : x ∈ (mainAir N).interactions publics inst) :
    (∃ j < N, ∃ t ∈ (mainAir N).rowTerms, x = t.eval ((mainAir N).env publics inst) j) ∨
      ∃ t ∈ (mainAir N).instanceTerms, x = t.eval ((mainAir N).env publics inst) 0 := by
  simp only [Air.interactions, Air.rowInteractions, Air.instanceInteractions, List.mem_append,
    List.mem_flatMap, List.mem_range, List.mem_map] at hx
  rcases hx with ⟨j, hj, t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact .inl ⟨j, hj, t, ht, rfl⟩
  · exact .inr ⟨t, ht, rfl⟩

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- Every interaction of Main on the operation bus is its operation pull, on some row. -/
lemma mainAir_mem_operation (hx : x ∈ (mainAir N).interactions publics inst)
    (h_bus : x.busId = OPERATION_BUS_ID) :
    ∃ j < N, x = assumeOp.eval ((mainAir N).env publics inst) j := by
  rcases mainAir_mem_interactions hx with ⟨j, hj, t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · refine ⟨j, hj, ?_⟩
    rw [mainAir_rowTerms] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals first | rfl | exact absurd h_bus (rangeBusId_ne_of_lt (by decide) _ _) |
      simp [readRom, loadA, loadB, storeC, regPreA, regA, regPreB, regB, regPreStore, regStore,
        ROM_BUS_ID, MEMORY_BUS_ID, OPERATION_BUS_ID] at h_bus
  · exfalso
    rw [mainAir_instanceTerms, List.mem_append, mem_flushTerms] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl) | ⟨r, -, rfl | rfl | rfl⟩
    all_goals first | exact absurd h_bus (rangeBusId_ne_of_lt (by decide) _ _) |
      simp [pullStart, pushEnd, flushPush, flushReload, MEMORY_BUS_ID, MAIN_CONTINUATION_BUS_ID,
        OPERATION_BUS_ID] at h_bus

end

omit [Fact (2 ^ 36 < p)] in
/-- Main's interactions, on any row and once per instance, add no requirement on the buses it
uses, given its constraints: its pulls have selectors 0 or 1, and the memory and continuation
buses only count. -/
lemma mainAir_requirements (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_seg : channels (rangeBusId 0 (MAX_STEPS / N - 1)) =
      (rangeChannel 0 (MAX_STEPS / N - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h24 : channels (rangeBusId 0 (2 ^ 24 - 1)) = (rangeChannel 0 (2 ^ 24 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MAIN_CONTINUATION_BUS_ID =
      mainContinuation.toRaw)
    (publics : ℕ → ZMod p) (inst : Instance (ZMod p))
    (hc : (mainAir N).ConstraintsHold publics inst) {t : BusTerm}
    (ht : t ∈ (mainAir N).busTerms) {i : ℕ} (hi : t.scope = .row → i < N) :
    (t.eval ((mainAir N).env publics inst) i).Requirements (channels t.busId) publics := by
  simp only [mainAir, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl) | ht
  · exact rangeCheck_requirements h_seg _ _ _
  · exact BusTerm.assumes_requirements h_op rfl (Main.assumeOp_sel hc (hi rfl))
  · exact romLookup_requirements h_rom _ _ _ _ _ _ _ _ _ _ _ _ _
  -- the memory bus only counts
  iterate 9 exact BusTerm.counted_requirements h_mem
  -- the range checks of the register steps are pulls with boolean selectors
  · simp only [Main.regRange]
    exact rangeCheck_requirements_sel h24 _ _ _ _
      (Main.eval_bool hc (x := Main.aSrcReg) (by simp [mainAir]) (hi rfl))
  · simp only [Main.regRange]
    exact rangeCheck_requirements_sel h24 _ _ _ _
      (Main.eval_bool hc (x := Main.bSrcReg) (by simp [mainAir]) (hi rfl))
  · simp only [Main.regRange]
    exact rangeCheck_requirements_sel h24 _ _ _ _
      (Main.eval_bool hc (x := Main.storeReg) (by simp [mainAir]) (hi rfl))
  -- the continuation bus only counts
  · exact BusTerm.counted_requirements h_cont
  · exact BusTerm.counted_requirements h_cont
  · -- the flush: its range checks are pulls, and the memory bus only counts
    obtain ⟨r, -, rfl | rfl | rfl⟩ := Main.mem_flushTerms.1 ht
    · exact rangeCheckOnce_requirements h24 _ _ _
    all_goals exact BusTerm.counted_requirements h_mem

open Main in
/-- Main is sound in every system that gives the operation bus, the range buses of the segment
number and of the register steps, and the ROM bus their meanings, and where the memory and
continuation buses only count, for a valid program. -/
theorem mainAir_soundness (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (rank : Rank (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_seg : channels (rangeBusId 0 (MAX_STEPS / N - 1)) =
      (rangeChannel 0 (MAX_STEPS / N - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h24 : channels (rangeBusId 0 (2 ^ 24 - 1)) = (rangeChannel 0 (2 ^ 24 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MAIN_CONTINUATION_BUS_ID =
      mainContinuation.toRaw)
    (hprog : prog.Valid) :
    (mainAir N).Soundness channels rank (MainSpec N prog) := by
  apply Air.soundness_of_rows
  · intro publics inst hc i hi x hx _
    simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hx
    exact mainAir_requirements N prog channels h_op h_seg h_rom h24 h_mem h_cont publics inst hc ht
      fun _ => hi
  · intro publics inst hc x hx _
    simp only [Air.instanceInteractions, Air.instanceTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hscope⟩, rfl⟩ := hx
    exact mainAir_requirements N prog channels h_op h_seg h_rom h24 h_mem h_cont publics inst hc ht
      fun h => by simp [h] at hscope
  · exact fun inst hc hg => mainSpec_of N prog channels h_op h_seg h_rom h24 hprog inst hc hg

/-! ## What Main Counts

Main's continuation bus and the memory bus carry no predicate: the system counts their messages
(`FormalSystem.matched`). On its continuation bus, a Main instance pulls where its segment starts
and pushes where it ends. On the memory bus, it pulls its accesses to memory: the loads of `a` and
`b` and the store of the value stored, of every row that makes them. And it both pushes and pulls
the accesses to its registers: every access pulls the register holding, at its step, what it leaves
there, and pushes it holding, at the step of the access before, what it found; the flush pushes
every register's last access in the segment, and pulls it again at the flush's step, but in the
last segment.
-/

namespace Main

/-- The memory accesses of row `i`, those it makes: the load of `a`, the load of `b` and the store
of the value stored. -/
def rowAccessesW (inst : Instance (ZMod p)) (i : ℕ) :
    List (MemAccess (ZMod p × ZMod p) × ZMod p) :=
  (if aSrcMemVal inst i = 1 then
    [(⟨false, (aOffsetVal inst i).val, memStepVal inst i 0, (aVal inst i 0, aVal inst i 1)⟩, 8)]
  else []) ++
  (if bSrcMemVal inst i + bSrcIndVal inst i = 1 then
    [(⟨false, (addr1Val inst i).val, memStepVal inst i 1, (bVal inst i 0, bVal inst i 1)⟩,
      bytesBVal inst i)]
  else []) ++
  (if storeMemVal inst i + storeIndVal inst i = 1 then
    [(⟨true, (addr2Val inst i).val, memStepVal inst i 2,
      (storeValueVal inst i 0, storeValueVal inst i 1)⟩, bytesCVal inst i)]
  else [])

/-- The memory accesses of row `i`, those it makes. -/
def rowAccesses (inst : Instance (ZMod p)) (i : ℕ) : List (MemAccess (ZMod p × ZMod p)) :=
  (rowAccessesW inst i).map Prod.fst

/-- The messages of the memory accesses of row `i`, with their widths. -/
def rowMsgs (inst : Instance (ZMod p)) (i : ℕ) : List (Array (ZMod p)) :=
  (rowAccessesW inst i).map fun x => accessMsgW x.1 x.2

/-- The messages of the memory accesses of an instance, row by row. -/
def msgs (N : ℕ) (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  (List.range N).flatMap (rowMsgs inst)

/-- The memory accesses of an instance, row by row. -/
def accesses (N : ℕ) (inst : Instance (ZMod p)) : List (MemAccess (ZMod p × ZMod p)) :=
  (List.range N).flatMap (rowAccesses inst)

/-- The accesses of row `i` to its registers, as the messages it pulls: the register holding, at
the access's step, what the access leaves there, `a` or `b` for a read and the value stored for a
store. -/
def rowRegPulls (inst : Instance (ZMod p)) (i : ℕ) : List (Array (ZMod p)) :=
  (if aSrcRegVal inst i = 1 then
    [regPoint (aOffsetVal inst i) (memStepVal inst i 0) (aVal inst i 0) (aVal inst i 1)]
  else []) ++
  (if bSrcRegVal inst i = 1 then
    [regPoint (bOffsetVal inst i) (memStepVal inst i 1) (bVal inst i 0) (bVal inst i 1)]
  else []) ++
  (if storeRegVal inst i = 1 then
    [regPoint (storeOffsetVal inst i) (memStepVal inst i 2) (storeValueVal inst i 0)
      (storeValueVal inst i 1)]
  else [])

/-- The accesses of row `i` to its registers, as the messages it pushes: the register holding, at
the step of the access before as the row claims it, what the access found there. -/
def rowRegPushes (inst : Instance (ZMod p)) (i : ℕ) : List (Array (ZMod p)) :=
  (if aSrcRegVal inst i = 1 then
    [regPoint (aOffsetVal inst i) (aRegPrevVal inst i) (aVal inst i 0) (aVal inst i 1)]
  else []) ++
  (if bSrcRegVal inst i = 1 then
    [regPoint (bOffsetVal inst i) (bRegPrevVal inst i) (bVal inst i 0) (bVal inst i 1)]
  else []) ++
  (if storeRegVal inst i = 1 then
    [regPoint (storeOffsetVal inst i) (storeRegPrevVal inst i) (storeRegPrevValueVal inst i 0)
      (storeRegPrevValueVal inst i 1)]
  else [])

/-- What the flush pushes: every register `r + 1` holding its last value `last_reg_value[r]` at its
last access in the segment, `last_reg_mem_step[r]`. -/
def flushPushes (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  (List.range 39).map fun r => regPoint ((r + 1 : ℕ) : ZMod p) (inst.airval (10 + 3 * r))
    (inst.airval (8 + 3 * r)) (inst.airval (9 + 3 * r))

/-- What the flush pulls, but in the last segment: every register `r + 1` holding its last value at
the flush's step. -/
def flushReloads (N : ℕ) (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  if inst.airval 0 = 1 then [] else
    (List.range 39).map fun r => regPoint ((r + 1 : ℕ) : ZMod p) (flushStepVal N inst : ZMod p)
      (inst.airval (8 + 3 * r)) (inst.airval (9 + 3 * r))

/-- What an instance pulls of its registers: its rows' accesses, then the flush's reloads. -/
def regPulls (N : ℕ) (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  (List.range N).flatMap (rowRegPulls inst) ++ flushReloads N inst

/-- What an instance pushes of its registers: its rows' accesses, then the flush's pushes. -/
def regPushes (N : ℕ) (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  (List.range N).flatMap (rowRegPushes inst) ++ flushPushes inst

/-- What the global terms `regInit` pull: every register `r + 1` holding 0 at step 0. -/
def regInitMsgs : List (Array (ZMod p)) :=
  (List.range 39).map fun r => regPoint ((r + 1 : ℕ) : ZMod p) 0 0 0

end Main

section
variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
open Main

omit [Fact (2 ^ 36 < p)] in
/-- On a row that reads a valid instruction, `b` comes from at most one place in memory, and the
value stored goes to at most one: their selectors are 0 or 1. -/
lemma sel_bits {prog : Program} {i : ℕ} (hr : RowReads prog inst i) :
    (bSrcMemVal inst i + bSrcIndVal inst i = 0 ∨ bSrcMemVal inst i + bSrcIndVal inst i = 1) ∧
    (storeMemVal inst i + storeIndVal inst i = 0 ∨ storeMemVal inst i + storeIndVal inst i = 1) := by
  obtain ⟨hv, -, -, -, hBM, hSM, -, -, -, hBI, hSI, -⟩ := hr
  rw [hBM, hBI, hSM, hSI]
  constructor
  · cases h : (prog.at (pcVal inst i)).bSrcInd
    · cases (prog.at (pcVal inst i)).bSrcMem <;> simp
    · simp [(hv.bInd h).2]
  · cases h : (prog.at (pcVal inst i)).storeInd
    · cases (prog.at (pcVal inst i)).storeMem <;> simp
    · simp [hv.storeKind h]

omit [Fact (2 ^ 36 < p)] in
/-- The interactions of row `i` on the memory bus: the loads of `a` and `b` and the store, and the
push and the pull of each access to a register. -/
lemma mainAir_row_memory {i : ℕ} (hi : i < N) :
    ((mainAir N).rowInteractions publics inst i).filter (·.busId = MEMORY_BUS_ID) =
      [⟨MEMORY_BUS_ID, -aSrcMemVal inst i, accessMsgW ⟨false, (aOffsetVal inst i).val,
          memStepVal inst i 0, (aVal inst i 0, aVal inst i 1)⟩ 8⟩,
        ⟨MEMORY_BUS_ID, -(bSrcMemVal inst i + bSrcIndVal inst i),
          accessMsgW ⟨false, (addr1Val inst i).val, memStepVal inst i 1,
            (bVal inst i 0, bVal inst i 1)⟩ (bytesBVal inst i)⟩,
        ⟨MEMORY_BUS_ID, -(storeMemVal inst i + storeIndVal inst i),
          accessMsgW ⟨true, (addr2Val inst i).val, memStepVal inst i 2,
            (storeValueVal inst i 0, storeValueVal inst i 1)⟩ (bytesCVal inst i)⟩,
        ⟨MEMORY_BUS_ID, aSrcRegVal inst i,
          regPoint (aOffsetVal inst i) (aRegPrevVal inst i) (aVal inst i 0) (aVal inst i 1)⟩,
        ⟨MEMORY_BUS_ID, -aSrcRegVal inst i,
          regPoint (aOffsetVal inst i) (memStepVal inst i 0) (aVal inst i 0) (aVal inst i 1)⟩,
        ⟨MEMORY_BUS_ID, bSrcRegVal inst i,
          regPoint (bOffsetVal inst i) (bRegPrevVal inst i) (bVal inst i 0) (bVal inst i 1)⟩,
        ⟨MEMORY_BUS_ID, -bSrcRegVal inst i,
          regPoint (bOffsetVal inst i) (memStepVal inst i 1) (bVal inst i 0) (bVal inst i 1)⟩,
        ⟨MEMORY_BUS_ID, storeRegVal inst i,
          regPoint (storeOffsetVal inst i) (storeRegPrevVal inst i) (storeRegPrevValueVal inst i 0)
            (storeRegPrevValueVal inst i 1)⟩,
        ⟨MEMORY_BUS_ID, -storeRegVal inst i,
          regPoint (storeOffsetVal inst i) (memStepVal inst i 2) (storeValueVal inst i 0)
            (storeValueVal inst i 1)⟩] := by
  have hi' : i < (mainAir N).N := hi
  have hr := rangeBusId_ne_of_lt (show (10 : ℕ) < RANGE_BUS_ID_BASE by decide)
  have h32 : (4294967296 : ZMod p) = 2 ^ 32 := by norm_num
  rw [Air.rowInteractions, mainAir_rowTerms]
  simp [BusTerm.eval, BusKind.sign, hr, assumeOp, readRom, loadA, loadB, storeC,
    regPreA, regA, regPreB, regB, regPreStore, regStore, regRange, regPoint, accessMsgW,
    eval_memStep hi, storeValue, storeValueVal, addr1, addr2, bytes, Main.a, Main.b, Main.c,
    Main.pc, aImm, bImm, aSrcMem, bSrcMem, bSrcInd, storeMem, storeInd, storeOffset, indWidth,
    aSrcReg, bSrcReg, storeReg, storePc, jmp2, aRegPrev, bRegPrev, storeRegPrev, storeRegPrevValue,
    aSrcMemVal, bSrcMemVal, bSrcIndVal, storeMemVal, storeIndVal, aOffsetVal, bOffsetVal,
    storeOffsetVal, addr1Val, addr2Val, indPtr, indPtrVal, h32, bytesBVal, bytesCVal, indWidthVal, aVal,
    bVal, cVal, pcVal, jmp2Val, aSrcRegVal, bSrcRegVal, storeRegVal, storePcVal, aRegPrevVal, bRegPrevVal,
    storeRegPrevVal, storeRegPrevValueVal, Air.eval_witness_cur _ _ hi', MEMORY_BUS_ID,
    OPERATION_BUS_ID, ROM_BUS_ID]

omit [Fact (2 ^ 36 < p)] in
/-- The interactions of an instance on the memory bus sent once: for each register, the flush's
push and its reload. -/
lemma mainAir_instance_memory :
    ((mainAir N).instanceInteractions publics inst).filter (·.busId = MEMORY_BUS_ID) =
      (List.range 39).flatMap fun r =>
        [⟨MEMORY_BUS_ID, 1, regPoint ((r + 1 : ℕ) : ZMod p) (inst.airval (10 + 3 * r))
            (inst.airval (8 + 3 * r)) (inst.airval (9 + 3 * r))⟩,
          ⟨MEMORY_BUS_ID, -(1 - inst.airval 0), regPoint ((r + 1 : ℕ) : ZMod p)
            (flushStepVal N inst : ZMod p) (inst.airval (8 + 3 * r))
            (inst.airval (9 + 3 * r))⟩] := by
  have hr := rangeBusId_ne_of_lt (show (10 : ℕ) < RANGE_BUS_ID_BASE by decide)
  rw [Air.instanceInteractions, mainAir_instanceTerms]
  simp [flushTerms, List.map_flatMap, List.filter_flatMap, BusTerm.eval, BusKind.sign, hr,
    pullStart,
    pushEnd, flushRange, flushPush, flushReload, regPoint, eval_flushStep, lastRegValue,
    lastRegStep, isLastSegment, MEMORY_BUS_ID, MAIN_CONTINUATION_BUS_ID,
    show ∀ r : ℕ, 8 + 3 * r + 1 = 9 + 3 * r from fun r => by omega]

omit [Fact (2 ^ 36 < p)] in
/-- The register accesses of row `i` are 0 or 1 each. -/
lemma reg_bits (hc : (mainAir N).ConstraintsHold publics inst) {i : ℕ} (hi : i < N) :
    (aSrcRegVal inst i = 0 ∨ aSrcRegVal inst i = 1) ∧
    (bSrcRegVal inst i = 0 ∨ bSrcRegVal inst i = 1) ∧
    (storeRegVal inst i = 0 ∨ storeRegVal inst i = 1) := by
  have hi' : i < (mainAir N).N := hi
  have bA := eval_bool hc (x := aSrcReg) (by simp [mainAir]) hi
  have bB := eval_bool hc (x := bSrcReg) (by simp [mainAir]) hi
  have bS := eval_bool hc (x := storeReg) (by simp [mainAir]) hi
  simp only [aSrcReg, bSrcReg, storeReg, Air.eval_witness_cur _ _ hi'] at bA bB bS
  exact ⟨bA, bB, bS⟩

/-- On one row, Main pulls from the memory bus its accesses to memory and the points its register
accesses leave, and pushes the points they found. -/
lemma mainAir_row_pullsPushes {prog : Program} (hc : (mainAir N).ConstraintsHold publics inst)
    {i : ℕ} (hi : i < N) (hr : RowReads prog inst i) :
    pullsOn MEMORY_BUS_ID ((mainAir N).rowInteractions publics inst i) =
      rowMsgs inst i ++ rowRegPulls inst i ∧
    pushesOn MEMORY_BUS_ID ((mainAir N).rowInteractions publics inst i) = rowRegPushes inst i := by
  have one_ne := one_ne_neg_one (p := p) (by have := (Fact.out : 2 ^ 36 < p); omega)
  have hi' : i < (mainAir N).N := hi
  have bA : aSrcMemVal inst i = 0 ∨ aSrcMemVal inst i = 1 := by
    have := eval_bool hc (x := aSrcMem) (by simp [mainAir]) hi
    simp only [aSrcMem, Air.eval_witness_cur _ _ hi'] at this
    exact this
  obtain ⟨bB, bC⟩ := sel_bits hr
  obtain ⟨bRA, bRB, bRS⟩ := reg_bits hc hi
  rw [← pullsOn_filter, ← pushesOn_filter, mainAir_row_memory hi]
  simp only [pullsOn_cons_cons, pushesOn_cons_cons, pullsOn_pull one_ne bA, pullsOn_pull one_ne bB,
    pullsOn_pull one_ne bC, pullsOn_pull one_ne bRA, pullsOn_pull one_ne bRB,
    pullsOn_pull one_ne bRS, pullsOn_push one_ne bRA, pullsOn_push one_ne bRB,
    pullsOn_push one_ne bRS, pushesOn_pull one_ne bA, pushesOn_pull one_ne bB,
    pushesOn_pull one_ne bC, pushesOn_pull one_ne bRA, pushesOn_pull one_ne bRB,
    pushesOn_pull one_ne bRS, pushesOn_push one_ne bRA, pushesOn_push one_ne bRB,
    pushesOn_push one_ne bRS]
  constructor
  · simp only [rowMsgs, rowAccessesW, rowRegPulls, List.map_append]
    split_ifs <;> simp
  · simp [rowRegPushes]

/-- Once per instance, Main pulls from the memory bus the flush's reloads, and pushes the flush's
pushes. -/
lemma mainAir_instance_pullsPushes (hN : 0 < N) (hc : (mainAir N).ConstraintsHold publics inst) :
    pullsOn MEMORY_BUS_ID ((mainAir N).instanceInteractions publics inst) = flushReloads N inst ∧
    pushesOn MEMORY_BUS_ID ((mainAir N).instanceInteractions publics inst) = flushPushes inst := by
  have one_ne := one_ne_neg_one (p := p) (by have := (Fact.out : 2 ^ 36 < p); omega)
  have bL := eval_bool hc (x := isLastSegment) (by simp [mainAir]) hN
  simp only [isLastSegment, Expr.eval_airval, Air.env_airval] at bL
  rw [← pullsOn_filter, ← pushesOn_filter, mainAir_instance_memory, pullsOn_flatMap,
    pushesOn_flatMap]
  rcases bL with h | h <;>
    simp [h, flushReloads, flushPushes, pullsOn, pushesOn, one_ne, one_ne.symm, List.map_eq_flatMap]

omit [Fact (2 ^ 36 < p)] in
/-- The interactions of an instance on the continuation bus: its start pull and its end push. -/
lemma mainAir_continuation :
    ((mainAir N).interactions publics inst).filter (·.busId = MAIN_CONTINUATION_BUS_ID) =
      [pullStart.eval ((mainAir N).env publics inst) 0,
        (pushEnd N).eval ((mainAir N).env publics inst) 0] := by
  have hr := rangeBusId_ne_of_lt (show (1000 : ℕ) < RANGE_BUS_ID_BASE by decide)
  have hnil (l : List ℕ) : l.flatMap (fun _ => ([] : List (Interaction (ZMod p)))) = [] := by
    simp [List.flatMap_eq_nil_iff]
  rw [Air.interactions, List.filter_append, List.filter_flatMap, Air.instanceInteractions,
    mainAir_instanceTerms]
  simp [Air.rowInteractions, mainAir_rowTerms, flushTerms, List.map_flatMap, List.filter_flatMap,
    hnil, BusTerm.eval, assumeOp, readRom, loadA, loadB, storeC, regPreA, regA, regPreB,
    regB, regPreStore, regStore, regRange, flushRange, flushPush, flushReload, pullStart, pushEnd,
    hr, MEMORY_BUS_ID, MAIN_CONTINUATION_BUS_ID, OPERATION_BUS_ID, ROM_BUS_ID]

end

namespace Main

/-- What a Main instance pushes on its counted buses: where its segment ends, on its continuation
bus, and the points its register accesses found and its flush, on the memory bus. -/
def pushes (N : ℕ) (bus : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    List (Array (ZMod p)) :=
  if bus = MAIN_CONTINUATION_BUS_ID then [((pushEnd N).eval ((mainAir N).env publics inst) 0).msg]
  else if bus = MEMORY_BUS_ID then regPushes N inst
  else []

/-- What a Main instance pulls from its counted buses: where its segment starts, on its
continuation bus, and its accesses to memory and the points its register accesses and its flush
leave, on the memory bus. -/
def pulls (N : ℕ) (bus : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    List (Array (ZMod p)) :=
  if bus = MAIN_CONTINUATION_BUS_ID then [(pullStart.eval ((mainAir N).env publics inst) 0).msg]
  else if bus = MEMORY_BUS_ID then msgs N inst ++ regPulls N inst
  else []

end Main

section
variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
open Main

/-- On its continuation bus and the memory bus, a Main instance whose constraints hold, and whose
rows read the ROM, has multiplicities `0`, `1` and `-1` only, and pushes and pulls there what
`Main.pushes` and `Main.pulls` say. It needs the ROM: that `b` is not loaded both directly and
indirectly, nor the value stored both ways, is the program's. And it needs a row, for the
constraint that `is_last_segment` is 0 or 1. -/
lemma mainAir_ledger {prog : Program} {channels : Channels (ZMod p)}
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) (hprog : prog.Valid) (hN : 0 < N)
    {bus : ℕ} (hbus : bus ∈ [MAIN_CONTINUATION_BUS_ID, MEMORY_BUS_ID])
    (hc : (mainAir N).ConstraintsHold publics inst)
    (hg : (mainAir N).Guarantees channels publics inst) :
    UnitMultsOn bus ((mainAir N).interactions publics inst) ∧
    (pushesOn bus ((mainAir N).interactions publics inst)).Perm (Main.pushes N bus publics inst) ∧
    (pullsOn bus ((mainAir N).interactions publics inst)).Perm (Main.pulls N bus publics inst) := by
  have one_ne := one_ne_neg_one (p := p) (by have := (Fact.out : 2 ^ 36 < p); omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbus
  rcases hbus with rfl | rfl
  · -- the continuation bus: the start pull and the end push
    have mult_pull : (pullStart.eval ((mainAir N).env publics inst) 0).mult = -1 := by
      simp [BusTerm.eval, BusKind.sign, pullStart]
    have mult_push : ((pushEnd N).eval ((mainAir N).env publics inst) 0).mult = 1 := by
      simp [BusTerm.eval, BusKind.sign, pushEnd]
    have b1 : pullStart.busId = MAIN_CONTINUATION_BUS_ID := rfl
    have b2 : (pushEnd N).busId = MAIN_CONTINUATION_BUS_ID := rfl
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hxb
      have hx' : x ∈ ((mainAir N).interactions publics inst).filter
          (·.busId = MAIN_CONTINUATION_BUS_ID) := List.mem_filter.2 ⟨hx, by simpa using hxb⟩
      rw [mainAir_continuation] at hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl
      · exact .inr (.inr mult_pull)
      · exact .inr (.inl mult_push)
    · rw [← pushesOn_filter, mainAir_continuation]
      simp [pushesOn, Main.pushes, b1, b2, mult_pull, mult_push, one_ne.symm]
    · rw [← pullsOn_filter, mainAir_continuation]
      simp [pullsOn, Main.pulls, b1, b2, mult_pull, mult_push, one_ne]
  · -- the memory bus: the accesses of the rows that make them, and the flush
    have hr : ∀ i < N, RowReads prog inst i :=
      fun i hi => mainAir_reads N prog channels h_rom hprog publics inst hc hg hi
    have hrows (f : List (Interaction (ZMod p)) → List (Array (ZMod p))) :
        f = pullsOn MEMORY_BUS_ID ∨ f = pushesOn MEMORY_BUS_ID →
        f ((mainAir N).interactions publics inst) =
          (List.range N).flatMap (fun i => f ((mainAir N).rowInteractions publics inst i)) ++
            f ((mainAir N).instanceInteractions publics inst) := by
      rintro (rfl | rfl) <;> simp [Air.interactions, pullsOn_flatMap, pushesOn_flatMap, mainAir]
    have hinst := mainAir_instance_pullsPushes hN hc
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hxb
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
        have hj : j < N := List.mem_range.1 hj
        have hx' : x ∈ ((mainAir N).rowInteractions publics inst j).filter
            (·.busId = MEMORY_BUS_ID) := List.mem_filter.2 ⟨hx, by simpa using hxb⟩
        rw [mainAir_row_memory hj] at hx'
        have bA := eval_bool hc (x := aSrcMem) (by simp [mainAir]) hj
        simp only [aSrcMem, Air.eval_witness_cur _ _ (show j < (mainAir N).N from hj)] at bA
        obtain ⟨bB, bC⟩ := sel_bits (hr j hj)
        obtain ⟨bRA, bRB, bRS⟩ := reg_bits hc hj
        have pos {s : ZMod p} (hs : s = 0 ∨ s = 1) : s = 0 ∨ s = 1 ∨ s = -1 := by
          rcases hs with h | h <;> simp [h]
        have neg {s : ZMod p} (hs : s = 0 ∨ s = 1) : -s = 0 ∨ -s = 1 ∨ -s = -1 := by
          rcases hs with h | h <;> simp [h]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact neg bA
        · exact neg bB
        · exact neg bC
        · exact pos bRA
        · exact neg bRA
        · exact pos bRB
        · exact neg bRB
        · exact pos bRS
        · exact neg bRS
      · have hx' : x ∈ ((mainAir N).instanceInteractions publics inst).filter
            (·.busId = MEMORY_BUS_ID) := List.mem_filter.2 ⟨hx, by simpa using hxb⟩
        rw [mainAir_instance_memory] at hx'
        have bL := eval_bool hc (x := isLastSegment) (by simp [mainAir]) hN
        simp only [isLastSegment, Expr.eval_airval, Air.env_airval] at bL
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx'
        obtain ⟨r, -, rfl | rfl⟩ := hx'
        · simp
        · rcases bL with h | h <;> simp [h]
    · rw [hrows _ (.inr rfl), hinst.2, List.flatMap_congr fun i hi =>
        (mainAir_row_pullsPushes hc (List.mem_range.1 hi) (hr i (List.mem_range.1 hi))).2]
      simp [Main.pushes, regPushes, MEMORY_BUS_ID, MAIN_CONTINUATION_BUS_ID]
    · rw [hrows _ (.inl rfl), hinst.1, List.flatMap_congr fun i hi =>
        (mainAir_row_pullsPushes hc (List.mem_range.1 hi) (hr i (List.mem_range.1 hi))).1]
      rw [Main.pulls, ite_eq_right (by decide), ite_eq_left rfl, regPulls, msgs,
        ← List.append_assoc]
      exact (flatMap_append_perm _ _ _).append_right _

end

open Main in
/-- Main needs nothing of the rank: its only pushes are on its counted buses, which carry no
predicate, and its other terms are pulls. Its spec uses the guarantees of the range, operation and
ROM buses, and its ledger, of the continuation and memory buses, those of the ROM, and a row. -/
def mainFormal (N : ℕ) (prog : Program) (channels : Channels (ZMod p)) {commitment : Commitment}
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_seg : channels (rangeBusId 0 (MAX_STEPS / N - 1)) =
      (rangeChannel 0 (MAX_STEPS / N - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h24 : channels (rangeBusId 0 (2 ^ 24 - 1)) = (rangeChannel 0 (2 ^ 24 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MAIN_CONTINUATION_BUS_ID = mainContinuation.toRaw)
    (hprog : prog.Valid) (hN : 0 < N) : FormalAir (ZMod p) channels commitment where
  air := mainAir N
  Spec := MainSpec N prog
  soundness rank _ := Air.soundness_of_cached_nil rfl <|
    mainAir_soundness N prog channels rank h_op h_seg h_rom h24 h_mem h_cont hprog
  ledger := {
    buses := [MAIN_CONTINUATION_BUS_ID, MEMORY_BUS_ID]
    pushes := Main.pushes N
    pulls := Main.pulls N
    holds _ hbus _ _ hc _ hg := mainAir_ledger h_rom hprog hN hbus hc hg }

end Zisk

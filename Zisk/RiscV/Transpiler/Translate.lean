import Zisk.RiscV.Decode
import Zisk.ISA.Bios

/-!
# The Transpiler

ZisK's transpiler as a function: the ZisK instructions it emits for a RISC-V instruction, at
their ROM addresses.

A translation of more than one ZisK instruction continues at *internal addresses*: odd ROM
addresses, which no RISC-V instruction has. A counter over the whole ROM hands them out; a
translation takes the first one it may use, `ia`, as a parameter, and the transpiler of a whole
program (`transpileCode`, in `Elf.lean`) runs the counter.

Not here, and not in the instructions: the flag that marks an instruction as an end, which only the
halts set (the machine has no `HALT` run, `NoFail`); and the ROM optimizer, a pass over the whole
ROM after the translation, which merges an `auipc` with the `jalr` or the `addi` after it, folds
constants and threads jumps. This is the ROM before it.

What it emits is valid (`translate_valid`): the machine can run it.
-/

namespace Zisk.RiscV

/-! ## RISC-V Operands -/

/-- A RISC-V register as operand `a`. -/
def regA (r : ℕ) : SrcA := if r = 0 then .imm 0 else .reg r

/-- A RISC-V register as operand `b`. -/
def regB (r : ℕ) : SrcB := if r = 0 then .imm 0 else .reg r

/-- A store to a RISC-V register. -/
def regDst (r : ℕ) : Dst := if r = 0 then .none else .reg r

/-- A signed integer as a 64-bit immediate. -/
def u64 (z : ℤ) : ℕ := (z % 2 ^ 64).toNat

/-! ## The Translations -/

/-- The mask of a `jalr` target: all bits but bit 0. -/
def JALR_MASK : ℕ := 2 ^ 64 - 2

/-- The register a translation of two instructions passes its intermediate value in: `r32`, the
first register beyond RISC-V's. -/
def SCRATCH_REG : ℕ := 32

/-- A translation into two ZisK instructions: `first` at `pc`, then `second` at the internal
address `ia`, then on to `pc + 4`. Each is given the jump that takes it on: from `pc` to `ia`, and
from `ia` to `pc + 4`. -/
def twoSteps (pc ia : ℕ) (first second : ℤ → Instr) : List (ℕ × Instr) :=
  [(pc, first ((ia : ℤ) - pc)), (ia, second ((pc : ℤ) + 4 - ia))]

section Translations
variable (w : ℕ)

/-- A register-register operation. -/
def registerOp (op : ℕ) : Instr := instr op (regA (rs1 w)) (regB (rs2 w)) (regDst (rd w)) 4 4

/-- A register-immediate operation. -/
def immediateOp (op : ℕ) (imm : ℤ) : Instr :=
  instr op (regA (rs1 w)) (.imm (u64 imm)) (regDst (rd w)) 4 4

/-- An operation on one register. -/
def singleSourceOp (op : ℕ) : Instr := instr op (.imm 0) (regB (rs1 w)) (regDst (rd w)) 4 4

/-- `zext.h`: the low 16 bits of `rs1`. -/
def zeroExtendH : Instr := instr OP_AND (regA (rs1 w)) (.imm 0xFFFF) (regDst (rd w)) 4 4

/-- The first step of the `.uw` operations, which take `rs1` zero-extended from 32 bits. -/
def zextRs1 (j : ℤ) : Instr :=
  instr OP_AND (regA (rs1 w)) (.imm 0xFFFFFFFF) (.reg SCRATCH_REG) j j

/-- The second step of `add.uw`. -/
def addScratch (j : ℤ) : Instr :=
  instr OP_ADD (regA (rs2 w)) (.reg SCRATCH_REG) (regDst (rd w)) j j

/-- The second step of `shNadd.uw`, with `op` ZisK's `shNadd`. -/
def shAddScratch (op : ℕ) (j : ℤ) : Instr :=
  instr op (.reg SCRATCH_REG) (regB (rs2 w)) (regDst (rd w)) j j

/-- No operation. -/
def nop : Instr := instr OP_FLAG (.imm 0) (.imm 0) .none 4 4

/-- A hint, an `addi` to `x0` from another register. -/
def hint : Instr := instr OP_FLAG (regA (rs1 w)) (.imm (u64 (immI w))) .none 4 4

/-- An error: a `halt`, which ends the run as failed. -/
def halt : Instr := instr OP_HALT (.imm 0) (.imm 0) .none 4 4

/-- A conditional branch. -/
def branchOp (op : ℕ) (neg : Bool) : Instr :=
  if neg then instr op (regA (rs1 w)) (regB (rs2 w)) .none 4 (immB w)
  else instr op (regA (rs1 w)) (regB (rs2 w)) .none (immB w) 4

/-- A load. -/
def loadOp (op width : ℕ) : Instr :=
  instr op (regA (rs1 w)) (.ind (immI w)) (regDst (rd w)) 4 4 (width := width)

/-- A store. -/
def storeOp (width : ℕ) : Instr :=
  instr OP_COPYB (regA (rs1 w)) (regB (rs2 w)) (.ind (immS w)) 4 4 (width := width)

/-- `lui`. -/
def lui : Instr := instr OP_COPYB (.imm 0) (.imm (u64 (immU w))) (regDst (rd w)) 4 4

/-- `auipc`. -/
def auipc (pc : ℕ) : Instr :=
  instr OP_COPYB (.imm 0) (.imm (u64 (pc + immU w))) (regDst (rd w)) 4 4

/-- `jal`. -/
def jal : Instr := instr OP_FLAG (.imm 0) (.imm 0) (regDst (rd w)) (immJ w) 4 (storePc := true)

/-- `jalr`, at `pc` and the internal address `ia`. -/
def jalr (pc ia : ℕ) : List (ℕ × Instr) :=
  if immI w % 2 = 0 then
    [(pc, instr OP_AND (.imm JALR_MASK) (regB (rs1 w)) (regDst (rd w)) (immI w) 4 (setPc := true)
      (storePc := true))]
  else
    twoSteps pc ia (fun j => instr OP_ADD (.imm (u64 (immI w))) (regB (rs1 w)) .none j j)
      (fun j => instr OP_AND (.imm JALR_MASK) .lastC (regDst (rd w)) 0 j (setPc := true)
        (storePc := true))

/-- `ecall`. -/
def ecall : Instr :=
  instr OP_COPYB (.imm 0) (.imm ECALL_HANDLER_ADDR) (.mem MEPC_ADDR) 0 4 (setPc := true)
    (storePc := true)

end Translations

/-- The operation of a register-register instruction. -/
def ROp.zop : ROp → ℕ
  | .add => OP_ADD | .sub => OP_SUB | .sll => OP_SLL | .slt => OP_LT | .sltu => OP_LTU
  | .xor => OP_XOR | .srl => OP_SRL | .sra => OP_SRA | .or => OP_OR | .and => OP_AND
  | .addw => OP_ADD_W | .subw => OP_SUB_W | .sllw => OP_SLL_W | .srlw => OP_SRL_W
  | .sraw => OP_SRA_W
  | .mul => OP_MUL | .mulh => OP_MULH | .mulhsu => OP_MULSUH | .mulhu => OP_MULUH
  | .div => OP_DIV | .divu => OP_DIVU | .rem => OP_REM | .remu => OP_REMU
  | .mulw => OP_MUL_W | .divw => OP_DIV_W | .divuw => OP_DIVU_W | .remw => OP_REM_W
  | .remuw => OP_REMU_W
  | .andn => OP_ANDN | .orn => OP_ORN | .xnor => OP_XNOR | .min => OP_MIN | .minu => OP_MINU
  | .max => OP_MAX | .maxu => OP_MAXU | .rol => OP_ROL | .ror => OP_ROR | .rolw => OP_ROL_W
  | .rorw => OP_ROR_W | .bclr => OP_BCLR | .bext => OP_BEXT | .binv => OP_BINV | .bset => OP_BSET
  | .pack => OP_PACK | .packh => OP_PACK_H | .packw => OP_PACK_W | .sh1add => OP_SH1ADD
  | .sh2add => OP_SH2ADD | .sh3add => OP_SH3ADD
  -- the `.uw` ones: the operation after the zero-extension of `rs1`
  | .addUw => OP_ADD | .sh1addUw => OP_SH1ADD | .sh2addUw => OP_SH2ADD | .sh3addUw => OP_SH3ADD

/-- The operation of an operation on one register. -/
def UOp.zop : UOp → ℕ
  | .clz => OP_CLZ | .clzw => OP_CLZ_W | .ctz => OP_CTZ | .ctzw => OP_CTZ_W | .cpop => OP_CPOP
  | .cpopw => OP_CPOP_W | .orcB => OP_ORC_B | .rev8 => OP_REV8 | .brev8 => OP_BREV8
  | .sextB => OP_SIGNEXTEND_B | .sextH => OP_SIGNEXTEND_H | .zextH => OP_AND

/-- The operation of a register-immediate instruction. -/
def IOp.zop : IOp → ℕ
  | .addi => OP_ADD | .slti => OP_LT | .sltiu => OP_LTU | .xori => OP_XOR | .ori => OP_OR
  | .andi => OP_AND | .addiw => OP_ADD_W

/-- The operation of a shift by an immediate. -/
def ShOp.zop : ShOp → ℕ
  | .slli => OP_SLL | .srli => OP_SRL | .srai => OP_SRA
  | .slliw => OP_SLL_W | .srliw => OP_SRL_W | .sraiw => OP_SRA_W
  | .rori => OP_ROR | .roriw => OP_ROR_W | .bclri => OP_BCLR | .bexti => OP_BEXT
  | .binvi => OP_BINV | .bseti => OP_BSET | .slliUw => OP_SLL_U_W

/-- The comparison of a branch, and whether the branch is taken on its negation. -/
def BOp.zop : BOp → ℕ × Bool
  | .beq => (OP_EQ, false) | .bne => (OP_EQ, true) | .blt => (OP_LT, false)
  | .bge => (OP_LT, true) | .bltu => (OP_LTU, false) | .bgeu => (OP_LTU, true)

/-- The operation of a load, which sign-extends or not, and its width. -/
def LOp.zop : LOp → ℕ × ℕ
  | .lb => (OP_SIGNEXTEND_B, 1) | .lbu => (OP_COPYB, 1) | .lh => (OP_SIGNEXTEND_H, 2)
  | .lhu => (OP_COPYB, 2) | .lw => (OP_SIGNEXTEND_W, 4) | .lwu => (OP_COPYB, 4)
  | .ld => (OP_COPYB, 8)

/-- The width of a store. -/
def SOp.width : SOp → ℕ
  | .sb => 1 | .sh => 2 | .sw => 4 | .sd => 8

/-- The ZisK instructions of the RISC-V instruction `ins`, the word `w`, at `pc`, with `ia` the
first internal address it may use. -/
def translate (w pc ia : ℕ) : Inst → List (ℕ × Instr)
  | .r .addUw => twoSteps pc ia (zextRs1 w) (addScratch w)
  | .r .sh1addUw => twoSteps pc ia (zextRs1 w) (shAddScratch w OP_SH1ADD)
  | .r .sh2addUw => twoSteps pc ia (zextRs1 w) (shAddScratch w OP_SH2ADD)
  | .r .sh3addUw => twoSteps pc ia (zextRs1 w) (shAddScratch w OP_SH3ADD)
  | .r op => [(pc, registerOp w op.zop)]
  | .i .addi =>
    [(pc, if rd w = 0 then (if rs1 w = 0 then nop else hint w) else immediateOp w OP_ADD (immI w))]
  | .i .addiw =>
    [(pc, if rd w = 0 ∧ rs1 w = 0 ∧ immI w = 0 then nop else immediateOp w OP_ADD_W (immI w))]
  | .i op => [(pc, immediateOp w op.zop (immI w))]
  | .shift op => [(pc, immediateOp w op.zop (shamt w))]
  | .branch op => [(pc, branchOp w op.zop.1 op.zop.2)]
  | .load op => [(pc, loadOp w op.zop.1 op.zop.2)]
  | .store op => [(pc, storeOp w op.width)]
  | .unary .zextH => [(pc, zeroExtendH w)]
  | .unary op => [(pc, singleSourceOp w op.zop)]
  | .lui => [(pc, lui w)]
  | .auipc => [(pc, auipc w pc)]
  | .jal => [(pc, jal w)]
  | .jalr => jalr w pc ia
  | .fence => [(pc, nop)]
  | .ecall => [(pc, ecall)]
  | .ebreak => [(pc, halt)]
  | .reserved => [(pc, halt)]

/-- The transpiler on the word `w` at `pc`: the ZisK instructions of what it decodes to, or `none`
for a word this spec does not describe. -/
def transpile (w pc ia : ℕ) : Option (List (ℕ × Instr)) := (decode w).map (translate w pc ia)

/-! ## Validity

What the transpiler emits is valid (`Instr.Valid`): every ZisK instruction it makes of a RISC-V
one is an instruction the machine can run. -/

/-- A RISC-V register as operand `a` is valid. -/
lemma regA_valid {r : ℕ} (h : r < 32) : (regA r).Valid := by
  unfold regA; split_ifs <;> simp [SrcA.Valid]; omega

/-- A RISC-V register as operand `b` is valid. -/
lemma regB_valid {r : ℕ} (h : r < 32) : (regB r).Valid := by
  unfold regB; split_ifs <;> simp [SrcB.Valid]; omega

/-- A store to a RISC-V register is valid. -/
lemma regDst_valid {r : ℕ} (h : r < 32) : (regDst r).Valid := by
  unfold regDst; split_ifs <;> simp [Dst.Valid]; omega

/-- A 64-bit immediate is below `2⁶⁴`. -/
lemma u64_lt (z : ℤ) : u64 z < 2 ^ 64 := by unfold u64; omega

/-- A RISC-V register as operand `b` is not read indirectly. -/
@[simp] lemma regB_not_isInd (r : ℕ) : ¬ (regB r).IsInd := by unfold regB; split_ifs <;> simp

/-- A store to a RISC-V register is not indirect. -/
@[simp] lemma regDst_not_isInd (r : ℕ) : ¬ (regDst r).IsInd := by unfold regDst; split_ifs <;> simp

/-- The operation of a register-register instruction is one an instruction may run. -/
lemma ROp.zop_mem (op : ROp) : op.zop ∈ instructionOps := by cases op <;> decide

/-- The operation of a register-immediate instruction is one an instruction may run. -/
lemma IOp.zop_mem (op : IOp) : op.zop ∈ instructionOps := by cases op <;> decide

/-- The operation of an operation on one register is one an instruction may run. -/
lemma UOp.zop_mem (op : UOp) : op.zop ∈ instructionOps := by cases op <;> decide

/-- The operation of a shift by an immediate is one an instruction may run. -/
lemma ShOp.zop_mem (op : ShOp) : op.zop ∈ instructionOps := by cases op <;> decide

/-- The comparison of a branch is an operation an instruction may run. -/
lemma BOp.zop_mem (op : BOp) : op.zop.1 ∈ instructionOps := by cases op <;> decide

/-- The operation of a load is one the machine runs itself, or one an instruction may run. -/
lemma LOp.zop_mem (op : LOp) : op.zop.1 ∈ mainOps ∨ op.zop.1 ∈ instructionOps := by
  cases op <;> decide

/-- A load reads 1, 2, 4 or 8 bytes. -/
lemma LOp.zop_width (op : LOp) :
    op.zop.2 = 1 ∨ op.zop.2 = 2 ∨ op.zop.2 = 4 ∨ op.zop.2 = 8 := by
  cases op <;> decide

/-- A store writes 1, 2, 4 or 8 bytes. -/
lemma SOp.width_mem (op : SOp) :
    op.width = 1 ∨ op.width = 2 ∨ op.width = 4 ∨ op.width = 8 := by
  cases op <;> decide

/-- Two steps of instructions valid for jumps below `2³²` in size are valid, at addresses below
`2³²`. -/
lemma twoSteps_valid {pc ia : ℕ} {first second : ℤ → Instr} (hpc : pc + 4 < 2 ^ 32)
    (hia : ia < 2 ^ 32) (h1 : ∀ j : ℤ, j.natAbs < 2 ^ 32 → (first j).Valid)
    (h2 : ∀ j : ℤ, j.natAbs < 2 ^ 32 → (second j).Valid) :
    ∀ e ∈ twoSteps pc ia first second, e.2.Valid := by
  simp only [twoSteps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨h1 _ (by omega), h2 _ (by omega)⟩

/-- A jump of the transpiler is below `2³²` in size: a constant, an immediate, or one assumed. -/
local macro "jmp_bound" : tactic =>
  `(tactic| first | assumption | with_reducible exact immI_natAbs _ |
    with_reducible exact immB_natAbs _ | with_reducible exact immJ_natAbs _ | decide)

section Validity
variable (w : ℕ)

/-- A register-register operation is valid. -/
lemma registerOp_valid {op : ℕ} (hop : op ∈ instructionOps) : (registerOp w op).Valid :=
  instr_valid (.inr hop) (regA_valid (reg_lt w 15)) (regB_valid (reg_lt w 20))
    (regDst_valid (reg_lt w 7)) (by simp) (by jmp_bound) (by jmp_bound)

/-- A register-immediate operation is valid. -/
lemma immediateOp_valid {op : ℕ} (hop : op ∈ instructionOps) (imm : ℤ) :
    (immediateOp w op imm).Valid :=
  instr_valid (.inr hop) (regA_valid (reg_lt w 15)) (u64_lt imm) (regDst_valid (reg_lt w 7))
    (by simp) (by jmp_bound) (by jmp_bound)

/-- An operation on one register is valid. -/
lemma singleSourceOp_valid {op : ℕ} (hop : op ∈ instructionOps) : (singleSourceOp w op).Valid :=
  instr_valid (.inr hop) (SrcA.valid_imm (by decide)) (regB_valid (reg_lt w 15))
    (regDst_valid (reg_lt w 7)) (by simp) (by jmp_bound) (by jmp_bound)

/-- `zext.h` is valid. -/
lemma zeroExtendH_valid : (zeroExtendH w).Valid :=
  instr_valid (.inr (by decide)) (regA_valid (reg_lt w 15)) (SrcB.valid_imm (by decide))
    (regDst_valid (reg_lt w 7)) (by simp) (by jmp_bound) (by jmp_bound)

/-- The first step of the `.uw` operations is valid. -/
lemma zextRs1_valid (j : ℤ) (hj : j.natAbs < 2 ^ 32) : (zextRs1 w j).Valid :=
  instr_valid (.inr (by decide)) (regA_valid (reg_lt w 15)) (SrcB.valid_imm (by decide))
    ⟨by decide, by decide⟩ (by simp) (by jmp_bound) (by jmp_bound)

/-- The second step of `add.uw` is valid. -/
lemma addScratch_valid (j : ℤ) (hj : j.natAbs < 2 ^ 32) : (addScratch w j).Valid :=
  instr_valid (.inr (by decide)) (regA_valid (reg_lt w 20)) ⟨by decide, by decide⟩
    (regDst_valid (reg_lt w 7)) (by simp) (by jmp_bound) (by jmp_bound)

/-- The second step of `shNadd.uw` is valid. -/
lemma shAddScratch_valid {op : ℕ} (hop : op ∈ instructionOps) (j : ℤ)
    (hj : j.natAbs < 2 ^ 32) : (shAddScratch w op j).Valid :=
  instr_valid (.inr hop) ⟨by decide, by decide⟩ (regB_valid (reg_lt w 20))
    (regDst_valid (reg_lt w 7)) (by simp) (by jmp_bound) (by jmp_bound)

/-- No operation is valid. -/
lemma nop_valid : nop.Valid :=
  instr_valid (.inl (by decide)) (SrcA.valid_imm (by decide)) (SrcB.valid_imm (by decide)) trivial
    (by simp) (by jmp_bound) (by jmp_bound)

/-- A hint is valid. -/
lemma hint_valid : (hint w).Valid :=
  instr_valid (.inl (by decide)) (regA_valid (reg_lt w 15)) (u64_lt _) trivial (by simp)
    (by jmp_bound) (by jmp_bound)

/-- An error is valid. -/
lemma halt_valid : halt.Valid :=
  instr_valid (.inl (by decide)) (SrcA.valid_imm (by decide)) (SrcB.valid_imm (by decide)) trivial
    (by simp) (by jmp_bound) (by jmp_bound)

/-- A conditional branch is valid. -/
lemma branchOp_valid {op : ℕ} (hop : op ∈ instructionOps) (neg : Bool) :
    (branchOp w op neg).Valid := by
  unfold branchOp; split_ifs <;>
    exact instr_valid (.inr hop) (regA_valid (reg_lt w 15)) (regB_valid (reg_lt w 20)) trivial
      (by simp) (by jmp_bound) (by jmp_bound)

/-- A load is valid. -/
lemma loadOp_valid {op width : ℕ} (hop : op ∈ mainOps ∨ op ∈ instructionOps)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) :
    (loadOp w op width).Valid :=
  instr_valid hop (regA_valid (reg_lt w 15)) (immI_natAbs w) (regDst_valid (reg_lt w 7))
    (fun _ => hw) (by jmp_bound) (by jmp_bound)

/-- A store is valid. -/
lemma storeOp_valid {width : ℕ} (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) :
    (storeOp w width).Valid :=
  instr_valid (.inl (by decide)) (regA_valid (reg_lt w 15)) (regB_valid (reg_lt w 20))
    (immS_natAbs w) (fun _ => hw) (by jmp_bound) (by jmp_bound)

/-- `lui` is valid. -/
lemma lui_valid : (lui w).Valid :=
  instr_valid (.inl (by decide)) (SrcA.valid_imm (by decide)) (u64_lt _) (regDst_valid (reg_lt w 7))
    (by simp) (by jmp_bound) (by jmp_bound)

/-- `auipc` is valid. -/
lemma auipc_valid (pc : ℕ) : (auipc w pc).Valid :=
  instr_valid (.inl (by decide)) (SrcA.valid_imm (by decide)) (u64_lt _) (regDst_valid (reg_lt w 7))
    (by simp) (by jmp_bound) (by jmp_bound)

/-- `jal` is valid. -/
lemma jal_valid : (jal w).Valid :=
  instr_valid (.inl (by decide)) (SrcA.valid_imm (by decide)) (SrcB.valid_imm (by decide))
    (regDst_valid (reg_lt w 7)) (by simp) (by jmp_bound) (by jmp_bound)

/-- `jalr`'s instructions, one or two, are valid. -/
lemma jalr_valid {pc ia : ℕ} (hpc : pc + 4 < 2 ^ 32) (hia : ia < 2 ^ 32) :
    ∀ e ∈ jalr w pc ia, e.2.Valid := by
  unfold jalr
  split_ifs
  · simp only [List.mem_singleton, forall_eq]
    exact instr_valid (.inr (by decide)) (SrcA.valid_imm (by decide)) (regB_valid (reg_lt w 15))
      (regDst_valid (reg_lt w 7)) (by simp) (by jmp_bound) (by jmp_bound)
  · exact twoSteps_valid hpc hia
      (fun _ _ => instr_valid (.inr (by decide)) (u64_lt _) (regB_valid (reg_lt w 15)) trivial
        (by simp) (by jmp_bound) (by jmp_bound))
      (fun _ _ => instr_valid (.inr (by decide)) (SrcA.valid_imm (by decide)) trivial
        (regDst_valid (reg_lt w 7)) (by simp) (by jmp_bound) (by jmp_bound))

/-- `ecall` is valid. -/
lemma ecall_valid : ecall.Valid :=
  instr_valid (.inl (by decide)) (SrcA.valid_imm (by decide)) (SrcB.valid_imm (by decide))
    (by unfold Dst.Valid MEPC_ADDR CSR_ADDR SYS_ADDR RAM_ADDR STACK_SIZE; norm_num) (by simp)
    (by jmp_bound) (by jmp_bound)

end Validity

/-- Every ZisK instruction the transpiler emits for a RISC-V instruction is valid: one the machine
can run, for a word whose next is below `2³²` and an internal address below `2³²`. -/
theorem translate_valid (w : ℕ) {pc ia : ℕ} (hpc : pc + 4 < 2 ^ 32) (hia : ia < 2 ^ 32)
    (inst : Inst) : ∀ e ∈ translate w pc ia inst, e.2.Valid := by
  cases inst with
  | jalr => exact jalr_valid w hpc hia
  | unary op =>
    cases op
    case zextH => simpa [translate] using zeroExtendH_valid w
    all_goals simpa [translate] using singleSourceOp_valid w (UOp.zop_mem _)
  | i op =>
    -- `addi` and `addiw` may be `nop` or `hint` instead
    cases op <;> simp only [translate, List.mem_singleton, forall_eq] <;> (try split_ifs) <;>
      first | exact nop_valid | exact hint_valid w | exact immediateOp_valid w (by decide) _
  | r op =>
    -- the `.uw` operations take two steps
    cases op
    case addUw => exact twoSteps_valid hpc hia (zextRs1_valid w) (addScratch_valid w)
    case sh1addUw | sh2addUw | sh3addUw =>
      exact twoSteps_valid hpc hia (zextRs1_valid w) (shAddScratch_valid w (by decide))
    all_goals simpa [translate] using registerOp_valid w (ROp.zop_mem _)
  | shift op => simpa [translate] using immediateOp_valid w op.zop_mem _
  | branch op => simpa [translate] using branchOp_valid w op.zop_mem _
  | load op => simpa [translate] using loadOp_valid w op.zop_mem op.zop_width
  | store op => simpa [translate] using storeOp_valid w op.width_mem
  | lui => simpa [translate] using lui_valid w
  | auipc => simpa [translate] using auipc_valid w pc
  | jal => simpa [translate] using jal_valid w
  | fence => simpa [translate] using nop_valid
  | ecall => simpa [translate] using ecall_valid
  | ebreak | reserved => simpa [translate] using halt_valid

end Zisk.RiscV

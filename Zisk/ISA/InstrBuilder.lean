import Zisk.ISA.Instr

/-!
# The Instruction Builder

A shorter way to write an instruction. An `Instr` is a flat record of flags (`aSrcImm`, `aSrcMem`,
`bSrcInd`, `storeMem`, …), most combinations of which make no sense. The builder says only what
an instruction means: where operand `a` comes from (`SrcA`), where `b` comes from (`SrcB`), where
its value goes (`Dst`), its operation and its jumps; and `instr` sets the flags to match. It
follows ZisK's own instruction builder, which its transpiler uses.

The builder is not part of the specification, and needs no trust: the machine runs `Instr`s, and
the transpiler is proved correct through what `instr` builds. Were it to set a flag wrongly,
nothing false would follow; the proofs about the instructions it builds would fail.
-/

namespace Zisk

/-- Where operand `a` comes from. -/
inductive SrcA
  /-- The immediate `v`, a 64-bit value. -/
  | imm (v : ℕ)
  /-- The register `r`, one of `r1` to `r39`. -/
  | reg (r : ℕ)
  /-- The 8 bytes at the address `addr`. -/
  | mem (addr : ℕ)
  /-- The result `c` of the last instruction. -/
  | lastC

/-- Where operand `b` comes from. -/
inductive SrcB
  /-- The immediate `v`, a 64-bit value. -/
  | imm (v : ℕ)
  /-- The register `r`, one of `r1` to `r39`. -/
  | reg (r : ℕ)
  /-- The 8 bytes at the address `addr`. -/
  | mem (addr : ℕ)
  /-- The bytes at `a + off`, as many as the instruction's width. -/
  | ind (off : ℤ)
  /-- The result `c` of the last instruction. -/
  | lastC

/-- Where the value stored goes. -/
inductive Dst
  /-- No store. -/
  | none
  /-- The register `r`, one of `r1` to `r39`. -/
  | reg (r : ℕ)
  /-- The 8 bytes at the address `addr`. -/
  | mem (addr : ℕ)
  /-- The low bytes of the value at `a + off`, as many as the instruction's width. -/
  | ind (off : ℤ)

/-- The ZisK instruction from its components. -/
def instr (op : ℕ) (a : SrcA) (b : SrcB) (dst : Dst) (jmp1 jmp2 : ℤ) (setPc : Bool := false)
    (storePc : Bool := false) (width : ℕ := 0) : Instr where
  op := op
  external := decide (op ∉ mainOps)
  aSrcImm := match a with | .imm _ => true | _ => false
  aSrcMem := match a with | .mem _ => true | _ => false
  aImm := match a with | .imm v => v | .reg r => r | .mem addr => addr | .lastC => 0
  bSrcImm := match b with | .imm _ => true | _ => false
  bSrcMem := match b with | .mem _ => true | _ => false
  bImm := match b with | .imm v => v | .reg r => r | .mem addr => addr | _ => 0
  storeMem := match dst with | .mem _ => true | _ => false
  storeOffset := match dst with | .reg r => r | .mem addr => addr | _ => 0
  jmp1 := jmp1
  jmp2 := jmp2
  setPc := setPc
  bSrcInd := match b with | .ind _ => true | _ => false
  bIndOffset := match b with | .ind off => off | _ => 0
  storeInd := match dst with | .ind _ => true | _ => false
  storeIndOffset := match dst with | .ind off => off | _ => 0
  indWidth := width
  aSrcReg := match a with | .reg _ => true | _ => false
  bSrcReg := match b with | .reg _ => true | _ => false
  storeReg := match dst with | .reg _ => true | _ => false
  storePc := storePc && match dst with | .reg _ => true | _ => false
  m32 := decide (op ∈ m32Ops)

/-! ## Validity -/

/-- An operand `a` a valid instruction may have. -/
def SrcA.Valid : SrcA → Prop
  | .imm v => v < 2 ^ 64
  | .reg r => 1 ≤ r ∧ r ≤ 39
  | .mem addr => addr < 2 ^ 33
  | .lastC => True

/-- An operand `b` a valid instruction may have. -/
def SrcB.Valid : SrcB → Prop
  | .imm v => v < 2 ^ 64
  | .reg r => 1 ≤ r ∧ r ≤ 39
  | .mem addr => addr < 2 ^ 33
  | .ind off => off.natAbs < 2 ^ 32
  | .lastC => True

/-- A destination a valid instruction may have. -/
def Dst.Valid : Dst → Prop
  | .none => True
  | .reg r => 1 ≤ r ∧ r ≤ 39
  | .mem addr => addr < 2 ^ 33
  | .ind off => off.natAbs < 2 ^ 32

/-- Whether a source of `a` is valid is decidable. -/
instance SrcA.decidableValid (a : SrcA) : Decidable a.Valid := by cases a <;> unfold SrcA.Valid <;> infer_instance

/-- Whether a source of `b` is valid is decidable. -/
instance SrcB.decidableValid (b : SrcB) : Decidable b.Valid := by cases b <;> unfold SrcB.Valid <;> infer_instance

/-- Whether a destination is valid is decidable. -/
instance Dst.decidableValid (d : Dst) : Decidable d.Valid := by cases d <;> unfold Dst.Valid <;> infer_instance

/-- An immediate `a` below `2⁶⁴` is valid. -/
lemma SrcA.valid_imm {v : ℕ} (h : v < 2 ^ 64) : (SrcA.imm v).Valid := h

/-- An immediate `b` below `2⁶⁴` is valid. -/
lemma SrcB.valid_imm {v : ℕ} (h : v < 2 ^ 64) : (SrcB.imm v).Valid := h

/-- Whether operand `b` is read indirectly, from memory at `a + off`. -/
def SrcB.IsInd : SrcB → Prop
  | .imm _ => False
  | .reg _ => False
  | .mem _ => False
  | .ind _ => True
  | .lastC => False

attribute [simp] SrcB.IsInd.eq_1 SrcB.IsInd.eq_2 SrcB.IsInd.eq_3 SrcB.IsInd.eq_4 SrcB.IsInd.eq_5

/-- Whether the value is stored indirectly, to memory at `a + off`. -/
def Dst.IsInd : Dst → Prop
  | .none => False
  | .reg _ => False
  | .mem _ => False
  | .ind _ => True

attribute [simp] Dst.IsInd.eq_1 Dst.IsInd.eq_2 Dst.IsInd.eq_3 Dst.IsInd.eq_4

/-- The builder makes a valid instruction of an operation the machine runs, valid operands and
destination, if it makes an indirect access, a width of 1, 2, 4 or 8 bytes, and jumps below `2³²`
in size. -/
lemma instr_valid {op : ℕ} {a : SrcA} {b : SrcB} {d : Dst} {jmp1 jmp2 : ℤ} {setPc storePc : Bool}
    {width : ℕ} (hop : op ∈ mainOps ∨ op ∈ instructionOps) (ha : a.Valid) (hb : b.Valid)
    (hd : d.Valid) (hw : b.IsInd ∨ d.IsInd → width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hj1 : jmp1.natAbs < 2 ^ 32) (hj2 : jmp2.natAbs < 2 ^ 32) :
    (instr op a b d jmp1 jmp2 setPc storePc width).Valid := by
  have hm : op ∈ m32Ops → op ∉ mainOps := (by decide : ∀ x ∈ m32Ops, x ∉ mainOps) op
  constructor
  -- the operation
  · intro h; simp only [instr, decide_eq_true_eq] at h; exact hop.resolve_left h
  · intro h; simpa [instr] using h
  -- the operands and the destination, one at a time
  · cases a <;> simp [instr, SrcA.Valid] at ha ⊢ <;> omega
  · cases b <;> simp [instr, SrcB.Valid] at hb ⊢ <;> omega
  · cases d <;> simp [instr, Dst.Valid] at hd ⊢ <;> omega
  · cases a <;> simp [instr, SrcA.Valid] at ha ⊢; exact ha
  · cases b <;> simp [instr, SrcB.Valid] at hb ⊢; exact hb
  · cases a <;> simp [instr]
  · cases b <;> simp [instr]
  · cases b <;> simp [instr]
  · cases d <;> simp [instr]
  · intro h; exact hw (by cases b <;> cases d <;> simp_all [instr])
  · cases b <;> simp [instr, SrcB.Valid] at hb ⊢; exact hb
  · cases d <;> simp [instr, Dst.Valid] at hd ⊢; exact hd
  · cases a <;> simp [instr, SrcA.Valid] at ha ⊢; exact ha
  · cases b <;> simp [instr, SrcB.Valid] at hb ⊢; exact hb
  · cases d <;> simp [instr, Dst.Valid] at hd ⊢; exact hd
  -- a 32-bit operation is external
  · intro h; simp only [instr, decide_eq_true_eq] at h ⊢; exact ⟨hm h, h⟩
  -- the jumps
  · exact hj1
  · exact hj2

end Zisk

import Mathlib.Tactic.Ring

/-!
# Decoding RISC-V

The RISC-V instructions ZisK's transpiler translates, as its decoder reads them from a word.
A word is a natural number below `2³²`; its fields are its bit ranges (`bits`), and its immediates are signed
integers, as the decoder sign-extends them.

So far: RV64I but the CSR instructions, with `fence` and `fence.i` (Zifencei), M, and the bit
manipulation of ZisK's default build: Zba, Zbb, Zbs and Zbkb. An atomic (A) decodes to `.reserved`:
ZisK's default build does not translate them, and makes each a halt with an error. A word of
another instruction decodes to `none` here, though the transpiler may translate it (the CSRs;
outside ZisK's default build, Zbc, Zbkc, Zbkx, Zicond, the floats and the compressed
instructions).
-/

namespace Zisk.RiscV

/-! ## Fields and Immediates

A word has one of six formats. They put the opcode, the registers and `funct3` at the same bits,
and split the immediate around them; `imm[i:j]` are bits `i` to `j` of the immediate, `[i]` its bit
`i`. B and J leave out bit 0 of theirs, as their offsets are even.

```
 31            25 24       20 19   15 14    12 11          7 6      0
|     funct7     |    rs2    |  rs1  | funct3 |      rd     | opcode | R-type

 31                        20 19   15 14    12 11          7 6      0
|         imm[11:0]          |  rs1  | funct3 |      rd     | opcode | I-type

 31            25 24       20 19   15 14    12 11          7 6      0
|   imm[11:5]    |    rs2    |  rs1  | funct3 |   imm[4:0]  | opcode | S-type

  31  30       25 24       20 19   15 14    12 11     8  7   6      0
|[12]| imm[10:5] |    rs2    |  rs1  | funct3 |imm[4:1]|[11]| opcode | B-type

 31                                         12 11          7 6      0
|                  imm[31:12]                 |      rd     | opcode | U-type

  31  30              21  20  19            12 11          7 6      0
|[20]|    imm[10:1]     |[11]|   imm[19:12]   |      rd     | opcode | J-type
```
-/

/-- The `len` bits of the word `w` from bit `lo` on. -/
def bits (w lo len : ℕ) : ℕ := w / 2 ^ lo % 2 ^ len

/-- The `n`-bit value `x` as a signed integer, in two's complement. -/
def sext (n x : ℕ) : ℤ := if x < 2 ^ (n - 1) then x else (x : ℤ) - 2 ^ n

section
variable (w : ℕ)

/-- Bits 0 to 6: the opcode. -/
def opcode : ℕ := bits w 0 7
/-- Bits 7 to 11: the destination register. -/
def rd : ℕ := bits w 7 5
/-- Bits 12 to 14. -/
def funct3 : ℕ := bits w 12 3
/-- Bits 15 to 19: the first source register. -/
def rs1 : ℕ := bits w 15 5
/-- Bits 20 to 24: the second source register. -/
def rs2 : ℕ := bits w 20 5
/-- Bits 25 to 31. -/
def funct7 : ℕ := bits w 25 7
/-- Bits 26 to 31: what of `funct7` a 64-bit shift by an immediate leaves. -/
def funct6 : ℕ := bits w 26 6

/-- The I-type immediate: bits 20 to 31, signed. -/
def immI : ℤ := sext 12 (bits w 20 12)
/-- The shift amount of a shift by an immediate: bits 20 to 25 (`i.imm &= 0x3F`). -/
def shamt : ℕ := bits w 20 6
/-- The S-type immediate: bits 25 to 31 above bits 7 to 11, signed. -/
def immS : ℤ := sext 12 (bits w 25 7 * 2 ^ 5 + bits w 7 5)
/-- The B-type immediate: imm[12|10:5|4:1|11], an even offset, signed. -/
def immB : ℤ :=
  sext 13 (bits w 31 1 * 2 ^ 12 + bits w 7 1 * 2 ^ 11 + bits w 25 6 * 2 ^ 5 + bits w 8 4 * 2)
/-- The U-type immediate: bits 12 to 31, shifted up 12 bits, signed. -/
def immU : ℤ := sext 32 (bits w 12 20 * 2 ^ 12)
/-- The J-type immediate: imm[20|10:1|11|19:12], an even offset, signed. -/
def immJ : ℤ :=
  sext 21 (bits w 31 1 * 2 ^ 20 + bits w 12 8 * 2 ^ 12 + bits w 20 1 * 2 ^ 11 + bits w 21 10 * 2)

end

/-- A field of `len` bits is below `2 ^ len`. -/
lemma bits_lt (w lo len : ℕ) : bits w lo len < 2 ^ len := Nat.mod_lt _ (Nat.two_pow_pos len)

/-- A register field names one of `x0` to `x31`. -/
lemma reg_lt (w lo : ℕ) : bits w lo 5 < 32 := bits_lt w lo 5

/-- The offset of `jal` is even. -/
lemma immJ_even (w : ℕ) : immJ w % 2 = 0 := by
  unfold immJ sext; split_ifs <;> omega

/-- The offset of a branch is even. -/
lemma immB_even (w : ℕ) : immB w % 2 = 0 := by
  unfold immB sext; split_ifs <;> omega

/-- The size of an `n`-bit value read as signed is at most `2 ^ n`. -/
lemma sext_natAbs_le {n x : ℕ} (h : x < 2 ^ n) : (sext n x).natAbs ≤ 2 ^ n := by
  have : ((2 ^ n : ℕ) : ℤ) = 2 ^ n := by norm_cast
  unfold sext; split_ifs <;> omega

/-- The I-type immediate is below `2³²` in size. -/
lemma immI_natAbs (w : ℕ) : (immI w).natAbs < 2 ^ 32 := by
  have := sext_natAbs_le (bits_lt w 20 12); unfold immI; omega

/-- The S-type immediate is below `2³²` in size. -/
lemma immS_natAbs (w : ℕ) : (immS w).natAbs < 2 ^ 32 := by
  have := bits_lt w 25 7; have := bits_lt w 7 5
  have := sext_natAbs_le (n := 12) (x := bits w 25 7 * 2 ^ 5 + bits w 7 5) (by omega)
  unfold immS; omega

/-- The B-type immediate is below `2³²` in size. -/
lemma immB_natAbs (w : ℕ) : (immB w).natAbs < 2 ^ 32 := by
  have := bits_lt w 31 1; have := bits_lt w 7 1; have := bits_lt w 25 6; have := bits_lt w 8 4
  have := sext_natAbs_le (n := 13)
    (x := bits w 31 1 * 2 ^ 12 + bits w 7 1 * 2 ^ 11 + bits w 25 6 * 2 ^ 5 + bits w 8 4 * 2)
    (by omega)
  unfold immB; omega

/-- The J-type immediate is below `2³²` in size. -/
lemma immJ_natAbs (w : ℕ) : (immJ w).natAbs < 2 ^ 32 := by
  have := bits_lt w 31 1; have := bits_lt w 12 8; have := bits_lt w 20 1; have := bits_lt w 21 10
  have := sext_natAbs_le (n := 21)
    (x := bits w 31 1 * 2 ^ 20 + bits w 12 8 * 2 ^ 12 + bits w 20 1 * 2 ^ 11 + bits w 21 10 * 2)
    (by omega)
  unfold immJ; omega

/-! ## The Instructions -/

/-- The register-register operations. -/
inductive ROp
  -- I Base Integer Instructions (64-bit)
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  -- I Base Integer Instructions (32-bit)
  | addw | subw | sllw | srlw | sraw
  -- M Extension
  | mul | mulh | mulhsu | mulhu | div | divu | rem | remu
  | mulw | divw | divuw | remw | remuw
  -- B Extension
  | andn | orn | xnor | min | minu | max | maxu | rol | ror | rolw | rorw
  | bclr | bext | binv | bset | pack | packh | packw
  | sh1add | sh2add | sh3add | addUw | sh1addUw | sh2addUw | sh3addUw
  deriving DecidableEq, Repr

/-- The operations on one register. -/
inductive UOp
  | clz | clzw | ctz | ctzw | cpop | cpopw | orcB | rev8 | brev8 | sextB | sextH | zextH
  deriving DecidableEq, Repr

/-- The register-immediate operations, but the shifts. -/
inductive IOp | addi | slti | sltiu | xori | ori | andi | addiw
  deriving DecidableEq, Repr

/-- The shifts by an immediate, and the operations that take the same 6-bit immediate. -/
inductive ShOp | slli | srli | srai | slliw | srliw | sraiw
  | rori | roriw | bclri | bexti | binvi | bseti | slliUw
  deriving DecidableEq, Repr

/-- The conditional branches. -/
inductive BOp | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq, Repr

/-- The loads. -/
inductive LOp | lb | lh | lw | ld | lbu | lhu | lwu
  deriving DecidableEq, Repr

/-- The stores. -/
inductive SOp | sb | sh | sw | sd
  deriving DecidableEq, Repr

/-- A RISC-V instruction. -/
inductive Inst
  | r (op : ROp) | i (op : IOp) | shift (op : ShOp) | branch (op : BOp)
  | load (op : LOp) | store (op : SOp) | unary (op : UOp)
  | lui | auipc | jal | jalr | fence | ecall | ebreak
  /-- A word ZisK reserves, or an atomic, which ZisK's default build does not translate: no
  instruction, which the transpiler makes a halt. -/
  | reserved
  deriving DecidableEq, Repr

/-- The instruction is one the transpiler makes a halt. -/
def Inst.halts : Inst → Bool
  | .ebreak | .reserved => true
  | _ => false

/-! ## Decoding -/

/-- The operation of an `OP` word (opcode 51), from its `funct3` and `funct7`. -/
def decodeOp : ℕ → ℕ → Option ROp
  | 0, 0 => some .add | 0, 32 => some .sub | 1, 0 => some .sll | 2, 0 => some .slt
  | 3, 0 => some .sltu | 4, 0 => some .xor | 5, 0 => some .srl | 5, 32 => some .sra
  | 6, 0 => some .or | 7, 0 => some .and
  | 0, 1 => some .mul | 1, 1 => some .mulh | 2, 1 => some .mulhsu | 3, 1 => some .mulhu
  | 4, 1 => some .div | 5, 1 => some .divu | 6, 1 => some .rem | 7, 1 => some .remu
  | 1, 20 => some .bset | 1, 36 => some .bclr | 1, 48 => some .rol | 1, 52 => some .binv
  | 2, 16 => some .sh1add | 4, 4 => some .pack | 4, 5 => some .min | 4, 16 => some .sh2add
  | 4, 32 => some .xnor | 5, 5 => some .minu | 5, 36 => some .bext | 5, 48 => some .ror
  | 6, 5 => some .max | 6, 16 => some .sh3add | 6, 32 => some .orn | 7, 4 => some .packh
  | 7, 5 => some .maxu | 7, 32 => some .andn
  | _, _ => none

/-- The operation of an `OP-32` word (opcode 59), from its `funct3` and `funct7`. -/
def decodeOp32 : ℕ → ℕ → Option ROp
  | 0, 0 => some .addw | 0, 32 => some .subw | 1, 0 => some .sllw
  | 5, 0 => some .srlw | 5, 32 => some .sraw
  | 0, 1 => some .mulw | 4, 1 => some .divw | 5, 1 => some .divuw | 6, 1 => some .remw
  | 7, 1 => some .remuw
  | 1, 48 => some .rolw | 4, 4 => some .packw | 5, 48 => some .rorw
  | 0, 4 => some .addUw | 2, 16 => some .sh1addUw | 4, 16 => some .sh2addUw
  | 6, 16 => some .sh3addUw
  | _, _ => none

/-- The register-register operations of `OP` that ZisK translates only outside its default build.
-/
def opGated (f3 f7 : ℕ) : Bool :=
  (f7 = 5 ∧ (f3 = 1 ∨ f3 = 2 ∨ f3 = 3)) ∨ (f7 = 20 ∧ (f3 = 2 ∨ f3 = 4)) ∨
    (f7 = 7 ∧ (f3 = 5 ∨ f3 = 7))

/-- What ZisK's decoder decodes the word `w` to. -/
def decode (w : ℕ) : Option Inst :=
  match opcode w with
  -- LOAD
  | 3 => match funct3 w with
    | 0 => some (.load .lb) | 1 => some (.load .lh) | 2 => some (.load .lw)
    | 3 => some (.load .ld) | 4 => some (.load .lbu) | 5 => some (.load .lhu)
    | 6 => some (.load .lwu) | _ => some .reserved
  -- MISC-MEM: `fence` and `fence.i`, whatever their other fields
  | 15 => if funct3 w = 0 ∨ funct3 w = 1 then some .fence else some .reserved
  -- OP-IMM: the operations on one register are whole immediates; the others, by `funct6`
  | 19 => match funct3 w with
    | 0 => some (.i .addi) | 2 => some (.i .slti) | 3 => some (.i .sltiu)
    | 4 => some (.i .xori) | 6 => some (.i .ori) | 7 => some (.i .andi)
    | 1 => match bits w 20 12 with
      | 0x604 => some (.unary .sextB) | 0x605 => some (.unary .sextH)
      | 0x600 => some (.unary .clz) | 0x601 => some (.unary .ctz) | 0x602 => some (.unary .cpop)
      | _ => match funct6 w with
        | 0 => some (.shift .slli) | 10 => some (.shift .bseti) | 18 => some (.shift .bclri)
        | 26 => some (.shift .binvi) | _ => some .reserved
    | 5 => match bits w 20 12 with
      | 0x6B8 => some (.unary .rev8) | 0x687 => some (.unary .brev8)
      | 0x287 => some (.unary .orcB)
      | _ => match funct6 w with
        | 0 => some (.shift .srli) | 16 => some (.shift .srai) | 18 => some (.shift .bexti)
        | 24 => some (.shift .rori) | _ => some .reserved
    | _ => some .reserved
  -- AUIPC
  | 23 => some .auipc
  -- OP-IMM-32
  | 27 => match funct3 w with
    | 0 => some (.i .addiw)
    | 1 => match bits w 20 12 with
      | 0x600 => some (.unary .clzw) | 0x601 => some (.unary .ctzw)
      | 0x602 => some (.unary .cpopw)
      | _ => if funct6 w = 2 then some (.shift .slliUw)
        else if funct7 w = 0 then some (.shift .slliw) else some .reserved
    | 5 => match funct7 w with
      | 0 => some (.shift .srliw) | 32 => some (.shift .sraiw) | 48 => some (.shift .roriw)
      | _ => some .reserved
    | _ => some .reserved
  -- STORE
  | 35 => match funct3 w with
    | 0 => some (.store .sb) | 1 => some (.store .sh) | 2 => some (.store .sw)
    | 3 => some (.store .sd) | _ => some .reserved
  -- AMO: without its `atomic` feature, ZisK's transpiler makes A's instructions halts, as it does
  -- the reserved words
  | 47 => some .reserved
  -- OP: Zbc's, Zbkx's and Zicond's operations are not described here
  | 51 => match decodeOp (funct3 w) (funct7 w) with
    | some op => some (.r op)
    | none => if opGated (funct3 w) (funct7 w) then none else some .reserved
  -- LUI
  | 55 => some .lui
  -- OP-32: `zext.h` is the encoding of `packw` from `x0`
  | 59 => if funct3 w = 4 ∧ bits w 20 12 = 0x080 then some (.unary .zextH)
    else match decodeOp32 (funct3 w) (funct7 w) with
      | some op => some (.r op)
      | none => some .reserved
  -- BRANCH
  | 99 => match funct3 w with
    | 0 => some (.branch .beq) | 1 => some (.branch .bne) | 4 => some (.branch .blt)
    | 5 => some (.branch .bge) | 6 => some (.branch .bltu) | 7 => some (.branch .bgeu)
    | _ => some .reserved
  -- JALR and JAL
  | 103 => if funct3 w = 0 then some .jalr else some .reserved
  | 111 => some .jal
  -- SYSTEM: `ecall` and `ebreak` are the one words `0x00000073` and `0x00100073`; the CSR
  -- instructions are not described here
  | 115 => match funct3 w with
    | 0 => if w = 0x00000073 then some .ecall else if w = 0x00100073 then some .ebreak
      else some .reserved
    | 4 => some .reserved
    | _ => none
  -- the floats' opcodes: not described here
  | 7 | 39 | 67 | 71 | 75 | 79 | 83 => none
  -- a word that starts with a 16-bit instruction, or of no opcode ZisK knows
  -- (the all-ones word `0xFFFFFFFF` is among them)
  | _ => some .reserved

/-- A word that decodes to a register-register operation is of `OP`, by `decodeOp`, or of `OP-32`,
by `decodeOp32` and not `zext.h`. -/
lemma decode_eq_r {w : ℕ} {op : ROp} (h : decode w = some (.r op)) :
    (opcode w = 51 ∧ decodeOp (funct3 w) (funct7 w) = some op) ∨
      (opcode w = 59 ∧ ¬ (funct3 w = 4 ∧ bits w 20 12 = 0x080) ∧
        decodeOp32 (funct3 w) (funct7 w) = some op) := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)

end Zisk.RiscV

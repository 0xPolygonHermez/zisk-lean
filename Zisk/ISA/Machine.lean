import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PilLean.Utils.ByteRuns
import Zisk.ISA.Program

/-!
# The Machine

What “the program ran” means, the role of ZisK's ISA specification.
A state is the program counter, the result `c` of the last instruction, the memory, and the
registers `r1` to `r39`. A step runs the instruction at `pc`, on operands that are its immediates,
words of memory, the 8 bytes from a byte address, little-endian (`load8`), registers, or `c`, may
store its result, or the return address `pc + jmp2`, as such a word (`store8`) or to a register,
and moves to the next instruction. The run starts at `BOOT_ADDR` with the registers at 0,
`c = 0`, and a memory that holds its input in the input data's region, and the program's data
in the ROM's region and the RAM (`State.boot`).

A run writes the public outputs, at any of its steps, possibly more than once. Every
write must agree with the public inputs (`OutputsAgree`), and every public output must be written
by some step (`WritesOutput`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

section
variable {p : ℕ}

/-- The number of bits of a step of the run. -/
def MAX_STEP_BITS : ℕ := 36

/-- The most steps a run can take. -/
def MAX_STEPS : ℕ := 2 ^ MAX_STEP_BITS

/-- The state of the machine. -/
@[ext] structure State where
  /-- The program counter: the address of the next instruction to run. -/
  pc : ℤ
  /-- The result of the last instruction run. -/
  c : ℕ
  /-- The memory, byte by byte: the byte at each byte address. -/
  mem : ℕ → ℕ
  /-- The registers: the value of each of `r1` to `r39`, by its index. -/
  regs : ℕ → ℕ

/-- The number of the `w` bytes of `mem` from the byte address `a`, little-endian. -/
def loadN (mem : ℕ → ℕ) (a w : ℕ) : ℕ := ∑ k ∈ Finset.range w, mem (a + k) * 256 ^ k

/-- `mem` with the low `w` bytes of `v` written from the byte address `a`, little-endian. -/
def storeN (mem : ℕ → ℕ) (a v w : ℕ) : ℕ → ℕ :=
  fun x => if a ≤ x ∧ x < a + w then v / 256 ^ (x - a) % 256 else mem x

/-- The word of the 8 bytes of `mem` from the byte address `a`, little-endian. -/
def load8 (mem : ℕ → ℕ) (a : ℕ) : ℕ := loadN mem a 8

/-- `mem` with the word `v` written to the 8 bytes from the byte address `a`, little-endian. -/
def store8 (mem : ℕ → ℕ) (a v : ℕ) : ℕ → ℕ := storeN mem a v 8

/-- Storing `w` bytes keeps every byte a byte. -/
lemma storeN_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a v w x : ℕ) : storeN mem a v w x < 256 := by
  unfold storeN
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · exact h x

/-- A word of bytes is below `2⁶⁴`. -/
lemma load8_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) : load8 mem a < 2 ^ 64 := by
  rw [load8, loadN, ← bytesN_eq_sum (fun k => mem (a + k)) 8]
  exact bytesN_lt fun k _ => h _

/-- Storing a word keeps every byte a byte. -/
lemma store8_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a v x : ℕ) : store8 mem a v x < 256 :=
  storeN_lt h a v 8 x

/-- The word just stored is read back. -/
lemma load8_store8_self (mem : ℕ → ℕ) (a : ℕ) {v : ℕ} (hv : v < 2 ^ 64) :
    load8 (store8 mem a v) a = v := by
  have e : load8 (store8 mem a v) a = bytesN (fun k => v / 256 ^ k % 256) 8 := by
    rw [load8, loadN, bytesN_eq_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    rw [store8, storeN, ite_eq_left (show a ≤ a + k ∧ a + k < a + 8 by omega), Nat.add_sub_cancel_left]
  rw [e, bytesN_bytes, Nat.mod_eq_of_lt (by norm_num; omega)]

/-- A word stored elsewhere leaves the word at `b` alone. -/
lemma load8_store8_of_disjoint (mem : ℕ → ℕ) {a b : ℕ} (v : ℕ) (h : a + 8 ≤ b ∨ b + 8 ≤ a) :
    load8 (store8 mem a v) b = load8 mem b := by
  unfold load8 loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [store8, storeN, ite_eq_right (show ¬ (a ≤ b + k ∧ b + k < a + 8) by omega)]

/-- A value stored elsewhere leaves the word at `b` alone. -/
lemma load8_storeN_of_disjoint (mem : ℕ → ℕ) {a b w : ℕ} (v : ℕ) (h : a + w ≤ b ∨ b + 8 ≤ a) :
    load8 (storeN mem a v w) b = load8 mem b := by
  unfold load8 loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [storeN, ite_eq_right (show ¬ (a ≤ b + k ∧ b + k < a + w) by omega)]

/-- The word of bytes from `a` as `bytesN`. -/
lemma load8_eq_bytesN (mem : ℕ → ℕ) (a : ℕ) : load8 mem a = bytesN (fun k => mem (a + k)) 8 := by
  rw [load8, loadN, bytesN_eq_sum]

/-- Byte `o` of the word from `a` is the byte at `a + o`. -/
lemma load8_byte {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) {o : ℕ} (ho : o < 8) :
    load8 mem a / 256 ^ o % 256 = mem (a + o) := by
  rw [load8_eq_bytesN]
  have := bytesN_window (x := fun k => mem (a + k)) (n := 8) (o := o) (w := 1)
    (fun k _ => h _) (by omega)
  simpa [bytesN, Nat.add_assoc] using this

/-- Storing the byte `c` at `a + o` changes the word from `a` by its byte `o`. -/
lemma load8_storeN_byte {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) {o c : ℕ} (ho : o < 8)
    (hc : c < 256) :
    load8 (storeN mem (a + o) c 1) a + load8 mem a / 256 ^ o % 256 * 256 ^ o =
      load8 mem a + c * 256 ^ o := by
  rw [load8_eq_bytesN, load8_eq_bytesN]
  have := bytesN_replace (x := fun k => mem (a + k)) (y := fun k => storeN mem (a + o) c 1 (a + k))
    (n := 8) (o := o) (w := 1) (fun k _ => h _) (by omega) (by
      intro k _ hk
      simp only [storeN]
      rw [ite_eq_right (show ¬ (a + o ≤ a + k ∧ a + k < a + o + 1) by omega)])
  rw [pow_one] at this
  rw [this]
  congr 2
  simp [bytesN, storeN, Nat.mod_eq_of_lt hc]

/-! ## A Step -/

/-- The memory a load sees. -/
def withFree (mem : ℕ → ℕ) (v : ℕ) : ℕ → ℕ := store8 mem FREE_INPUT_ADDR v

/-- The memory the run starts with. -/
def bootMem (prog : Program) (input : ℕ → ℕ) : ℕ → ℕ :=
  fun a =>
    if INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE then input a else prog.dataByte a

/-- Where the run starts. -/
def State.boot (prog : Program) (input : ℕ → ℕ) : State :=
  ⟨(BOOT_ADDR : ℤ), 0, bootMem prog input, fun _ => 0⟩

/-- The source of operand `a`. -/
def Instr.srcA (ins : Instr) (c : ℕ) (mem regs : ℕ → ℕ) : ℕ :=
  if ins.aSrcImm then ins.aImm else if ins.aSrcMem then load8 mem ins.aImm
  else if ins.aSrcReg then regs ins.aImm else c

/-- The byte address `a + offset` of an indirect access, from the operand `a`. -/
def indAddr (a : ℕ) (offset : ℤ) : ℕ := ((a : ℤ) + offset).toNat

/-- The source of operand `b`. -/
def Instr.srcB (ins : Instr) (a c : ℕ) (mem regs : ℕ → ℕ) : ℕ :=
  if ins.bSrcImm then ins.bImm else if ins.bSrcMem then load8 mem ins.bImm
  else if ins.bSrcReg then regs ins.bImm
  else if ins.bSrcInd then loadN mem (indAddr a ins.bIndOffset) ins.indWidth else c

/-- The result of the instruction.
The free-input calls run as `COPYB`: what else they do is choose the free input, which
the proof leaves free.
`HALT` stops the run with an error, which no accepted proof shows (`NoFail`). -/
def Instr.result (ins : Instr) (a b : ℕ) : ℕ :=
  if ins.external then opResult ins.op a b else if ins.op = OP_FLAG then 0 else b

/-- The flag of the instruction. -/
def Instr.flag (ins : Instr) (a b : ℕ) : ℕ :=
  if ins.external then opFlag ins.op a b else if ins.op = OP_FLAG then 1 else 0

/-- The value the instruction at `pc` stores. -/
def Instr.storeValue (ins : Instr) (pc c : ℕ) : ℕ :=
  if ins.storePc then ((pc : ℤ) + ins.jmp2).toNat else c

/-- The memory after the instruction stores the value `v`, if it stores to memory. -/
def Instr.store (ins : Instr) (a : ℕ) (mem : ℕ → ℕ) (v : ℕ) : ℕ → ℕ :=
  if ins.storeMem then store8 mem ins.storeOffset v
  else if ins.storeInd then storeN mem (indAddr a ins.storeIndOffset) v ins.indWidth else mem

/-- The registers after the instruction stores the value `v`, if it stores to a register. -/
def Instr.storeRegs (ins : Instr) (regs : ℕ → ℕ) (v : ℕ) : ℕ → ℕ :=
  if ins.storeReg then Function.update regs ins.storeOffset v else regs

/-- The next program counter. -/
def nextPc (ins : Instr) (pc : ℤ) (c flag : ℕ) : ℤ :=
  (ins.setPc.toNat : ℤ) * (((c % 2 ^ 32 : ℕ) : ℤ) + ins.jmp1) +
    (1 - (ins.setPc.toNat : ℤ)) * (pc + ins.jmp2) + (flag : ℤ) * (ins.jmp1 - ins.jmp2)

/-- The flag of an instruction is 0 or 1. -/
lemma Instr.flag_le_one (ins : Instr) (a b : ℕ) : ins.flag a b ≤ 1 := by
  unfold Instr.flag
  split_ifs
  · exact opFlag_le_one _ _ _
  · omega
  · omega

/-- From an address below `2³²`, with jumps below `2³²` in size and a flag of 0 or 1, the next
program counter is within `2³⁵` of 0. -/
lemma nextPc_bound (ins : Instr) {pc : ℤ} (c : ℕ) {flag : ℕ} (h0 : 0 ≤ pc) (h1 : pc < 2 ^ 32)
    (hj1 : ins.jmp1.natAbs < 2 ^ 32) (hj2 : ins.jmp2.natAbs < 2 ^ 32) (hf : flag ≤ 1) :
    -2 ^ 35 < nextPc ins pc c flag ∧ nextPc ins pc c flag < 2 ^ 35 := by
  have hc : c % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  unfold nextPc
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hf with rfl | rfl <;>
    cases ins.setPc <;> simp <;> omega

/-- One step, whose loads of `a` and `b` see the free values `f`: run the instruction at `pc` on
its operands, store its result if it does, and move to the next instruction with its result. -/
def State.step (prog : Program) (f : ℕ × ℕ) (s : State) : State :=
  let ins := prog.at s.pc
  let a := ins.srcA s.c (withFree s.mem f.1) s.regs
  let b := ins.srcB a s.c (withFree s.mem f.2) s.regs
  let c := ins.result a b
  let v := ins.storeValue s.pc.toNat c
  ⟨nextPc ins s.pc c (ins.flag a b), c, ins.store a s.mem v, ins.storeRegs s.regs v⟩

/-- From an address below `2³²`, a step of a program of valid instructions moves the program
counter to within `2³⁵` of 0. -/
lemma State.step_pc_bound (prog : Program) (hins : ∀ r < prog.size, (prog.instr r).Valid)
    (f : ℕ × ℕ) {s : State} (h0 : 0 ≤ s.pc) (h1 : s.pc < 2 ^ 32) :
    -2 ^ 35 < (State.step prog f s).pc ∧ (State.step prog f s).pc < 2 ^ 35 := by
  obtain ⟨hj1, hj2⟩ := prog.at_jmp hins s.pc
  exact nextPc_bound _ _ h0 h1 hj1 hj2 (Instr.flag_le_one _ _ _)

/-- The run of `prog` on the input `input`, with the free values `free t` at step `t`. -/
def State.run (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) : ℕ → State
  | 0 => State.boot prog input
  | t + 1 => State.step prog (free t) (State.run prog input free t)

/-- The step from `s` fails, which no accepted proof shows: it runs a `HALT`, the instruction a
program halts with on an error, and the one the machine runs where the program has none
(`Instr.fallback`); or it makes a computed jump from a result of `2³²` or more, of which ZisK jumps
from the low 32 bits only (`nextPc`). -/
def State.Fails (prog : Program) (f : ℕ × ℕ) (s : State) : Prop :=
  (prog.at s.pc).halts = true ∨ ((prog.at s.pc).setPc = true ∧ 2 ^ 32 ≤ (State.step prog f s).c)

/-- No step among the first `n` of the run of `prog` on the input `input` fails. -/
def NoFail (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (n : ℕ) : Prop :=
  ∀ k < n, ¬ State.Fails prog (free k) (State.run prog input free k)

/-! ## Public Outputs -/

/-- The step from `s` writes only the public outputs the public inputs hold: if it runs a
`PUBOUT`, its index is below `NUM_PUBLIC_OUTPUTS` and its value is that public output. -/
def State.OutputAgrees (prog : Program) (publics : ℕ → ZMod p) (f : ℕ × ℕ) (s : State) : Prop :=
  (prog.at s.pc).external = true →
    OpPublic publics (prog.at s.pc).op ((prog.at s.pc).srcA s.c (withFree s.mem f.1) s.regs)
      ((prog.at s.pc).srcB ((prog.at s.pc).srcA s.c (withFree s.mem f.1) s.regs) s.c
        (withFree s.mem f.2) s.regs)

/-- The first `n` steps of the run of `prog` write only the public outputs the public inputs
hold. -/
def OutputsAgree (prog : Program) (publics : ℕ → ZMod p) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ)
    (n : ℕ) : Prop :=
  ∀ k < n, (State.run prog input free k).OutputAgrees prog publics (free k)

/-- Step `k` of the run of `prog` on the input `input` writes the value `v` to public output
`i`. -/
def WritesOutput (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (k i v : ℕ) : Prop :=
  ∃ s : State, State.run prog input free k = s ∧
    (prog.at s.pc).external = true ∧ (prog.at s.pc).op = OP_PUBOUT ∧
    (prog.at s.pc).srcA s.c (withFree s.mem (free k).1) s.regs = i ∧
    (prog.at s.pc).srcB ((prog.at s.pc).srcA s.c (withFree s.mem (free k).1) s.regs) s.c
      (withFree s.mem (free k).2) s.regs = v

end

end Zisk

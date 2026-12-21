import Zisk.ISA.Memory
import Zisk.ISA.Program

/-!
# The Machine

What “the program ran” means: ZisK's instruction set, as a machine.

A state is what the machine keeps from one instruction to the next: where it is in the program,
the last result, the memory and the registers (`State`). A step runs the instruction there: it
reads its operands, computes, may store what it computed, and moves on (`State.step`). A run is
the steps, one after another, from the state a program and its input start in (`State.boot`,
`State.run`).

What a run did is said of the states it goes through: whether a step fails
(`State.Fails`, `NoFail`), and which public outputs it writes (`OutputsAgree`, `WritesOutput`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

section

/-- The number of bits of a step of the run. -/
def MAX_STEP_BITS : ℕ := 36

/-- The most steps a run can take. -/
def MAX_STEPS : ℕ := 2 ^ MAX_STEP_BITS

/-! ## The State -/

/-- The state of the machine. -/
@[ext] structure State where
  /-- The program counter: the address of the next instruction to run. -/
  pc : ℤ
  /-- The result of the last instruction run. -/
  c : ℕ
  /-- The memory. -/
  mem : ℕ → ℕ
  /-- The registers. -/
  regs : ℕ → ℕ

/-- The memory the run starts with. -/
def bootMem (prog : Program) (input : ℕ → ℕ) : ℕ → ℕ :=
  fun a =>
    if INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE then input a else prog.dataByte a

/-- Where the run starts. -/
def State.boot (prog : Program) (input : ℕ → ℕ) : State :=
  ⟨(BOOT_ADDR : ℤ), 0, bootMem prog input, fun _ => 0⟩

/-! ## A Step -/

/-- The source of operand `a`. -/
def Instr.srcA (ins : Instr) (c : ℕ) (mem regs : ℕ → ℕ) : ℕ :=
  if ins.aSrcImm then ins.aImm else if ins.aSrcMem then load8 mem ins.aImm
  else if ins.aSrcReg then regs ins.aImm else c

/-- The byte address `a + offset` of an indirect access. -/
def indAddr (a : ℕ) (offset : ℤ) : ℕ := ((a : ℤ) + offset).toNat

/-- The source of operand `b`. -/
def Instr.srcB (ins : Instr) (a c : ℕ) (mem regs : ℕ → ℕ) : ℕ :=
  if ins.bSrcImm then ins.bImm else if ins.bSrcMem then load8 mem ins.bImm
  else if ins.bSrcReg then regs ins.bImm
  else if ins.bSrcInd then loadN mem (indAddr a ins.bIndOffset) ins.indWidth else c

/-- The result of the instruction. The free-input calls run as `COPYB`. `HALT` stops
the run with an error, which no accepted proof shows (`NoFail`). -/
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

/-! ## Words and Bytes

The machine's values are natural numbers, but a run keeps them words and bytes: every byte of
the memory below `2⁸`, the result and every register below `2⁶⁴`. -/

/-- When a state is well-formed. -/
structure State.WellFormed (s : State) : Prop where
  /-- The last result is a 64-bit word. -/
  c : s.c < 2 ^ 64
  /-- Every register holds a 64-bit word. -/
  regs : ∀ r, s.regs r < 2 ^ 64
  /-- Every byte of the memory is a byte. -/
  mem : ∀ a, s.mem a < 256

/-- Operand `a` of a valid instruction, on words and bytes, is a 64-bit word. -/
lemma Instr.srcA_lt {ins : Instr} (hv : ins.Valid) {c : ℕ} {mem regs : ℕ → ℕ} (hc : c < 2 ^ 64)
    (hmem : ∀ x, mem x < 256) (hregs : ∀ r, regs r < 2 ^ 64) : ins.srcA c mem regs < 2 ^ 64 := by
  unfold Instr.srcA
  split_ifs
  · exact hv.aImm
  · exact load8_lt hmem _
  · exact hregs _
  · exact hc

/-- Operand `b` of a valid instruction, on words and bytes, is a 64-bit word. -/
lemma Instr.srcB_lt {ins : Instr} (hv : ins.Valid) (a : ℕ) {c : ℕ} {mem regs : ℕ → ℕ}
    (hc : c < 2 ^ 64) (hmem : ∀ x, mem x < 256) (hregs : ∀ r, regs r < 2 ^ 64) :
    ins.srcB a c mem regs < 2 ^ 64 := by
  unfold Instr.srcB
  split_ifs with h1 h2 h3 h4
  · exact hv.bImm
  · exact load8_lt hmem _
  · exact hregs _
  · exact loadN_lt hmem _ (by rcases hv.indWidth (.inl h4) with h | h | h | h <;> omega)
  · exact hc

/-- The result of an instruction on 64-bit operands is a 64-bit word. -/
lemma Instr.result_lt (ins : Instr) {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ins.result a b < 2 ^ 64 := by
  unfold Instr.result
  split_ifs
  · exact opResult_lt _ ha hb
  · norm_num
  · exact hb

/-- **Every step keeps the values words and bytes.** From a well-formed state, a step of a valid
program, whatever free values its loads see, reaches a well-formed state. -/
lemma State.step_wellFormed {prog : Program} (hprog : prog.Valid) (f : ℕ × ℕ) {s : State}
    (hs : s.WellFormed) : (State.step prog f s).WellFormed := by
  have hv := prog.at_valid hprog.instr s.pc
  have hfa : ∀ x, withFree s.mem f.1 x < 256 := store8_lt hs.mem _ _
  have hfb : ∀ x, withFree s.mem f.2 x < 256 := store8_lt hs.mem _ _
  have ha := Instr.srcA_lt hv hs.c hfa hs.regs
  have hc := Instr.result_lt (prog.at s.pc) ha
    (Instr.srcB_lt hv ((prog.at s.pc).srcA s.c (withFree s.mem f.1) s.regs) hs.c hfb hs.regs)
  -- the value stored: the result, or a return address below `2³²`
  have hval : (prog.at s.pc).storeValue s.pc.toNat
      ((prog.at s.pc).result ((prog.at s.pc).srcA s.c (withFree s.mem f.1) s.regs)
        ((prog.at s.pc).srcB ((prog.at s.pc).srcA s.c (withFree s.mem f.1) s.regs) s.c
          (withFree s.mem f.2) s.regs)) < 2 ^ 64 := by
    unfold Instr.storeValue
    split_ifs with hpc
    · rcases prog.at_cases' s.pc with ⟨r, hr, epc, e⟩ | ⟨-, e⟩
      · rw [e] at hpc ⊢
        obtain ⟨-, -, h2⟩ := hprog.storePc r hr hpc
        rw [← epc, Int.toNat_natCast]
        omega
      · rw [e] at hpc; simp [Instr.fallback] at hpc
    · exact hc
  refine ⟨hc, fun r => ?_, fun x => ?_⟩
  · simp only [State.step, Instr.storeRegs]
    split_ifs
    · rw [Function.update_apply]; split_ifs
      · exact hval
      · exact hs.regs r
    · exact hs.regs r
  · simp only [State.step, Instr.store]
    split_ifs
    · exact store8_lt hs.mem _ _ x
    · exact storeN_lt hs.mem _ _ _ x
    · exact hs.mem x

/-- On an input of bytes, the state a run starts in is well-formed. -/
lemma State.boot_wellFormed (prog : Program) {input : ℕ → ℕ} (hin : ∀ a, input a < 256) :
    (State.boot prog input).WellFormed := by
  refine ⟨by simp [State.boot], fun _ => by simp [State.boot], fun a => ?_⟩
  simp only [State.boot, bootMem]
  split_ifs
  · exact hin a
  · unfold Program.dataByte
    split
    · exact Nat.mod_lt _ (by norm_num)
    · norm_num

/-- **The machine's values are words and bytes.** On an input of bytes, every state of the run of
a valid program, whatever the free values, holds bytes in its memory, and 64-bit words in its
registers and as its last result. -/
theorem State.run_wellFormed {prog : Program} (hprog : prog.Valid) {input : ℕ → ℕ}
    (hin : ∀ a, input a < 256) (free : ℕ → ℕ × ℕ) : ∀ t, (State.run prog input free t).WellFormed
  | 0 => State.boot_wellFormed prog hin
  | t + 1 => State.step_wellFormed hprog (free t) (State.run_wellFormed hprog hin free t)

/-- **The machine has 39 registers.** In every state of the run of a valid program, every register
but `r1` to `r39` holds 0. -/
theorem State.run_regs_eq_zero {prog : Program} (hprog : prog.Valid) (input : ℕ → ℕ)
    (free : ℕ → ℕ × ℕ) {r : ℕ} (hr : ¬ (1 ≤ r ∧ r ≤ 39)) :
    ∀ t, (State.run prog input free t).regs r = 0
  | 0 => rfl
  | t + 1 => by
    have hv := prog.at_valid hprog.instr (State.run prog input free t).pc
    have ih := State.run_regs_eq_zero hprog input free hr t
    simp only [State.run, State.step, Instr.storeRegs]
    split_ifs with h
    · obtain ⟨-, -, h1, h2⟩ := hv.storeRegKind h
      rw [Function.update_of_ne (by omega)]
      exact ih
    · exact ih

/-- The memory writes of the instruction `ins` from the state `s`, whose loads see the free values
`f`, each as its address and its width. -/
def Instr.writes (ins : Instr) (s : State) (f : ℕ × ℕ) : List (ℕ × ℕ) :=
  let a := ins.srcA s.c (withFree s.mem f.1) s.regs
  if ins.storeMem then [(ins.storeOffset, 8)]
    else if ins.storeInd then [(indAddr a ins.storeIndOffset, ins.indWidth)] else []

/-- The memory accesses of the instruction `ins` from the state `s`, whose loads see the free values
`f`, each as its address and its width. -/
def Instr.accesses (ins : Instr) (s : State) (f : ℕ × ℕ) : List (ℕ × ℕ) :=
  let a := ins.srcA s.c (withFree s.mem f.1) s.regs
  (if !ins.aSrcImm && ins.aSrcMem then [(ins.aImm, 8)] else []) ++
  (if !ins.bSrcImm && ins.bSrcMem then [(ins.bImm, 8)] else []) ++
  (if !ins.bSrcImm && !ins.bSrcMem && !ins.bSrcReg && ins.bSrcInd then
    [(indAddr a ins.bIndOffset, ins.indWidth)] else []) ++
  ins.writes s f

/-- The step from `s` fails, which no accepted proof shows. -/
def State.Fails (prog : Program) (f : ℕ × ℕ) (s : State) : Prop :=
  (prog.at s.pc).halts = true ∨ ((prog.at s.pc).setPc = true ∧ 2 ^ 32 ≤ (State.step prog f s).c) ∨
    (∃ e ∈ (prog.at s.pc).accesses s f, ∃ i < e.2, ¬ InRegions (e.1 + i)) ∨
    (∃ e ∈ (prog.at s.pc).writes s f, ∃ i < e.2, ¬ InRam (e.1 + i))

/-- No step among the first `n` of the run of `prog` on the input `input` fails. -/
def NoFail (n : ℕ) (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) : Prop :=
  ∀ k < n, ¬ State.Fails prog (free k) (State.run prog input free k)

/-- **A run that does not fail stays on the program.** Every state before the `n`-th of a run
without failures is at the address of one of the program's instructions, below `2³²` for a valid
program: anywhere else the machine runs the fallback, which halts. -/
theorem State.run_pc_of_noFail {n : ℕ} {prog : Program} (hprog : prog.Valid) {input : ℕ → ℕ}
    {free : ℕ → ℕ × ℕ} (hnf : NoFail n prog input free) {k : ℕ} (hk : k < n) :
    ∃ r < prog.size, (State.run prog input free k).pc = prog.addr r ∧
      (State.run prog input free k).pc < 2 ^ 32 := by
  obtain ⟨r, hr, e⟩ := prog.addr_of_halts_false (pc := (State.run prog input free k).pc)
    (Bool.eq_false_iff.2 fun h => hnf k hk (.inl h))
  have := hprog.addrs r hr
  exact ⟨r, hr, e.symm, by omega⟩

/-! ## Public Outputs -/

/-- The step from `s` writes only the public outputs `out`. -/
def State.OutputAgrees (prog : Program) (f : ℕ × ℕ) (s : State) (out : ℕ → ℕ) : Prop :=
  (prog.at s.pc).external = true →
    OpPublic out (prog.at s.pc).op ((prog.at s.pc).srcA s.c (withFree s.mem f.1) s.regs)
      ((prog.at s.pc).srcB ((prog.at s.pc).srcA s.c (withFree s.mem f.1) s.regs) s.c
        (withFree s.mem f.2) s.regs)

/-- The first `n` steps of the run of `prog` write only the public outputs `out`. -/
def OutputsAgree (n : ℕ) (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (out : ℕ → ℕ) : Prop :=
  ∀ k < n, (State.run prog input free k).OutputAgrees prog (free k) out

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

import Mathlib.Data.List.Find
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Iterate
import Zisk.Correct

/-!
# Running a Program

Tools to prove what a concrete program outputs. The machine's memory and registers are functions,
so its run is not something `decide` can evaluate. Over the naturals it is: `stepNat` is the same
step on an `NState`, whose memory is the list of the words written to it, at their byte addresses,
latest first, and whose registers the list of the values written to them; and while the program
counters stay non-negative (`InRange`) the run is the natural one (`run_eqFrom`).
So what a program does can be checked by `decide`, and `outputs_of_run` turns that into what every
accepted proof of it shows: its public outputs.

The natural run starts from a memory that holds the program's data, written as its words, and an
accepted proof shows the run on some input and free values. A run that never reads a byte of the
input data's region (`ReadsNoInput`, checked by `decide` too), the free input's word among them, is
the same on every input and with every free value (`run_eqFrom`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

variable {p : ℕ}

/-- The instruction programs fall back to where there is none, a `HALT`. -/
instance : Inhabited Instr := ⟨Instr.fallback⟩

/-- A program from its instructions at their addresses, and its data. -/
def Program.ofList (l : List (ℕ × Instr)) (data : List DataRow := []) : Program where
  size := l.length
  addr r := (l.getD r (0, default)).1
  instr r := (l.getD r (0, default)).2
  data := data

/-- The instruction at the address `pc`, a natural number. -/
def Program.atNat (prog : Program) (pc : ℕ) : Instr :=
  match (List.range prog.size).find? (fun r => decide (prog.addr r = pc)) with
  | some r => prog.instr r
  | none => Instr.fallback

/-- The instruction at a natural number, as an integer, is the one at that natural number. -/
lemma Program.at_natCast_int (prog : Program) (pc : ℕ) : prog.at (pc : ℤ) = prog.atNat pc := by
  have h : (List.range prog.size).find? (fun r => decide ((prog.addr r : ℤ) = pc)) =
      (List.range prog.size).find? (fun r => decide (prog.addr r = pc)) := by
    apply List.find?_congr
    intro r _
    simp only [Nat.cast_inj]
  unfold Program.at Program.atNat
  rw [h]
  rfl

/-! ## The Run over the Naturals -/

/-- A state of the machine over the naturals: the program counter, the last result, the memory,
as the values written to it at their byte addresses, with their widths, latest first, and the
registers, as the values written to them, latest first. -/
structure NState where
  /-- The program counter: the address of the next instruction to run. -/
  pc : ℕ
  /-- The result of the last instruction run. -/
  c : ℕ
  /-- The writes to memory, latest first: each its byte address, its value and its width in bytes.
  -/
  mem : List (ℕ × ℕ × ℕ)
  /-- The writes to registers, latest first: each its register and its value. -/
  regs : List (ℕ × ℕ) := []

/-- Equality of states is decidable, field by field, which the kernel evaluates quickly. -/
instance : DecidableEq NState := fun s t =>
  decidable_of_iff (s.pc = t.pc ∧ s.c = t.c ∧ s.mem = t.mem ∧ s.regs = t.regs)
    (by cases s; cases t; simp)

/-- The value of register `r`: the latest written to it, or 0. -/
def regGet : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (q, v) :: l, r => if q = r then v else regGet l r

/-- The registers after the instruction stores the value `v`, if it stores to a register. -/
def Instr.storeRegsNat (ins : Instr) (l : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × ℕ) :=
  if ins.storeReg then (ins.storeOffset, v) :: l else l

/-- Storing to registers over the naturals is storing to registers. -/
lemma Instr.regGet_storeRegsNat (ins : Instr) (l : List (ℕ × ℕ)) (v : ℕ) :
    regGet (ins.storeRegsNat l v) = ins.storeRegs (regGet l) v := by
  funext r
  unfold Instr.storeRegsNat Instr.storeRegs
  split_ifs
  · simp [regGet, Function.update_apply, eq_comm]
  · rfl

/-- The byte at address `a`: that of the latest value written over it, little-endian, or 0. -/
def memGet : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (b, v, w) :: l, a => if b ≤ a ∧ a < b + w then v / 256 ^ (a - b) % 256 else memGet l a

/-- The memory after the instruction stores the value `c`, if it stores to memory: its 8 bytes at
its address, or its low `indWidth` bytes from `a + storeIndOffset`. -/
def Instr.storeNat (ins : Instr) (a : ℕ) (l : List (ℕ × ℕ × ℕ)) (c : ℕ) : List (ℕ × ℕ × ℕ) :=
  if ins.storeMem then (ins.storeOffset, c, 8) :: l
  else if ins.storeInd then (indAddr a ins.storeIndOffset, c, ins.indWidth) :: l else l

/-- Storing over the naturals is storing. -/
lemma Instr.memGet_storeNat (ins : Instr) (a : ℕ) (l : List (ℕ × ℕ × ℕ)) (c : ℕ) :
    memGet (ins.storeNat a l c) = ins.store a (memGet l) c := by
  funext x
  unfold Instr.storeNat Instr.store
  split_ifs <;> rfl

/-- The next program counter, as an integer, from `pc`, the result `c` and the flag. -/
def Instr.nextPcInt (ins : Instr) (pc c flag : ℕ) : ℤ :=
  (ins.setPc.toNat : ℤ) * (((c % 2 ^ 32 : ℕ) : ℤ) + ins.jmp1) +
    (1 - (ins.setPc.toNat : ℤ)) * ((pc : ℤ) + ins.jmp2) + (flag : ℤ) * (ins.jmp1 - ins.jmp2)

/-- The program counter after `s`, as an integer. -/
def stepPcInt (prog : Program) (s : NState) : ℤ :=
  let ins := prog.atNat s.pc
  let a := ins.srcA s.c (memGet s.mem) (regGet s.regs)
  let b := ins.srcB a s.c (memGet s.mem) (regGet s.regs)
  ins.nextPcInt s.pc (ins.result a b) (ins.flag a b)

/-- One step of the machine over the naturals. -/
def stepNat (prog : Program) (s : NState) : NState :=
  let ins := prog.atNat s.pc
  let a := ins.srcA s.c (memGet s.mem) (regGet s.regs)
  let c := ins.result a (ins.srcB a s.c (memGet s.mem) (regGet s.regs))
  let v := ins.storeValue s.pc c
  ⟨(stepPcInt prog s).toNat, c, ins.storeNat a s.mem v, ins.storeRegsNat s.regs v⟩

/-- The program's data as writes: each word, at its byte address, 8 bytes wide. -/
def Program.dataWrites (prog : Program) : List (ℕ × ℕ × ℕ) :=
  prog.dataWords.map fun x => (x.1, x.2, 8)

/-- The writes of the program's data hold its bytes. -/
lemma Program.memGet_dataWrites (prog : Program) : memGet prog.dataWrites = prog.dataByte := by
  funext a
  unfold Program.dataWrites Program.dataByte
  induction prog.dataWords with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨b, v⟩ := x
    simp only [List.map_cons, memGet, List.find?_cons]
    by_cases h : b ≤ a ∧ a < b + 8
    · simp [h]
    · simp only [h, ↓reduceIte, decide_false]
      exact ih

/-- Where the natural run starts: `BOOT_ADDR`, with `c = 0`, the program's data, and every
register 0. -/
def boot (prog : Program) : NState := ⟨BOOT_ADDR, 0, prog.dataWrites, []⟩

/-- The run over the naturals stays in range for its first `n` steps: the program counter after
each is never negative. -/
def InRange (prog : Program) (n : ℕ) : Prop :=
  ∀ k ≤ n, 0 ≤ stepPcInt prog ((stepNat prog)^[k] (boot prog))

/-! ## Runs that Read No Input -/

/-- The byte at address `a` from the writes `l`, latest first, over the memory `base`: that of the
latest value written over it, or `base`'s. -/
def memGetFrom (base : ℕ → ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], a => base a
  | (b, v, w) :: l, a => if b ≤ a ∧ a < b + w then v / 256 ^ (a - b) % 256 else memGetFrom base l a

/-- Storing over the naturals, over a memory, is storing. -/
lemma Instr.memGetFrom_storeNat (base : ℕ → ℕ) (ins : Instr) (a : ℕ) (l : List (ℕ × ℕ × ℕ))
    (c : ℕ) : memGetFrom base (ins.storeNat a l c) = ins.store a (memGetFrom base l) c := by
  funext x
  unfold Instr.storeNat Instr.store
  split_ifs <;> rfl

/-- Whether the byte address `a` is in the input data's region. -/
def InInput (a : ℕ) : Prop := INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE

/-- Whether a byte address is in the input data's region is decidable. -/
instance (a : ℕ) : Decidable (InInput a) := by unfold InInput; infer_instance

/-- The input, in the input data's region, and 0 elsewhere. -/
def inputMem (input : ℕ → ℕ) : ℕ → ℕ :=
  fun a => if INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE then input a else 0

/-- Outside the input data's region, writes over the input read as writes over nothing. -/
lemma memGetFrom_inputMem (input : ℕ → ℕ) (l : List (ℕ × ℕ × ℕ)) {a : ℕ} (ha : ¬ InInput a) :
    memGetFrom (inputMem input) l a = memGet l a := by
  induction l with
  | nil =>
    have ha' : ¬ (INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE) := ha
    simp [memGetFrom, memGet, inputMem, ha']
  | cons x l ih =>
    obtain ⟨b, v, w⟩ := x
    simp only [memGetFrom, memGet, ih]

/-- Whether one of the `w` bytes from `x` is in the input data's region. -/
def hitsInput (x w : ℕ) : Bool := (List.range w).any fun k => decide (InInput (x + k))

/-- The `w` bytes from `x`, none in the input data's region, read the same on every input and with
every free value: the free input's word is in that region. -/
lemma loadN_inputMem (input : ℕ → ℕ) (l : List (ℕ × ℕ × ℕ)) (v : ℕ) {x w : ℕ}
    (h : hitsInput x w = false) :
    loadN (withFree (memGetFrom (inputMem input) l) v) x w = loadN (memGet l) x w := by
  unfold loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have : ¬ InInput (x + k) := by
    have := List.any_eq_false.1 h k (List.mem_range.2 (Finset.mem_range.1 hk))
    simpa using this
  have hf : ¬ (FREE_INPUT_ADDR ≤ x + k ∧ x + k < FREE_INPUT_ADDR + 8) := by
    simp only [InInput, FREE_INPUT_ADDR, INPUT_ADDR, INPUT_WINDOW_SIZE] at this ⊢; omega
  simp only [withFree, store8, storeN, hf, ↓reduceIte]
  rw [memGetFrom_inputMem input l this]

/-- Whether the step from `s` reads a byte of the input data's region: an operand loaded from
memory, directly or indirectly. -/
def readsInput (prog : Program) (s : NState) : Bool :=
  let ins := prog.atNat s.pc
  (!ins.aSrcImm && ins.aSrcMem && hitsInput ins.aImm 8) ||
  (!ins.bSrcImm && ins.bSrcMem && hitsInput ins.bImm 8) ||
  (!ins.bSrcImm && !ins.bSrcMem && ins.bSrcInd &&
    hitsInput (indAddr (ins.srcA s.c (memGet s.mem) (regGet s.regs)) ins.bIndOffset) ins.indWidth)

/-- A step that reads no input takes the same operands on every input and with every free value. -/
lemma operands_inputMem (input : ℕ → ℕ) (f : ℕ × ℕ) {prog : Program} {s : NState}
    (hr : readsInput prog s = false) :
    (prog.atNat s.pc).srcA s.c (withFree (memGetFrom (inputMem input) s.mem) f.1)
        (regGet s.regs) = (prog.atNat s.pc).srcA s.c (memGet s.mem) (regGet s.regs) ∧
      (prog.atNat s.pc).srcB ((prog.atNat s.pc).srcA s.c (memGet s.mem) (regGet s.regs)) s.c
          (withFree (memGetFrom (inputMem input) s.mem) f.2) (regGet s.regs) =
        (prog.atNat s.pc).srcB ((prog.atNat s.pc).srcA s.c (memGet s.mem) (regGet s.regs)) s.c
          (memGet s.mem) (regGet s.regs) := by
  simp only [readsInput, Bool.or_eq_false_iff] at hr
  obtain ⟨⟨ha, hb⟩, hi⟩ := hr
  constructor
  · unfold Instr.srcA load8
    split_ifs with h1 h2
    · rfl
    · rw [loadN_inputMem input s.mem _ (by simpa [h1, h2] using ha)]
    all_goals rfl
  · unfold Instr.srcB load8
    split_ifs with h1 h2 h3 h4
    · rfl
    · rw [loadN_inputMem input s.mem _ (by simpa [h1, h2] using hb)]
    · rfl
    · rw [loadN_inputMem input s.mem _ (by simpa [h1, h2, h4] using hi)]
    · rfl

/-- A state over the naturals as a state of the machine on the input `input`: its writes over the
input. -/
def toStateFrom (input : ℕ → ℕ) (s : NState) : State :=
  ⟨(s.pc : ℤ), s.c, memGetFrom (inputMem input) s.mem, regGet s.regs⟩

/-- A step that reads no input, to a non-negative program counter, is the natural step, on every
input and with every free value. -/
lemma step_toStateFrom (input : ℕ → ℕ) (f : ℕ × ℕ) {prog : Program} {s : NState}
    (hnext : 0 ≤ stepPcInt prog s) (hr : readsInput prog s = false) :
    State.step prog f (toStateFrom input s) = toStateFrom input (stepNat prog s) := by
  obtain ⟨ha, hb⟩ := operands_inputMem input f hr
  simp only [toStateFrom, State.step, prog.at_natCast_int, ha, hb, stepNat, Int.toNat_natCast]
  ext
  · simp only
    rw [Int.toNat_of_nonneg hnext]
    rfl
  · rfl
  · simp only [Instr.memGetFrom_storeNat]
  · simp only [Instr.regGet_storeRegsNat]

/-- The run over the naturals reads no input in its first `n + 1` steps. -/
def ReadsNoInput (prog : Program) (n : ℕ) : Prop :=
  ∀ k ≤ n, readsInput prog ((stepNat prog)^[k] (boot prog)) = false

/-- Writes none of which covers the byte address `a` leave the byte there alone. -/
lemma memGetFrom_of_not_mem (base : ℕ → ℕ) {l : List (ℕ × ℕ × ℕ)} {a : ℕ}
    (h : ∀ x ∈ l, ¬ (x.1 ≤ a ∧ a < x.1 + x.2.2)) : memGetFrom base l a = base a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, v, w⟩ := x
    simp only [memGetFrom, h (b, v, w) (by simp), ↓reduceIte]
    exact ih fun x hx => h x (by simp [hx])

/-- The natural run starts where the machine does, on every input: the program's data lies outside
the input data's region. -/
lemma boot_toStateFrom (input : ℕ → ℕ) {prog : Program} (hdata : ∀ d ∈ prog.data, d.Valid) :
    (State.boot prog input : State) = toStateFrom input (boot prog) := by
  simp only [State.boot, toStateFrom, boot, State.mk.injEq, true_and]
  refine ⟨?_, by funext r; rfl⟩
  funext a
  by_cases ha : INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE
  · -- the data words lie past the input data's region
    rw [bootMem, ite_eq_left ha, memGetFrom_of_not_mem _ fun x hx => ?_, inputMem, ite_eq_left ha]
    obtain ⟨wd, hwd, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, hd, hwd⟩ := List.mem_flatMap.1 hwd
    obtain ⟨-, hreg, -⟩ := hdata d hd
    simp only [DataRow.words, List.mem_cons, List.not_mem_nil, or_false] at hwd
    simp only [INPUT_ADDR, INPUT_WINDOW_SIZE] at ha
    split_ifs at hreg <;> simp only [ROM_ADDR, ROM_SIZE, RAM_ADDR, RAM_WINDOW_SIZE] at hreg <;>
      rcases hwd with rfl | rfl | rfl | rfl <;> simp only <;> omega
  · rw [bootMem, ite_eq_right ha, memGetFrom_inputMem input _ ha, prog.memGet_dataWrites]

/-- **A run that reads no input is the same on every input.** A run that stays in range and reads
no input for `n` steps and then stops is, on every input and with every free value, the natural run
up to step `n`, and that state after it. -/
lemma run_eqFrom (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) {prog : Program}
    (hdata : ∀ d ∈ prog.data, d.Valid) {n : ℕ}
    (hrange : InRange prog n) (hno : ReadsNoInput prog n)
    (hfix : stepNat prog ((stepNat prog)^[n] (boot prog)) = (stepNat prog)^[n] (boot prog))
    (k : ℕ) :
    State.run prog input free k =
      toStateFrom input ((stepNat prog)^[min k n] (boot prog)) := by
  induction k with
  | zero => simpa [State.run] using boot_toStateFrom input hdata
  | succ k ih =>
    show State.step prog (free k) (State.run prog input free k) = _
    rw [ih, step_toStateFrom input (free k) (hrange (min k n) (min_le_right _ _)) (hno _ (min_le_right _ _))]
    congr 1
    rcases le_or_gt n k with h | h
    · rw [min_eq_right h, min_eq_right (by omega), hfix]
    · rw [min_eq_left h.le, min_eq_left (show k + 1 ≤ n by omega), Function.iterate_succ_apply']

/-! ## What a Program Outputs -/

/-- The step from `s` writes `out i` to every index `i` it writes: if it runs a `PUBOUT`, its
value is `out` of its index. -/
def PuboutOk (prog : Program) (out : ℕ → ℕ) (s : NState) : Prop :=
  (prog.atNat s.pc).external = true → (prog.atNat s.pc).op = OP_PUBOUT →
    (prog.atNat s.pc).srcB ((prog.atNat s.pc).srcA s.c (memGet s.mem) (regGet s.regs)) s.c
        (memGet s.mem) (regGet s.regs) =
      out ((prog.atNat s.pc).srcA s.c (memGet s.mem) (regGet s.regs))

variable [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-- What every accepted proof of a program shows: if its run over the naturals stays in range and
reads no input for `n` steps and then stops, and every `PUBOUT` on the way writes `out i` to index
`i`, then the public output `i` is `out i`, whatever the input. -/
theorem outputs_of_run {prog : Program} (hprog : prog.Valid) {n : ℕ} (out : ℕ → ℕ)
    (hrange : InRange prog n) (hno : ReadsNoInput prog n)
    (hfix : stepNat prog ((stepNat prog)^[n] (boot prog)) = (stepNat prog)^[n] (boot prog))
    (hout : ∀ k ≤ n, PuboutOk prog out ((stepNat prog)^[k] (boot prog)))
    (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (hM : 0 < M)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = out i := by
  intro i hi
  have hp : 2 ^ 40 < p := lt_of_le_of_lt (Nat.le_add_left _ _) hpM
  -- some step of the run writes the public output `i` to index `i`
  obtain ⟨input, -, free, _, -, -, -, -, -, hwrite⟩ :=
    ziskSystem_run N M hN hM hN_max hpM prog hprog publics w accepts
  obtain ⟨k, -, s, hs, he, hop, hA, hB⟩ := hwrite i hi
  -- that step is a step of the natural run, which reads no input
  rw [run_eqFrom input free hprog.data hrange hno hfix k] at hs
  subst hs
  have hm := hout (min k n) (min_le_right _ _)
  obtain ⟨ea, eb⟩ := operands_inputMem input (free k) (hno (min k n) (min_le_right _ _))
  simp only [toStateFrom, prog.at_natCast_int, ea, eb] at he hop hA hB
  rw [← hB, hm he hop, hA]

/-! ## Programs that Write Their Input

A program whose public outputs are words of its input cannot be run by `decide`: the input is
unknown. But if every `PUBOUT` of the program writes, to an immediate index, an immediate or a word
of the input data's region (`Instr.pubStatic`), and no instruction stores into that region
(`Instr.keepsInput`), then each public output is known without running the program: what one of
its `PUBOUT`s writes, on the input of the run (`outputs_of_pubs`).
-/

/-- Whether the `w` bytes from `x` all lie in the input data's region, past the free input's
word. -/
def inInput (x w : ℕ) : Bool :=
  (List.range w).all fun k => decide (InInput (x + k) ∧ FREE_INPUT_ADDR + 8 ≤ x + k)

/-- Whether the instruction, if it is a `PUBOUT`, writes a value known before the run: to an
immediate index, an immediate or a word of the input data's region. -/
def Instr.pubStatic (ins : Instr) : Bool :=
  !(ins.external && decide (ins.op = OP_PUBOUT)) ||
    (ins.aSrcImm && (ins.bSrcImm || (ins.bSrcMem && inInput ins.bImm 8)))

/-- Whether the instruction never stores into the input data's region: no indirect store, and a
direct one outside it. -/
def Instr.keepsInput (ins : Instr) : Bool :=
  !ins.storeInd && (!ins.storeMem || !hitsInput ins.storeOffset 8)

/-- The value a `PUBOUT` known before the run writes, on the input `input`: its immediate, or the
word of the input at its address. -/
def Instr.pubValue (ins : Instr) (input : ℕ → ℕ) : ℕ :=
  if ins.bSrcImm then ins.bImm else load8 (inputMem input) ins.bImm

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The instruction at an address is one of the program's, or the one programs fall back to. -/
lemma Program.at_cases {R : Type*} [NatCast R] [DecidableEq R] (prog : Program) (pc : R) :
    (∃ r < prog.size, prog.at pc = prog.instr r) ∨ prog.at pc = default := by
  unfold Program.at
  cases hfind : (List.range prog.size).find? (fun r => decide ((prog.addr r : R) = pc)) with
  | none => exact .inr rfl
  | some r => exact .inl ⟨r, List.mem_range.1 (List.mem_of_find?_eq_some hfind), rfl⟩

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The 8 bytes from `x`, all in the input data's region past the free input's word, of a memory
that holds the input there, are the input's, whatever the free value. -/
lemma load8_of_inInput {mem : ℕ → ℕ} {input : ℕ → ℕ} {x : ℕ} (v : ℕ) (hx : inInput x 8 = true)
    (hm : ∀ a, InInput a → mem a = inputMem input a) :
    load8 (withFree mem v) x = load8 (inputMem input) x := by
  unfold load8 loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have := List.all_eq_true.1 hx k (List.mem_range.2 (Finset.mem_range.1 hk))
  simp only [decide_eq_true_eq] at this
  have hf : ¬ (FREE_INPUT_ADDR ≤ x + k ∧ x + k < FREE_INPUT_ADDR + 8) := by omega
  simp only [withFree, store8, storeN, hf, ↓reduceIte]
  rw [hm _ this.1]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The input, in its region, is the input's bytes. -/
lemma load8_inputMem {input : ℕ → ℕ} {x : ℕ} (hx : inInput x 8 = true) :
    load8 (inputMem input) x = load8 input x := by
  unfold load8 loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have := List.all_eq_true.1 hx k (List.mem_range.2 (Finset.mem_range.1 hk))
  have h : INPUT_ADDR ≤ x + k ∧ x + k < INPUT_ADDR + INPUT_WINDOW_SIZE := by
    simp only [decide_eq_true_eq] at this; exact this.1
  simp [inputMem, h]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A run that never stores into the input data's region keeps the input there. -/
lemma run_keepsInput (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) {prog : Program}
    (hkeep : ∀ r < prog.size, (prog.instr r).keepsInput = true) (k : ℕ) {a : ℕ} (ha : InInput a) :
    (State.run prog input free k).mem a = inputMem input a := by
  induction k with
  | zero =>
    have ha' : INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE := ha
    simp [State.run, State.boot, bootMem, inputMem, ha']
  | succ k ih =>
    show (State.step prog (free k) (State.run prog input free k)).mem a = _
    set s := State.run prog input free k
    have hk : (prog.at s.pc).keepsInput = true := by
      rcases prog.at_cases s.pc with ⟨r, hr, e⟩ | e
      · rw [e]; exact hkeep r hr
      · rw [e]; rfl
    simp only [Instr.keepsInput, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.or_eq_true] at hk
    obtain ⟨hind, hmem⟩ := hk
    simp only [State.step, Instr.store, hind, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hs
    · rcases hmem with h | h
      · simp [h] at hs
      · have hno : ¬ ((prog.at s.pc).storeOffset ≤ a ∧ a < (prog.at s.pc).storeOffset + 8) := by
          intro ⟨h1, h2⟩
          unfold hitsInput at h
          have := List.any_eq_false.1 h (a - (prog.at s.pc).storeOffset)
            (List.mem_range.2 (by omega))
          simp only [decide_eq_true_eq] at this
          exact this (by rwa [Nat.add_sub_cancel' h1])
        simp only [store8, storeN, hno, ↓reduceIte, ih]
    · exact ih

/-- **What a program that writes its input outputs.** If every `PUBOUT` of a valid program writes
a value known before the run, and no instruction stores into the input data's region, then every
accepted proof of it shows, for some input in bytes: each public output `i` is what a `PUBOUT` of
the program to index `i` writes on that input. -/
theorem outputs_of_pubs {prog : Program} (hprog : prog.Valid)
    (hpub : ∀ r < prog.size, (prog.instr r).pubStatic = true)
    (hkeep : ∀ r < prog.size, (prog.instr r).keepsInput = true)
    (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (hM : 0 < M)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ input : ℕ → ℕ, (∀ a, input a < 256) ∧ ∀ i < NUM_PUBLIC_OUTPUTS, ∃ r < prog.size,
      (prog.instr r).external = true ∧ (prog.instr r).op = OP_PUBOUT ∧ (prog.instr r).aImm = i ∧
        publicOutput publics i = (prog.instr r).pubValue input := by
  obtain ⟨input, hin, free, _, -, -, -, -, -, hwrite⟩ :=
    ziskSystem_run N M hN hM hN_max hpM prog hprog publics w accepts
  refine ⟨input, hin, fun i hi => ?_⟩
  obtain ⟨k, -, s, hs, he, hop, hA, hB⟩ := hwrite i hi
  -- the step runs one of the program's instructions: the fallback is not external
  rcases prog.at_cases s.pc with ⟨r, hr, e⟩ | e
  swap
  · rw [e] at he; exact absurd he (by decide)
  rw [e] at he hop hA hB
  refine ⟨r, hr, he, hop, ?_, ?_⟩
  all_goals
    have hp := hpub r hr
    simp only [Instr.pubStatic, he, hop, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hp
    obtain ⟨ha, hb⟩ := hp
    simp only [Instr.srcA, ha, ↓reduceIte] at hA hB
  · exact hA
  · -- its value: an immediate, or a word of the input, which the run keeps
    rw [← hB, Instr.pubValue]
    rcases hb with hb | ⟨hm, hx⟩
    · simp [Instr.srcB, hb]
    · have hb' : (prog.instr r).bSrcImm = false := by
        have := (hprog.instr r hr).bSrc
        cases h : (prog.instr r).bSrcImm
        · rfl
        · simp [this h] at hm
      simp only [Instr.srcB, hb', hm, Bool.false_eq_true, ↓reduceIte]
      exact load8_of_inInput _ hx fun a ha => hs ▸ run_keepsInput input free hkeep k ha

/-! ## Checking a Program -/

/-- Whether an instruction is valid, as a boolean. -/
def Instr.validB (ins : Instr) : Bool :=
  (!ins.external || decide (ins.op ∈ instructionOps)) &&
    (ins.external || decide (ins.op ∈ mainOps)) &&
    decide (ins.aImm < 2 ^ 64) && decide (ins.bImm < 2 ^ 64) &&
    decide (ins.storeOffset < 2 ^ 33) && (!ins.aSrcMem || decide (ins.aImm < 2 ^ 33)) &&
    (!ins.bSrcMem || decide (ins.bImm < 2 ^ 33)) && (!ins.aSrcImm || !ins.aSrcMem) &&
    (!ins.bSrcImm || !ins.bSrcMem) && (!ins.bSrcInd || (!ins.bSrcImm && !ins.bSrcMem)) &&
    (!ins.storeInd || !ins.storeMem) &&
    (!(ins.bSrcInd || ins.storeInd) || decide (ins.indWidth = 1 ∨ ins.indWidth = 2 ∨ ins.indWidth = 4 ∨ ins.indWidth = 8)) &&
    decide (ins.bIndOffset.natAbs < 2 ^ 32) && decide (ins.storeIndOffset.natAbs < 2 ^ 32) &&
    (!ins.aSrcReg || (!ins.aSrcImm && !ins.aSrcMem && decide (1 ≤ ins.aImm ∧ ins.aImm ≤ 39))) &&
    (!ins.bSrcReg || (!ins.bSrcImm && !ins.bSrcMem && !ins.bSrcInd &&
      decide (1 ≤ ins.bImm ∧ ins.bImm ≤ 39))) &&
    (!ins.storeReg || (!ins.storeMem && !ins.storeInd &&
      decide (1 ≤ ins.storeOffset ∧ ins.storeOffset ≤ 39))) &&
    (!ins.m32 || (ins.external && decide (ins.op ∈ m32Ops))) &&
    decide (ins.jmp1.natAbs < 2 ^ 32) && decide (ins.jmp2.natAbs < 2 ^ 32)

/-- An instruction whose check passes is valid. -/
lemma Instr.valid_of_validB {ins : Instr} (h : ins.validB = true) : ins.Valid := by
  simp only [validB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hA⟩, hB⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩ := h
  refine ⟨fun he => ?_, fun he => ?_, h3, h4, h5, fun ha => ?_, fun hb => ?_, fun ha => ?_,
    fun hb => ?_, fun hi => ?_, fun hs => ?_, fun hw => ?_, h11, h12, fun hr => ?_, fun hr => ?_,
    fun hr => ?_, fun hm => ?_, h17, h18⟩
  · rcases h1 with h | h
    · simp [he] at h
    · exact h
  · rcases h2 with h | h
    · simp [he] at h
    · exact h
  · rcases hA with h | h
    · simp [ha] at h
    · exact h
  · rcases hB with h | h
    · simp [hb] at h
    · exact h
  · rcases h6 with h | h
    · simp [ha] at h
    · exact h
  · rcases h7 with h | h
    · simp [hb] at h
    · exact h
  · rcases h8 with h | h
    · simp [hi] at h
    · exact h
  · rcases h9 with h | h
    · simp [hs] at h
    · exact h
  · rcases h10 with h | h
    · simp only [Bool.or_eq_false_iff] at h
      rcases hw with hw | hw <;> simp_all
    · exact h
  · rcases h13 with h | h
    · simp [hr] at h
    · exact ⟨h.1.1, h.1.2, h.2⟩
  · rcases h14 with h | h
    · simp [hr] at h
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · rcases h15 with h | h
    · simp [hr] at h
    · exact ⟨h.1.1, h.1.2, h.2⟩
  · rcases h16 with h | h
    · simp [hm] at h
    · exact h

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A program is valid if its addresses are distinct and below `2³²`, its instructions are valid,
it has one, the first makes no memory access, and its data rows are valid, at distinct addresses,
and fit in the ROM with its instructions. -/
lemma Program.valid_of_check {prog : Program}
    (haddr : ∀ r < prog.size, prog.addr r < 2 ^ 32)
    (hnodup : ((List.range prog.size).map prog.addr).Nodup)
    (hins : ∀ r < prog.size, (prog.instr r).validB = true) (hsize : 0 < prog.size)
    (hboot : (prog.atNat BOOT_ADDR).accessesMemory = false)
    (hrows : prog.size + prog.data.length ≤ MAX_PROGRAM_ROWS) (hdata : ∀ d ∈ prog.data, d.Valid)
    (hdataAddr : (prog.dataWords.map Prod.fst).Nodup)
    (hstorePc : ∀ r < prog.size, (prog.instr r).storePc = true → prog.addr r < 2 ^ 32 ∧
      0 ≤ (prog.addr r : ℤ) + (prog.instr r).jmp2 ∧
        (prog.addr r : ℤ) + (prog.instr r).jmp2 < 2 ^ 32) :
    prog.Valid where
  addr r hr s hs h :=
    List.inj_on_of_nodup_map hnodup (List.mem_range.2 hr) (List.mem_range.2 hs) h
  addrs := haddr
  instr r hr := Instr.valid_of_validB (hins r hr)
  size := hsize
  boot := by
    rw [prog.at_natCast_int]
    exact hboot
  rows := hrows
  data := hdata
  dataAddr := hdataAddr
  storePc := hstorePc

end Zisk

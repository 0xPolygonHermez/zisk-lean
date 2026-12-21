import Zisk.Programs.Run

/-!
# Example Programs

What ZisK proves about some example programs. `sumProg`, `maxProg`, `jumpProg` and `dataProg`
compute their outputs, and their runs are checked by `decide` (`outputs_of_run`); `dataProg` reads
its data, read-only and read-write, and writes over the latter. `guardProg` passes a parameter to a
free-input call, which runs as `COPYB`, and halts with an error if a check fails; the check passes,
so its proofs exist, and they show it. `echoProg` writes words of its
input, which no run can compute before the input is known, but which every accepted proof pins to
some input (`outputs_of_pubs`). `regProg` keeps its values in registers; `loopProg`, which keeps
its counter and its sum in registers too, is only checked to be valid.

Each program ends by writing the public outputs it does not use as 0, and jumping to
`END_PC_ADDR`, where it stays, with `c = 0`.
-/

namespace Zisk.Programs

open PilLean

open Zisk

/-- Where an operand comes from: an immediate, the word of memory at a byte address, a register,
or the last result `c`. -/
inductive Src
  /-- The immediate `v`. -/
  | imm (v : ℕ)
  /-- The word of memory at the byte address `addr`. -/
  | mem (addr : ℕ)
  /-- The register `r`, one of `r1` to `r39`. -/
  | reg (r : ℕ)
  /-- The result `c` of the last instruction. -/
  | c

/-- Whether the operand is an immediate. -/
def Src.isImm : Src → Bool
  | .imm _ => true
  | _ => false

/-- Whether the operand is a word of memory. -/
def Src.isMem : Src → Bool
  | .mem _ => true
  | _ => false

/-- Whether the operand is a register. -/
def Src.isReg : Src → Bool
  | .reg _ => true
  | _ => false

/-- The immediate, the address, or the register. -/
def Src.val : Src → ℕ
  | .imm v => v
  | .mem a => a
  | .reg r => r
  | .c => 0

/-- An instruction of the program: operation `op`, external or not, operands `a` and `b`, the
jumps, the address the result is stored at, if any, whether it jumps to the result, and the
register the result is stored to, if any. It is marked `m32` if its operation is a 32-bit one, as
ZisK's instruction builder marks it. -/
def instr (op : ℕ) (external : Bool) (a b : Src) (jmp1 jmp2 : ℤ) (store : Option ℕ := none)
    (setPc : Bool := false) (toReg : Option ℕ := none) : Instr :=
  ⟨op, external, a.isImm, a.isMem, a.val, b.isImm, b.isMem, b.val, store.isSome,
    store.getD (toReg.getD 0), jmp1, jmp2, setPc, false, 0, false, 0, 8, a.isReg, b.isReg,
    toReg.isSome, false, decide (op ∈ m32Ops)⟩

/-- Public outputs 1 to 31 written as 0 from address `start`. -/
def zeroOutputs (start : ℕ) : List (ℕ × Instr) :=
  (List.range 31).map fun j => (start + 4 * j, instr OP_PUBOUT true (.imm (j + 1)) (.imm 0) 0 4)

/-- At `addr`, `FLAG`: `c = 0`, and its branch to `END_PC_ADDR`. -/
def jumpToEnd (addr : ℕ) : ℕ × Instr :=
  (addr, instr OP_FLAG false .c .c ((END_PC_ADDR : ℤ) - addr) 0)

/-- At `END_PC_ADDR`, `FLAG` with no jump: the run stays there, with `c = 0`. -/
def halt : ℕ × Instr := (END_PC_ADDR, instr OP_FLAG false .c .c 0 0)

/-- The end of every example: outputs 1 to 31, then the jump to `END_PC_ADDR`. -/
def epilogue : List (ℕ × Instr) := zeroOutputs 0x2004 ++ [jumpToEnd (0x2004 + 4 * 31), halt]

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-! ## An Addition -/

/-- `c = 2 + 3`, written to output 0.

```
0x1000: c = ADD(2, 3);              goto 0x2000
0x2000: PUBOUT(0, c)
```
-/
def sumProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_ADD true (.imm 2) (.imm 3) 0 0x1000),
    (0x2000, instr OP_PUBOUT true (.imm 0) .c 0 4)] ++ epilogue

omit [Fact p.Prime] in
/-- `sumProg` is a valid program Main can run. -/
lemma sumProg_valid : sumProg.Valid :=
  Program.valid_of_check (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every accepted proof of `sumProg` has public output 0 equal to 5, and the others 0. -/
theorem sumProg_outputs (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (hM : 0 < M) (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM sumProg sumProg_valid).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM sumProg sumProg_valid).system.Accepts publics w
        sumProg.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 5 else 0 :=
  outputs_of_run sumProg_valid _ (n := 34) (by unfold InRange; decide +kernel)
    (by unfold ReadsNoInput; decide +kernel)
    (by decide +kernel) (by unfold PuboutOk; decide +kernel) N M hN hN_max hM hpM publics w accepts

/-! ## A Branch -/

/-- The larger of 3 and 7, by a branch on their comparison, written to output 0.

```
0x1000: c = LTU(3, 7);              if flag goto 0x2000 else goto 0x3000
0x2000: PUBOUT(0, 7)
0x3000: PUBOUT(0, 3);               goto 0x2004
```
-/
def maxProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_LTU true (.imm 3) (.imm 7) 0x1000 0x2000),
    (0x2000, instr OP_PUBOUT true (.imm 0) (.imm 7) 0 4),
    (0x3000, instr OP_PUBOUT true (.imm 0) (.imm 3) 0 (0x2004 - 0x3000))] ++ epilogue

omit [Fact p.Prime] in
/-- `maxProg` is a valid program Main can run. -/
lemma maxProg_valid : maxProg.Valid :=
  Program.valid_of_check (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every accepted proof of `maxProg` has public output 0 equal to 7, and the others 0: the branch
is taken. -/
theorem maxProg_outputs (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (hM : 0 < M) (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM maxProg maxProg_valid).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM maxProg maxProg_valid).system.Accepts publics w
        maxProg.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 7 else 0 :=
  outputs_of_run maxProg_valid _ (n := 34) (by unfold InRange; decide +kernel)
    (by unfold ReadsNoInput; decide +kernel)
    (by decide +kernel) (by unfold PuboutOk; decide +kernel) N M hN hN_max hM hpM publics w accepts

/-! ## A Computed Jump -/

/-- A jump to an address the program computes, `0x3000 + 0x10`, which it writes to output 0.

```
0x1000: c = ADD(0x3000, 0x10);      goto 0x2000
0x2000: c = COPYB(c);               goto c
0x3010: PUBOUT(0, c);               goto 0x2004
```
-/
def jumpProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_ADD true (.imm 0x3000) (.imm 0x10) 0 0x1000),
    (0x2000, instr OP_COPYB false .c .c 0 0 (setPc := true)),
    (0x3010, instr OP_PUBOUT true (.imm 0) .c 0 (0x2004 - 0x3010))] ++ epilogue

omit [Fact p.Prime] in
/-- `jumpProg` is a valid program Main can run. -/
lemma jumpProg_valid : jumpProg.Valid :=
  Program.valid_of_check (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every accepted proof of `jumpProg` has public output 0 equal to `0x3010`, and the others 0:
the jump lands where the program computed. -/
theorem jumpProg_outputs (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (hM : 0 < M) (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM jumpProg jumpProg_valid).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM jumpProg jumpProg_valid).system.Accepts publics w
        jumpProg.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 0x3010 else 0 :=
  outputs_of_run jumpProg_valid _ (n := 35) (by unfold InRange; decide +kernel)
    (by unfold ReadsNoInput; decide +kernel)
    (by decide +kernel) (by unfold PuboutOk; decide +kernel) N M hN hN_max hM hpM publics w accepts

/-! ## A Guard -/

/-- A check that `7 < 10`, whose result is written to output 0; if it failed, the program would
halt with an error, and no proof of it would exist. The first instruction passes `7` as a
parameter to a free-input call, which runs as `COPYB`: `c = 7`.

```
0x1000: c = FCALL_PARAM(1, 7);                          goto 0x1008
0x1008: c = LTU(c, 10);         if flag goto 0x2000 else goto 0x1010
0x1010: HALT
0x2000: PUBOUT(0, c)
```
-/
def guardProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_FCALL_PARAM false (.imm 1) (.imm 7) 0 8),
    (0x1008, instr OP_LTU true .c (.imm 10) (0x2000 - 0x1008) 8),
    (0x1010, instr OP_HALT false (.imm 0) (.imm 0) 4 4),
    (0x2000, instr OP_PUBOUT true (.imm 0) .c 0 4)] ++ epilogue

omit [Fact p.Prime] in
/-- `guardProg` is a valid program Main can run. -/
lemma guardProg_valid : guardProg.Valid :=
  Program.valid_of_check (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every accepted proof of `guardProg` has public output 0 equal to `1`, the result of `7 < 10`,
and the others 0. -/
theorem guardProg_outputs (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (hM : 0 < M) (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM guardProg guardProg_valid).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM guardProg guardProg_valid).system.Accepts publics w
        guardProg.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 1 else 0 :=
  outputs_of_run guardProg_valid _ (n := 35) (by unfold InRange; decide +kernel)
    (by unfold ReadsNoInput; decide +kernel)
    (by decide +kernel) (by unfold PuboutOk; decide +kernel) N M hN hN_max hM hpM publics w accepts

/-! ## Data -/

/-- A word of read-only data, `5`, added to a word of read-write data, `37`, in place; the sum is
written to output 0. The data is the program's: the ROM's region holds the first, the RAM the
second, when the run starts. The first instruction may not access memory, so the program starts by
jumping over `END_PC_ADDR`.

```
0x1000: c = COPYB(0);                                       goto 0x1008
0x1008: mem[RAM_ADDR] = ADD(mem[RAM_ADDR], mem[ROM_ADDR]);  goto 0x2000
0x2000: PUBOUT(0, mem[RAM_ADDR])

data:   ROM_ADDR: 5, 0, 0, 0 (read-only);  RAM_ADDR: 37, 0, 0, 0 (read-write)
```
-/
def dataProg : Program := Program.ofList
  ([(BOOT_ADDR, instr OP_COPYB false .c (.imm 0) 0 8),
    (0x1008, instr OP_ADD true (.mem RAM_ADDR) (.mem ROM_ADDR) 0 (0x2000 - 0x1008)
      (store := some RAM_ADDR)),
    (0x2000, instr OP_PUBOUT true (.imm 0) (.mem RAM_ADDR) 0 4)] ++ epilogue)
  [⟨ROM_ADDR, true, 5, 0, 0, 0⟩, ⟨RAM_ADDR, false, 37, 0, 0, 0⟩]

omit [Fact p.Prime] in
/-- `dataProg` is a valid program Main can run. -/
lemma dataProg_valid : dataProg.Valid :=
  Program.valid_of_check (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every accepted proof of `dataProg` has public output 0 equal to `42`, and the others 0: the
run starts with the program's data in memory. -/
theorem dataProg_outputs (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (hM : 0 < M) (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM dataProg dataProg_valid).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM dataProg dataProg_valid).system.Accepts publics w
        dataProg.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 42 else 0 :=
  outputs_of_run dataProg_valid _ (n := 35) (by unfold InRange; decide +kernel)
    (by unfold ReadsNoInput; decide +kernel)
    (by decide +kernel) (by unfold PuboutOk; decide +kernel) N M hN hN_max hM hpM publics w accepts

/-! ## Registers -/

/-- `r1 = 2 + 3`, `r2 = r1 + r1`, `r1 = r2 + 1`: 11, written to output 0. The registers keep the
values across instructions, and the last write to `r1` replaces the first. The program starts by
jumping over `END_PC_ADDR`.

```
0x1000: r1 = ADD(2, 3);             goto 0x1008
0x1008: r2 = ADD(r1, r1)
0x100c: r1 = ADD(r2, 1)
0x1010: PUBOUT(0, r1);              goto 0x2004
```
-/
def regProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_ADD true (.imm 2) (.imm 3) 0 8 (toReg := some 1)),
    (0x1008, instr OP_ADD true (.reg 1) (.reg 1) 0 4 (toReg := some 2)),
    (0x100c, instr OP_ADD true (.reg 2) (.imm 1) 0 4 (toReg := some 1)),
    (0x1010, instr OP_PUBOUT true (.imm 0) (.reg 1) 0 (0x2004 - 0x1010))] ++ epilogue

omit [Fact p.Prime] in
/-- `regProg` is a valid program Main can run. -/
lemma regProg_valid : regProg.Valid :=
  Program.valid_of_check (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every accepted proof of `regProg` has public output 0 equal to 11, and the others 0. -/
theorem regProg_outputs (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (hM : 0 < M) (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM regProg regProg_valid).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM regProg regProg_valid).system.Accepts publics w
        regProg.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 11 else 0 :=
  outputs_of_run regProg_valid _ (n := 36) (by unfold InRange; decide +kernel)
    (by unfold ReadsNoInput; decide +kernel)
    (by decide +kernel) (by unfold PuboutOk; decide +kernel) N M hN hN_max hM hpM publics w accepts

/-! ## A Loop -/

/-- The sum `10 + 9 + ⋯ + 1`, by a loop over a counter `i` in `r1`, with the sum `s` in `r2`,
written to output 0. The program starts by jumping over `END_PC_ADDR`.

```
0x1000: r1 = COPYB(10);                     goto 0x1008             ; i = 10
0x1008: r2 = COPYB(0)                                               ; s = 0
0x100c: r2 = ADD(r2, r1)                                            ; s = s + i
0x1010: r1 = ADD(r1, 2^64 - 1)                                      ; i = i - 1
0x1014: c = EQ(r1, 0);                      if flag goto 0x2000 else goto 0x100c
0x2000: PUBOUT(0, r2)
```
-/
def loopProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_COPYB false .c (.imm 10) 0 8 (toReg := some 1)),
    (0x1008, instr OP_COPYB false .c (.imm 0) 0 4 (toReg := some 2)),
    (0x100c, instr OP_ADD true (.reg 2) (.reg 1) 0 4 (toReg := some 2)),
    (0x1010, instr OP_ADD true (.reg 1) (.imm (2 ^ 64 - 1)) 0 4 (toReg := some 1)),
    (0x1014, instr OP_EQ true (.reg 1) (.imm 0) (0x2000 - 0x1014) (0x100c - 0x1014)),
    (0x2000, instr OP_PUBOUT true (.imm 0) (.reg 2) 0 4)] ++ epilogue

omit [Fact p.Prime] in
/-- `loopProg` is a valid program Main can run. -/
lemma loopProg_valid : loopProg.Valid :=
  Program.valid_of_check (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- `loopProg_outputs`, that its public output 0 is `55`, is left out for now: checking its 65 steps
-- by `decide +kernel` evaluates `opResult` at each, which dispatches over every modelled
-- operation, and since the divisions it takes more than ten minutes.

/-! ## Echoing the Input -/

/-- The first two words of the input, written to outputs 0 and 1, and the others as 0. As in ZisK,
the input's words start at `INPUT_ADDR + 8`: the region's first word is the free input. The first
instruction may not access memory, so the program starts by jumping over `END_PC_ADDR`.

```
0x1000: c = COPYB(0);                     goto 0x1008
0x1008: PUBOUT(0, mem[INPUT_ADDR + 8])
0x100c: PUBOUT(1, mem[INPUT_ADDR + 16]);  goto 0x2000
0x2000: PUBOUT(2, 0) … PUBOUT(31, 0);     goto END_PC_ADDR
```
-/
def echoProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_COPYB false .c (.imm 0) 0 8),
    (0x1008, instr OP_PUBOUT true (.imm 0) (.mem (INPUT_ADDR + 8)) 0 4),
    (0x100c, instr OP_PUBOUT true (.imm 1) (.mem (INPUT_ADDR + 16)) 0 (0x2000 - 0x100c))] ++
  (List.range 30).map (fun j => (0x2000 + 4 * j, instr OP_PUBOUT true (.imm (j + 2)) (.imm 0) 0 4)) ++
  [jumpToEnd (0x2000 + 4 * 30), halt]

omit [Fact p.Prime] in
/-- `echoProg` is a valid program Main can run. -/
lemma echoProg_valid : echoProg.Valid :=
  Program.valid_of_check (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every accepted proof of `echoProg` shows, for some input: public outputs 0 and 1 are the first
two words of the input, and the others 0. -/
theorem echoProg_outputs (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (hM : 0 < M) (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM echoProg echoProg_valid).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM echoProg echoProg_valid).system.Accepts publics w
        echoProg.romCommitment) :
    ∃ input : ℕ → ℕ, (∀ a, input a < 256) ∧
      publicOutput publics 0 = load8 input (INPUT_ADDR + 8) ∧
      publicOutput publics 1 = load8 input (INPUT_ADDR + 16) ∧
      ∀ i, 2 ≤ i → i < NUM_PUBLIC_OUTPUTS → publicOutput publics i = 0 := by
  obtain ⟨input, hin, h⟩ := outputs_of_pubs echoProg_valid (by decide) (by decide) N M hN hN_max hM
    hpM publics w accepts
  -- which `PUBOUT` writes each index, and what
  have h0 : ∀ r < echoProg.size, (echoProg.instr r).external = true →
      (echoProg.instr r).op = OP_PUBOUT → (echoProg.instr r).aImm = 0 →
      (echoProg.instr r).bSrcImm = false ∧ (echoProg.instr r).bImm = INPUT_ADDR + 8 := by
    decide
  have h1 : ∀ r < echoProg.size, (echoProg.instr r).external = true →
      (echoProg.instr r).op = OP_PUBOUT → (echoProg.instr r).aImm = 1 →
      (echoProg.instr r).bSrcImm = false ∧ (echoProg.instr r).bImm = INPUT_ADDR + 16 := by
    decide
  have h2 : ∀ r < echoProg.size, (echoProg.instr r).external = true →
      (echoProg.instr r).op = OP_PUBOUT → 2 ≤ (echoProg.instr r).aImm →
      (echoProg.instr r).bSrcImm = true ∧ (echoProg.instr r).bImm = 0 := by
    decide
  -- a word of the input, read from its region
  have word (k : ℕ) (hk : k = 8 ∨ k = 16) :
      load8 (inputMem input) (INPUT_ADDR + k) = load8 input (INPUT_ADDR + k) := by
    rcases hk with rfl | rfl <;> exact load8_inputMem (by decide)
  refine ⟨input, hin, ?_, ?_, fun i hi2 hi => ?_⟩
  · obtain ⟨r, hr, he, hop, ha, hv⟩ := h 0 (by decide)
    obtain ⟨hb, hb'⟩ := h0 r hr he hop ha
    simp only [hv, Instr.pubValue, hb, hb', Bool.false_eq_true, ↓reduceIte, word 8 (.inl rfl)]
  · obtain ⟨r, hr, he, hop, ha, hv⟩ := h 1 (by decide)
    obtain ⟨hb, hb'⟩ := h1 r hr he hop ha
    simp only [hv, Instr.pubValue, hb, hb', Bool.false_eq_true, ↓reduceIte, word 16 (.inr rfl)]
  · obtain ⟨r, hr, he, hop, ha, hv⟩ := h i hi
    obtain ⟨hb, hb'⟩ := h2 r hr he hop (ha ▸ hi2)
    simp only [hv, Instr.pubValue, hb, hb', ↓reduceIte]

end Zisk.Programs

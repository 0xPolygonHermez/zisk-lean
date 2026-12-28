import Zisk.ISA.InstrBuilder
import Zisk.ISA.Machine

/-!
# The BIOS

The instructions ZisK puts around every program.

```
BOOT_ADDR                  goto ENTRY_EXIT_JMP_ADDR                 skip the end instruction
END_PC_ADDR                c := 0; goto END_PC_ADDR                 the end: the run stays here
ENTRY_EXIT_JMP_ADDR        mem[ARCH_ID_CSR_ADDR] := ARCH_ID_ZISK    ZisK's architecture ID
                    + 4    mem[MTVEC_ADDR] := ECALL_HANDLER_ADDR    where traps go
                    + 8    r10 := INPUT_ADDR                        the program's input
                    + 12   r11 := OUTPUT_ADDR                       and its output
                    + 16   r1 := BIOS_RETURN_ADDR; goto entry       call the program
BIOS_RETURN_ADDR           r11 := 32                                the number of outputs
                    + 4    r12 := 0                                 the next output's index
                    + 8    r13 := OUTPUT_ADDR                       and its address
                    + 12   if r12 = r11 goto + 32                   all published: end
                    + 16   c := mem[r13]
                    + 20   publish c as output r12
                    + 24   r13 := r13 + 8
                    + 28   r12 := r12 + 1; goto + 12                the next output
                    + 32   c := END_PC_ADDR; goto END_PC_ADDR       end the run
ECALL_HANDLER_ADDR         if r17 = CAUSE_EXIT goto + 8             the exit system call?
                    + 4    goto mem[MEPC_ADDR] + 4                  no: return after the ecall
                    + 8    if r10 = 0 goto BIOS_RETURN_ADDR         exit with code 0: publish, end
                    + 12   halt                                     exit with another code: fail
```

The program is called with its input and output addresses in `r10` and `r11`, and `r1` set to
`BIOS_RETURN_ADDR`: when it returns, the BIOS publishes the 32 words from `OUTPUT_ADDR` as the
public outputs and jumps to `END_PC_ADDR`, where the run stays, with `c = 0` as a run must end. A
transpiled `ecall` stores its own address at `MEPC_ADDR`, as a RISC-V trap stores it in
`mepc`, and jumps to the handler, which reads the system call's number in `r17` and its code in
`r10`. The exit system call with code 0 ends the run as a return does; with another code, it
halts, which no proof shows. Any other system call does nothing, and returns to the instruction
after the `ecall`, 4 past the address at `MEPC_ADDR`: no general register changes.
-/

namespace Zisk

/-- ZisK's architecture ID. -/
def ARCH_ID_ZISK : ℕ := 0xFFFEEEE

/-- The exit system call's number, in `r17`. -/
def CAUSE_EXIT : ℕ := 93

/-- Where the BIOS's entry/exit block starts. -/
def ENTRY_EXIT_JMP_ADDR : ℕ := BOOT_ADDR + 4 * 2

/-- Where the program returns to. -/
def BIOS_RETURN_ADDR : ℕ := ENTRY_EXIT_JMP_ADDR + 4 * 5

/-- Where `ecall` jumps. -/
def ECALL_HANDLER_ADDR : ℕ := BIOS_RETURN_ADDR + 4 * 9

/-- The BIOS's instructions at their addresses, for a program starting at `entry`. -/
def bios (entry : ℕ) : List (ℕ × Instr) :=
  [ -- skip the end instruction
    (BOOT_ADDR, instr OP_COPYB (.imm 0) (.imm 0) .none 8 8),
    -- the end: `c := 0`, and the run stays here
    (END_PC_ADDR, instr OP_COPYB (.imm 0) (.imm 0) .none 0 0),
    -- `mem[ARCH_ID_CSR_ADDR] := ARCH_ID_ZISK`
    (ENTRY_EXIT_JMP_ADDR, instr OP_COPYB (.imm 0) (.imm ARCH_ID_ZISK) (.mem ARCH_ID_CSR_ADDR) 4 4),
    -- `mem[MTVEC_ADDR] := ECALL_HANDLER_ADDR`
    (ENTRY_EXIT_JMP_ADDR + 4,
      instr OP_COPYB (.imm 0) (.imm ECALL_HANDLER_ADDR) (.mem MTVEC_ADDR) 4 4),
    -- `r10 := INPUT_ADDR`
    (ENTRY_EXIT_JMP_ADDR + 8, instr OP_COPYB (.imm 0) (.imm INPUT_ADDR) (.reg 10) 0 4),
    -- `r11 := OUTPUT_ADDR`
    (ENTRY_EXIT_JMP_ADDR + 12, instr OP_COPYB (.imm 0) (.imm OUTPUT_ADDR) (.reg 11) 0 4),
    -- call the program: `r1 := BIOS_RETURN_ADDR`, the address after this one, and jump to `entry`
    (ENTRY_EXIT_JMP_ADDR + 16,
      instr OP_COPYB (.imm 0) (.imm entry) (.reg 1) 0 4 (setPc := true) (storePc := true)),
    -- `r11 := 32`, the number of outputs
    (BIOS_RETURN_ADDR,
      instr OP_COPYB (.imm 0) (.imm NUM_PUBLIC_OUTPUTS) (.reg 11) 0 4 (width := 4)),
    -- `r12 := 0`, the next output's index
    (BIOS_RETURN_ADDR + 4, instr OP_COPYB (.imm 0) (.imm 0) (.reg 12) 0 4),
    -- `r13 := OUTPUT_ADDR`, the next output's address
    (BIOS_RETURN_ADDR + 8, instr OP_COPYB (.imm 0) (.imm OUTPUT_ADDR) (.reg 13) 0 4),
    -- all published, `r12 = r11`: jump to the end, 20 bytes on
    (BIOS_RETURN_ADDR + 12, instr OP_EQ (.reg 11) (.reg 12) .none 20 4),
    -- `c := mem[r13]`
    (BIOS_RETURN_ADDR + 16, instr OP_COPYB (.reg 13) (.ind 0) .none 0 4 (width := 8)),
    -- publish `c` as output `r12`
    (BIOS_RETURN_ADDR + 20, instr OP_PUBOUT (.reg 12) .lastC .none 0 4),
    -- `r13 := r13 + 8`
    (BIOS_RETURN_ADDR + 24, instr OP_ADD (.reg 13) (.imm 8) (.reg 13) 0 4),
    -- `r12 := r12 + 1`, and back to the test, 16 bytes before
    (BIOS_RETURN_ADDR + 28, instr OP_ADD (.reg 12) (.imm 1) (.reg 12) 4 (-16)),
    -- end the run: jump to `END_PC_ADDR`
    (BIOS_RETURN_ADDR + 32, instr OP_COPYB (.imm 0) (.imm END_PC_ADDR) .none 0 0 (setPc := true)),
    -- the handler: the exit system call, `r17 = CAUSE_EXIT`, is 8 bytes on
    (ECALL_HANDLER_ADDR, instr OP_EQ (.reg 17) (.imm CAUSE_EXIT) .none 8 4),
    -- any other: return to `mem[MEPC_ADDR] + 4`, after the `ecall`
    (ECALL_HANDLER_ADDR + 4, instr OP_COPYB (.imm 0) (.mem MEPC_ADDR) .none 4 4 (setPc := true)),
    -- exit with code 0, `r10 = 0`: publish the output and end, as on a return
    (ECALL_HANDLER_ADDR + 8,
      instr OP_EQ (.reg 10) (.imm 0) .none ((BIOS_RETURN_ADDR : ℤ) - (ECALL_HANDLER_ADDR + 8)) 4),
    -- exit with another code: halt, with the code
    (ECALL_HANDLER_ADDR + 12, instr OP_HALT (.reg 10) (.imm 0) .none 0 0)]

/-- The handler starts where the output's jump to the end leaves off. -/
lemma ecall_handler_after_return : ECALL_HANDLER_ADDR = BIOS_RETURN_ADDR + 36 := rfl

/-- Every instruction of the BIOS is valid, for a program's entry below `2⁶⁴`. -/
theorem bios_valid {entry : ℕ} (h : entry < 2 ^ 64) : ∀ e ∈ bios entry, e.2.Valid := by
  have hops : ∀ op ∈ [OP_COPYB, OP_EQ, OP_PUBOUT, OP_ADD, OP_HALT],
      op ∈ mainOps ∨ op ∈ instructionOps := by decide
  intro e he
  simp only [bios, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
  first
    | exact instr_valid (hops _ (by simp)) (by decide) (by decide) (by decide) (by simp) (by decide)
        (by decide)
    -- the call of the entry
    | exact instr_valid (hops _ (by simp)) (by decide) h (by decide) (by simp) (by decide)
        (by decide)

/-! ## The Operations the BIOS Runs -/

/-- `EQ` returns 1 when its operands are equal, 0 otherwise. -/
lemma opResult_eq (a b : ℕ) : opResult OP_EQ a b = if a = b then 1 else 0 := by
  simp [opResult, aluResult, aluOps, OP_EQ, OP_PUBOUT, OP_MINU, OP_MIN, OP_MAXU, OP_MAX, OP_LTU,
    OP_LT, OP_GT]

/-- `EQ`'s flag is its result. -/
lemma opFlag_eq (a b : ℕ) : opFlag OP_EQ a b = if a = b then 1 else 0 := by
  simp only [opFlag, show OP_EQ ∈ cmpOps ∨ (OP_EQ ∈ wOps ∧ wBase OP_EQ ∈ cmpOps) from
    .inl (by decide), ite_true, opResult_eq]

/-- `ADD` adds modulo `2⁶⁴`. -/
lemma opResult_add (a b : ℕ) : opResult OP_ADD a b = (a + b) % 2 ^ 64 := by
  simp [opResult, aluResult, aluOps, OP_ADD, OP_PUBOUT, OP_MINU, OP_MIN, OP_MAXU, OP_MAX, OP_LTU,
    OP_LT, OP_GT, OP_EQ]

/-- `ADD`'s flag is 0. -/
lemma opFlag_add (a b : ℕ) : opFlag OP_ADD a b = 0 := by
  have h1 : ¬ (OP_ADD ∈ cmpOps ∨ (OP_ADD ∈ wOps ∧ wBase OP_ADD ∈ cmpOps)) := by decide
  have h2 : OP_ADD ∉ divOps := by decide
  simp only [opFlag, h1, h2, ite_false]

/-- `PUBOUT` returns its value, `b`. -/
lemma opResult_pubout (a b : ℕ) : opResult OP_PUBOUT a b = b := by simp [opResult]

/-- `PUBOUT`'s flag is 0. -/
lemma opFlag_pubout (a b : ℕ) : opFlag OP_PUBOUT a b = 0 := by
  have h1 : ¬ (OP_PUBOUT ∈ cmpOps ∨ (OP_PUBOUT ∈ wOps ∧ wBase OP_PUBOUT ∈ cmpOps)) := by decide
  have h2 : OP_PUBOUT ∉ divOps := by decide
  simp only [opFlag, h1, h2, ite_false]

/-- The operations the BIOS runs. -/
lemma bios_ops : OP_EQ ∉ mainOps ∧ OP_ADD ∉ mainOps ∧ OP_PUBOUT ∉ mainOps ∧ OP_COPYB ∈ mainOps ∧
    OP_COPYB ≠ OP_FLAG := by decide

/-! ## The BIOS on the Machine

What the BIOS does on ZisK's machine, for a program that holds it (`Program.HasBios`): it starts the
program (`bios_start`); from its return address, it publishes the output and ends the run
(`bios_output`), which then stays at its end (`bios_end`); and its handler ends the run on the exit
system call (`bios_exit_zero`, `bios_exit_halt`) and returns from any other (`bios_ecall_return`).
-/

section Run

variable {prog : Program} {entry : ℕ} {input : ℕ → ℕ}
  {free : ℕ → ℕ × ℕ}

/-- `prog` holds the BIOS of a program at `entry`. -/
def Program.HasBios (prog : Program) (entry : ℕ) : Prop :=
  ∀ e ∈ bios entry, prog.at (e.1 : ℤ) = e.2

/-- The instruction at the address of the BIOS's `k`-th. -/
lemma Program.HasBios.at {prog : Program} {entry : ℕ} (hb : prog.HasBios entry) (k : ℕ)
    (hk : k < (bios entry).length) :
    prog.at (((bios entry)[k]'hk).1 : ℤ) = ((bios entry)[k]'hk).2 :=
  hb _ (List.getElem_mem hk)

/-- One step of the BIOS: unfold the instruction and what it computes. -/
local macro "bios_step" : tactic => `(tactic| simp [instr, nextPc, Instr.srcA, Instr.srcB,
  Instr.result, Instr.flag, Instr.storeValue, Instr.store, Instr.storeRegs, bios_ops, opResult_eq, opFlag_eq,
  opResult_add, opFlag_add, opResult_pubout, opFlag_pubout])

/-- **The start.** Six steps from the boot, the run is at the program's entry, with `c` the
entry, `r1` the BIOS's return address, `r10` and `r11` the input's and the output's
addresses, the other registers 0, and the boot memory with the words at `ARCH_ID_CSR_ADDR` and
`MTVEC_ADDR` written. -/
theorem bios_start (hb : prog.HasBios entry) :
    State.run prog input free 6 = ⟨(entry : ℤ), entry,
      store8 (store8 (bootMem prog input) ARCH_ID_CSR_ADDR ARCH_ID_ZISK) MTVEC_ADDR
        ECALL_HANDLER_ADDR,
      Function.update (Function.update (Function.update (fun _ => 0) 10 INPUT_ADDR) 11 OUTPUT_ADDR)
        1 BIOS_RETURN_ADDR⟩ := by
  have a0 := hb.at 0 (by simp [bios])
  have a1 := hb.at 2 (by simp [bios])
  have a2 := hb.at 3 (by simp [bios])
  have a3 := hb.at 4 (by simp [bios])
  have a4 := hb.at 5 (by simp [bios])
  have a5 := hb.at 6 (by simp [bios])
  simp [bios, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR] at a0 a1 a2 a3 a4 a5
  -- the jump over the end instruction
  have r1 : State.run prog input free 1 = ⟨(4104 : ℤ), 0, bootMem prog input, fun _ => 0⟩ := by
    simp only [State.run, State.step, State.boot, BOOT_ADDR, Nat.cast_ofNat, a0]
    bios_step
  -- the words at `ARCH_ID_CSR_ADDR` and `MTVEC_ADDR`
  have r2 : State.run prog input free 2 =
      ⟨(4108 : ℤ), ARCH_ID_ZISK, store8 (bootMem prog input) ARCH_ID_CSR_ADDR ARCH_ID_ZISK,
        fun _ => 0⟩ := by
    rw [State.run, r1]
    simp only [State.step, a1]
    bios_step
  have r3 : State.run prog input free 3 =
      ⟨(4112 : ℤ), ECALL_HANDLER_ADDR,
        store8 (store8 (bootMem prog input) ARCH_ID_CSR_ADDR ARCH_ID_ZISK) MTVEC_ADDR
          ECALL_HANDLER_ADDR, fun _ => 0⟩ := by
    rw [State.run, r2]
    simp only [State.step, a2]
    bios_step
  -- `r10` and `r11`
  have r4 : State.run prog input free 4 =
      ⟨(4116 : ℤ), INPUT_ADDR,
        store8 (store8 (bootMem prog input) ARCH_ID_CSR_ADDR ARCH_ID_ZISK) MTVEC_ADDR
          ECALL_HANDLER_ADDR, Function.update (fun _ => 0) 10 INPUT_ADDR⟩ := by
    rw [State.run, r3]
    simp only [State.step, a3]
    bios_step
  have r5 : State.run prog input free 5 =
      ⟨(4120 : ℤ), OUTPUT_ADDR,
        store8 (store8 (bootMem prog input) ARCH_ID_CSR_ADDR ARCH_ID_ZISK) MTVEC_ADDR
          ECALL_HANDLER_ADDR,
        Function.update (Function.update (fun _ => 0) 10 INPUT_ADDR) 11 OUTPUT_ADDR⟩ := by
    rw [State.run, r4]
    simp only [State.step, a4]
    bios_step
  -- the call of the entry
  have v : (4120 : ℤ).toNat = 4120 := rfl
  rw [State.run, r5]
  simp only [State.step, a5, v]
  bios_step
  simp [BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR]

/-- The free input, at the input's first word, is far from the output. -/
lemma output_away_from_free (M : ℕ → ℕ) (v i : ℕ) :
    loadN (withFree M v) (OUTPUT_ADDR + 8 * i) 8 = load8 M (OUTPUT_ADDR + 8 * i) :=
  load8_store8_of_disjoint M v (.inl (by
    simp [FREE_INPUT_ADDR, INPUT_ADDR, OUTPUT_ADDR, SYS_ADDR, SYS_SIZE, RAM_ADDR, STACK_SIZE]; omega))

/-- **One turn of the output loop.** From its comparison, with `i < 32` words published, `r11` the
32 to reach, `r12 = i` and `r13` the address of word `i`: three steps on, it publishes word `i`, the
8 bytes at `OUTPUT_ADDR + 8 i`, as output `i`; five steps on, it is back at the comparison with
`i + 1`. Memory is unchanged. -/
lemma bios_output_turn (hb : prog.HasBios entry) {n i : ℕ} (hi : i < 32) {M : ℕ → ℕ}
    (hpc : (State.run prog input free n).pc = ((BIOS_RETURN_ADDR + 12 : ℕ) : ℤ))
    (hmem : (State.run prog input free n).mem = M)
    (h11 : (State.run prog input free n).regs 11 = 32)
    (h12 : (State.run prog input free n).regs 12 = i)
    (h13 : (State.run prog input free n).regs 13 = OUTPUT_ADDR + 8 * i) :
    (State.run prog input free (n + 5)).pc = ((BIOS_RETURN_ADDR + 12 : ℕ) : ℤ) ∧
      (State.run prog input free (n + 5)).mem = M ∧
      (State.run prog input free (n + 5)).regs 11 = 32 ∧
      (State.run prog input free (n + 5)).regs 12 = i + 1 ∧
      (State.run prog input free (n + 5)).regs 13 = OUTPUT_ADDR + 8 * (i + 1) ∧
      WritesOutput prog input free (n + 2) i (load8 M (OUTPUT_ADDR + 8 * i)) := by
  have a10 := hb.at 10 (by simp [bios])
  have a11 := hb.at 11 (by simp [bios])
  have a12 := hb.at 12 (by simp [bios])
  have a13 := hb.at 13 (by simp [bios])
  have a14 := hb.at 14 (by simp [bios])
  simp [bios, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR] at a10 a11 a12 a13 a14
  simp only [BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, Nat.reduceMul, Nat.reduceAdd,
    Nat.cast_ofNat] at hpc ⊢
  generalize hR : (State.run prog input free n).regs = R at h11 h12 h13
  have hx : ((OUTPUT_ADDR : ℤ) + 8 * (i : ℤ)).toNat = OUTPUT_ADDR + 8 * i := by omega
  -- the comparison: `i ≠ 32`, on
  have e1 : State.run prog input free (n + 1) = ⟨(4140 : ℤ), 0, M, R⟩ := by
    rw [State.run]
    simp only [State.step, hpc, a10]
    bios_step
    simp [h11, h12, hmem, hR, show (32 : ℕ) ≠ i by omega]
  -- the load of word `i`
  have e2 : State.run prog input free (n + 2) =
      ⟨(4144 : ℤ), load8 M (OUTPUT_ADDR + 8 * i), M, R⟩ := by
    rw [State.run, e1]
    simp only [State.step, a11]
    bios_step
    simp [h13, indAddr, hx, output_away_from_free]
  -- its publication as output `i`
  have e3 : State.run prog input free (n + 3) =
      ⟨(4148 : ℤ), load8 M (OUTPUT_ADDR + 8 * i), M, R⟩ := by
    rw [State.run, e2]
    simp only [State.step, a12]
    bios_step
  -- the next word's address, and the count
  have e4 : State.run prog input free (n + 4) =
      ⟨(4152 : ℤ), OUTPUT_ADDR + 8 * (i + 1), M,
        Function.update R 13 (OUTPUT_ADDR + 8 * (i + 1))⟩ := by
    rw [State.run, e3]
    simp only [State.step, a13]
    bios_step
    rw [h13, Nat.mod_eq_of_lt (by simp [OUTPUT_ADDR, SYS_ADDR, SYS_SIZE, RAM_ADDR, STACK_SIZE]; omega)]
    ring_nf
    trivial
  have e5 : State.run prog input free (n + 5) =
      ⟨(4136 : ℤ), i + 1, M,
        Function.update (Function.update R 13 (OUTPUT_ADDR + 8 * (i + 1))) 12 (i + 1)⟩ := by
    rw [State.run, e4]
    simp only [State.step, a14]
    bios_step
    simp [h12, Nat.mod_eq_of_lt (show i + 1 < 18446744073709551616 by omega)]
  refine ⟨by rw [e5], by rw [e5], by simp [e5, h11], by simp [e5], by simp [e5],
    ⟨_, e2, ?_⟩⟩
  simp only [a12]
  bios_step
  exact h12

/-- **The output.** From the BIOS's return address, the run publishes the 32 words from
`OUTPUT_ADDR` of its memory there, word `i` as output `i`, and reaches `END_PC_ADDR` 165 steps
later. -/
theorem bios_output (hb : prog.HasBios entry) {t : ℕ}
    (ht : (State.run prog input free t).pc = (BIOS_RETURN_ADDR : ℤ)) :
    (State.run prog input free (t + 165)).pc = (END_PC_ADDR : ℤ) ∧
      ∀ i < NUM_PUBLIC_OUTPUTS, WritesOutput prog input free (t + 5 + 5 * i) i
        (load8 (State.run prog input free t).mem (OUTPUT_ADDR + 8 * i)) := by
  have a7 := hb.at 7 (by simp [bios])
  have a8 := hb.at 8 (by simp [bios])
  have a9 := hb.at 9 (by simp [bios])
  have a10 := hb.at 10 (by simp [bios])
  have a15 := hb.at 15 (by simp [bios])
  simp [bios, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR] at a7 a8 a9 a10 a15
  simp only [BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, Nat.reduceMul, Nat.reduceAdd,
    Nat.cast_ofNat] at ht
  generalize hM : (State.run prog input free t).mem = M
  generalize hR : (State.run prog input free t).regs = R
  -- the loop's start: 32 words to publish, from word 0, at `OUTPUT_ADDR`
  have s3 : State.run prog input free (t + 3) = ⟨(4136 : ℤ), OUTPUT_ADDR, M,
      Function.update (Function.update (Function.update R 11 32) 12 0) 13 OUTPUT_ADDR⟩ := by
    have s1 : State.run prog input free (t + 1) =
        ⟨(4128 : ℤ), 32, M, Function.update R 11 32⟩ := by
      rw [State.run]
      simp only [State.step, ht, a7]
      bios_step
      simp [hM, hR, NUM_PUBLIC_OUTPUTS]
    have s2 : State.run prog input free (t + 2) =
        ⟨(4132 : ℤ), 0, M, Function.update (Function.update R 11 32) 12 0⟩ := by
      rw [State.run, s1]
      simp only [State.step, a8]
      bios_step
    rw [State.run, s2]
    simp only [State.step, a9]
    bios_step
  -- the turns: after `i` of them, words `0` to `i - 1` are published
  have loop : ∀ i ≤ 32,
      (State.run prog input free (t + 3 + 5 * i)).pc = ((BIOS_RETURN_ADDR + 12 : ℕ) : ℤ) ∧
      (State.run prog input free (t + 3 + 5 * i)).mem = M ∧
      (State.run prog input free (t + 3 + 5 * i)).regs 11 = 32 ∧
      (State.run prog input free (t + 3 + 5 * i)).regs 12 = i ∧
      (State.run prog input free (t + 3 + 5 * i)).regs 13 = OUTPUT_ADDR + 8 * i ∧
      ∀ j < i, WritesOutput prog input free (t + 5 + 5 * j) j
        (load8 M (OUTPUT_ADDR + 8 * j)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [s3, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR]
    | succ i ih =>
      intro hi
      obtain ⟨hpc, hmem, h11, h12, h13, hw⟩ := ih (by omega)
      obtain ⟨hpc', hmem', h11', h12', h13', hwi⟩ :=
        bios_output_turn hb (show i < 32 by omega) hpc hmem h11 h12 h13
      rw [show t + 3 + 5 * (i + 1) = t + 3 + 5 * i + 5 by ring]
      refine ⟨hpc', hmem', h11', h12', h13', fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hw j hj
      · rwa [show t + 5 + 5 * j = t + 3 + 5 * j + 2 by ring]
  obtain ⟨hpc, hmem, h11, h12, -, hw⟩ := loop 32 le_rfl
  refine ⟨?_, fun i hi => hw i hi⟩
  simp only [BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, Nat.reduceMul, Nat.reduceAdd,
    Nat.cast_ofNat] at hpc
  -- all published: out of the loop, and the jump to the end
  have e1 : (State.run prog input free (t + 164)).pc = (4156 : ℤ) := by
    rw [show t + 164 = t + 3 + 5 * 32 + 1 by ring, State.run]
    simp only [State.step, hpc, a10]
    bios_step
    simp [h11, h12]
  rw [show t + 165 = t + 164 + 1 by ring, State.run]
  simp only [State.step, e1, a15]
  bios_step

/-- **The exit system call, with code 0.** From the handler, with `r17 = 93` and `r10 = 0`, the run
is at the BIOS's return address two steps later, with its memory unchanged: `bios_output` then
publishes the output and ends the run. -/
theorem bios_exit_zero (hb : prog.HasBios entry) {t : ℕ}
    (ht : (State.run prog input free t).pc = (ECALL_HANDLER_ADDR : ℤ))
    (h17 : (State.run prog input free t).regs 17 = CAUSE_EXIT)
    (h10 : (State.run prog input free t).regs 10 = 0) :
    (State.run prog input free (t + 2)).pc = (BIOS_RETURN_ADDR : ℤ) ∧
      (State.run prog input free (t + 2)).mem =
        (State.run prog input free t).mem := by
  have a16 := hb.at 16 (by simp [bios])
  have a18 := hb.at 18 (by simp [bios])
  simp [bios, ECALL_HANDLER_ADDR, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR] at a16 a18
  simp only [ECALL_HANDLER_ADDR, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, Nat.reduceMul, Nat.reduceAdd,
    Nat.cast_ofNat] at ht
  -- the exit system call
  have e1 : State.run prog input free (t + 1) =
      ⟨(4168 : ℤ), 1, (State.run prog input free t).mem,
        (State.run prog input free t).regs⟩ := by
    rw [State.run]
    simp only [State.step, ht, a16]
    bios_step
    simp [h17, CAUSE_EXIT]
  -- with code 0
  rw [State.run, e1]
  simp only [State.step, a18]
  bios_step
  simp [h10, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR]

/-- **The exit system call, with another code.** From the handler, with `r17 = 93` and `r10 ≠ 0`,
the run reaches the BIOS's `HALT`, at `ECALL_HANDLER_ADDR + 12`, two steps later: no run of more steps
is free of failures. -/
theorem bios_exit_halt (hb : prog.HasBios entry) {t : ℕ}
    (ht : (State.run prog input free t).pc = (ECALL_HANDLER_ADDR : ℤ))
    (h17 : (State.run prog input free t).regs 17 = CAUSE_EXIT)
    (h10 : (State.run prog input free t).regs 10 ≠ 0) :
    (State.run prog input free (t + 2)).pc = ((ECALL_HANDLER_ADDR + 12 : ℕ) : ℤ) ∧
      ∀ n, t + 2 < n → ¬ NoFail n prog input free := by
  have a16 := hb.at 16 (by simp [bios])
  have a18 := hb.at 18 (by simp [bios])
  have a19 := hb.at 19 (by simp [bios])
  simp [bios, ECALL_HANDLER_ADDR, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR] at a16 a18 a19
  simp only [ECALL_HANDLER_ADDR, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, Nat.reduceMul, Nat.reduceAdd,
    Nat.cast_ofNat] at ht
  -- the exit system call
  have e1 : State.run prog input free (t + 1) =
      ⟨(4168 : ℤ), 1, (State.run prog input free t).mem,
        (State.run prog input free t).regs⟩ := by
    rw [State.run]
    simp only [State.step, ht, a16]
    bios_step
    simp [h17, CAUSE_EXIT]
  -- with another code: the `HALT`
  have e2 : (State.run prog input free (t + 2)).pc = (4172 : ℤ) := by
    rw [State.run, e1]
    simp only [State.step, a18]
    bios_step
    simp [h10]
  refine ⟨by rw [e2]; simp [ECALL_HANDLER_ADDR, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR], ?_⟩
  intro n hn hno
  apply hno (t + 2) hn
  left
  rw [State.Halts, e2, a19]
  simp [Instr.halts, instr]
  decide

/-- **Any other system call.** From the handler, with `r17 ≠ 93`, the run returns to 4 past the
address at `MEPC_ADDR` two steps later, with its memory and registers unchanged. -/
theorem bios_ecall_return (hb : prog.HasBios entry) {t : ℕ}
    (ht : (State.run prog input free t).pc = (ECALL_HANDLER_ADDR : ℤ))
    (h17 : (State.run prog input free t).regs 17 ≠ CAUSE_EXIT) :
    (State.run prog input free (t + 2)).pc =
        (load8 (State.run prog input free t).mem MEPC_ADDR : ℤ) + 4 ∧
      (State.run prog input free (t + 2)).mem =
        (State.run prog input free t).mem ∧
      (State.run prog input free (t + 2)).regs =
        (State.run prog input free t).regs := by
  have a16 := hb.at 16 (by simp [bios])
  have a17 := hb.at 17 (by simp [bios])
  simp [bios, ECALL_HANDLER_ADDR, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR] at a16 a17
  simp only [ECALL_HANDLER_ADDR, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, Nat.reduceMul, Nat.reduceAdd,
    Nat.cast_ofNat] at ht
  -- not the exit system call
  have e1 : State.run prog input free (t + 1) =
      ⟨(4164 : ℤ), 0, (State.run prog input free t).mem,
        (State.run prog input free t).regs⟩ := by
    rw [State.run]
    simp only [State.step, ht, a16]
    bios_step
    simp [h17]
  -- the return to 4 past the address at `MEPC_ADDR`, which the free input's word leaves alone
  rw [State.run, e1]
  simp only [State.step, a17]
  bios_step
  exact load8_withFree_mepc _ _

/-- The instruction at `END_PC_ADDR`: a copy of 0 that stays there. -/
lemma Program.HasBios.at_end (hb : prog.HasBios entry) :
    prog.at (END_PC_ADDR : ℤ) = Zisk.instr OP_COPYB (.imm 0) (.imm 0) .none 0 0 := by
  simpa [bios] using hb.at 1 (by simp [bios])

/-- **The end.** From `END_PC_ADDR`, the run stays there. -/
theorem bios_end (hb : prog.HasBios entry) {n : ℕ}
    (hend : (State.run prog input free n).pc = (END_PC_ADDR : ℤ)) (j : ℕ) :
    (State.run prog input free (n + j)).pc = (END_PC_ADDR : ℤ) := by
  have a1 := hb.at_end
  induction j with
  | zero => exact hend
  | succ j ih =>
    rw [← add_assoc, State.run]
    simp only [State.step, ih, a1]
    simp [instr, nextPc]

end Run

end Zisk

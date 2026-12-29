import Zisk.RiscV.Simulation.Imm
import Zisk.RiscV.Transpiler.ElfFile
import Zisk.Correct

/-!
# From an Accepted Proof to a RISC-V Run

The end-to-end theorem (`riscv_run`): if ZisK's transpiler accepts the bytes of an ELF file
(`elf2rom`) and the verifier accepts a proof for the ZisK program it builds of them, then the file's
RISC-V program `P`, run as RISC-V (`Zisk.RiscV.run`, the machine of
`Zisk/RiscV/Machine.lean`) from a start on the same input, exits successfully with the outputs the
proof publishes; unless, at some step before, it does something ZisK and RISC-V disagree on, which
the theorem assumes away (`Breaks`). The definitions it is stated with are in
`Zisk/RiscV/Simulation/Relation.lean`.

It composes `ziskSystem_run`, which gives a run of ZisK's machine that reaches `END_PC_ADDR`, with
a simulation of the RISC-V run by ZisK's:

* **start** (`start_exists`, `start_related`): there is a start, and a start of the RISC-V machine
  is related (`Related`) to the state of ZisK's run once its BIOS has jumped to the program;
* **step** (`step_related`): a step of the RISC-V machine that goes on is matched by the one or two
  steps of ZisK's run that its transpilation takes, or the three of a system call other than the
  exit, through ZisK's BIOS (`ecall_return_related`), and the states stay related, unless ZisK's
  step halts;
* **halt** (`step_halt`): on a word the transpiler makes a halt, ZisK's
  run halts, whatever the RISC-V machine does;
* **failure** (`step_failure`): a step of the RISC-V machine that fails is matched by a step of
  ZisK's run that halts, accesses memory outside ZisK's regions, or writes outside its RAM;
* **exit** (`step_exit_success`, `step_exit_error`): an exit with code 0 is matched by ZisK's BIOS
  reaching `END_PC_ADDR` having published the words at `OUTPUT_ADDR`; an exit with another code, by
  ZisK never reaching it without failing first.

The start and the simulation of each kind of instruction are in
`Zisk/RiscV/Simulation/Basic.lean` (the register operations, `jal`, `jalr`, the branches, the loads,
the stores and the halts) and `Zisk/RiscV/Simulation/Imm.lean` (the operations with an immediate,
the shifts by an immediate, the operations on one register, `lui`, `auipc` and the fences). Here
they are put together into `step_related` and `step_failure`, by the instruction our decoder reads.

The start and the exits go through ZisK's BIOS (`Zisk.ISA.Bios`), which the transpilation holds
(`Translates.bios`): its theorems are what ZisK's run does there. The program returns to the BIOS's
return address (`RA0`).

ZisK's run is a function of its input and free values (`State.run`), so the run `ziskSystem_run`
gives is the one the simulation follows (`simulate`, `simulate_spec`), the RISC-V run's free input
at each step ZisK's free value at the step it is matched with (`simFree`). ZisK's run reaches
`END_PC_ADDR` and stays there, where `P` has no code: so the RISC-V run cannot go on forever without
breaking. No step of ZisK's run fails, so the RISC-V run cannot have failed, nor exited with another
code: it exited with code 0.

The simulation holds for any ZisK program that is the transpilation of `P` (`Translates`) and valid
(`riscv_run_of_translates`); `transpileElf` is both (`Zisk/RiscV/Transpiler/ElfValid.lean`). What
`elf2rom` accepts is a payload `transpileElf` covers (`Zisk/RiscV/Transpiler/ElfFile.lean`), so
`riscv_run` assumes nothing of the file but that ZisK's transpiler accepts it.

What is not proved yet is ZisK's ROM optimizer: `transpileElf` is ZisK's ROM before it, and its
passes are to be verified.
-/

open PilLean

namespace Zisk.RiscV

/-- A word our decoder reads as `ecall` is its one word. -/
lemma decode_eq_ecall {w : ℕ} (h : decode w = some .ecall) : w = 0x00000073 := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)

/-- The pc of a step that does not exit at once is not the return address, and holds a word of
`P` that our decoder reads as an instruction, unless the machine breaks. -/
lemma step_word {P : RvProgram} {s s' : RvState} {fi : BitVec 64}
    {pick : (n : ℕ) → 0 < n → Fin n} {st : RvStatus} (hok : ¬ Breaks P s)
    (hstep : step RA0 fi pick s = (st, s')) (hst : st ≠ .exit 0) :
    s.regs .PC ≠ RA0 ∧ ∃ w inst, P.code (s.regs .PC).toNat = some w ∧ decode w = some inst := by
  have hra : s.regs .PC ≠ RA0 := by
    intro h
    simp only [step, h, ite_true, Prod.mk.injEq] at hstep
    exact hst hstep.1.symm
  refine ⟨hra, ?_⟩
  cases hc : P.code (s.regs .PC).toNat with
  | none => exact absurd (Or.inl ⟨hc, hra⟩) hok
  | some w =>
    cases hd : decode w with
    | none => exact absurd (Or.inr (Or.inl ⟨w, hc, hd⟩)) hok
    | some i => exact ⟨w, i, rfl, hd⟩

/-- A step of the machine on `ecall` exits, if it is the exit call; otherwise it goes on at the
next instruction, nothing else changed. -/
lemma step_ecall {P : RvProgram} {s s' : RvState} {fi : BitVec 64}
    {pick : (n : ℕ) → 0 < n → Fin n} {st : RvStatus} (hinv : RvInv P s)
    (hra : s.regs .PC ≠ RA0) {w : ℕ} (hcode : P.code (s.regs .PC).toNat = some w)
    (hdecode : decode w = some .ecall) (hstep : step RA0 fi pick s = (st, s')) :
    (s.regs .x17 = SYS_EXIT ∧ st = .exit (s.regs .x10)) ∨
      (s.regs .x17 ≠ SYS_EXIT ∧ st = .running ∧ s' = s.set .PC (s.regs .PC + 4)) := by
  have hw : s.word = ECALL := by
    apply BitVec.eq_of_toNat_eq
    rw [hinv.word hcode, decode_eq_ecall hdecode]
    rfl
  by_cases hx : s.regs .x17 = SYS_EXIT
  · simp only [step, hra, hw, hx, ite_true, ite_false, Prod.mk.injEq] at hstep
    exact .inl ⟨hx, hstep.1.symm⟩
  · simp only [step, hra, hw, hx, ite_true, ite_false, Prod.mk.injEq] at hstep
    exact .inr ⟨hx, hstep.1.symm, hstep.2.symm⟩

/-- ZisK's run within its regions for some steps is within them for fewer. -/
lemma InRegionsUntil.mono {prog : Program} {input : ℕ → ℕ} {zfree : ℕ → ℕ × ℕ} {m n : ℕ}
    (h : InRegionsUntil prog input zfree n) (hmn : m ≤ n) :
    InRegionsUntil prog input zfree m :=
  fun k hk => h k (by omega)

/-- A step of ZisK's run on the transpilation of `ecall`: to the BIOS's handler, the registers as
they were, and its own address stored at `MEPC_ADDR`. -/
lemma State.step_ecall (prog : Program) (f : ℕ × ℕ) (z : State) (hat : prog.at z.pc = ecall) :
    (State.step prog f z).pc = (ECALL_HANDLER_ADDR : ℤ) ∧
      (State.step prog f z).mem = store8 z.mem MEPC_ADDR z.pc.toNat ∧
      (State.step prog f z).regs = z.regs := by
  unfold State.step
  simp only [hat, ecall]
  refine ⟨?_, ?_, ?_⟩
  · simp [nextPc, instr, Instr.flag, Instr.result, Instr.srcB, OP_COPYB, mainOps, OP_FLAG,
      ECALL_HANDLER_ADDR, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR]
  · simp only [instr, Instr.store, Instr.storeValue]
    simp
    congr 1
    omega
  · simp [instr, Instr.storeRegs]

/-- **Any other system call.** A system call of the machine other than the exit, which goes on at
the next instruction, is matched by ZisK's run three steps on: the transpiled `ecall`, which stores
its own address at `MEPC_ADDR`, then the BIOS's handler, which returns 4 past it. The states stay
related, as the word at `MEPC_ADDR` is in the system area. -/
theorem ecall_return_related (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (s : RvState) (t : ℕ)
    (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (hcode : P.code (s.regs .PC).toNat = some 0x00000073) (h17 : s.regs .x17 ≠ SYS_EXIT) :
    Related P (s.set .PC (s.regs .PC + 4)) (State.run prog input zfree (t + 3)) ∧
      RvInv P (s.set .PC (s.regs .PC + 4)) := by
  have hb := htr.hasBios
  have hat := at_pc_of_translate htr hrel hcode (inst := .ecall) rfl ecall
    (fun ia => by simp [translate])
  obtain ⟨e1, m1, r1⟩ := State.step_ecall prog (zfree t) _ hat
  -- the pc is in the ROM, so the address after it does not overflow
  obtain ⟨-, hhi, -⟩ := P.code_in_rom _ _ hcode
  have hz : (State.run prog input zfree t).pc.toNat = (s.regs .PC).toNat := by
    rw [← hrel.pc]
    simp
  have hpc4 : (s.regs .PC).toNat + 4 < 2 ^ 64 := by
    unfold ROM_ADDR ROM_SIZE at hhi
    omega
  -- the handler: not the exit call, so it returns to 4 past the word at `MEPC_ADDR`
  have h17' : (State.run prog input zfree (t + 1)).regs 17 ≠ CAUSE_EXIT := by
    rw [State.run, r1, ← hrel.regs 17 (by decide) (by decide)]
    intro h
    exact h17 (BitVec.eq_of_toNat_eq h)
  obtain ⟨e3, m3, r3⟩ := bios_ecall_return hb (by rw [State.run]; exact e1) h17'
  rw [show t + 1 + 2 = t + 3 from rfl] at e3 m3 r3
  have m1' : (State.run prog input zfree (t + 1)).mem =
      store8 (State.run prog input zfree t).mem MEPC_ADDR (s.regs .PC).toNat := by
    rw [State.run, m1, hz]
  refine ⟨⟨?_, fun i hi1 hi32 => ?_, fun a ha hsys hexo => ?_⟩, ⟨?_, ?_, ?_⟩⟩
  -- the pc: the address after the `ecall`
  · rw [e3, m1', load8_store8_self _ _ (s.regs .PC).isLt]
    simp [RvState.set, BitVec.toNat_add]
    omega
  -- the registers: as they were
  · rw [RvState.x_set _ _ _ (by decide), r3, State.run, r1]
    exact hrel.regs i hi1 hi32
  -- the memory: as it was, but the word at `MEPC_ADDR`, in the system area
  · have hn : ¬ (MEPC_ADDR ≤ a ∧ a < MEPC_ADDR + 8) := by
      intro h
      apply hsys
      have e1 : MEPC_ADDR = SYS_ADDR + 39432 := by unfold MEPC_ADDR CSR_ADDR; norm_num
      have e2 : OUTPUT_ADDR = SYS_ADDR + 65536 := by unfold OUTPUT_ADDR SYS_SIZE; norm_num
      unfold InSystemArea
      omega
    rw [m3, m1']
    simp only [store8, storeN, hn, ite_false]
    exact hrel.mem a ha hsys hexo
  · exact hinv.ready.set _ _ (by decide)
  · rw [RvState.set_regs_ne _ _ _ _ (by decide)]
    exact hinv.mtvec
  · exact hinv.rom

/-- A step of the machine that goes on is matched by the steps of ZisK's run its transpilation
takes, one to three, and the states stay related. ZisK's accesses being in its regions is what makes a
load's or a store's address, a sum of integers for ZisK, RISC-V's, a sum modulo `2⁶⁴`. ZisK's jumps
landing between 0 and `2³²` is what makes a `jalr`'s target, a sum of integers for ZisK too,
RISC-V's. ZisK's step not halting is what rules out the words the
transpiler makes a halt (`step_halt`), some of which RISC-V runs. -/
theorem step_related (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState) (t : ℕ)
    (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (hok : ¬ Breaks P s) (hregions : InRegionsUntil prog input zfree (t + 2))
    (hjumps : JumpsUntil prog input zfree (t + 2))
    (hhalt : (prog.at (State.run prog input zfree t).pc).halts = false)
    (hstep : step RA0 (fiOf zfree t) pick s = (.running, s')) :
    ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ Related P s' (State.run prog input zfree (t + k)) ∧
      RvInv P s' := by
  obtain ⟨hra, w, inst, hcode, hdecode⟩ := step_word hok hstep (by simp)
  -- the instructions of one step
  have one : RvStatus.running = .running ∧
      Related P s' (State.run prog input zfree (t + 1)) ∧ RvInv P s' →
      ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ Related P s' (State.run prog input zfree (t + k)) ∧
        RvInv P s' := fun h => ⟨1, le_rfl, by omega, h.2⟩
  cases inst with
  | r op =>
    by_cases hop : op ∈ uwOps
    · obtain ⟨-, h1, h2⟩ := step_related_uw op hop P prog htr input zfree pick s s' t
        hrel hinv w hcode hdecode hstep
      exact ⟨2, by omega, by omega, h1, h2⟩
    · exact one (step_related_reg op (by cases op <;> simp_all [uwOps, regOps, opRegOps,
        opRegWOps]) P prog htr input zfree pick s s' t hrel hinv w hcode hdecode hstep)
  | i op => exact one (step_related_imm op P prog htr input zfree pick s s' t hrel hinv
      w hcode hdecode hstep)
  | shift op => exact one (step_related_shift op P prog htr input zfree pick s s' t hrel
      hinv w hcode hdecode hstep)
  | unary op => exact one (step_related_unary op P prog htr input zfree pick s s' t hrel
      hinv w hcode hdecode hstep)
  | lui => exact one (step_related_lui P prog htr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  | auipc => exact one (step_related_auipc P prog htr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  | fence => exact one (step_related_fence P prog htr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  | load op => exact one (step_related_load op P prog htr input zfree pick s s' t hrel
      hinv w hcode hdecode hok (hregions.mono (by omega)) hstep)
  | store op => exact one (step_related_store op P prog htr input zfree pick s s' t hrel
      hinv w hcode hdecode (hregions.mono (by omega)) hstep)
  -- the jumps: a running step lands where ZisK's does
  | branch op =>
    rcases step_related_branch op P prog htr input zfree pick s s' t hrel hinv w hcode
      hdecode hstep with h | ⟨h, -⟩
    · exact one h
    · exact absurd h (by simp)
  | jal =>
    rcases step_related_jal P prog htr input zfree pick s s' t hrel hinv w hcode
      hdecode hstep with h | ⟨h, -⟩
    · exact one h
    · exact absurd h (by simp)
  | jalr =>
    rcases step_related_jalr P prog htr input zfree pick s s' t hrel hinv w hcode
      hdecode hjumps hstep with ⟨-, h1, h2⟩ | ⟨h, -⟩
    · exact ⟨_, by split <;> omega, by split <;> omega, h1, h2⟩
    · exact absurd h (by simp)
  -- `ecall`: not the exit call, which does not go on; ZisK's handler returns after it
  | ecall =>
    rcases step_ecall hinv hra hcode hdecode hstep with ⟨-, h⟩ | ⟨h17, -, rfl⟩
    · exact absurd h (by simp)
    · obtain rfl := decode_eq_ecall hdecode
      exact ⟨3, by omega, le_rfl, ecall_return_related P prog htr input zfree s t hrel hinv hcode h17⟩
  -- the halts: ZisK's step halts
  | ebreak | reserved =>
    exact absurd (step_halt P prog htr input zfree s t hrel w hcode _ hdecode rfl)
      (by simp [hhalt])

/-- A step of the machine that fails is matched by a step of ZisK's run that halts, or that
accesses memory outside its regions, or writes outside its RAM. A jump to a target that is not a
multiple of 4, or to `TRAP_ADDR`, fails, and ZisK's run lands where its program has no
instruction (`Translates.holes`). -/
theorem step_failure (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState) (t : ℕ)
    (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (hok : ¬ Breaks P s) (hjumps : JumpsUntil prog input zfree (t + 2))
    (hstep : step RA0 (fiOf zfree t) pick s = (.failure, s')) :
    ∃ k ≤ 2, (prog.at (State.run prog input zfree (t + k)).pc).halts = true ∨
      ¬ InRegionsUntil prog input zfree (t + k + 1) := by
  obtain ⟨hra, w, inst, hcode, hdecode⟩ := step_word hok hstep (by simp)
  -- the steps that cannot fail
  have hne : ∀ {q : Prop}, (RvStatus.failure = .running ∧ q) → ∃ k ≤ 2,
      (prog.at (State.run prog input zfree (t + k)).pc).halts = true ∨
        ¬ InRegionsUntil prog input zfree (t + k + 1) := fun h => absurd h.1 (by simp)
  cases inst with
  | r op =>
    by_cases hop : op ∈ uwOps
    · exact hne (step_related_uw op hop P prog htr input zfree pick s s' t hrel hinv w
        hcode hdecode hstep)
    · exact hne (step_related_reg op (by cases op <;> simp_all [uwOps, regOps, opRegOps,
        opRegWOps]) P prog htr input zfree pick s s' t hrel hinv w hcode hdecode hstep)
  | i op => exact hne (step_related_imm op P prog htr input zfree pick s s' t hrel hinv
      w hcode hdecode hstep)
  | shift op => exact hne (step_related_shift op P prog htr input zfree pick s s' t hrel
      hinv w hcode hdecode hstep)
  | unary op => exact hne (step_related_unary op P prog htr input zfree pick s s' t hrel
      hinv w hcode hdecode hstep)
  | lui => exact hne (step_related_lui P prog htr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  | auipc => exact hne (step_related_auipc P prog htr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  | fence => exact hne (step_related_fence P prog htr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  -- a load or a store fails only on an access ZisK makes outside its regions
  | load op =>
    by_cases hreg : InRegionsUntil prog input zfree (t + 1)
    · exact hne (step_related_load op P prog htr input zfree pick s s' t hrel hinv w
        hcode hdecode hok hreg hstep)
    · exact ⟨0, by omega, .inr hreg⟩
  | store op =>
    by_cases hreg : InRegionsUntil prog input zfree (t + 1)
    · exact hne (step_related_store op P prog htr input zfree pick s s' t hrel hinv w
        hcode hdecode hreg hstep)
    · exact ⟨0, by omega, .inr hreg⟩
  -- a jump fails where ZisK's run halts
  | branch op =>
    rcases step_related_branch op P prog htr input zfree pick s s' t hrel hinv w hcode
      hdecode hstep with h | ⟨-, h⟩
    · exact hne h
    · exact ⟨1, by omega, .inl h⟩
  | jal =>
    rcases step_related_jal P prog htr input zfree pick s s' t hrel hinv w hcode
      hdecode hstep with h | ⟨-, h⟩
    · exact hne h
    · exact ⟨1, by omega, .inl h⟩
  | jalr =>
    rcases step_related_jalr P prog htr input zfree pick s s' t hrel hinv w hcode
      hdecode hjumps hstep with h | ⟨-, h⟩
    · exact hne h
    · exact ⟨_, by split <;> omega, .inl h⟩
  -- `ecall` exits or goes on
  | ecall =>
    rcases step_ecall hinv hra hcode hdecode hstep with ⟨-, h⟩ | ⟨-, h, -⟩ <;> exact absurd h (by simp)
  -- the halts: ZisK's step halts
  | ebreak | reserved =>
    exact ⟨0, by omega, .inl (step_halt P prog htr input zfree s t hrel w hcode _
      hdecode rfl)⟩

/-! ## The Exits -/

/-- The machine's exit, not at the return address: the exit system call, on `P`'s `ecall`, with
the code in `a0`. -/
lemma exit_ecall {P : RvProgram} {s : RvState} {fi : BitVec 64}
    {pick : (n : ℕ) → 0 < n → Fin n} {code : BitVec 64} (hok : ¬ Breaks P s) (hinv : RvInv P s)
    (hra : s.regs .PC ≠ RA0) (hstep : step RA0 fi pick s = (.exit code, s)) :
    P.code (s.regs .PC).toNat = some 0x00000073 ∧ s.regs .x17 = SYS_EXIT ∧ s.regs .x10 = code := by
  simp only [step, hra, ite_false] at hstep
  split at hstep
  · next hw =>
    split at hstep
    · next hx =>
      simp only [Prod.mk.injEq, RvStatus.exit.injEq] at hstep
      refine ⟨?_, hx, hstep.1⟩
      cases hc : P.code (s.regs .PC).toNat with
      | none => exact absurd (Or.inl ⟨hc, hra⟩) hok
      | some w =>
        rw [← hinv.word hc, hw]
        rfl
    · simp at hstep
  · split at hstep
    · split at hstep <;> simp at hstep
    · simp at hstep

/-- The ZisK state after the transpiled `ecall` of a related state: at the BIOS's handler, with
`a7` and `a0` the machine's, and its memory with the address of the `ecall` at `MEPC_ADDR`. -/
lemma ecall_related (P : RvProgram) (prog : Program) (htr : Translates P prog) (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (s : RvState) (t : ℕ)
    (hrel : Related P s (State.run prog input zfree t))
    (hcode : P.code (s.regs .PC).toNat = some 0x00000073) :
    (State.run prog input zfree (t + 1)).pc = (ECALL_HANDLER_ADDR : ℤ) ∧
      (State.run prog input zfree (t + 1)).mem =
        store8 (State.run prog input zfree t).mem MEPC_ADDR
          (State.run prog input zfree t).pc.toNat ∧
      (State.run prog input zfree (t + 1)).regs 17 = (s.regs .x17).toNat ∧
      (State.run prog input zfree (t + 1)).regs 10 = (s.regs .x10).toNat := by
  have hat := at_pc_of_translate htr hrel hcode (inst := .ecall) rfl ecall
    (fun ia => by simp [translate])
  obtain ⟨ha, hb, hc⟩ := State.step_ecall prog (zfree t) _ hat
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [State.run, hc]
    exact (hrel.regs 17 (by decide) (by decide)).symm
  · rw [State.run, hc]
    exact (hrel.regs 10 (by decide) (by decide)).symm

/-- The machine's output words, in the RAM outside the system area, are ZisK's. -/
lemma output_related {P : RvProgram} {s : RvState} {z : State} (hrel : Related P s z) {i : ℕ}
    (hi : i < NUM_PUBLIC_OUTPUTS) :
    (readBytes s.mem (OUTPUT_ADDR + 8 * i) 8).toNat = loadN z.mem (OUTPUT_ADDR + 8 * i) 8 := by
  rw [readBytes_toNat]
  unfold loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  unfold NUM_PUBLIC_OUTPUTS at hi
  rw [hrel.mem _ (.inr (.inr ?_)) ?_ ?_]
  · unfold RAM_ADDR RAM_WINDOW_SIZE OUTPUT_ADDR SYS_ADDR SYS_SIZE RAM_ADDR STACK_SIZE
    omega
  · unfold InSystemArea OUTPUT_ADDR
    omega
  -- the output is in the RAM, above the ROM, where the execute-only code is
  · intro h
    have := P.execOnly_rom h
    unfold ROM_ADDR ROM_SIZE OUTPUT_ADDR SYS_ADDR SYS_SIZE RAM_ADDR STACK_SIZE at *
    omega

/-- **An exit with code 0.** An exit of the machine with code 0 is matched by ZisK's run
publishing, as its public outputs, the machine's output words, and ending: at once if the program
returns to the BIOS, after the BIOS's handler if it makes the exit system call. -/
theorem step_exit_success (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s : RvState) (t : ℕ)
    (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (hok : ¬ Breaks P s) (hstep : step RA0 (fiOf zfree t) pick s = (.exit 0, s)) :
    ∃ t' ≥ t, PublishesFrom prog input zfree t' ∧
      ∀ i < NUM_PUBLIC_OUTPUTS, (readBytes s.mem (OUTPUT_ADDR + 8 * i) 8).toNat =
        loadN (State.run prog input zfree t').mem (OUTPUT_ADDR + 8 * i) 8 := by
  have hb := htr.hasBios
  by_cases hra : s.regs .PC = RA0
  -- the return to the BIOS
  · have hz : (State.run prog input zfree t).pc = (BIOS_RETURN_ADDR : ℤ) := by
      rw [← hrel.pc, hra]
      simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR]
    exact ⟨t, le_rfl, publishesFrom_of_return hb hz, fun i hi => output_related hrel hi⟩
  -- the exit system call: the handler, then the return
  · obtain ⟨hcode, h17, h10⟩ := exit_ecall hok hinv hra hstep
    obtain ⟨e1, m1, r17, r10⟩ := ecall_related P prog htr input zfree s t hrel hcode
    obtain ⟨e3, m3⟩ := bios_exit_zero hb e1 (by rw [r17, h17]; rfl) (by rw [r10, h10]; rfl)
    refine ⟨t + 1 + 2, by omega, publishesFrom_of_return hb e3, fun i hi => ?_⟩
    -- the word at `MEPC_ADDR` is below the output
    have hd := load8_store8_of_disjoint (State.run prog input zfree t).mem
      (State.run prog input zfree t).pc.toNat (a := MEPC_ADDR) (b := OUTPUT_ADDR + 8 * i)
      (.inl (by unfold MEPC_ADDR CSR_ADDR OUTPUT_ADDR SYS_SIZE; omega))
    unfold load8 at hd
    rw [m3, m1, hd]
    exact output_related hrel hi

/-- **An exit with another code.** An exit of the machine with a code other than 0, which is the
exit system call, is matched by ZisK's run never reaching `END_PC_ADDR` without failing first: the
BIOS's handler halts. -/
theorem step_exit_error (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s : RvState) (t : ℕ)
    (code : BitVec 64) (hcode : code ≠ 0)
    (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (hok : ¬ Breaks P s) (hstep : step RA0 (fiOf zfree t) pick s = (.exit code, s)) :
    ∀ n, t ≤ n → (State.run prog input zfree n).pc = (END_PC_ADDR : ℤ) →
      ¬ NoFail n prog input zfree := by
  have hb := htr.hasBios
  -- not the return to the BIOS, whose code is 0
  have hra : s.regs .PC ≠ RA0 := by
    intro h
    simp only [step, h, ite_true, Prod.mk.injEq, RvStatus.exit.injEq] at hstep
    exact hcode hstep.1.symm
  obtain ⟨hpc, h17, h10⟩ := exit_ecall hok hinv hra hstep
  obtain ⟨e1, -, r17, r10⟩ := ecall_related P prog htr input zfree s t hrel hpc
  obtain ⟨e3, hhalt⟩ := bios_exit_halt hb e1 (by rw [r17, h17]; rfl)
    (by rw [r10, h10]; exact fun h => hcode (BitVec.eq_of_toNat_eq h))
  intro n hn hend
  by_cases hn3 : t + 1 + 2 < n
  · exact hhalt n hn3
  -- before: the run would stay at the end, but is at the `HALT`
  · exfalso
    have := bios_end hb hend (t + 1 + 2 - n)
    rw [show n + (t + 1 + 2 - n) = t + 1 + 2 by omega, e3] at this
    norm_num [ECALL_HANDLER_ADDR, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, END_PC_ADDR] at this

/-! ## The Run

The run of the machine that ZisK's run simulates: its states, each matched with a step of ZisK's
run (`simulate`), and its free inputs, ZisK's free values at those steps (`simFree`). By induction
on its steps (`simulate_spec`), it has broken, or exited with code 0 with the proof's outputs, or it
goes on, related to ZisK's run at a step at least as far as its own. ZisK's run ends, and stays at
`END_PC_ADDR`, where `P` has no code: so the machine cannot go on forever without breaking.
-/

open Classical in
/-- The states of the machine along its run from `s0`, each with the step of ZisK's run it is
matched with, from `t0`. A step of the machine is matched with the next step of ZisK's run if the
states are related there, with the one after if they are related there (the instructions ZisK
runs in two steps), and with the one after that otherwise (a system call other than the exit,
which ZisK's BIOS handles in two more steps). The step's free input is ZisK's free value at its matched step. -/
noncomputable def simulate (P : RvProgram) (prog : Program) (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ)
    (pick : (n : ℕ) → 0 < n → Fin n) (s0 : RvState) (t0 : ℕ) : ℕ → RvState × ℕ
  | 0 => (s0, t0)
  | k + 1 =>
    let s := simulate P prog input zfree pick s0 t0 k
    let s' := (step RA0 (fiOf zfree s.2) pick s.1).2
    (s', if Related P s' (State.run prog input zfree (s.2 + 1)) then s.2 + 1
      else if Related P s' (State.run prog input zfree (s.2 + 2)) then s.2 + 2 else s.2 + 3)

/-- The free inputs of the machine's run that ZisK's run simulates: at each step, ZisK's free value
at the step it is matched with. -/
noncomputable def simFree (P : RvProgram) (prog : Program) (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ)
    (pick : (n : ℕ) → 0 < n → Fin n) (s0 : RvState) (t0 : ℕ) (k : ℕ) : BitVec 64 :=
  fiOf zfree (simulate P prog input zfree pick s0 t0 k).2

/-- A step of the machine that exits leaves the state as it was. -/
lemma step_exit_eq {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n} {s s' : RvState}
    {c : BitVec 64} (h : step RA0 fi pick s = (.exit c, s')) : s' = s := by
  unfold step at h
  split at h
  · exact (Prod.mk.inj h).2.symm
  · split at h
    · split at h
      · exact (Prod.mk.inj h).2.symm
      · simp at h
    · split at h
      · split at h <;> simp at h
      · simp at h

/-- A state of the machine related to ZisK's at `END_PC_ADDR` breaks: `P` has no code there, and it
is not the return address. -/
lemma breaks_of_end {P : RvProgram} {s : RvState} {z : State} (hrel : Related P s z)
    (hz : z.pc = (END_PC_ADDR : ℤ)) : Breaks P s := by
  have hpc : (s.regs .PC).toNat = END_PC_ADDR := by
    have := hrel.pc
    rw [hz] at this
    exact_mod_cast this
  unfold Breaks
  left
  refine ⟨?_, fun h => ?_⟩
  · cases hc : P.code (s.regs .PC).toNat with
    | none => rfl
    | some w =>
      obtain ⟨hlo, -, -⟩ := P.code_in_rom _ _ hc
      rw [hpc] at hlo
      unfold ROM_ADDR END_PC_ADDR at hlo
      omega
  · rw [h] at hpc
    simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, END_PC_ADDR] at hpc

/-- A run within ZisK's regions until it reaches `END_PC_ADDR` is within them at every step: the
instruction there accesses no memory. -/
lemma inRegionsUntil_of_end {prog : Program} {entry : ℕ} (hb : prog.HasBios entry)
    {input : ℕ → ℕ} {zfree : ℕ → ℕ × ℕ} {n : ℕ}
    (hend : (State.run prog input zfree n).pc = (END_PC_ADDR : ℤ))
    (h : InRegionsUntil prog input zfree n) (m : ℕ) :
    InRegionsUntil prog input zfree m := by
  intro k _
  by_cases hk : k < n
  · exact h k hk
  · obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
    rw [bios_end hb hend j, hb.at_end]
    simp [Instr.accesses, Instr.writes, instr]

variable {p : ℕ}

/-- Every output a run that reaches `END_PC_ADDR` writes, its outputs agreeing with the public
inputs, is the public output: the instruction there writes none. -/
lemma writesOutput_public {prog : Program} {entry : ℕ} (hb : prog.HasBios entry)
    {input : ℕ → ℕ} {zfree : ℕ → ℕ × ℕ} {publics : ℕ → ZMod p} {n : ℕ}
    (hend : (State.run prog input zfree n).pc = (END_PC_ADDR : ℤ))
    (hagree : OutputsAgree n prog input zfree (publicOutput publics)) {k i v : ℕ}
    (hw : WritesOutput prog input zfree k i v) : v = publicOutput publics i := by
  obtain ⟨s, hs, hext, hop, ha, hv⟩ := hw
  by_cases hk : k < n
  · have h := hagree k hk
    rw [hs] at h
    have h2 := (h hext hop).2
    rw [hv, ha] at h2
    exact h2
  · obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
    rw [← hs, bios_end hb hend j, hb.at_end] at hop
    simp [instr, OP_COPYB, OP_PUBOUT] at hop

open Classical in
/-- **The simulated run.** Along the machine's run that ZisK's run simulates, from a state related
to it, each step has broken before, or has exited with code 0 with the public outputs as its
output words, or goes on, related to ZisK's run at a step at least as far as its own. -/
theorem simulate_spec (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n)
    (s0 : RvState) (t0 : ℕ) (hrel0 : Related P s0 (State.run prog input zfree t0))
    (hinv0 : RvInv P s0) (publics : ℕ → ZMod p) (n : ℕ)
    (hend : (State.run prog input zfree n).pc = (END_PC_ADDR : ℤ))
    (hnf : NoFail n prog input zfree) (hagree : OutputsAgree n prog input zfree (publicOutput publics))
    (hreg : ∀ m, InRegionsUntil prog input zfree m) (k : ℕ) :
    let sim := simulate P prog input zfree pick s0 t0
    let r := run RA0 (simFree P prog input zfree pick s0 t0) pick
    (∃ j < k, Breaks P (r j s0).2) ∨
    ((r k s0).1 = .exit 0 ∧ ∀ i < NUM_PUBLIC_OUTPUTS,
      (readBytes (r k s0).2.mem (OUTPUT_ADDR + 8 * i) 8).toNat = publicOutput publics i) ∨
    (r k s0 = (.running, (sim k).1) ∧
      Related P (sim k).1 (State.run prog input zfree (sim k).2) ∧ RvInv P (sim k).1 ∧
      t0 + k ≤ (sim k).2) := by
  intro sim r
  have hb := htr.hasBios
  have hjumps := jumpsUntil_of_run htr hend hnf
  -- from `n` on, ZisK's run is at the end
  have hendT : ∀ T, n ≤ T → (State.run prog input zfree T).pc =
      (END_PC_ADDR : ℤ) := fun T hT => by
    have := bios_end hb hend (T - n)
    rwa [show n + (T - n) = T by omega] at this
  -- ZisK's run never halts: before `n`, it does not fail; from `n` on, it copies 0
  have hnohalt : ∀ T, (prog.at (State.run prog input zfree T).pc).halts = false := by
    intro T
    by_cases hT : T < n
    · exact Bool.eq_false_iff.2 fun h => hnf T hT (.inl h)
    · rw [hendT T (by omega), hb.at_end]
      simp [Instr.halts, instr, OP_COPYB, OP_HALT]
  -- a step of the machine from a running state is `step`, matched as `simulate` says
  have hsucc : ∀ k, sim (k + 1) = ((step RA0 (fiOf zfree (sim k).2) pick (sim k).1).2,
      if Related P (step RA0 (fiOf zfree (sim k).2) pick (sim k).1).2
        (State.run prog input zfree ((sim k).2 + 1)) then (sim k).2 + 1
      else if Related P (step RA0 (fiOf zfree (sim k).2) pick (sim k).1).2
        (State.run prog input zfree ((sim k).2 + 2)) then (sim k).2 + 2
      else (sim k).2 + 3) := fun _ => rfl
  induction k with
  | zero => exact .inr (.inr ⟨rfl, hrel0, hinv0, by simp [sim, simulate]⟩)
  | succ k ih =>
    rcases ih with ⟨j, hj, hbr⟩ | ⟨hex, hout⟩ | ⟨hrun, hrel, hinv, ht⟩
    -- broken before: still
    · exact .inl ⟨j, by omega, hbr⟩
    -- exited: still, the state as it was
    · rcases hx : r k s0 with ⟨st, s⟩
      rw [hx] at hex hout
      dsimp only at hex hout
      subst hex
      have e : r (k + 1) s0 = (.exit 0, s) := by
        simp only [r] at hx ⊢
        rw [run, hx]
      rw [e]
      exact .inr (.inl ⟨rfl, hout⟩)
    -- going on: the next step
    · by_cases hbr : Breaks P (sim k).1
      · exact .inl ⟨k, by omega, by rw [hrun]; exact hbr⟩
      have hr1 : r (k + 1) s0 = step RA0 (fiOf zfree (sim k).2) pick (sim k).1 := by
        simp only [r]
        rw [run]
        simp only [r] at hrun
        rw [hrun]
        rfl
      rcases hst : step RA0 (fiOf zfree (sim k).2) pick (sim k).1 with ⟨st, s'⟩
      rw [hst] at hr1
      cases st with
      -- going on: related one to three steps on
      | running =>
        obtain ⟨d, hd1, hd2, hreld, hinv'⟩ := step_related P prog htr input zfree pick _ s' _
          hrel hinv hbr (hreg _) (hjumps _) (hnohalt _) hst
        rw [hsucc, hst]
        refine .inr (.inr ⟨hr1, ?_, hinv', ?_⟩)
        · dsimp only
          split_ifs with h1 h2
          · exact h1
          · exact h2
          · obtain rfl : d = 3 := by
              by_contra hne
              rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
              · exact h1 hreld
              · exact h2 hreld
            exact hreld
        · dsimp only
          split_ifs <;> omega
      -- failing: ZisK's run would halt, or leave its regions
      | failure =>
        exfalso
        obtain ⟨d, -, h | h⟩ := step_failure P prog htr input zfree pick _ s' _ hrel hinv hbr
          (hjumps _) hst
        · rw [hnohalt] at h
          exact Bool.false_ne_true h
        · exact h (hreg _)
      -- exiting: with code 0, the outputs; with another, ZisK's run could not end
      | exit c =>
        obtain rfl := step_exit_eq hst
        by_cases hc : c = 0
        · subst hc
          obtain ⟨t', -, ⟨kk, -, hw⟩, hout⟩ := step_exit_success P prog htr input zfree pick
            _ _ hrel hinv hbr hst
          refine .inr (.inl ⟨by rw [hr1], fun i hi => ?_⟩)
          rw [hr1]
          obtain ⟨j, -, hwj⟩ := hw i hi
          rw [hout i hi]
          exact writesOutput_public hb hend hagree hwj
        · exfalso
          have htn : (sim k).2 < n := by
            by_contra h
            exact hbr (breaks_of_end hrel (hendT _ (by omega)))
          exact step_exit_error P prog htr input zfree pick _ _ c hc hrel hinv hbr hst n
            (by omega) hend hnf

/-! ## A Run of a Transpilation -/

variable [Fact p.Prime]

/-- **From an accepted proof to a RISC-V run, for any transpilation.** If the verifier accepts a
proof for `prog`, a valid transpilation of the RISC-V program `P`, then on some
input, `P`, run as RISC-V from a start, exits successfully, its output the
proof's public outputs; or it breaks, before, one of the theorem's assumptions on programs. -/
theorem riscv_run_of_translates [Fact (2 ^ 36 < p)] (P : RvProgram) (prog : Program)
    (htr : Translates P prog) (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (hN_max : N ≤ MAX_STEPS)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (hprog : prog.Valid) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ input : ℕ → ℕ, (∀ a, input a < 256) ∧
      ∃ (free : ℕ → BitVec 64) (pick : (n : ℕ) → 0 < n → Fin n) (s0 : RvState) (n : ℕ),
        IsStart (BitVec.ofNat 64 P.entry) RA0 (P.mem0 input) s0 ∧
        (((run RA0 free pick n s0).1 = .exit 0 ∧
          ∀ i < NUM_PUBLIC_OUTPUTS,
            (readBytes (run RA0 free pick n s0).2.mem (OUTPUT_ADDR + 8 * i) 8).toNat =
              publicOutput publics i) ∨
        ∃ k < n, Breaks P (run RA0 free pick k s0).2) := by
  have hb := htr.hasBios
  -- ZisK's run: it ends without failing, its outputs the public ones
  obtain ⟨input, hin, zfree, n, -, hend, -, hnf, hagree, -⟩ :=
    ziskSystem_run N M hN hM hN_max hpM prog hprog publics w accepts
  have hreg := inRegionsUntil_of_end hb hend (inRegionsUntil_of_noFail hnf)
  -- the machine's start, related to ZisK's run once its BIOS has jumped to the program
  let pick : (n : ℕ) → 0 < n → Fin n := fun _ h => ⟨0, h⟩
  obtain ⟨s0, hs0⟩ := start_exists P input
  obtain ⟨t0, hrel0, hinv0⟩ := start_related P prog htr input hin zfree s0 hs0
  refine ⟨input, hin, simFree P prog input zfree pick s0 t0, pick, s0, ?_⟩
  -- `n + 1` steps on, the machine has broken, or exited; or it is related to ZisK's run at the
  -- end, where it breaks
  rcases simulate_spec P prog htr input zfree pick s0 t0 hrel0 hinv0 publics n hend hnf hagree
    hreg (n + 1) with ⟨j, hj, hbr⟩ | ⟨hex, hout⟩ | ⟨hrun, hrel, -, ht⟩
  · exact ⟨n + 1, hs0, .inr ⟨j, hj, hbr⟩⟩
  · exact ⟨n + 1, hs0, .inl ⟨hex, hout⟩⟩
  · refine ⟨n + 2, hs0, .inr ⟨n + 1, by omega, ?_⟩⟩
    rw [hrun]
    have := bios_end hb hend ((simulate P prog input zfree pick s0 t0 (n + 1)).2 - n)
    rw [show n + ((simulate P prog input zfree pick s0 t0 (n + 1)).2 - n) =
      (simulate P prog input zfree pick s0 t0 (n + 1)).2 by omega] at this
    exact breaks_of_end hrel this

/-! ## The Theorem -/

/-- **From an accepted proof to a RISC-V run.** If ZisK's transpiler accepts the bytes of an ELF
file (`elf2rom`) and the verifier accepts a proof for the ZisK program it builds of them, then the
payload it reads of the file is one the proof covers, and on some input the file's RISC-V program
(`ElfPayload.toRv`), run as RISC-V from a start, exits successfully, its output the proof's public
outputs; or it breaks, before, one of the theorem's assumptions on programs. -/
theorem riscv_run [Fact (2 ^ 36 < p)] (file : List (Fin 256)) (prog : Program)
    (h : elf2rom file = .ok prog)
    (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (hN_max : N ≤ MAX_STEPS) (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog (elf2rom_valid h)).system.Witness
      (ZMod p))
    (accepts : (ziskSystem (p := p) N M hN hM prog (elf2rom_valid h)).system.Accepts
      publics w prog.romCommitment) :
    ∃ E : ElfPayload, collectElfPayload file = .ok E ∧ ∃ hE : E.WellFormed,
    ∃ input : ℕ → ℕ, (∀ a, input a < 256) ∧
      ∃ (free : ℕ → BitVec 64) (pick : (n : ℕ) → 0 < n → Fin n) (s0 : RvState) (n : ℕ),
        IsStart (BitVec.ofNat 64 E.entry) RA0 ((E.toRv hE).mem0 input) s0 ∧
        (((run RA0 free pick n s0).1 = .exit 0 ∧
          ∀ i < NUM_PUBLIC_OUTPUTS,
            (readBytes (run RA0 free pick n s0).2.mem (OUTPUT_ADDR + 8 * i) 8).toNat =
              publicOutput publics i) ∨
        ∃ k < n, Breaks (E.toRv hE) (run RA0 free pick k s0).2) := by
  -- the program is the transpilation of the payload the transpiler reads
  obtain ⟨E, hE_read, hE, hfit, rfl⟩ := elf2rom_ok h
  exact ⟨E, hE_read, hE, riscv_run_of_translates (E.toRv hE) (transpileElf E)
    (transpileElf_translates hE hfit) N M hN hM hN_max hpM _ publics w accepts⟩

end Zisk.RiscV

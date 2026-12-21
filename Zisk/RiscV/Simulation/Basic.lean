import Zisk.RiscV.Simulation.Relation
import Zisk.RiscV.Alu.Basic
import Zisk.RiscV.Sail.DecodeReg
import Zisk.RiscV.Sail.Start
import Zisk.RiscV.Sail.Access
import Zisk.RiscV.Sail.Uw
import Zisk.RiscV.Sail.Trap

/-!
# The Simulation, Instruction by Instruction

A step of the RISC-V machine and the steps of ZisK's run on its transpilation, side by side: if
the states are related before, they are after (`Related`), and the machine keeps what it keeps
along a run (`RvInv`). These are the cases of the end-to-end theorem's `step_related`, one
instruction at a time.

The simulation starts once ZisK's BIOS has jumped to the program (`start_related`).

On the RISC-V side, a step is Sail's RISC-V step (`interpret_try_step`): the word at the pc,
decoded by the model (`sail_decode_reg`) and executed by it (`interpret_execute_sailR`). On ZisK's,
it is the transpiled instruction, run by ZisK's machine (`State.step`): one step, or two for the
`.uw` operations and `jalr` with an odd offset, the second at an internal address. The values agree
because ZisK's operations are RISC-V's (`opResult_sailRFun`, `uwResult_eq`), the pcs because ZisK
takes a branch when RISC-V does (`branch_flag`) and jumps where RISC-V does (`jalr_one_target`,
from ZisK's jumps being below `2³²`: `JumpsUntil`), and memory because a load or a store accesses
the same bytes on both sides (`loadN_withFree_eq`, `writeBytes_toNat_eq`).

Each theorem takes a step of the machine with any status, and says which it is (`step_ok`). A step
that cannot fail goes on. A jump to a target `4k + 2` traps (`interpret_try_step_trap_here`), and
one that lands at `TRAP_ADDR` fails, as the machine stops there: ZisK's run then lands where its
program has no instruction (`Translates.holes`), and halts (`halts_of_val`). So these are also the
jumps' cases of `step_failure`.
-/

open PilLean LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

namespace Zisk.RiscV

/-! ## The Bookkeeping of a Step -/

/-- The registers a step needs of the state (`RvState.Ready`). -/
def readyRegs : List Register :=
  [.cur_privilege, .hart_state, .mip, .mie, .pma_regions, .htif_tohost_base, .elp,
    .written_trigger_index, .misa, .mstatus, .mseccfg]

/-- Setting a register a step does not need keeps a state ready. -/
lemma RvState.Ready.set {s : RvState} (h : s.Ready) (r : Register) (v : RegisterType r)
    (hr : r ∉ readyRegs) : (s.set r v).Ready := by
  constructor <;> rw [RvState.set_regs_ne _ _ _ _ (by rintro rfl; exact hr (by decide))]
  exacts [h.priv, h.active, h.mip, h.mie, h.regions, h.htif, h.elp, h.triggers, h.misaM,
    h.misaB, h.mprv, h.pmm]

/-- `endStep` changes no register but the pc, the count of retired instructions and the counter
event written. -/
lemma RvState.endStep_regs (s : RvState) (r : Register)
    (hr : r ∉ [Register.PC, .minstret, .written_event_index]) : s.endStep.regs r = s.regs r := by
  have h1 : r ≠ .PC := by rintro rfl; exact hr (by decide)
  have h2 : r ≠ .minstret := by rintro rfl; exact hr (by decide)
  have h3 : r ≠ .written_event_index := by rintro rfl; exact hr (by decide)
  unfold RvState.endStep
  dsimp only
  rw [RvState.set_regs_ne _ _ _ _ h3]
  split <;> simp only [RvState.set_regs_ne _ _ _ _ h1, RvState.set_regs_ne _ _ _ _ h2]

/-- `endStep` moves the pc to the next pc. -/
lemma RvState.endStep_pc (s : RvState) : s.endStep.regs .PC = s.regs .nextPC := by
  unfold RvState.endStep
  dsimp only
  rw [RvState.set_regs_ne _ _ _ _ (by decide)]
  split
  · rw [RvState.set_regs_ne _ _ _ _ (by decide)]; rfl
  · rfl

/-- `endStep` leaves memory as it was. -/
lemma RvState.endStep_mem (s : RvState) : s.endStep.mem = s.mem := by
  unfold RvState.endStep
  dsimp only
  split <;> rfl

/-- `endStep` leaves the general registers as they were. -/
lemma RvState.endStep_x (s : RvState) (j : ℕ) : s.endStep.x j = s.x j := by
  unfold RvState.endStep
  dsimp only
  rw [RvState.x_set _ _ _ (by decide)]
  split
  · rw [RvState.x_set _ _ _ (by decide), RvState.x_set _ _ _ (by decide)]
  · rw [RvState.x_set _ _ _ (by decide)]

/-- `endStep` keeps a state ready. -/
lemma RvState.Ready.endStep {s : RvState} (h : s.Ready) : s.endStep.Ready := by
  unfold RvState.endStep
  dsimp only
  apply RvState.Ready.set _ _ _ (by decide)
  split
  · exact (h.set _ _ (by decide)).set _ _ (by decide)
  · exact h.set _ _ (by decide)

/-- A step of the machine whose Sail step returns ends in the state Sail's step leaves: it fails if
the pc is at `TRAP_ADDR`, and goes on otherwise. -/
lemma step_ok {ra0 fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n} {s s' S : RvState}
    {st : RvStatus} {b : Bool} (hra : s.regs .PC ≠ ra0)
    (hw : ¬ (s.word = ECALL ∧ s.regs .x17 = SYS_EXIT))
    (h : interpret fi pick (try_step 0 false) s = .ok b S)
    (hstep : step ra0 fi pick s = (st, s')) :
    s' = S ∧ st = if s'.regs .PC = TRAP_ADDR then .failure else .running := by
  unfold step at hstep
  rw [ite_eq_right hra, ite_eq_right hw, h] at hstep
  dsimp only at hstep
  split at hstep <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep <;> simp_all

/-- The status `step_ok` gives, with the pc elsewhere than `TRAP_ADDR`: the step goes on. -/
lemma status_running {st : RvStatus} {x : BitVec 64}
    (hst : st = if x = TRAP_ADDR then .failure else .running) (h : x.toNat ≠ 4) :
    st = .running := by
  rw [hst, ite_eq_right (fun e => h (by rw [e]; rfl))]

/-- The status `step_ok` gives, with the pc at `TRAP_ADDR`: the step fails. -/
lemma status_failure {st : RvStatus} {x : BitVec 64}
    (hst : st = if x = TRAP_ADDR then .failure else .running) (h : x = TRAP_ADDR) :
    st = .failure := by
  rw [hst, ite_eq_left h]

/-- ZisK's run at a state whose pc is where a RISC-V jump fails, at an address `4k + 2` or at
`TRAP_ADDR`, runs the fallback, a `HALT`. -/
lemma halts_of_val {P : RvProgram} {prog : Program} (htr : Translates P prog) {z : State} {a : ℕ}
    (hz : z.pc = a) (ha : a % 4 = 2 ∨ a = TRAP_ADDR.toNat) : (prog.at z.pc).halts = true := by
  rw [hz]
  exact htr.halts_at ha

/-! ## ZisK's Side -/

section

/-- The value of a register operand: `r`, or 0 for `x0`. -/
def regVal (regs : ℕ → ℕ) (r : ℕ) : ℕ := if r = 0 then 0 else regs r

/-- A step of ZisK's run on the transpilation of a register operation (`registerOp`), with an
operation `op` the machine does not run itself: the pc 4 bytes on, memory as it was, and `rd`, if
not `x0`, set to `op` on `rs1` and `rs2`. -/
lemma State.step_registerOp (prog : Program) (f : ℕ × ℕ) (z : State) (w op : ℕ)
    (hext : op ∉ mainOps) (hat : prog.at z.pc = registerOp w op) :
    (State.step prog f z).pc = z.pc + 4 ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs = if rd w = 0 then z.regs else
      Function.update z.regs (rd w)
        (opResult op (regVal z.regs (rs1 w)) (regVal z.regs (rs2 w))) := by
  unfold State.step
  simp only [hat, registerOp, regA, regB, regDst, regVal]
  refine ⟨?_, ?_, ?_⟩
  -- the pc: no jump
  · simp [nextPc, instr]
  -- memory: no store to it
  · split <;> split <;> split <;> simp [instr, Instr.store]
  -- the registers: `rd`, unless `x0`, from `rs1` and `rs2`, each 0 for `x0`
  · split <;> split <;> split <;> simp_all [instr, Instr.storeRegs, Instr.storeValue, Instr.result,
      Instr.srcA, Instr.srcB]

/-- A step of ZisK's run on the transpilation of a branch (`branchOp`), comparing with an
operation `op` whose flag is 0 or 1: the pc to the offset if the flag is 1 (0 for a negated
branch), 4 bytes on otherwise; memory and registers as they were. -/
lemma State.step_branchOp (prog : Program) (f : ℕ × ℕ) (z : State) (w op : ℕ) (neg : Bool)
    (hext : op ∉ mainOps)
    (hflag : opFlag op (regVal z.regs (rs1 w)) (regVal z.regs (rs2 w)) ≤ 1)
    (hat : prog.at z.pc = branchOp w op neg) :
    (State.step prog f z).pc =
      (if (decide (opFlag op (regVal z.regs (rs1 w)) (regVal z.regs (rs2 w)) = 1) != neg) = true
        then z.pc + immB w else z.pc + 4) ∧
    (State.step prog f z).mem = z.mem ∧ (State.step prog f z).regs = z.regs := by
  unfold State.step
  simp only [hat]
  have hx : (instr op (regA (rs1 w)) (regB (rs2 w)) .none 4 (immB w)).external = true ∧
      (instr op (regA (rs1 w)) (regB (rs2 w)) .none (immB w) 4).external = true := by
    simp [instr, hext]
  refine ⟨?_, ?_, ?_⟩
  -- the pc: the offset if the branch is taken, 4 bytes on otherwise
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hflag with h | h <;>
    cases neg <;>
    · simp only [branchOp, nextPc, Instr.flag, hx, ite_true]
      simp only [instr, regA, regB, regVal] at h ⊢
      split_ifs at h ⊢ <;> simp_all [Instr.srcA, Instr.srcB]
  -- memory and registers: no store
  · cases neg <;> simp [branchOp, instr, Instr.store]
  · cases neg <;> simp [branchOp, instr, Instr.storeRegs]

/-- A step of ZisK's run on the transpilation of `jal`: the pc to the offset, memory as it was,
and `rd`, if not `x0`, set to the return address, 4 bytes on. -/
lemma State.step_jal (prog : Program) (f : ℕ × ℕ) (z : State) (w : ℕ)
    (hat : prog.at z.pc = jal w) :
    (State.step prog f z).pc = z.pc + immJ w ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs =
      if rd w = 0 then z.regs else Function.update z.regs (rd w) (z.pc.toNat + 4) := by
  unfold State.step
  simp only [hat, jal, regDst]
  refine ⟨?_, ?_, ?_⟩
  -- the pc: to the offset, as the flag is 1
  · simp [nextPc, instr, Instr.flag, OP_FLAG, mainOps]
  -- memory: no store to it
  · split <;> simp [instr, Instr.store]
  -- the registers: `rd`, unless `x0`, to the return address
  · split <;> simp [instr, Instr.storeRegs, Instr.storeValue]
    congr 1
    omega

/-- A step of ZisK's run on the transpilation of a load (`loadOp`): the pc 4 bytes on, memory as it
was, and `rd`, if not `x0`, set to the operation's result on what it reads, `width` bytes from
`rs1` plus the offset. -/
lemma State.step_loadOp (prog : Program) (f : ℕ × ℕ) (z : State) (w op width : ℕ)
    (hat : prog.at z.pc = loadOp w op width) :
    (State.step prog f z).pc = z.pc + 4 ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs = if rd w = 0 then z.regs else
      Function.update z.regs (rd w) ((loadOp w op width).result (regVal z.regs (rs1 w))
        (loadN (withFree z.mem f.2) (indAddr (regVal z.regs (rs1 w)) (immI w)) width)) := by
  unfold State.step
  simp only [hat]
  refine ⟨?_, ?_, ?_⟩
  -- the pc: no jump
  · simp [nextPc, loadOp, instr]
  -- memory: no store to it
  · simp only [loadOp, regDst]
    split <;> simp [instr, Instr.store]
  -- the registers: `rd`, unless `x0`, from what it reads
  · simp only [loadOp, regA, regDst, regVal]
    split <;> split <;> simp_all [instr, Instr.storeRegs, Instr.storeValue, Instr.srcA, Instr.srcB]

/-- A step of ZisK's run on the transpilation of a store (`storeOp`): the pc 4 bytes on, the
registers as they were, and memory with `rs2`'s low `width` bytes written from `rs1` plus the
offset. -/
lemma State.step_storeOp (prog : Program) (f : ℕ × ℕ) (z : State) (w width : ℕ)
    (hat : prog.at z.pc = storeOp w width) :
    (State.step prog f z).pc = z.pc + 4 ∧
    (State.step prog f z).mem = storeN z.mem (indAddr (regVal z.regs (rs1 w)) (immS w))
      (regVal z.regs (rs2 w)) width ∧
    (State.step prog f z).regs = z.regs := by
  unfold State.step
  simp only [hat]
  refine ⟨?_, ?_, ?_⟩
  · simp [nextPc, storeOp, instr, Instr.flag, OP_COPYB, mainOps]
  · simp only [storeOp, regA, regB, regVal]
    split <;> split <;> simp_all [instr, Instr.store, Instr.storeValue, Instr.result, Instr.srcA,
      Instr.srcB, OP_COPYB, mainOps, OP_FLAG]
  · simp [storeOp, instr, Instr.storeRegs]
end

/-! ## The Register Operations -/

/-- **The simulation of the register operations**. A step of the machine on a word of `P` that
decodes to one of them goes on, and is matched by one step of ZisK's run on its transpilation: the
states stay related, and the machine keeps its invariant. -/
theorem step_related_reg (op : ROp) (hop : op ∈ regOps) (P : RvProgram) (prog : Program)
    (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some (.r op))
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    st = .running ∧ Related s' (State.run prog input zfree (t + 1)) ∧ RvInv P s' := by
  obtain ⟨hlo, hhi, hal⟩ := P.code_in_rom _ _ hcode
  -- the word at the pc is `P`'s
  have hword := hinv.word hcode
  have h51 := decode_reg_opcode hop hdecode
  have hr := hinv.ready
  -- the model's step: the word decodes to `op`, which writes `x rd`
  have hrvc : s.word.extractLsb 1 0 = 0b11#2 := field_eq (by
    rw [hword]; unfold opcode bits at h51; unfold bits; omega)
  have hdec := sail_decode_reg (fi := fiOf zfree t) (pick := pick) op hop s.word
    (hword ▸ hdecode) s.beginStep hr.beginStep.misaM hr.beginStep.misaB
  have hexec := interpret_execute_sailR (fi := fiOf zfree t) (pick := pick) op hop
    (s.word.extractLsb 24 20) (s.word.extractLsb 19 15) (s.word.extractLsb 11 7)
    (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4))
  have hs'' : ∀ (i : ℕ) (v : BitVec 64) (r : Register), ¬ IsXReg r → r ≠ .nextPC →
      r ≠ .minstret_increment →
      ((s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).setX i v).regs r = s.regs r :=
    fun i v r h1 h2 h3 => Eq.trans (RvState.setX_regs _ i v r h1)
      (Eq.trans (RvState.set_regs_ne s.beginStep .nextPC r _ h2) (RvState.beginStep_regs s r h3))
  have htry := interpret_try_step (fi := fiOf zfree t) (pick := pick) s _ hr ⟨hlo, hhi⟩ hal
    hrvc _ hdec hexec ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.active)
    ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.triggers)
  -- our machine's step: not a return to the BIOS, not the exit call
  have hpc4 : (BitVec.addInt (s.regs .PC) 4).toNat = (s.regs .PC).toNat + 4 := by
    unfold ROM_ADDR ROM_SIZE at hhi
    simp [BitVec.addInt]
    omega
  have hra : s.regs .PC ≠ RA0 := by
    intro h; rw [h] at hlo
    simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, ROM_ADDR] at hlo
  have hecall : s.word ≠ ECALL := by
    intro h; rw [h] at hword; subst hword
    simp [ECALL, opcode, bits] at h51
  obtain ⟨hs', hst⟩ := step_ok hra (fun h => hecall h.1) htry hstep
  -- the state the instruction leaves
  have hrd : (s.word.extractLsb 11 7).toNat = rd w := by rw [extractLsb_toNat, hword]; rfl
  have hrs1 : (s.word.extractLsb 19 15).toNat = rs1 w := by rw [extractLsb_toNat, hword]; rfl
  have hrs2 : (s.word.extractLsb 24 20).toNat = rs2 w := by rw [extractLsb_toNat, hword]; rfl
  have ht1x : ∀ j, (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).x j = s.x j := by
    intro j
    rw [RvState.x_set _ _ _ (by decide)]
    exact RvState.x_set _ _ _ (by decide) j
  rw [hrd, hrs1, hrs2, ht1x, ht1x] at hs'
  have hnext := hs'' (rd w) (sailRFun op (s.x (rs1 w)) (s.x (rs2 w)))
  generalize hS : (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).setX (rd w)
    (sailRFun op (s.x (rs1 w)) (s.x (rs2 w))) = s2 at hs' hnext
  subst hs'
  have hnpc : s2.regs .nextPC = BitVec.addInt (s.regs .PC) 4 := by
    rw [← hS, RvState.setX_regs _ _ _ _ (by decide)]
    exact Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
  refine ⟨status_running hst (by
    rw [RvState.endStep_pc, hnpc, hpc4]; unfold ROM_ADDR at hlo; omega), ?_⟩
  have hmem : s2.mem = s.mem := by rw [← hS, RvState.setX_mem]; rfl
  have hready : s2.Ready := by
    rw [← hS]; exact ((hr.beginStep).set _ _ (by decide)).setX _ _
  -- ZisK's step: the transpiled operation
  have hzpc : (State.run prog input zfree t).pc = ((s.regs .PC).toNat : ℤ) := hrel.pc.symm
  have hat : prog.at (State.run prog input zfree t).pc = registerOp w op.zop := by
    obtain ⟨ia, hl⟩ := htr.code _ _ _ hcode hdecode
    rw [hzpc, prog.at_natCast_int]
    exact hl ((s.regs .PC).toNat, registerOp w op.zop)
      (by cases op <;> simp [regOps, opRegOps, opRegWOps] at hop <;> simp [translate])
  have hext : op.zop ∉ mainOps := by
    cases op <;> simp [regOps, opRegOps, opRegWOps] at hop <;> decide
  obtain ⟨hzpc', hzmem, hzregs⟩ := State.step_registerOp prog (zfree t) _ w _ hext hat
  have hrun : State.run prog input zfree (t + 1) =
    State.step prog (zfree t) (State.run prog input zfree t) := rfl
  rw [hrun]
  -- the operands: ZisK's registers are the machine's, and `x0` is 0
  have hval : ∀ r, r < 32 →
      regVal (State.run prog input zfree t).regs r = (s.x r).toNat := by
    intro r hr32
    unfold regVal
    split
    · subst_vars; rfl
    · exact (hrel.regs r (by omega) hr32).symm
  have hrs1 : rs1 w < 32 := Nat.mod_lt _ (by decide)
  have hrs2 : rs2 w < 32 := Nat.mod_lt _ (by decide)
  have hrd : rd w < 32 := Nat.mod_lt _ (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hready.endStep, ?_, ?_⟩⟩
  -- the pc: 4 bytes on
  · rw [RvState.endStep_pc, hnpc, hpc4, hzpc', hzpc]
    omega
  -- the registers: `rd` the operation's value, the same on both sides; the others as they were
  · intro j hj1 hj32
    rw [RvState.endStep_x, ← hS, hzregs]
    by_cases h0 : rd w = 0
    · rw [h0, RvState.setX_zero, ite_eq_left rfl, ht1x]
      exact hrel.regs j hj1 hj32
    · rw [RvState.x_setX _ _ _ _ ⟨by omega, hrd⟩ ⟨hj1, hj32⟩, ite_eq_right h0]
      by_cases hj : j = rd w
      · subst hj
        rw [ite_eq_left rfl, Function.update_self, hval _ hrs1, hval _ hrs2,
          opResult_sailRFun op hop]
      · rw [ite_eq_right hj, Function.update_of_ne hj, ht1x]
        exact hrel.regs j hj1 hj32
  -- memory: as it was
  · intro a ha hsys
    rw [RvState.endStep_mem, hmem, hzmem]
    exact hrel.mem a ha hsys
  -- `mtvec`: as it was
  · rw [RvState.endStep_regs _ _ (by decide), hnext _ (by decide) (by decide) (by decide)]
    exact hinv.mtvec
  -- the ROM: as it was
  · intro a h1 h2
    rw [RvState.endStep_mem, hmem]
    exact hinv.rom a h1 h2

/-! ## The Jumps

`jal` and the branches move the pc by an offset of less than `2 ^ 20` bytes: from the ROM, the
target does not wrap around in RISC-V's 64 bits (`jump_bounds`). A jump to a
target that is not a multiple of 4 traps, so it is no running step; these cases are for the jumps
that are.
-/

/-- A jump by less than `2 ^ 20` bytes from the ROM lands between 0 and `2 ^ 36`. -/
lemma jump_bounds {pc : ℕ} {d : ℤ} (hlo : ROM_ADDR ≤ pc) (hhi : pc + 4 ≤ ROM_ADDR + ROM_SIZE)
    (hd : -2 ^ 20 ≤ d ∧ d < 2 ^ 20) : 0 ≤ (pc : ℤ) + d ∧ (pc : ℤ) + d < 2 ^ 36 := by
  unfold ROM_ADDR at hlo
  unfold ROM_ADDR ROM_SIZE at hhi
  omega

/-- **The simulation of `jal`**. A step of the machine on a word of `P` that decodes to `jal` goes
on, and is matched by one step of ZisK's run on its transpilation: the states stay related, and the
machine keeps its invariant. Or, its target `4k + 2`, it fails, and ZisK's step lands where its
program has no instruction, and the run halts there. -/
theorem step_related_jal (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some .jal)
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    (st = .running ∧ Related s' (State.run prog input zfree (t + 1)) ∧ RvInv P s') ∨
      (st = .failure ∧
        (prog.at (State.run prog input zfree (t + 1)).pc).halts = true) := by
  obtain ⟨hlo, hhi, hal⟩ := P.code_in_rom _ _ hcode
  -- the word at the pc is `P`'s
  have hword := hinv.word hcode
  have h111 := decode_eq_jal hdecode
  have hr := hinv.ready
  -- the target: no wrap-around
  have hJ := sailImmJ_toInt s.word
  rw [hword] at hJ
  have hJr := toInt_bounds (sailImmJ s.word)
  rw [hJ] at hJr
  obtain ⟨hpos, hlt⟩ := jump_bounds hlo hhi hJr
  have htgt := add_sign_extend_toNat (s.regs .PC) (sailImmJ s.word) (by norm_num)
    (by rw [hJ]; exact hpos) (by rw [hJ]; exact hlt.trans (by norm_num))
  rw [hJ] at htgt
  generalize htarget : s.regs .PC + sign_extend (m := 64) (sailImmJ s.word) = target at htgt
  -- the model's step: the word decodes to `jal`
  have hrvc : s.word.extractLsb 1 0 = 0b11#2 := field_eq (by
    rw [hword]; unfold opcode bits at h111; unfold bits; omega)
  have hdec := sail_decode_jal (fi := fiOf zfree t) (pick := pick) s.word (hword ▸ hdecode)
    s.beginStep
  have hTpc : (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).regs .PC = s.regs .PC :=
    (RvState.set_regs_ne _ _ _ _ (by decide)).trans (RvState.beginStep_regs s _ (by decide))
  -- our machine's step: not a return to the BIOS, not the exit call
  have hra : s.regs .PC ≠ RA0 := by
    intro h; rw [h] at hlo
    simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, ROM_ADDR] at hlo
  have hecall : s.word ≠ ECALL := by
    intro h; rw [h] at hword; subst hword
    simp [ECALL, opcode, bits] at h111
  -- ZisK's step: the transpiled jump, to the target
  have hzpc : (State.run prog input zfree t).pc = ((s.regs .PC).toNat : ℤ) := hrel.pc.symm
  have hat : prog.at (State.run prog input zfree t).pc = jal w := by
    obtain ⟨ia, hl⟩ := htr.code _ _ _ hcode hdecode
    rw [hzpc, prog.at_natCast_int]
    exact hl ((s.regs .PC).toNat, jal w) (by simp [translate])
  obtain ⟨hzpc', hzmem, hzregs⟩ := State.step_jal prog (zfree t) _ w hat
  have hrun : State.run prog input zfree (t + 1) =
    State.step prog (zfree t) (State.run prog input zfree t) := rfl
  rw [hrun]
  have hzt : (State.step prog (zfree t) (State.run prog input zfree t)).pc =
      (target.toNat : ℤ) := by
    rw [htgt, hzpc', hzpc, Int.toNat_of_nonneg hpos]
  -- the target is even: a multiple of 4, or `4k + 2`, where `jal` traps and ZisK halts
  have := immJ_even w
  rcases (show target.toNat % 4 = 0 ∨ target.toNat % 4 = 2 by rw [htgt]; omega) with h4 | h4
  swap
  · obtain ⟨S, hS, hpc⟩ := interpret_try_step_trap_here (fi := fiOf zfree t) (pick := pick) s hr
      hinv.mtvec ⟨hlo, hhi⟩ hal hrvc _ hdec
      (interpret_execute_jal_trap _ _ _ (by rw [hTpc, htarget]; exact h4))
    obtain ⟨rfl, hst⟩ := step_ok hra (fun h => hecall h.1) hS hstep
    exact .inr ⟨status_failure hst hpc, halts_of_val htr hzt (.inl h4)⟩
  left
  obtain ⟨h0, h1⟩ := access_low_of_mod_four target h4
  -- `jal` jumps and writes `x rd`
  have hexec := interpret_execute_jal (fi := fiOf zfree t) (pick := pick) (sailImmJ s.word)
    (s.word.extractLsb 11 7) (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4))
    (by rw [hTpc, htarget]; exact h0) (by rw [hTpc, htarget]; exact h1)
  have hTn : (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).regs .nextPC =
      BitVec.addInt (s.regs .PC) 4 :=
    Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
  rw [hTpc, htarget, RvState.set_set, hTn] at hexec
  have hs'' : ∀ (i : ℕ) (v : BitVec 64) (r : Register), ¬ IsXReg r → r ≠ .nextPC →
      r ≠ .minstret_increment → ((s.beginStep.set .nextPC target).setX i v).regs r = s.regs r :=
    fun i v r h1 h2 h3 => Eq.trans (RvState.setX_regs _ i v r h1)
      (Eq.trans (RvState.set_regs_ne s.beginStep .nextPC r _ h2) (RvState.beginStep_regs s r h3))
  have htry := interpret_try_step (fi := fiOf zfree t) (pick := pick) s _ hr
    ⟨hlo, hhi⟩
    hal hrvc _ hdec hexec ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.active)
    ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.triggers)
  -- our machine's step: Sail's
  have hpc4 : (BitVec.addInt (s.regs .PC) 4).toNat = (s.regs .PC).toNat + 4 := by
    unfold ROM_ADDR ROM_SIZE at hhi
    simp [BitVec.addInt]
    omega
  obtain ⟨hs', hst⟩ := step_ok hra (fun h => hecall h.1) htry hstep
  -- the state the instruction leaves
  have hrd : (s.word.extractLsb 11 7).toNat = rd w := by rw [extractLsb_toNat, hword]; rfl
  rw [hrd] at hs'
  have hnext := hs'' (rd w) (BitVec.addInt (s.regs .PC) 4)
  generalize hS : (s.beginStep.set .nextPC target).setX (rd w) (BitVec.addInt (s.regs .PC) 4)
    = s2 at hs' hnext
  subst hs'
  have hnpc : s2.regs .nextPC = target := by
    rw [← hS, RvState.setX_regs _ _ _ _ (by decide)]
    exact Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
  refine ⟨status_running hst (by
    rw [RvState.endStep_pc, hnpc, htgt]; unfold ROM_ADDR at hlo; omega), ?_⟩
  have hmem : s2.mem = s.mem := by rw [← hS, RvState.setX_mem]; rfl
  have hready : s2.Ready := by
    rw [← hS]; exact ((hr.beginStep).set _ _ (by decide)).setX _ _
  have ht1x : ∀ j, (s.beginStep.set .nextPC target).x j = s.x j := by
    intro j
    rw [RvState.x_set _ _ _ (by decide)]
    exact RvState.x_set _ _ _ (by decide) j
  have hrdl : rd w < 32 := Nat.mod_lt _ (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hready.endStep, ?_, ?_⟩⟩
  -- the pc: the target
  · rw [RvState.endStep_pc, hnpc, hzt]
  -- the registers: `rd` the return address, the others as they were
  · intro j hj1 hj32
    rw [RvState.endStep_x, ← hS, hzregs]
    by_cases h0 : rd w = 0
    · rw [h0, RvState.setX_zero, ite_eq_left rfl, ht1x]
      exact hrel.regs j hj1 hj32
    · rw [RvState.x_setX _ _ _ _ ⟨Nat.one_le_iff_ne_zero.2 h0, hrdl⟩ ⟨hj1, hj32⟩, ite_eq_right h0]
      by_cases hj : j = rd w
      · subst hj
        rw [ite_eq_left rfl, Function.update_self, hpc4, ← hrel.pc, Int.toNat_natCast]
      · rw [ite_eq_right hj, Function.update_of_ne hj, ht1x]
        exact hrel.regs j hj1 hj32
  -- memory: as it was
  · intro a ha hsys
    rw [RvState.endStep_mem, hmem, hzmem]
    exact hrel.mem a ha hsys
  -- `mtvec`: as it was
  · rw [RvState.endStep_regs _ _ (by decide), hnext _ (by decide) (by decide) (by decide)]
    exact hinv.mtvec
  -- the ROM: as it was
  · intro a h1 h2
    rw [RvState.endStep_mem, hmem]
    exact hinv.rom a h1 h2

/-- **The simulation of the branches**. A step of the machine on a word of `P` that decodes to a
branch goes on, and is matched by one step of ZisK's run on its transpilation: the states stay
related, and the machine keeps its invariant. Or, taken to a target `4k + 2`, it fails, and ZisK's
step lands where its program has no instruction, and the run halts there. -/
theorem step_related_branch (op : BOp) (P : RvProgram) (prog : Program)
    (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some (.branch op))
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    (st = .running ∧ Related s' (State.run prog input zfree (t + 1)) ∧ RvInv P s') ∨
      (st = .failure ∧
        (prog.at (State.run prog input zfree (t + 1)).pc).halts = true) := by
  obtain ⟨hlo, hhi, hal⟩ := P.code_in_rom _ _ hcode
  -- the word at the pc is `P`'s
  have hword := hinv.word hcode
  have h99 := (decode_eq_branch hdecode).1
  have hr := hinv.ready
  have hrs1 : (s.word.extractLsb 19 15).toNat = rs1 w := by rw [extractLsb_toNat, hword]; rfl
  have hrs2 : (s.word.extractLsb 24 20).toNat = rs2 w := by rw [extractLsb_toNat, hword]; rfl
  -- the target: no wrap-around
  have hB := sailImmB_toInt s.word
  rw [hword] at hB
  have hBr := toInt_bounds (sailImmB s.word)
  rw [hB] at hBr
  obtain ⟨hpos, hlt⟩ := jump_bounds hlo hhi
    ⟨le_trans (by norm_num) hBr.1, hBr.2.trans (by norm_num)⟩
  have htgt := add_sign_extend_toNat (s.regs .PC) (sailImmB s.word) (by norm_num)
    (by rw [hB]; exact hpos) (by rw [hB]; exact hlt.trans (by norm_num))
  rw [hB] at htgt
  generalize htarget : s.regs .PC + sign_extend (m := 64) (sailImmB s.word) = target at htgt
  -- the model's step: the word decodes to the branch
  have hrvc : s.word.extractLsb 1 0 = 0b11#2 := field_eq (by
    rw [hword]; unfold opcode bits at h99; unfold bits; omega)
  have hdec := sail_decode_branch (fi := fiOf zfree t) (pick := pick) op s.word
    (hword ▸ hdecode) s.beginStep
  have hTpc : (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).regs .PC = s.regs .PC :=
    (RvState.set_regs_ne _ _ _ _ (by decide)).trans (RvState.beginStep_regs s _ (by decide))
  have ht1x : ∀ (v : BitVec 64) j, (s.beginStep.set .nextPC v).x j = s.x j := by
    intro v j
    rw [RvState.x_set _ _ _ (by decide)]
    exact RvState.x_set _ _ _ (by decide) j
  -- our machine's step: not a return to the BIOS, not the exit call
  have hra : s.regs .PC ≠ RA0 := by
    intro h; rw [h] at hlo
    simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, ROM_ADDR] at hlo
  have hecall : s.word ≠ ECALL := by
    intro h; rw [h] at hword; subst hword
    simp [ECALL, opcode, bits] at h99
  -- ZisK's step: the transpiled branch
  have hzpc : (State.run prog input zfree t).pc = ((s.regs .PC).toNat : ℤ) := hrel.pc.symm
  have hat : prog.at (State.run prog input zfree t).pc =
      branchOp w op.zop.1 op.zop.2 := by
    obtain ⟨ia, hl⟩ := htr.code _ _ _ hcode hdecode
    rw [hzpc, prog.at_natCast_int]
    exact hl ((s.regs .PC).toNat, branchOp w op.zop.1 op.zop.2) (by simp [translate])
  have hext : op.zop.1 ∉ mainOps := by cases op <;> decide
  -- the operands: ZisK's registers are the machine's, and `x0` is 0
  have hval : ∀ r, r < 32 →
      regVal (State.run prog input zfree t).regs r = (s.x r).toNat := by
    intro r hr32
    unfold regVal
    split
    · subst_vars; rfl
    · exact (hrel.regs r (by omega) hr32).symm
  have hval1 := hval (rs1 w) (Nat.mod_lt _ (by decide))
  have hval2 := hval (rs2 w) (Nat.mod_lt _ (by decide))
  have hflag := branch_flag op (s.x (rs1 w)) (s.x (rs2 w))
  rw [← hval1, ← hval2] at hflag
  obtain ⟨hzpc', hzmem, hzregs⟩ := State.step_branchOp prog (zfree t) _ w _ _ hext hflag.1 hat
  rw [hflag.2, hzpc] at hzpc'
  have hrun : State.run prog input zfree (t + 1) =
    State.step prog (zfree t) (State.run prog input zfree t) := rfl
  rw [hrun]
  -- the target is even: a multiple of 4, or `4k + 2`, where a branch taken traps and ZisK halts
  have := immB_even w
  by_cases htrap : btaken op.sail (s.x (rs1 w)) (s.x (rs2 w)) = true ∧ target.toNat % 4 = 2
  · obtain ⟨hb, h⟩ := htrap
    obtain ⟨S, hS, hpc⟩ := interpret_try_step_trap_here (fi := fiOf zfree t) (pick := pick) s hr
      hinv.mtvec ⟨hlo, hhi⟩ hal hrvc _ hdec
      (interpret_execute_btype_trap _ _ _ _ _ (by rw [ht1x, ht1x, hrs1, hrs2]; exact hb)
        (by rw [hTpc, htarget]; exact h))
    obtain ⟨rfl, hst⟩ := step_ok hra (fun h => hecall h.1) hS hstep
    refine .inr ⟨status_failure hst hpc, halts_of_val htr ?_ (.inl h)⟩
    rw [hzpc', ite_eq_left hb, htgt, Int.toNat_of_nonneg hpos]
  left
  have h4 : btaken op.sail (s.x (rs1 w)) (s.x (rs2 w)) = true → target.toNat % 4 = 0 := by
    intro hb
    rcases (show target.toNat % 4 = 0 ∨ target.toNat % 4 = 2 by rw [htgt]; omega) with h | h
    · exact h
    · exact absurd ⟨hb, h⟩ htrap
  -- the branch moves the next pc if taken
  have hexec := interpret_execute_btype (fi := fiOf zfree t) (pick := pick) (sailImmB s.word)
    (s.word.extractLsb 24 20) (s.word.extractLsb 19 15) op.sail
    (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4))
    (by
      rw [ht1x, ht1x, hrs1, hrs2, hTpc, htarget]
      intro hb
      exact access_low_of_mod_four target (h4 hb))
  rw [ht1x, ht1x, hrs1, hrs2, hTpc, htarget] at hexec
  -- the next pc: the target if the branch is taken, 4 bytes on otherwise
  generalize hb : btaken op.sail (s.x (rs1 w)) (s.x (rs2 w)) = b at hexec h4 hzpc'
  have hS : (if b = true then (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).set
        .nextPC target else s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)) =
      s.beginStep.set .nextPC (if b then target else BitVec.addInt (s.regs .PC) 4) := by
    cases b
    · rfl
    · exact RvState.set_set _ _ _ _
  rw [hS] at hexec
  generalize hnpc : (if b then target else BitVec.addInt (s.regs .PC) 4) = npc at hexec
  have hs'' : ∀ (r : Register), r ≠ .nextPC → r ≠ .minstret_increment →
      (s.beginStep.set .nextPC npc).regs r = s.regs r :=
    fun r h2 h3 => Eq.trans (RvState.set_regs_ne s.beginStep .nextPC r _ h2)
      (RvState.beginStep_regs s r h3)
  have htry := interpret_try_step (fi := fiOf zfree t) (pick := pick) s _ hr ⟨hlo, hhi⟩
    hal hrvc _ hdec hexec ((hs'' _ (by decide) (by decide)).trans hr.active)
    ((hs'' _ (by decide) (by decide)).trans hr.triggers)
  -- our machine's step: Sail's
  have hpc4 : (BitVec.addInt (s.regs .PC) 4).toNat = (s.regs .PC).toNat + 4 := by
    unfold ROM_ADDR ROM_SIZE at hhi
    simp [BitVec.addInt]
    omega
  obtain ⟨hs', hst⟩ := step_ok hra (fun h => hecall h.1) htry hstep
  subst hs'
  have hn : (s.beginStep.set .nextPC npc).regs .nextPC = npc :=
    Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
  refine ⟨status_running hst (by
    rw [RvState.endStep_pc, hn, ← hnpc]
    unfold ROM_ADDR at hlo
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hpc4]; omega
    · simp only [↓reduceIte]; rw [htgt]; omega), ?_⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨((hr.beginStep).set _ _ (by decide)).endStep, ?_, ?_⟩⟩
  -- the pc: the target if the branch is taken, 4 bytes on otherwise
  · rw [RvState.endStep_pc, hn, hzpc', ← hnpc]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpc4]
      omega
    · simp only [↓reduceIte]
      rw [htgt, Int.toNat_of_nonneg hpos]
  -- the registers: as they were
  · intro j hj1 hj32
    rw [RvState.endStep_x, ht1x, hzregs]
    exact hrel.regs j hj1 hj32
  -- memory: as it was
  · intro a ha hsys
    rw [RvState.endStep_mem, hzmem]
    exact hrel.mem a ha hsys
  -- `mtvec`: as it was
  · rw [RvState.endStep_regs _ _ (by decide), hs'' _ (by decide) (by decide)]
    exact hinv.mtvec
  -- the ROM: as it was
  · intro a h1 h2
    rw [RvState.endStep_mem]
    exact hinv.rom a h1 h2

/-! ## The `.uw` Operations

ZisK makes two steps of `add.uw` and `shNadd.uw`: the first writes `rs1`'s low 32 bits to a scratch
register beyond RISC-V's (`SCRATCH_REG`) and jumps to an internal address, which the second, the
operation itself, leaves for `pc + 4`: the jumps add up.
-/

/-- The second step of a `.uw` operation: `add.uw` adds `rs2` to the scratch register,
`shNadd.uw` shifts the scratch register and adds `rs2`. -/
def ROp.uwSecond (op : ROp) (w : ℕ) (j : ℤ) : Instr :=
  if op = .addUw then addScratch w j else shAddScratch w op.zop j

/-- The value of a `.uw` operation's second step, from `rs2` and the scratch register. -/
def ROp.uwResult (op : ROp) (x2 z : ℕ) : ℕ :=
  if op = .addUw then opResult OP_ADD x2 z else opResult op.zop z x2

/-- The transpilation of a `.uw` operation: the zero-extension of `rs1`, then its second step. -/
lemma translate_uw {op : ROp} (hop : op ∈ uwOps) (w pc ia : ℕ) :
    translate w pc ia (.r op) = twoSteps pc ia (zextRs1 w) (op.uwSecond w) := by
  cases op <;> simp [uwOps] at hop <;> rfl

/-- A step of ZisK's run on the first step of a `.uw` operation: the pc by the jump, memory as it
was, and the scratch register set to the low 32 bits of `rs1`. -/
lemma State.step_zextRs1 (prog : Program) (f : ℕ × ℕ) (z : State) (w : ℕ) (j : ℤ)
    (hat : prog.at z.pc = zextRs1 w j) :
    (State.step prog f z).pc = z.pc + j ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs = Function.update z.regs SCRATCH_REG
      (opResult OP_AND (regVal z.regs (rs1 w)) 0xFFFFFFFF) := by
  unfold State.step
  simp only [hat, zextRs1, regA, regVal]
  refine ⟨?_, ?_, ?_⟩
  -- the pc: no jump but the one to the second step
  · simp [nextPc, instr]
  -- memory: no store to it
  · split <;> simp [instr, Instr.store]
  -- the registers: the scratch register
  · split <;> simp_all [instr, Instr.storeRegs, Instr.storeValue, Instr.result, Instr.srcA,
      Instr.srcB, mainOps, OP_AND, OP_FLAG, OP_COPYB, OP_FCALL_PARAM, OP_FCALL, OP_FCALL_GET,
      OP_HALT]

/-- A step of ZisK's run on the second step of a `.uw` operation: the pc by the jump, memory as it
was, and `rd`, if not `x0`, set to the operation's value. -/
lemma State.step_uwSecond (prog : Program) (f : ℕ × ℕ) (z : State) {op : ROp}
    (hop : op ∈ uwOps) (w : ℕ) (j : ℤ) (hat : prog.at z.pc = op.uwSecond w j) :
    (State.step prog f z).pc = z.pc + j ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs = if rd w = 0 then z.regs else
      Function.update z.regs (rd w) (op.uwResult (regVal z.regs (rs2 w)) (z.regs SCRATCH_REG)) := by
  unfold State.step
  cases op <;> simp [uwOps] at hop <;>
    simp only [hat, ROp.uwSecond, ROp.uwResult, addScratch, shAddScratch, regA, regB, regDst,
      regVal, ROp.zop, reduceCtorEq, ↓reduceIte] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    first
    | (simp [nextPc, instr]; done)
    | (split <;> split <;> simp [instr, Instr.store]; done)
    | (split <;> split <;> simp_all [instr, Instr.storeRegs, Instr.storeValue, Instr.result,
        Instr.srcA, Instr.srcB, mainOps, OP_ADD, OP_SH1ADD, OP_SH2ADD, OP_SH3ADD, OP_FLAG,
        OP_COPYB, OP_FCALL_PARAM, OP_FCALL, OP_FCALL_GET, OP_HALT, SCRATCH_REG])

/-- The value of a `.uw` operation: ZisK's two steps compute RISC-V's. -/
lemma uwResult_eq {op : ROp} (hop : op ∈ uwOps) (x1 x2 : BitVec 64) :
    op.uwResult x2.toNat (opResult OP_AND x1.toNat 0xFFFFFFFF) =
      (SailRV64.zba_rtypeuw x2 x1 op.uwShamt).toNat := by
  -- the scratch register: `rs1` zero-extended from 32 bits
  have hz : opResult OP_AND x1.toNat 0xFFFFFFFF =
      (zero_extend (m := 64) (Sail.BitVec.extractLsb x1 31 0)).toNat := by
    have := opResult_rtype .AND x1 0xFFFFFFFF#64
    simp only [ofRop, ROp.zop] at this
    rw [show (0xFFFFFFFF : ℕ) = (0xFFFFFFFF#64).toNat from rfl, this]
    congr 1
    simp only [SailRV64.rtype, zero_extend, Sail.BitVec.extractLsb, Sail.BitVec.zeroExtend]
    bv_decide
  rw [hz]
  simp only [SailRV64.zba_rtypeuw]
  generalize zero_extend (m := 64) (Sail.BitVec.extractLsb x1 31 0) = Z
  -- the second step: an addition, or a shift and an addition
  cases op <;> simp [uwOps] at hop <;> simp only [ROp.uwResult, ROp.uwShamt, ROp.zop,
    reduceCtorEq, ↓reduceIte]
  · have := opResult_rtype .ADD x2 Z
    simp only [ofRop, ROp.zop] at this
    rw [this]
    congr 1
    simp only [SailRV64.rtype, Sail.shift_bits_left]
    bv_decide
  · exact opResult_sh1add Z x2
  · exact opResult_sh2add Z x2
  · exact opResult_sh3add Z x2

/-- **The simulation of the `.uw` operations**. A step of the machine on a word of `P` that decodes
to one of them goes on, and is matched by two steps of ZisK's run on its transpilation: the states
stay related, and the machine keeps its invariant. -/
theorem step_related_uw (op : ROp) (hop : op ∈ uwOps) (P : RvProgram) (prog : Program)
    (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some (.r op))
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    st = .running ∧ Related s' (State.run prog input zfree (t + 2)) ∧ RvInv P s' := by
  obtain ⟨hlo, hhi, hal⟩ := P.code_in_rom _ _ hcode
  -- the word at the pc is `P`'s
  have hword := hinv.word hcode
  have h59 := (decode_eq_uw hop hdecode).1
  have hr := hinv.ready
  -- the model's step: the word decodes to `op`, which writes `x rd`
  have hrvc : s.word.extractLsb 1 0 = 0b11#2 := field_eq (by
    rw [hword]; unfold opcode bits at h59; unfold bits; omega)
  have hdec := sail_decode_uw (fi := fiOf zfree t) (pick := pick) op hop s.word
    (hword ▸ hdecode) s.beginStep hr.beginStep.misaB
  have hexec := interpret_execute_uw (fi := fiOf zfree t) (pick := pick) op.uwShamt
    (s.word.extractLsb 24 20) (s.word.extractLsb 19 15) (s.word.extractLsb 11 7)
    (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4))
  have hs'' : ∀ (i : ℕ) (v : BitVec 64) (r : Register), ¬ IsXReg r → r ≠ .nextPC →
      r ≠ .minstret_increment →
      ((s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).setX i v).regs r = s.regs r :=
    fun i v r h1 h2 h3 => Eq.trans (RvState.setX_regs _ i v r h1)
      (Eq.trans (RvState.set_regs_ne s.beginStep .nextPC r _ h2) (RvState.beginStep_regs s r h3))
  have htry := interpret_try_step (fi := fiOf zfree t) (pick := pick) s _ hr ⟨hlo, hhi⟩ hal
    hrvc _ hdec hexec ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.active)
    ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.triggers)
  -- our machine's step: not a return to the BIOS, not the exit call
  have hpc4 : (BitVec.addInt (s.regs .PC) 4).toNat = (s.regs .PC).toNat + 4 := by
    unfold ROM_ADDR ROM_SIZE at hhi
    simp [BitVec.addInt]
    omega
  have hra : s.regs .PC ≠ RA0 := by
    intro h; rw [h] at hlo
    simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, ROM_ADDR] at hlo
  have hecall : s.word ≠ ECALL := by
    intro h; rw [h] at hword; subst hword
    simp [ECALL, opcode, bits] at h59
  obtain ⟨hs', hst⟩ := step_ok hra (fun h => hecall h.1) htry hstep
  -- the state the instruction leaves
  have hrd : (s.word.extractLsb 11 7).toNat = rd w := by rw [extractLsb_toNat, hword]; rfl
  have hrs1 : (s.word.extractLsb 19 15).toNat = rs1 w := by rw [extractLsb_toNat, hword]; rfl
  have hrs2 : (s.word.extractLsb 24 20).toNat = rs2 w := by rw [extractLsb_toNat, hword]; rfl
  have ht1x : ∀ j, (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).x j = s.x j := by
    intro j
    rw [RvState.x_set _ _ _ (by decide)]
    exact RvState.x_set _ _ _ (by decide) j
  rw [hrd, hrs1, hrs2, ht1x, ht1x] at hs'
  have hnext := hs'' (rd w) (SailRV64.zba_rtypeuw (s.x (rs2 w)) (s.x (rs1 w)) op.uwShamt)
  generalize hS : (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).setX (rd w)
    (SailRV64.zba_rtypeuw (s.x (rs2 w)) (s.x (rs1 w)) op.uwShamt) = s2 at hs' hnext
  subst hs'
  have hnpc : s2.regs .nextPC = BitVec.addInt (s.regs .PC) 4 := by
    rw [← hS, RvState.setX_regs _ _ _ _ (by decide)]
    exact Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
  refine ⟨status_running hst (by
    rw [RvState.endStep_pc, hnpc, hpc4]; unfold ROM_ADDR at hlo; omega), ?_⟩
  have hmem : s2.mem = s.mem := by rw [← hS, RvState.setX_mem]; rfl
  have hready : s2.Ready := by
    rw [← hS]; exact ((hr.beginStep).set _ _ (by decide)).setX _ _
  -- ZisK's two steps: the zero-extension of `rs1`, at the pc, then the operation, at an internal
  -- address
  have hzpc : (State.run prog input zfree t).pc = ((s.regs .PC).toNat : ℤ) := hrel.pc.symm
  obtain ⟨ia, hl⟩ := htr.code _ _ _ hcode hdecode
  rw [translate_uw hop] at hl
  have hl1 := hl _ (List.mem_cons_self ..)
  have hl2 := hl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  dsimp only at hl1 hl2
  have hat1 : prog.at (State.run prog input zfree t).pc =
      zextRs1 w ((ia : ℤ) - (s.regs .PC).toNat) := by
    rw [hzpc, prog.at_natCast_int]; exact hl1
  obtain ⟨hz1pc, hz1mem, hz1regs⟩ := State.step_zextRs1 prog (zfree t) _ w _ hat1
  generalize hz1 : State.step prog (zfree t) (State.run prog input zfree t) = z1
    at hz1pc hz1mem hz1regs
  have hz1pc' : z1.pc = (ia : ℤ) := by rw [hz1pc, hzpc]; ring
  have hat2 : prog.at z1.pc = op.uwSecond w ((s.regs .PC).toNat + 4 - ia) := by
    rw [hz1pc', prog.at_natCast_int]; exact hl2
  obtain ⟨hz2pc, hz2mem, hz2regs⟩ := State.step_uwSecond prog (zfree (t + 1)) z1 hop w _ hat2
  have hrun : State.run prog input zfree (t + 2) =
      State.step prog (zfree (t + 1)) z1 := by
    rw [← hz1]; rfl
  rw [hrun]
  -- the operands: ZisK's registers are the machine's, and `x0` is 0
  have hval : ∀ r, r < 32 →
      regVal (State.run prog input zfree t).regs r = (s.x r).toNat := by
    intro r hr32
    unfold regVal
    split
    · subst_vars; rfl
    · exact (hrel.regs r (by omega) hr32).symm
  have hrs1 : rs1 w < 32 := Nat.mod_lt _ (by decide)
  have hrs2 : rs2 w < 32 := Nat.mod_lt _ (by decide)
  have hrd : rd w < 32 := Nat.mod_lt _ (by decide)
  have hval1 : ∀ r, r < 32 → regVal z1.regs r = (s.x r).toNat := by
    intro r hr32
    rw [← hval r hr32, hz1regs]
    unfold regVal
    split
    · rfl
    · exact Function.update_of_ne (by unfold SCRATCH_REG; omega) _ _
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hready.endStep, ?_, ?_⟩⟩
  -- the pc: 4 bytes on
  · rw [RvState.endStep_pc, hnpc, hpc4, hz2pc, hz1pc']
    omega
  -- the registers: `rd` the operation's value, the same on both sides; the others as they were
  · intro j hj1 hj32
    rw [RvState.endStep_x, ← hS, hz2regs]
    have hj : (State.run prog input zfree t).regs j = z1.regs j := by
      rw [hz1regs, Function.update_of_ne (by unfold SCRATCH_REG; omega)]
    by_cases h0 : rd w = 0
    · rw [h0, RvState.setX_zero, ite_eq_left rfl, ht1x, ← hj]
      exact hrel.regs j hj1 hj32
    · rw [RvState.x_setX _ _ _ _ ⟨by omega, hrd⟩ ⟨hj1, hj32⟩, ite_eq_right h0]
      by_cases hjr : j = rd w
      · subst hjr
        rw [ite_eq_left rfl, Function.update_self, hval1 _ hrs2, hz1regs, Function.update_self,
          hval _ hrs1, uwResult_eq hop]
      · rw [ite_eq_right hjr, Function.update_of_ne hjr, ht1x, ← hj]
        exact hrel.regs j hj1 hj32
  -- memory: as it was
  · intro a ha hsys
    rw [RvState.endStep_mem, hmem, hz2mem, hz1mem]
    exact hrel.mem a ha hsys
  -- `mtvec`: as it was
  · rw [RvState.endStep_regs _ _ (by decide), hnext _ (by decide) (by decide) (by decide)]
    exact hinv.mtvec
  -- the ROM: as it was
  · intro a h1 h2
    rw [RvState.endStep_mem, hmem]
    exact hinv.rom a h1 h2

/-! ## `jalr`

`jalr` jumps to `rs1` plus an offset, bit 0 cleared, modulo `2⁶⁴` (`jalrTarget`). ZisK takes one
step for an even offset: it clears bit 0 of `rs1`, cuts it to 32 bits, and adds the offset. For an odd offset, it takes two: the sum, then its bit 0 cleared, cut to 32 bits.
-/

/-- The target of `jalr` from the value `x` of `rs1`, for the word `w`: `rs1` plus the offset,
modulo `2⁶⁴`, bit 0 cleared. -/
def jalrTarget (x : BitVec 64) (w : ℕ) : ℕ := u64 (x.toNat + immI w) / 2 * 2

/-- A step of ZisK's run on `jalr`'s one step, for an even offset: the pc to `rs1`, bit 0 cleared,
cut to 32 bits, plus the offset; memory as it was; `rd`, if not `x0`, set to the return address,
4 bytes on; and the result `rs1`, bit 0 cleared. -/
lemma State.step_jalrOne (prog : Program) (f : ℕ × ℕ) (z : State) (w : ℕ)
    (hat : prog.at z.pc = instr OP_AND (.imm JALR_MASK) (regB (rs1 w)) (regDst (rd w)) (immI w) 4
      (setPc := true) (storePc := true)) :
    (State.step prog f z).pc =
      ((opResult OP_AND JALR_MASK (regVal z.regs (rs1 w)) % 2 ^ 32 : ℕ) : ℤ) + immI w ∧
    (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs =
      (if rd w = 0 then z.regs else Function.update z.regs (rd w) (z.pc.toNat + 4)) ∧
    (State.step prog f z).c = opResult OP_AND JALR_MASK (regVal z.regs (rs1 w)) := by
  unfold State.step
  simp only [hat, regB, regDst, regVal]
  refine ⟨?_, ?_, ?_, ?_⟩
  -- the pc: to the target, as `AND` sets no flag
  · split <;> split <;> simp [nextPc, instr, Instr.flag, Instr.result, Instr.srcA, Instr.srcB,
      opFlag_14, mainOps, OP_AND, OP_FLAG, OP_COPYB, OP_FCALL_PARAM, OP_FCALL, OP_FCALL_GET,
      OP_HALT]
  -- memory: no store to it
  · split <;> split <;> simp [instr, Instr.store]
  -- the registers: `rd`, unless `x0`, to the return address
  · split <;> split <;> simp [instr, Instr.storeRegs, Instr.storeValue]
    all_goals (congr 1; omega)
  -- the result: `rs1` with bit 0 cleared
  · by_cases h0 : rs1 w = 0 <;> simp [h0, instr, Instr.result, Instr.srcA, Instr.srcB, mainOps,
      OP_AND, OP_FLAG, OP_COPYB, OP_FCALL_PARAM, OP_FCALL, OP_FCALL_GET, OP_HALT]

/-- A step of ZisK's run on `jalr`'s first step, for an odd offset: the pc by the jump, memory and
registers as they were, and the result `rs1` plus the offset. -/
lemma State.step_jalrFirst (prog : Program) (f : ℕ × ℕ) (z : State) (w : ℕ) (j : ℤ)
    (hat : prog.at z.pc = instr OP_ADD (.imm (u64 (immI w))) (regB (rs1 w)) .none j j) :
    (State.step prog f z).pc = z.pc + j ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs = z.regs ∧
    (State.step prog f z).c = opResult OP_ADD (u64 (immI w)) (regVal z.regs (rs1 w)) := by
  unfold State.step
  simp only [hat, regB, regVal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nextPc, instr]
  · split <;> simp [instr, Instr.store]
  · split <;> simp [instr, Instr.storeRegs]
  · split <;> simp_all [instr, Instr.result, Instr.srcA, Instr.srcB, mainOps, OP_ADD, OP_FLAG,
      OP_COPYB, OP_FCALL_PARAM, OP_FCALL, OP_FCALL_GET, OP_HALT]

/-- A step of ZisK's run on `jalr`'s second step: the pc to the last result, bit 0 cleared, cut to
32 bits; memory as it was; `rd`, if not `x0`, set to the return address, the jump on; and the
result the last one, bit 0 cleared. -/
lemma State.step_jalrSecond (prog : Program) (f : ℕ × ℕ) (z : State) (w : ℕ) (j : ℤ)
    (hat : prog.at z.pc = instr OP_AND (.imm JALR_MASK) .lastC (regDst (rd w)) 0 j (setPc := true)
      (storePc := true)) :
    (State.step prog f z).pc = ((opResult OP_AND JALR_MASK z.c % 2 ^ 32 : ℕ) : ℤ) ∧
    (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs =
      (if rd w = 0 then z.regs else Function.update z.regs (rd w) ((z.pc.toNat : ℤ) + j).toNat) ∧
    (State.step prog f z).c = opResult OP_AND JALR_MASK z.c := by
  unfold State.step
  simp only [hat, regDst]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nextPc, instr, Instr.flag, Instr.result, Instr.srcA, Instr.srcB, opFlag_14, mainOps,
      OP_AND, OP_FLAG, OP_COPYB, OP_FCALL_PARAM, OP_FCALL, OP_FCALL_GET, OP_HALT]
  · split <;> simp [instr, Instr.store]
  · split <;> simp [instr, Instr.storeRegs, Instr.storeValue]
  · simp [instr, Instr.result, Instr.srcA, Instr.srcB, mainOps, OP_AND, OP_FLAG, OP_COPYB,
      OP_FCALL_PARAM, OP_FCALL, OP_FCALL_GET, OP_HALT]

/-- The model's sum of a value and a sign-extended offset: the sum modulo `2⁶⁴`. -/
lemma add_sign_extend_u64 {n : ℕ} (x : BitVec 64) (y : BitVec n) (hn : n ≤ 64) :
    (x + sign_extend (m := 64) y).toNat = u64 (x.toNat + y.toInt) := by
  have he : (sign_extend (m := 64) y).toInt = y.toInt := by
    simp only [sign_extend, Sail.BitVec.signExtend]
    exact BitVec.toInt_signExtend_of_le hn
  have hc := BitVec.toInt_eq_toNat_cond (sign_extend (m := 64) y)
  have hlt := (sign_extend (m := 64) y).isLt
  have hx := x.isLt
  rw [BitVec.toNat_add]
  unfold u64
  split_ifs at hc <;> omega

/-- ZisK's target of `jalr`'s one step, for an even offset: `rs1` with bit 0 cleared, plus the
offset, as integers. It is RISC-V's when `rs1` with bit 0 cleared is below `2³²`, so that ZisK's cut
to 32 bits changes nothing, and the sum is not below 0. -/
lemma jalr_one_target (X : ℕ) (d : ℤ) (hd : -2 ^ 11 ≤ d ∧ d < 2 ^ 11) (heven : d % 2 = 0)
    (hX : X / 2 * 2 < 2 ^ 32) (hpos : 0 ≤ ((X / 2 * 2 : ℕ) : ℤ) + d) :
    ((X / 2 * 2 : ℕ) : ℤ) + d = ((u64 (X + d) / 2 * 2 : ℕ) : ℤ) := by
  unfold u64
  omega

/-- The offset of `jalr` is between `-2¹¹` and `2¹¹`. -/
lemma immI_bounds (w : ℕ) : -2 ^ 11 ≤ immI w ∧ immI w < 2 ^ 11 := by
  have := bits_lt w 20 12
  unfold immI sext
  split_ifs <;> push_cast <;> omega

/-- **The simulation of `jalr`**. When ZisK's run jumps from results below `2³²` and lands below
`2³²`, as an accepted proof's does, a step of the machine on a word of `P` that decodes to `jalr`
goes on, and is matched by the steps of ZisK's run on its transpilation, one for an even offset,
two for an odd one: the states stay related, and the machine keeps its invariant. Or, its target
`4k + 2` or `TRAP_ADDR`, it fails, and ZisK's steps land where its program has no instruction, and
the run halts there. -/
theorem step_related_jalr (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some .jalr)
    (hjumps : JumpsUntil prog input zfree (t + 2))
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    (st = .running ∧
        Related s' (State.run prog input zfree (t + if immI w % 2 = 0 then 1 else 2)) ∧
        RvInv P s') ∨
      (st = .failure ∧ (prog.at (State.run prog input zfree
        (t + if immI w % 2 = 0 then 1 else 2)).pc).halts = true) := by
  obtain ⟨hlo, hhi, hal⟩ := P.code_in_rom _ _ hcode
  -- the word at the pc is `P`'s
  have hword := hinv.word hcode
  have h103 := (decode_eq_jalr hdecode).1
  have hr := hinv.ready
  have hrs1 : (s.word.extractLsb 19 15).toNat = rs1 w := by rw [extractLsb_toNat, hword]; rfl
  have hrd : (s.word.extractLsb 11 7).toNat = rd w := by rw [extractLsb_toNat, hword]; rfl
  -- the target: `rs1` plus the offset, bit 0 cleared
  have hI := sailImmI_toInt s.word
  rw [hword] at hI
  have htgt : (Sail.BitVec.update (s.x (rs1 w) + sign_extend (m := 64) (s.word.extractLsb 31 20))
      0 0#1).toNat = jalrTarget (s.x (rs1 w)) w := by
    rw [update_zero_toNat, add_sign_extend_u64 _ _ (by norm_num), hI]; rfl
  generalize htarget' : Sail.BitVec.update (s.x (rs1 w) +
    sign_extend (m := 64) (s.word.extractLsb 31 20)) 0 0#1 = target at htgt
  -- the model's step: the word decodes to `jalr`
  have hrvc : s.word.extractLsb 1 0 = 0b11#2 := field_eq (by
    rw [hword]; unfold opcode bits at h103; unfold bits; omega)
  have hdec := sail_decode_jalr (fi := fiOf zfree t) (pick := pick) s.word (hword ▸ hdecode)
    s.beginStep
  have ht1x : ∀ j, (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).x j = s.x j := by
    intro j
    rw [RvState.x_set _ _ _ (by decide)]
    exact RvState.x_set _ _ _ (by decide) j
  -- our machine's step: not a return to the BIOS, not the exit call
  have hra : s.regs .PC ≠ RA0 := by
    intro h; rw [h] at hlo
    simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, ROM_ADDR] at hlo
  have hecall : s.word ≠ ECALL := by
    intro h; rw [h] at hword; subst hword
    simp [ECALL, opcode, bits] at h103
  -- ZisK's side: the target, the same; `rd`, the return address
  have hzpc : (State.run prog input zfree t).pc = ((s.regs .PC).toNat : ℤ) := hrel.pc.symm
  have hval : ∀ r, r < 32 →
      regVal (State.run prog input zfree t).regs r = (s.x r).toNat := by
    intro r hr32
    unfold regVal
    split
    · subst_vars; rfl
    · exact (hrel.regs r (by omega) hr32).symm
  have hrs1l : rs1 w < 32 := Nat.mod_lt _ (by decide)
  have hrdl : rd w < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨ia, hl⟩ := htr.code _ _ _ hcode hdecode
  simp only [translate, jalr] at hl
  -- what ZisK's steps leave: memory as it was, `rd` the return address, the pc the target
  obtain ⟨hzm, hzr, hzp⟩ :
      (State.run prog input zfree (t + if immI w % 2 = 0 then 1 else 2)).mem =
        (State.run prog input zfree t).mem ∧
      (∀ j, 1 ≤ j → j < 32 →
        (State.run prog input zfree (t + if immI w % 2 = 0 then 1 else 2)).regs j =
          if j = rd w then (s.regs .PC).toNat + 4
          else (State.run prog input zfree t).regs j) ∧
      (State.run prog input zfree (t + if immI w % 2 = 0 then 1 else 2)).pc =
        (jalrTarget (s.x (rs1 w)) w : ℤ) := by
    -- the registers a step that writes `rd` leaves
    have hregs : ∀ v : ℕ, ∀ j, 1 ≤ j → j < 32 →
        (if rd w = 0 then (State.run prog input zfree t).regs
          else Function.update (State.run prog input zfree t).regs (rd w) v) j =
        if j = rd w then v else (State.run prog input zfree t).regs j := by
      intro v j hj1 _
      split
      · rw [ite_eq_right (by omega)]
      · by_cases hj : j = rd w
        · subst hj; rw [Function.update_self, ite_eq_left rfl]
        · rw [Function.update_of_ne hj, ite_eq_right hj]
    by_cases hev : immI w % 2 = 0
    -- an even offset: one step, the target from `rs1`, cut to 32 bits, plus the offset
    · rw [ite_eq_left hev] at hl ⊢
      have hat : prog.at (State.run prog input zfree t).pc =
          instr OP_AND (.imm JALR_MASK) (regB (rs1 w)) (regDst (rd w)) (immI w) 4 (setPc := true)
            (storePc := true) := by
        rw [hzpc, prog.at_natCast_int]
        exact hl _ (List.mem_singleton_self _)
      obtain ⟨hzpc', hzmem, hzregs, hzc⟩ := State.step_jalrOne prog (zfree t) _ w hat
      have hrun : State.run prog input zfree (t + 1) =
        State.step prog (zfree t) (State.run prog input zfree t) := rfl
      -- ZisK jumps from a result below `2³²`, and lands below `2³²`
      obtain ⟨hn, hland⟩ := hjumps t (by omega)
      have hX := hn (by simp [hat, instr])
      rw [hrun, hzc, hval _ hrs1l, opResult_and_mask] at hX
      rw [hrun, hzpc', hval _ hrs1l, opResult_and_mask] at hland
      rw [hrun]
      refine ⟨hzmem, ?_, ?_⟩
      · intro j hj1 hj32
        rw [hzregs, hregs _ j hj1 hj32, hzpc, Int.toNat_natCast]
      · rw [hzpc', hval _ hrs1l, opResult_and_mask]
        unfold jalrTarget
        have hd := immI_bounds w
        generalize (s.x (rs1 w)).toNat = X at hX hland ⊢
        rw [Nat.mod_eq_of_lt hX] at hland ⊢
        -- ZisK lands at 0 or above: RISC-V's target
        exact jalr_one_target X (immI w) hd hev hX hland.1
    -- an odd offset: two steps, `rs1` plus the offset, then its bit 0 cleared
    · rw [ite_eq_right hev] at hl ⊢
      simp only [twoSteps] at hl
      have hl1 := hl _ (List.mem_cons_self ..)
      have hl2 := hl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp only at hl1 hl2
      have hat1 : prog.at (State.run prog input zfree t).pc =
          instr OP_ADD (.imm (u64 (immI w))) (regB (rs1 w)) .none ((ia : ℤ) - (s.regs .PC).toNat)
            ((ia : ℤ) - (s.regs .PC).toNat) := by
        rw [hzpc, prog.at_natCast_int]; exact hl1
      obtain ⟨hz1pc, hz1mem, hz1regs, hz1c⟩ := State.step_jalrFirst prog (zfree t) _ w _ hat1
      generalize hz1 : State.step prog (zfree t) (State.run prog input zfree t) = z1
        at hz1pc hz1mem hz1regs hz1c
      have hz1pc' : z1.pc = (ia : ℤ) := by rw [hz1pc, hzpc]; ring
      have hat2 : prog.at z1.pc = instr OP_AND (.imm JALR_MASK) .lastC (regDst (rd w)) 0
          ((s.regs .PC).toNat + 4 - ia) (setPc := true) (storePc := true) := by
        rw [hz1pc', prog.at_natCast_int]; exact hl2
      obtain ⟨hz2pc, hz2mem, hz2regs, hz2c⟩ :=
        State.step_jalrSecond prog (zfree (t + 1)) z1 w _ hat2
      have hrun : State.run prog input zfree (t + 2) =
          State.step prog (zfree (t + 1)) z1 := by
        rw [← hz1]; rfl
      have hrun1 : State.run prog input zfree (t + 1) = z1 := by
        rw [← hz1]; rfl
      -- ZisK's second step jumps from a result below `2³²`: RISC-V's target
      have hu : u64 ((s.x (rs1 w)).toNat + immI w) < 2 ^ 64 := by unfold u64; omega
      have hT : opResult OP_AND JALR_MASK (u64 ((s.x (rs1 w)).toNat + immI w)) =
          jalrTarget (s.x (rs1 w)) w := by
        rw [show u64 ((s.x (rs1 w)).toNat + immI w) =
            (BitVec.ofNat 64 (u64 ((s.x (rs1 w)).toNat + immI w))).toNat by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu], opResult_and_mask, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hu]
        rfl
      have hlt : jalrTarget (s.x (rs1 w)) w < 2 ^ 32 := by
        have h : (State.run prog input zfree (t + 2)).c < 2 ^ 32 :=
          (hjumps (t + 1) (by omega)).1 (by simp [hrun1, hat2, instr])
        rwa [hrun, hz2c, hz1c, hval _ hrs1l, opResult_add_u64, hT] at h
      rw [hrun]
      refine ⟨hz2mem.trans hz1mem, ?_, ?_⟩
      · intro j hj1 hj32
        rw [hz2regs, hz1regs, hregs _ j hj1 hj32, hz1pc']
        congr 1
        omega
      · rw [hz2pc, hz1c, hval _ hrs1l, opResult_add_u64, hT, Nat.mod_eq_of_lt hlt]
  -- the target is even: a multiple of 4, or `4k + 2`, where `jalr` traps and ZisK halts
  rcases (show target.toNat % 4 = 0 ∨ target.toNat % 4 = 2 by
    rw [htgt]; unfold jalrTarget; omega) with h4 | h4
  swap
  · obtain ⟨S, hS, hpc⟩ := interpret_try_step_trap_here (fi := fiOf zfree t) (pick := pick) s hr
      hinv.mtvec ⟨hlo, hhi⟩ hal hrvc _ hdec
      (interpret_execute_jalr_trap _ _ _ _ (by rw [ht1x, hrs1, htarget']; exact h4))
    obtain ⟨rfl, hst⟩ := step_ok hra (fun h => hecall h.1) hS hstep
    exact .inr ⟨status_failure hst hpc, halts_of_val htr (a := target.toNat) (by rw [hzp, htgt]) (.inl h4)⟩
  obtain ⟨h0, h1⟩ := access_low_of_mod_four target h4
  -- `jalr` jumps and writes `x rd`
  have hexec := interpret_execute_jalr (fi := fiOf zfree t) (pick := pick)
    (s.word.extractLsb 31 20) (s.word.extractLsb 19 15) (s.word.extractLsb 11 7)
    (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4))
    (by rw [ht1x, hrs1, htarget']; exact h0) (by rw [ht1x, hrs1, htarget']; exact h1)
  have hTn : (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).regs .nextPC =
      BitVec.addInt (s.regs .PC) 4 :=
    Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
  rw [ht1x, hrs1, htarget', RvState.set_set, hTn] at hexec
  have hs'' : ∀ (i : ℕ) (v : BitVec 64) (r : Register), ¬ IsXReg r → r ≠ .nextPC →
      r ≠ .minstret_increment → ((s.beginStep.set .nextPC target).setX i v).regs r = s.regs r :=
    fun i v r h1 h2 h3 => Eq.trans (RvState.setX_regs _ i v r h1)
      (Eq.trans (RvState.set_regs_ne s.beginStep .nextPC r _ h2) (RvState.beginStep_regs s r h3))
  have htry := interpret_try_step (fi := fiOf zfree t) (pick := pick) s _ hr
    ⟨hlo, hhi⟩
    hal hrvc _ hdec hexec ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.active)
    ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.triggers)
  -- our machine's step: Sail's
  have hpc4 : (BitVec.addInt (s.regs .PC) 4).toNat = (s.regs .PC).toNat + 4 := by
    unfold ROM_ADDR ROM_SIZE at hhi
    simp [BitVec.addInt]
    omega
  obtain ⟨hs', hst⟩ := step_ok hra (fun h => hecall h.1) htry hstep
  -- the state the instruction leaves
  rw [hrd] at hs'
  have hnext := hs'' (rd w) (BitVec.addInt (s.regs .PC) 4)
  generalize hS : (s.beginStep.set .nextPC target).setX (rd w) (BitVec.addInt (s.regs .PC) 4)
    = s2 at hs' hnext
  subst hs'
  have hnpc : s2.regs .nextPC = target := by
    rw [← hS, RvState.setX_regs _ _ _ _ (by decide)]
    exact Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
  have hmem : s2.mem = s.mem := by rw [← hS, RvState.setX_mem]; rfl
  have hready : s2.Ready := by
    rw [← hS]; exact ((hr.beginStep).set _ _ (by decide)).setX _ _
  have ht2x : ∀ j, (s.beginStep.set .nextPC target).x j = s.x j := by
    intro j
    rw [RvState.x_set _ _ _ (by decide)]
    exact RvState.x_set _ _ _ (by decide) j
  -- a jump to `TRAP_ADDR` fails, and ZisK halts there
  by_cases htrap : target = TRAP_ADDR
  · exact .inr ⟨status_failure hst (by rw [RvState.endStep_pc, hnpc]; exact htrap),
      halts_of_val htr (a := target.toNat) (by rw [hzp, htgt]) (.inr (by rw [htrap]))⟩
  refine .inl ⟨status_running hst (by
    rw [RvState.endStep_pc, hnpc]
    exact fun h => htrap (BitVec.eq_of_toNat_eq (by rw [h]; rfl))), ?_⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hready.endStep, ?_, ?_⟩⟩
  · rw [RvState.endStep_pc, hnpc, htgt, hzp]
  · intro j hj1 hj32
    rw [RvState.endStep_x, ← hS, hzr j hj1 hj32]
    by_cases h0 : rd w = 0
    · rw [h0, RvState.setX_zero, ite_eq_right (by omega), ht2x]
      exact hrel.regs j hj1 hj32
    · rw [RvState.x_setX _ _ _ _ ⟨Nat.one_le_iff_ne_zero.2 h0, hrdl⟩ ⟨hj1, hj32⟩]
      by_cases hj : j = rd w
      · rw [ite_eq_left hj, ite_eq_left hj, hpc4]
      · rw [ite_eq_right hj, ite_eq_right hj, ht2x]
        exact hrel.regs j hj1 hj32
  · intro a ha hsys
    rw [RvState.endStep_mem, hmem, hzm]
    exact hrel.mem a ha hsys
  · rw [RvState.endStep_regs _ _ (by decide), hnext _ (by decide) (by decide) (by decide)]
    exact hinv.mtvec
  · intro a h1 h2
    rw [RvState.endStep_mem, hmem]
    exact hinv.rom a h1 h2

/-! ## Loads and Stores

A load or a store accesses the bytes from `rs1` plus an offset. ZisK adds them as integers
(`indAddr`), RISC-V modulo `2⁶⁴`; they agree because ZisK's access is in its regions
(`indAddr_of_inRegions`), the hypothesis `InRegionsUntil` of the end-to-end theorem. The access is
then inside one region, where the model finds it (`matching_pma_region_of_inRegions`), and it reads,
or writes, the same bytes on both sides, but the free input, which ZisK's load sees in the step's
free value (`loadN_withFree_eq`). The model accesses memory as machine mode, with no translation,
since `mstatus.MPRV` and pointer masking are off: the reset leaves them so, and no step proved
here writes `mstatus` or `mseccfg` (`RvState.Ready`).
-/

/-- ZisK's sign extension of an 8-, 16- or 32-bit value is Sail's. -/
lemma sextBits_eq {n : ℕ} (hn : n = 8 ∨ n = 16 ∨ n = 32) (v : BitVec n) :
    sextBits n v.toNat = (sign_extend (m := 64) v).toNat := by
  simp only [sign_extend, Sail.BitVec.signExtend, sextBits]
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide]
  have := v.isLt
  rcases hn with rfl | rfl | rfl <;>
  · rw [Nat.mod_eq_of_lt (by omega)]
    split <;> simp only [decide_eq_true_eq] <;> split <;> omega

/-- ZisK's result of a load is RISC-V's: what it reads, extended to 64 bits, with its sign or
with zeros. -/
lemma loadOp_result (w : ℕ) (op : LOp) (a : ℕ) (v : BitVec (8 * op.sail.2)) :
    (loadOp w op.zop.1 op.zop.2).result a v.toNat = (extend_value op.sail.1 v).toNat := by
  have hr : ∀ op' width', (loadOp w op' width').result a v.toNat =
      if op' ∉ mainOps then opResult op' a v.toNat else if op' = OP_FLAG then 0 else v.toNat := by
    intro op' width'
    simp [loadOp, instr, Instr.result]
  rw [hr]
  cases op
  -- the signed loads: ZisK's sign extensions
  case lb | lh | lw =>
    rw [ite_eq_left (by decide), (opResult_of_ext (by decide)).1]
    simp (config := {decide := true}) only [LOp.sail, extend_value, extResult, ↓reduceIte]
    exact sextBits_eq (by decide) _
  -- `ld`: a copy of all 64 bits
  case ld =>
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    dsimp only [LOp.sail, Nat.reduceMul] at v ⊢
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  -- the unsigned loads: a copy, extended with zeros
  all_goals
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    dsimp only [LOp.sail, Nat.reduceMul] at v ⊢
    have := v.isLt
    simp only [extend_value, zero_extend, Sail.BitVec.zeroExtend, ↓reduceIte,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    omega

/-- Storing the low `w` bytes of `v` stores those of `v` mod `256 ^ w`. -/
lemma storeN_mod (mem : ℕ → ℕ) (a v w : ℕ) : storeN mem a (v % 256 ^ w) w = storeN mem a v w := by
  funext x
  unfold storeN
  split
  · rename_i h
    obtain ⟨k, rfl⟩ : ∃ k, x = a + k := ⟨x - a, by omega⟩
    rw [Nat.add_sub_cancel_left, show w = k + (w - k) by omega, pow_add,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 256 (by omega))]
  · rfl

/-- The word ZisK stores at `a` is read back, mod `2⁶⁴`. -/
lemma load8_store8_mod (mem : ℕ → ℕ) (a v : ℕ) : load8 (store8 mem a v) a = v % 2 ^ 64 := by
  rw [store8, ← storeN_mod, ← store8, show (256 : ℕ) ^ 8 = 2 ^ 64 by norm_num,
    load8_store8_self _ _ (Nat.mod_lt _ (by norm_num))]

/-- What ZisK's load reads, from memory with the step's free value, is what the model's does: the
free input for the 8-byte read of it, and otherwise the bytes of memory, where the two agree. -/
lemma loadN_withFree_eq (zmem : ℕ → ℕ) (smem : ℕ → BitVec 8) (v A width : ℕ)
    (hmem : ∀ i < width, (smem (A + i)).toNat = zmem (A + i))
    (hpart : ¬ PartlyFreeInput A width) :
    loadN (withFree zmem v) A width = (loadValue (BitVec.ofNat 64 v) smem A width).toNat := by
  unfold loadValue
  split
  -- the 8 bytes of the free input: the free value
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ dvd_rfl]
    exact load8_store8_mod _ _ _
  -- no byte of the free input: memory
  · rename_i h
    have hno : ∀ i < width, ¬ (FREE_INPUT_ADDR ≤ A + i ∧ A + i < FREE_INPUT_ADDR + 8) :=
      fun i hi hin => hpart ⟨⟨i, hi, hin⟩, h⟩
    rw [readBytes_toNat]
    unfold loadN
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [withFree, store8, storeN, ite_eq_right (hno i this), hmem i this]

/-- A byte the model's store writes is the byte ZisK's writes, where the two memories agree. -/
lemma writeBytes_toNat_eq (smem : ℕ → BitVec 8) (zmem : ℕ → ℕ) (A width : ℕ) (x : BitVec 64)
    (b : ℕ) (hb : (smem b).toNat = zmem b) :
    (writeBytes smem A width (x.setWidth (8 * width)) b).toNat = storeN zmem A x.toNat width b := by
  unfold writeBytes storeN
  split
  · rename_i h
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    obtain ⟨k, rfl⟩ : ∃ k, b = A + k := ⟨b - A, by omega⟩
    rw [Nat.add_sub_cancel_left, show 8 * width = 8 * (k + (width - k)) by omega, pow_mul,
      show (2 : ℕ) ^ 8 = 256 by norm_num, pow_add, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_pow_self 256 (by omega))]
  · exact hb

/-- An access of 1 to 8 bytes, each in one of ZisK's regions, is inside one region: the one the
model finds. -/
lemma matching_pma_region_of_inRegions (a : BitVec 64) (width : ℕ) (hw : 1 ≤ width ∧ width ≤ 8)
    (h : ∀ i < width, InRegions (a.toNat + i)) :
    ∃ base size mt wr ex, matching_pma_region ziskRegions (.Physaddr a) width =
      some (pmaRegion base size mt wr ex) := by
  have h0 := h 0 (by omega)
  have h1 := h (width - 1) (by omega)
  unfold InRegions at h0 h1
  unfold INPUT_ADDR INPUT_WINDOW_SIZE ROM_ADDR ROM_SIZE RAM_ADDR RAM_WINDOW_SIZE at h0 h1
  rcases h0 with h0 | h0 | h0
  · exact ⟨_, _, _, _, _, matching_pma_region_input a width hw (by
      unfold INPUT_ADDR INPUT_WINDOW_SIZE; omega)⟩
  · exact ⟨_, _, _, _, _, matching_pma_region_rom_data a width hw (by
      unfold ROM_ADDR ROM_SIZE; omega)⟩
  · exact ⟨_, _, _, _, _, matching_pma_region_ram a width hw (by
      unfold RAM_ADDR RAM_WINDOW_SIZE; omega)⟩

/-- An indirect access whose bytes are in ZisK's regions does not wrap: `a + offset` is between 0
and `2⁶⁴`, and is the access's address. -/
lemma indAddr_of_inRegions (a : ℕ) (offset : ℤ) (width : ℕ) (hw : 1 ≤ width)
    (h : ∀ i < width, InRegions (indAddr a offset + i)) :
    0 ≤ (a : ℤ) + offset ∧ (a : ℤ) + offset + width < 2 ^ 64 ∧
      indAddr a offset = ((a : ℤ) + offset).toNat := by
  have h0 := h 0 (by omega)
  have h1 := h (width - 1) (by omega)
  unfold InRegions at h0 h1
  unfold INPUT_ADDR INPUT_WINDOW_SIZE ROM_ADDR ROM_SIZE RAM_ADDR RAM_WINDOW_SIZE at h0 h1
  unfold indAddr at h0 h1 ⊢
  omega

/-- The memory accesses of ZisK's load: its `width` bytes from `rs1` plus the offset. -/
lemma accesses_loadOp (z : State) (f : ℕ × ℕ) (w op width : ℕ) :
    Instr.accesses (loadOp w op width) z f = [(indAddr (regVal z.regs (rs1 w)) (immI w), width)] := by
  unfold Instr.accesses Instr.writes
  simp only [loadOp, regA, regDst, regVal]
  split <;> split <;> simp_all [instr, Instr.srcA]

/-- The memory accesses of ZisK's store: its `width` bytes from `rs1` plus the offset. -/
lemma accesses_storeOp (z : State) (f : ℕ × ℕ) (w width : ℕ) :
    Instr.accesses (storeOp w width) z f = [(indAddr (regVal z.regs (rs1 w)) (immS w), width)] := by
  unfold Instr.accesses Instr.writes
  simp only [storeOp, regA, regB, regVal]
  split <;> split <;> simp_all [instr, Instr.srcA]

/-- The memory write of ZisK's store: its `width` bytes from `rs1` plus the offset. -/
lemma writes_storeOp (z : State) (f : ℕ × ℕ) (w width : ℕ) :
    Instr.writes (storeOp w width) z f = [(indAddr (regVal z.regs (rs1 w)) (immS w), width)] := by
  unfold Instr.writes
  simp only [storeOp, regA, regB, regVal]
  split <;> split <;> simp_all [instr, Instr.srcA]

/-! ### The Loads -/

/-- The width of a load is the same for ZisK and the model. -/
lemma LOp.zop_width_eq (op : LOp) : op.zop.2 = op.sail.2 := by
  cases op <;> rfl

/-- **The simulation of the loads**. A step of the machine on a word of `P` that decodes to a load,
if ZisK's step on its transpilation accesses only ZisK's regions, goes on, and is matched by that
step: the states stay related, and the machine keeps its invariant. -/
theorem step_related_load (op : LOp) (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some (.load op))
    (hok : ¬ Breaks P s) (hregions : InRegionsUntil prog input zfree (t + 1))
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    st = .running ∧ Related s' (State.run prog input zfree (t + 1)) ∧ RvInv P s' := by
  obtain ⟨hlo, hhi, hal⟩ := P.code_in_rom _ _ hcode
  have hzs := op.zop_width_eq
  have hw := hzs ▸ op.zop_width
  -- the word at the pc is `P`'s
  have hword := hinv.word hcode
  have h3 := (decode_eq_load hdecode).1
  have hr := hinv.ready
  have hrs1 : (s.word.extractLsb 19 15).toNat = rs1 w := by rw [extractLsb_toNat, hword]; rfl
  have hrd : (s.word.extractLsb 11 7).toNat = rd w := by rw [extractLsb_toNat, hword]; rfl
  -- ZisK's step: the transpiled load
  have hzpc : (State.run prog input zfree t).pc = ((s.regs .PC).toNat : ℤ) := hrel.pc.symm
  have hat : prog.at (State.run prog input zfree t).pc = loadOp w op.zop.1 op.zop.2 := by
    obtain ⟨ia, hl⟩ := htr.code _ _ _ hcode hdecode
    rw [hzpc, prog.at_natCast_int]
    exact hl ((s.regs .PC).toNat, loadOp w op.zop.1 op.zop.2) (by simp [translate])
  -- the operands: ZisK's registers are the machine's, and `x0` is 0
  have hval : ∀ r, r < 32 →
      regVal (State.run prog input zfree t).regs r = (s.x r).toNat := by
    intro r hr32
    unfold regVal
    split
    · subst_vars; rfl
    · exact (hrel.regs r (by omega) hr32).symm
  have hval1 := hval (rs1 w) (Nat.mod_lt _ (by decide))
  -- the address: ZisK's access is in its regions, so it does not wrap
  have hacc := (hregions t (by omega)).1 _
    (by rw [hat, accesses_loadOp]; exact List.mem_singleton_self _)
  simp only [hval1] at hacc
  obtain ⟨hA0, hA1, hA⟩ := indAddr_of_inRegions _ _ _ (by rw [hzs]; omega) hacc
  generalize hAdef : indAddr (s.x (rs1 w)).toNat (immI w) = A at hacc hA
  have hI := sailImmI_toInt s.word
  rw [hword] at hI
  have hb0 : 0 ≤ ((s.x (rs1 w)).toNat : ℤ) + (s.word.extractLsb 31 20).toInt := by
    rw [hI]; exact hA0
  have hlt : ((s.x (rs1 w)).toNat : ℤ) + immI w < 2 ^ 64 :=
    lt_of_le_of_lt (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) hA1
  have hb1 : ((s.x (rs1 w)).toNat : ℤ) + (s.word.extractLsb 31 20).toInt < 2 ^ 64 := by
    rw [hI]; exact hlt
  have hsa : (s.x (rs1 w) + sign_extend (m := 64) (s.word.extractLsb 31 20)).toNat = A := by
    rw [add_sign_extend_toNat _ _ (by norm_num) hb0 hb1, hI, hA]
  have hfitA : A + op.sail.2 ≤ 2 ^ 64 := by
    have h : ((A + op.zop.2 : ℕ) : ℤ) < 2 ^ 64 := by
      rw [Nat.cast_add, hA, Int.toNat_of_nonneg hA0]; exact hA1
    rw [← hzs]; exact_mod_cast h.le
  -- the region the model finds it in
  obtain ⟨base, size, mt, wr, ex, hm⟩ := matching_pma_region_of_inRegions
    (s.x (rs1 w) + sign_extend (m := 64) (s.word.extractLsb 31 20)) op.sail.2
    (by omega) (by rw [hsa, ← hzs]; exact hacc)
  -- what the theorem assumes: the load touches no system area, and reads the free input whole
  have hmacc : memAccess s w = some (A, op.zop.2) := by
    simp only [memAccess, hdecode, ← hAdef, indAddr, u64]
    rw [Int.emod_eq_of_lt hA0 hlt]
  have hsys : ¬ TouchesSystemArea A op.zop.2 := fun h =>
    hok (Or.inr (Or.inr (Or.inr ⟨w, A, op.zop.2, hcode, hmacc, Or.inl h⟩)))
  have hpart : ¬ PartlyFreeInput A op.zop.2 := fun h =>
    hok (Or.inr (Or.inr (Or.inr ⟨w, A, op.zop.2, hcode, hmacc, Or.inr h⟩)))
  -- the model's step: the word decodes to the load, which writes `x rd`
  have hrvc : s.word.extractLsb 1 0 = 0b11#2 := field_eq (by
    rw [hword]; unfold opcode bits at h3; unfold bits; omega)
  have hdec := sail_decode_load (fi := fiOf zfree t) (pick := pick) op s.word (hword ▸ hdecode)
    s.beginStep
  have hT : ∀ r, r ≠ .nextPC → r ≠ .minstret_increment →
      (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).regs r = s.regs r :=
    fun r h2 h3 => Eq.trans (RvState.set_regs_ne s.beginStep .nextPC r _ h2)
      (RvState.beginStep_regs s r h3)
  have ht1x : ∀ j, (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).x j = s.x j := by
    intro j
    rw [RvState.x_set _ _ _ (by decide)]
    exact RvState.x_set _ _ _ (by decide) j
  have hexec := interpret_execute_load (fi := fiOf zfree t) (pick := pick) base size mt wr ex
    (s.word.extractLsb 31 20) (s.word.extractLsb 19 15) (s.word.extractLsb 11 7) op.sail.1
    op.sail.2 (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)) hw
    ((hT _ (by decide) (by decide)).trans hr.priv)
    (by rw [hT _ (by decide) (by decide)]; exact hr.mprv)
    (by rw [hT _ (by decide) (by decide)]; exact hr.pmm)
    ((hT _ (by decide) (by decide)).trans hr.regions)
    ((hT _ (by decide) (by decide)).trans hr.htif)
    (by rw [ht1x, hrs1]; exact hm) (by rw [ht1x, hrs1, hsa]; exact hfitA)
  rw [ht1x, hrs1, hrd, hsa] at hexec
  generalize hv : extend_value op.sail.1 (loadValue (fiOf zfree t)
    (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).mem A op.sail.2) = v at hexec
  have hs'' : ∀ (i : ℕ) (v : BitVec 64) (r : Register), ¬ IsXReg r → r ≠ .nextPC →
      r ≠ .minstret_increment →
      ((s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).setX i v).regs r = s.regs r :=
    fun i v r h1 h2 h3 => Eq.trans (RvState.setX_regs _ i v r h1) (hT r h2 h3)
  have htry := interpret_try_step (fi := fiOf zfree t) (pick := pick) s _ hr ⟨hlo, hhi⟩
    hal hrvc _ hdec hexec ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.active)
    ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.triggers)
  -- our machine's step: not a return to the BIOS, not the exit call
  have hpc4 : (BitVec.addInt (s.regs .PC) 4).toNat = (s.regs .PC).toNat + 4 := by
    unfold ROM_ADDR ROM_SIZE at hhi
    simp [BitVec.addInt]
    omega
  have hra : s.regs .PC ≠ RA0 := by
    intro h; rw [h] at hlo
    simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, ROM_ADDR] at hlo
  have hecall : s.word ≠ ECALL := by
    intro h; rw [h] at hword; subst hword
    simp [ECALL, opcode, bits] at h3
  obtain ⟨hs', hst⟩ := step_ok hra (fun h => hecall h.1) htry hstep
  -- the state the load leaves
  have hnext := hs'' (rd w) v
  generalize hS : (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).setX (rd w) v = s2
    at hs' hnext
  subst hs'
  have hnpc : s2.regs .nextPC = BitVec.addInt (s.regs .PC) 4 := by
    rw [← hS, RvState.setX_regs _ _ _ _ (by decide)]
    exact Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
  refine ⟨status_running hst (by
    rw [RvState.endStep_pc, hnpc, hpc4]; unfold ROM_ADDR at hlo; omega), ?_⟩
  have hmem : s2.mem = s.mem := by rw [← hS, RvState.setX_mem]; rfl
  have hready : s2.Ready := by
    rw [← hS]; exact ((hr.beginStep).set _ _ (by decide)).setX _ _
  -- ZisK's step, and the value it reads: the model's
  obtain ⟨hzpc', hzmem, hzregs⟩ := State.step_loadOp prog (zfree t) _ w _ _ hat
  rw [hval1, hAdef] at hzregs
  have hread : loadN (withFree (State.run prog input zfree t).mem (zfree t).2) A
      op.zop.2 = (loadValue (fiOf zfree t) s.mem A op.sail.2).toNat := by
    rw [hzs]
    refine loadN_withFree_eq _ _ _ _ _ (fun i hi => ?_) (hzs ▸ hpart)
    exact hrel.mem _ (hacc i (hzs ▸ hi)) (fun h => hsys ⟨i, hzs ▸ hi, h⟩)
  have hrun : State.run prog input zfree (t + 1) =
    State.step prog (zfree t) (State.run prog input zfree t) := rfl
  rw [hrun]
  have hrdl : rd w < 32 := Nat.mod_lt _ (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hready.endStep, ?_, ?_⟩⟩
  -- the pc: 4 bytes on
  · rw [RvState.endStep_pc, hnpc, hpc4, hzpc', hzpc]
    omega
  -- the registers: `rd` the value read, extended; the others as they were
  · intro j hj1 hj32
    rw [RvState.endStep_x, ← hS, hzregs]
    by_cases h0 : rd w = 0
    · rw [h0, RvState.setX_zero, ite_eq_left rfl, ht1x]
      exact hrel.regs j hj1 hj32
    · rw [RvState.x_setX _ _ _ _ ⟨Nat.one_le_iff_ne_zero.2 h0, hrdl⟩ ⟨hj1, hj32⟩, ite_eq_right h0]
      by_cases hj : j = rd w
      · subst hj
        rw [ite_eq_left rfl, Function.update_self, hread, loadOp_result, ← hv]
        rfl
      · rw [ite_eq_right hj, Function.update_of_ne hj, ht1x]
        exact hrel.regs j hj1 hj32
  -- memory: as it was
  · intro a ha hsys'
    rw [RvState.endStep_mem, hmem, hzmem]
    exact hrel.mem a ha hsys'
  -- `mtvec`: as it was
  · rw [RvState.endStep_regs _ _ (by decide), hnext _ (by decide) (by decide) (by decide)]
    exact hinv.mtvec
  -- the ROM: as it was
  · intro a h1 h2
    rw [RvState.endStep_mem, hmem]
    exact hinv.rom a h1 h2

/-! ### The Stores -/

/-- Memory is not what a step needs of the state: a ready state is ready with any memory. -/
lemma RvState.Ready.withMem {s : RvState} (h : s.Ready) (m : ℕ → BitVec 8) :
    ({ s with mem := m } : RvState).Ready :=
  ⟨h.priv, h.active, h.mip, h.mie, h.regions, h.htif, h.elp, h.triggers, h.misaM, h.misaB, h.mprv,
    h.pmm⟩

/-- A store's bytes leave the bytes below them as they were. -/
lemma writeBytes_of_lt (mem : ℕ → BitVec 8) (A width : ℕ) (v : BitVec (8 * width)) (b : ℕ)
    (hb : b < A) : writeBytes mem A width v b = mem b := by
  unfold writeBytes
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- **The simulation of the stores**. A step of the machine on a word of `P` that decodes to a
store, if ZisK's step on its transpilation accesses only ZisK's regions, and writes only its RAM,
goes on, and is matched by that step: the states stay related, and the machine keeps its
invariant. -/
theorem step_related_store (op : SOp) (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some (.store op))
    (hregions : InRegionsUntil prog input zfree (t + 1))
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    st = .running ∧ Related s' (State.run prog input zfree (t + 1)) ∧ RvInv P s' := by
  obtain ⟨hlo, hhi, hal⟩ := P.code_in_rom _ _ hcode
  have hw := op.width_mem
  -- the word at the pc is `P`'s
  have hword := hinv.word hcode
  have h35 := (decode_eq_store hdecode).1
  have hr := hinv.ready
  have hrs1 : (s.word.extractLsb 19 15).toNat = rs1 w := by rw [extractLsb_toNat, hword]; rfl
  have hrs2 : (s.word.extractLsb 24 20).toNat = rs2 w := by rw [extractLsb_toNat, hword]; rfl
  -- ZisK's step: the transpiled store
  have hzpc : (State.run prog input zfree t).pc = ((s.regs .PC).toNat : ℤ) := hrel.pc.symm
  have hat : prog.at (State.run prog input zfree t).pc = storeOp w op.width := by
    obtain ⟨ia, hl⟩ := htr.code _ _ _ hcode hdecode
    rw [hzpc, prog.at_natCast_int]
    exact hl ((s.regs .PC).toNat, storeOp w op.width) (by simp [translate])
  -- the operands: ZisK's registers are the machine's, and `x0` is 0
  have hval : ∀ r, r < 32 →
      regVal (State.run prog input zfree t).regs r = (s.x r).toNat := by
    intro r hr32
    unfold regVal
    split
    · subst_vars; rfl
    · exact (hrel.regs r (by omega) hr32).symm
  have hval1 := hval (rs1 w) (Nat.mod_lt _ (by decide))
  have hval2 := hval (rs2 w) (Nat.mod_lt _ (by decide))
  -- the address: ZisK's access is in its regions, so it does not wrap; it is in the RAM
  have hacc := (hregions t (by omega)).1 _
    (by rw [hat, accesses_storeOp]; exact List.mem_singleton_self _)
  have hin := (hregions t (by omega)).2 _
    (by rw [hat, writes_storeOp]; exact List.mem_singleton_self _)
  simp only [hval1] at hacc hin
  obtain ⟨hA0, hA1, hA⟩ := indAddr_of_inRegions _ _ _ (by omega) hacc
  generalize hAdef : indAddr (s.x (rs1 w)).toNat (immS w) = A at hacc hin hA
  have hlt : ((s.x (rs1 w)).toNat : ℤ) + immS w < 2 ^ 64 :=
    lt_of_le_of_lt (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) hA1
  have hIS := sailImmS_toInt s.word
  rw [hword] at hIS
  have hsa : (s.x (rs1 w) + sign_extend (m := 64)
      (s.word.extractLsb 31 25 ++ s.word.extractLsb 11 7)).toNat = A := by
    rw [add_sign_extend_toNat _ _ (by norm_num) (by rw [hIS]; exact hA0) (by rw [hIS]; exact hlt),
      hIS, hA]
  -- ZisK writes only its RAM
  have hAram : RAM_ADDR ≤ A := (hin 0 (by omega)).1
  have hAend : A + op.width ≤ RAM_ADDR + RAM_WINDOW_SIZE := by
    have := (hin (op.width - 1) (by omega)).2; omega
  have hm := matching_pma_region_ram (s.x (rs1 w) + sign_extend (m := 64)
      (s.word.extractLsb 31 25 ++ s.word.extractLsb 11 7)) op.width (by omega)
    (by rw [hsa]; exact ⟨hAram, hAend⟩)
  -- the model's step: the word decodes to the store, which writes memory
  have hrvc : s.word.extractLsb 1 0 = 0b11#2 := field_eq (by
    rw [hword]; unfold opcode bits at h35; unfold bits; omega)
  have hdec := sail_decode_store (fi := fiOf zfree t) (pick := pick) op s.word
    (hword ▸ hdecode) s.beginStep
  have hT : ∀ r, r ≠ .nextPC → r ≠ .minstret_increment →
      (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).regs r = s.regs r :=
    fun r h2 h3 => Eq.trans (RvState.set_regs_ne s.beginStep .nextPC r _ h2)
      (RvState.beginStep_regs s r h3)
  have ht1x : ∀ j, (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).x j = s.x j := by
    intro j
    rw [RvState.x_set _ _ _ (by decide)]
    exact RvState.x_set _ _ _ (by decide) j
  have hexec := interpret_execute_store (fi := fiOf zfree t) (pick := pick) _ _ _ _
    (s.word.extractLsb 31 25 ++ s.word.extractLsb 11 7) (s.word.extractLsb 19 15)
    (s.word.extractLsb 24 20) op.width (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)) hw
    ((hT _ (by decide) (by decide)).trans hr.priv)
    (by rw [hT _ (by decide) (by decide)]; exact hr.mprv)
    (by rw [hT _ (by decide) (by decide)]; exact hr.pmm)
    ((hT _ (by decide) (by decide)).trans hr.regions)
    ((hT _ (by decide) (by decide)).trans hr.htif)
    (by rw [ht1x, hrs1]; exact hm)
    (by rw [ht1x, hrs1, hsa]; exact hAend.trans (by unfold RAM_ADDR RAM_WINDOW_SIZE; norm_num))
  rw [ht1x, ht1x, hrs1, hrs2, hsa] at hexec
  set T := s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4) with hT0
  have hTmem : T.mem = s.mem := rfl
  have hTready := ((hr.beginStep).set .nextPC (BitVec.addInt (s.regs .PC) 4) (by decide)).withMem
    (writeBytes T.mem A op.width ((s.x (rs2 w)).setWidth (8 * op.width)))
  have htry := interpret_try_step (fi := fiOf zfree t) (pick := pick) s _ hr ⟨hlo, hhi⟩
    hal hrvc _ hdec hexec ((hT _ (by decide) (by decide)).trans hr.active)
    ((hT _ (by decide) (by decide)).trans hr.triggers)
  -- our machine's step: not a return to the BIOS, not the exit call
  have hpc4 : (BitVec.addInt (s.regs .PC) 4).toNat = (s.regs .PC).toNat + 4 := by
    unfold ROM_ADDR ROM_SIZE at hhi
    simp [BitVec.addInt]
    omega
  have hra : s.regs .PC ≠ RA0 := by
    intro h; rw [h] at hlo
    simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, ROM_ADDR] at hlo
  have hecall : s.word ≠ ECALL := by
    intro h; rw [h] at hword; subst hword
    simp [ECALL, opcode, bits] at h35
  obtain ⟨hs', hst⟩ := step_ok hra (fun h => hecall h.1) htry hstep
  subst hs'
  have hTn : T.regs .nextPC = BitVec.addInt (s.regs .PC) 4 :=
    Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
  refine ⟨status_running hst (by
    rw [RvState.endStep_pc]; show (T.regs .nextPC).toNat ≠ 4
    rw [hTn, hpc4]; unfold ROM_ADDR at hlo; omega), ?_⟩
  -- ZisK's step: memory with the store's bytes
  obtain ⟨hzpc', hzmem, hzregs⟩ := State.step_storeOp prog (zfree t) _ w _ hat
  rw [hval1, hAdef, hval2] at hzmem
  have hrun : State.run prog input zfree (t + 1) =
    State.step prog (zfree t) (State.run prog input zfree t) := rfl
  rw [hrun]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hTready.endStep, ?_, ?_⟩⟩
  -- the pc: 4 bytes on
  · have hn : T.regs .nextPC = BitVec.addInt (s.regs .PC) 4 :=
      Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
    rw [RvState.endStep_pc]
    show ((T.regs .nextPC).toNat : ℤ) = _
    rw [hn, hpc4, hzpc', hzpc]
    omega
  -- the registers: as they were
  · intro j hj1 hj32
    rw [RvState.endStep_x]
    show (T.x j).toNat = _
    rw [ht1x, hzregs]
    exact hrel.regs j hj1 hj32
  -- memory: the store's bytes, the same on both sides
  · intro a ha hsys
    rw [RvState.endStep_mem, hzmem]
    show (writeBytes T.mem A op.width _ a).toNat = _
    rw [hTmem]
    exact writeBytes_toNat_eq _ _ _ _ _ _ (hrel.mem a ha hsys)
  -- `mtvec`: as it was
  · rw [RvState.endStep_regs _ _ (by decide)]
    show T.regs .mtvec = _
    rw [hT _ (by decide) (by decide)]
    exact hinv.mtvec
  -- the ROM: as it was, below the RAM
  · intro a h1 h2
    rw [RvState.endStep_mem]
    show (writeBytes T.mem A op.width _ a).toNat = _
    rw [writeBytes_of_lt _ _ _ _ _
        (by unfold ROM_ADDR ROM_SIZE at h2; unfold RAM_ADDR at hAram; omega),
      hTmem]
    exact hinv.rom a h1 h2

/-! ## The Halts -/

/-- **The halts**. On a word of `P` that the transpiler makes a halt,
ZisK's run halts, whatever the machine does: a run with an accepted proof never gets
there. -/
theorem step_halt (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (s : RvState) (t : ℕ)
    (hrel : Related s (State.run prog input zfree t))
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (i : Inst) (hdecode : decode w = some i)
    (hi : i.halts = true) :
    (prog.at (State.run prog input zfree t).pc).halts = true := by
  have hzpc : (State.run prog input zfree t).pc = ((s.regs .PC).toNat : ℤ) := hrel.pc.symm
  rw [hzpc, prog.at_natCast_int]
  -- the transpilation of the word: one halt
  obtain ⟨ia, hl⟩ := htr.code _ _ _ hcode hdecode
  cases i <;> simp only [Inst.halts, Bool.false_eq_true] at hi <;>
    simp only [translate, List.mem_singleton, forall_eq] at hl <;> rw [hl] <;> decide

/-! ## The Start -/

/-- ZisK's bytes are bytes. -/
lemma _root_.Zisk.Program.dataByte_lt (prog : Program) (a : ℕ) : prog.dataByte a < 256 := by
  unfold Program.dataByte
  split
  · exact Nat.mod_lt _ (by norm_num)
  · norm_num

/-- The machine has a start for any program and input: Sail's RISC-V initialisation succeeds. -/
theorem start_exists (P : RvProgram) (input : ℕ → ℕ) :
    ∃ s, IsStart (BitVec.ofNat 64 P.entry) RA0 (P.mem0 input) s :=
  isStart_exists _ _ _

/-- **The start**. A start of the machine, on an input of bytes, is related to ZisK's run once
its BIOS has jumped to the program, six steps in. -/
theorem start_related (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (hinput : ∀ a, input a < 256) (free : ℕ → ℕ × ℕ) (s : RvState)
    (hs : IsStart (BitVec.ofNat 64 P.entry) RA0 (P.mem0 input) s) :
    ∃ k, Related s (State.run prog input free k) ∧ RvInv P s := by
  -- the entry is in the ROM, below `2³²`
  obtain ⟨w, hw⟩ := P.entry_code
  obtain ⟨-, hhi, -⟩ := P.code_in_rom _ _ hw
  have he : P.entry < 2 ^ 32 := by unfold ROM_ADDR ROM_SIZE at hhi; omega
  refine ⟨6, ?_, ⟨hs.ready, hs.mtvec, ?_⟩⟩
  swap
  -- the ROM: `P`'s bytes, below the input window
  · intro a h1 _
    rw [hs.mem]
    unfold RvProgram.mem0
    rw [ite_eq_right (by unfold ROM_ADDR at h1; unfold INPUT_ADDR INPUT_WINDOW_SIZE; omega),
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (htr.data a ▸ prog.dataByte_lt a)
  rw [bios_start htr.hasBios he]
  refine ⟨?_, ?_, ?_⟩
  -- the pc: the entry
  · rw [hs.pc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the registers: `ra`, `a0` and `a1`, the others 0
  · intro i h1 h2
    rw [hs.x i h1 h2]
    unfold startX
    by_cases e1 : i = 1
    · subst e1; simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR]
    by_cases e10 : i = 10
    · subst e10; simp [INPUT_ADDR]
    by_cases e11 : i = 11
    · subst e11; simp [OUTPUT_ADDR, SYS_ADDR, SYS_SIZE, RAM_ADDR, STACK_SIZE]
    simp [e1, e10, e11]
  -- memory: the program's bytes and the input, but in the system area, where the BIOS writes
  · intro a _ hsys
    unfold InSystemArea OUTPUT_ADDR SYS_SIZE at hsys
    -- the BIOS writes `mtvec` and `marchid`, in the system area
    have h1 : ¬ (MTVEC_ADDR ≤ a ∧ a < MTVEC_ADDR + 8) := by
      unfold MTVEC_ADDR CSR_ADDR; generalize SYS_ADDR = S at *; omega
    have h2 : ¬ (ARCH_ID_CSR_ADDR ≤ a ∧ a < ARCH_ID_CSR_ADDR + 8) := by
      unfold ARCH_ID_CSR_ADDR CSR_ADDR; generalize SYS_ADDR = S at *; omega
    show _ = store8 (store8 (bootMem prog input) ARCH_ID_CSR_ADDR ARCH_ID_ZISK) MTVEC_ADDR
      ECALL_HANDLER_ADDR a
    simp only [hs.mem, RvProgram.mem0, store8, storeN, h1, h2, bootMem, htr.data, ite_false]
    split
    · exact Nat.mod_eq_of_lt (hinput a)
    · exact Nat.mod_eq_of_lt (htr.data a ▸ prog.dataByte_lt a)

end Zisk.RiscV

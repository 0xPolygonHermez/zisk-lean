import Zisk.RiscV.Simulation.Basic
import Zisk.RiscV.Alu.Imm
import Zisk.RiscV.Sail.DecodeImm

/-!
# The Simulation of the Other Simple Instructions

The operations with an immediate, the shifts by an immediate, the operations on one register,
`lui`, `auipc` and the fences: like the register operations (`step_related_reg`), each is one step
of the machine that writes `rd`, or nothing, and goes on to the next instruction, and one step of
ZisK's run on its transpilation, which does the same.

So they share one argument (`step_related_write`): from a word the model decodes to an instruction
whose execution writes `v` to `x d`, and a ZisK step that moves the pc 4 bytes on and writes the
same value to register `d`, the states stay related and the machine keeps its invariant. Each kind
gives the model's side (`sail_decode_imm`, `interpret_execute_sailI`, …), ZisK's side
(`State.step_immediateOp`, …) and why the values agree (`opResult_sailIFun`, …).
-/

open PilLean LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

namespace Zisk.RiscV

/-! ## ZisK's Side -/

section

/-- A step of ZisK's run on the transpilation of an operation with an immediate (`immediateOp`),
with an operation `op` the machine does not run itself: the pc 4 bytes on, memory as it was, and
`rd`, if not `x0`, set to `op` on `rs1` and the immediate. -/
lemma State.step_immediateOp (prog : Program) (f : ℕ × ℕ) (z : State) (w op : ℕ) (imm : ℤ)
    (hext : op ∉ mainOps) (hat : prog.at z.pc = immediateOp w op imm) :
    (State.step prog f z).pc = z.pc + 4 ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs = if rd w = 0 then z.regs else
      Function.update z.regs (rd w) (opResult op (regVal z.regs (rs1 w)) (u64 imm)) := by
  unfold State.step
  simp only [hat, immediateOp, regA, regDst, regVal]
  refine ⟨?_, ?_, ?_⟩
  -- the pc: no jump
  · simp [nextPc, instr]
  -- memory: no store to it
  · split <;> split <;> simp [instr, Instr.store]
  -- the registers: `rd`, unless `x0`, from `rs1`, 0 for `x0`, and the immediate
  · split <;> split <;> simp_all [instr, Instr.storeRegs, Instr.storeValue, Instr.result,
      Instr.srcA, Instr.srcB]

/-- A step of ZisK's run on the transpilation of an operation on one register
(`singleSourceOp`), with an operation `op` the machine does not run itself: the pc 4 bytes on,
memory as it was, and `rd`, if not `x0`, set to `op` on 0 and `rs1`. -/
lemma State.step_singleSourceOp (prog : Program) (f : ℕ × ℕ) (z : State) (w op : ℕ)
    (hext : op ∉ mainOps) (hat : prog.at z.pc = singleSourceOp w op) :
    (State.step prog f z).pc = z.pc + 4 ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs = if rd w = 0 then z.regs else
      Function.update z.regs (rd w) (opResult op 0 (regVal z.regs (rs1 w))) := by
  unfold State.step
  simp only [hat, singleSourceOp, regB, regDst, regVal]
  refine ⟨?_, ?_, ?_⟩
  · simp [nextPc, instr]
  · split <;> split <;> simp [instr, Instr.store]
  · split <;> split <;> simp_all [instr, Instr.storeRegs, Instr.storeValue, Instr.result,
      Instr.srcA, Instr.srcB]

/-- A step of ZisK's run on the transpilation of `zext.h` (`zeroExtendH`): the pc 4 bytes on,
memory as it was, and `rd`, if not `x0`, set to `AND` of `rs1` and `0xFFFF`. -/
lemma State.step_zeroExtendH (prog : Program) (f : ℕ × ℕ) (z : State) (w : ℕ)
    (hat : prog.at z.pc = zeroExtendH w) :
    (State.step prog f z).pc = z.pc + 4 ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs = if rd w = 0 then z.regs else
      Function.update z.regs (rd w) (opResult OP_AND (regVal z.regs (rs1 w)) 0xFFFF) := by
  unfold State.step
  simp only [hat, zeroExtendH, regA, regDst, regVal]
  refine ⟨?_, ?_, ?_⟩
  · simp [nextPc, instr]
  · split <;> split <;> simp [instr, Instr.store]
  · split <;> split <;> simp_all (config := {decide := true}) [instr, Instr.storeRegs,
      Instr.storeValue, Instr.result, Instr.srcA, Instr.srcB, OP_AND]

/-- A step of ZisK's run on a copy of the immediate `v` to `rd` (`lui`, `auipc`): the pc 4 bytes
on, memory as it was, and `rd`, if not `x0`, set to `v`. -/
lemma State.step_copyImm (prog : Program) (f : ℕ × ℕ) (z : State) (w v : ℕ)
    (hat : prog.at z.pc = instr OP_COPYB (.imm 0) (.imm v) (regDst (rd w)) 4 4) :
    (State.step prog f z).pc = z.pc + 4 ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs = if rd w = 0 then z.regs else Function.update z.regs (rd w) v := by
  unfold State.step
  simp only [hat, regDst]
  refine ⟨?_, ?_, ?_⟩
  · simp [nextPc, instr, Instr.flag, OP_COPYB, mainOps]
  · split <;> simp [instr, Instr.store]
  · split <;> simp_all [instr, Instr.storeRegs, Instr.storeValue, Instr.result, Instr.srcB,
      OP_COPYB, mainOps, OP_FLAG]

/-- A step of ZisK's run on an instruction that stores nothing (`nop`, `hint`): the pc 4 bytes on,
memory and registers as they were. -/
lemma State.step_flag (prog : Program) (f : ℕ × ℕ) (z : State) (a : SrcA) (v : ℕ)
    (hat : prog.at z.pc = instr OP_FLAG a (.imm v) .none 4 4) :
    (State.step prog f z).pc = z.pc + 4 ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs = z.regs := by
  unfold State.step
  simp only [hat]
  refine ⟨?_, ?_, ?_⟩
  · simp [nextPc, instr, Instr.flag, OP_FLAG, mainOps]
  · simp [instr, Instr.store]
  · simp [instr, Instr.storeRegs]

end

/-! ## The Shared Argument -/

/-- The general registers of the state a step starts from, with the next pc set, are the
state's. -/
lemma RvState.x_beginStep_set (s : RvState) (v : BitVec 64) (j : ℕ) :
    (s.beginStep.set .nextPC v).x j = s.x j := by
  rw [RvState.x_set _ _ _ (by decide)]
  exact RvState.x_set _ _ _ (by decide) j

/-- ZisK's value of a RISC-V register operand of related states is the machine's: `x0` is 0. -/
lemma regVal_of_related {P : RvProgram} {s : RvState} {z : State} (hrel : Related P s z) {r : ℕ} (hr : r < 32) :
    regVal z.regs r = (s.x r).toNat := by
  unfold regVal
  split
  · subst_vars; rfl
  · exact (hrel.regs r (by omega) hr).symm

/-- The instruction of ZisK's run at the pc of a related state of the machine, on a word of `P`
that decodes to `inst`: one its transpilation puts at that address, whatever the internal
address it starts from. -/
lemma at_pc_of_translate {P : RvProgram} {prog : Program} (htr : Translates P prog) {s : RvState}
    {z : State}
    (hrel : Related P s z) {w : ℕ} (hcode : P.code (s.regs .PC).toNat = some w) {inst : Inst}
    (hdecode : decode w = some inst) (zi : Instr)
    (hmem : ∀ ia, ((s.regs .PC).toNat, zi) ∈ translate w (s.regs .PC).toNat ia inst) :
    prog.at z.pc = zi := by
  obtain ⟨ia, hl⟩ := htr.code _ _ _ hcode hdecode
  rw [← hrel.pc, prog.at_natCast_int]
  exact hl _ (hmem ia)

/-- **The simulation of an instruction that writes a register and goes on.** A step of the machine
on a word of `P` the model decodes to an instruction `ins` whose execution writes `v` to `x d`, or
nothing for `d = 0`, goes on; and a step of ZisK's run that moves the pc 4 bytes on, leaves memory
as it was and writes `v` to register `d` matches it: the states stay related, and the machine keeps
its invariant. The word is a 32-bit instruction (its opcode ends in `11`) and not `ecall`. -/
theorem step_related_write (P : RvProgram) (prog : Program)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w)
    (hopc : opcode w % 4 = 3) (hecall : opcode w ≠ 115) (ins : instruction)
    (hdec : interpret (fiOf zfree t) pick (ext_decode s.word) s.beginStep = .ok ins s.beginStep)
    (d : ℕ) (hd : d < 32) (v : BitVec 64)
    (hexec : interpret (fiOf zfree t) pick (execute ins)
      (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)) =
        .ok (.Retire_Success ())
          ((s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).setX d v))
    (hz : let z := State.run prog input zfree t
      (State.step prog (zfree t) z).pc = z.pc + 4 ∧ (State.step prog (zfree t) z).mem = z.mem ∧
      (State.step prog (zfree t) z).regs =
        if d = 0 then z.regs else Function.update z.regs d v.toNat)
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    st = .running ∧ Related P s' (State.run prog input zfree (t + 1)) ∧ RvInv P s' := by
  obtain ⟨hlo, hhi, hal⟩ := P.code_in_rom _ _ hcode
  -- the word at the pc is `P`'s
  have hword := hinv.word hcode
  have hr := hinv.ready
  -- the model's step: the instruction writes `x d`
  have hrvc : s.word.extractLsb 1 0 = 0b11#2 := field_eq (by
    rw [hword]; unfold opcode bits at hopc; unfold bits; omega)
  have hs'' : ∀ (r : Register), ¬ IsXReg r → r ≠ .nextPC → r ≠ .minstret_increment →
      ((s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).setX d v).regs r = s.regs r :=
    fun r h1 h2 h3 => Eq.trans (RvState.setX_regs _ d v r h1)
      (Eq.trans (RvState.set_regs_ne s.beginStep .nextPC r _ h2) (RvState.beginStep_regs s r h3))
  have htry := interpret_try_step (fi := fiOf zfree t) (pick := pick) s _ hr ⟨hlo, hhi⟩ hal
    hrvc _ hdec hexec ((hs'' _ (by decide) (by decide) (by decide)).trans hr.active)
    ((hs'' _ (by decide) (by decide) (by decide)).trans hr.triggers)
  -- our machine's step: not a return to the BIOS, not the exit call
  have hpc4 : (BitVec.addInt (s.regs .PC) 4).toNat = (s.regs .PC).toNat + 4 := by
    unfold ROM_ADDR ROM_SIZE at hhi
    simp [BitVec.addInt]
    omega
  have hra : s.regs .PC ≠ RA0 := by
    intro h; rw [h] at hlo
    simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, ROM_ADDR] at hlo
  have hecall' : s.word ≠ ECALL := by
    intro h; rw [h] at hword; subst hword
    simp [ECALL, opcode, bits] at hecall
  obtain ⟨hs', hst⟩ := step_ok hra hecall' htry hstep
  generalize hS : (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).setX d v = s2
    at hs' hs''
  subst hs'
  have hnpc : s2.regs .nextPC = BitVec.addInt (s.regs .PC) 4 := by
    rw [← hS, RvState.setX_regs _ _ _ _ (by decide)]
    exact Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
  refine ⟨status_running hst (by
    rw [RvState.endStep_pc, hnpc, hpc4]; unfold ROM_ADDR at hlo; omega), ?_⟩
  have hmem : s2.mem = s.mem := by rw [← hS, RvState.setX_mem]; rfl
  have hready : s2.Ready := by
    rw [← hS]; exact ((hr.beginStep).set _ _ (by decide)).setX _ _
  -- ZisK's step
  have hzpc : (State.run prog input zfree t).pc = ((s.regs .PC).toNat : ℤ) := hrel.pc.symm
  obtain ⟨hzpc', hzmem, hzregs⟩ := hz
  have hrun : State.run prog input zfree (t + 1) =
    State.step prog (zfree t) (State.run prog input zfree t) := rfl
  rw [hrun]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hready.endStep, ?_, ?_⟩⟩
  -- the pc: 4 bytes on
  · rw [RvState.endStep_pc, hnpc, hpc4, hzpc', hzpc]
    omega
  -- the registers: `d` the value, the same on both sides; the others as they were
  · intro j hj1 hj32
    rw [RvState.endStep_x, ← hS, hzregs]
    by_cases h0 : d = 0
    · rw [h0, RvState.setX_zero, ite_eq_left rfl, RvState.x_beginStep_set]
      exact hrel.regs j hj1 hj32
    · rw [RvState.x_setX _ _ _ _ ⟨by omega, hd⟩ ⟨hj1, hj32⟩, ite_eq_right h0]
      by_cases hj : j = d
      · subst hj
        rw [ite_eq_left rfl, Function.update_self]
      · rw [ite_eq_right hj, Function.update_of_ne hj, RvState.x_beginStep_set]
        exact hrel.regs j hj1 hj32
  -- memory: as it was
  · intro a ha hsys hexo
    rw [RvState.endStep_mem, hmem, hzmem]
    exact hrel.mem a ha hsys hexo
  -- `mtvec`: as it was
  · rw [RvState.endStep_regs _ _ (by decide), hs'' _ (by decide) (by decide) (by decide)]
    exact hinv.mtvec
  -- the ROM: as it was
  · intro a h1 h2
    rw [RvState.endStep_mem, hmem]
    exact hinv.rom a h1 h2

/-! ## The Instructions -/

/-- **The simulation of the operations with an immediate.** A step of the machine on a word of `P`
that decodes to one of them goes on, and is matched by one step of ZisK's run on its
transpilation (`addi` to `x0` a `nop` or a hint, which write nothing): the states stay related,
and the machine keeps its invariant. -/
theorem step_related_imm (op : IOp) (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some (.i op))
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    st = .running ∧ Related P s' (State.run prog input zfree (t + 1)) ∧ RvInv P s' := by
  have hword := hinv.word hcode
  obtain ⟨h1, -⟩ := decode_eq_imm hdecode
  have hrd : (s.word.extractLsb 11 7).toNat = rd w := by rw [extractLsb_toNat, hword]; rfl
  have hrs1 : (s.word.extractLsb 19 15).toNat = rs1 w := by rw [extractLsb_toNat, hword]; rfl
  refine step_related_write P prog input zfree pick s s' t hrel hinv w hcode
    (by rw [h1]; cases op <;> decide) (by rw [h1]; cases op <;> decide) (sailIInst op s.word)
    (sail_decode_imm op s.word (hword ▸ hdecode) _) (rd w) (reg_lt w 7)
    (sailIFun op (s.word.extractLsb 31 20) (s.x (rs1 w))) ?_ ?_ hstep
  -- the model: the operation's value, written to `x rd`
  · rw [interpret_execute_sailI, hrd, hrs1, RvState.x_beginStep_set]
  -- ZisK: the operation's value, the same, unless `rd` is `x0`
  · have hv : opResult op.zop (regVal (State.run prog input zfree t).regs (rs1 w))
        (u64 (immI w)) = (sailIFun op (s.word.extractLsb 31 20) (s.x (rs1 w))).toNat := by
      rw [regVal_of_related hrel (r := rs1 w) (reg_lt w 15), ← opResult_sailIFun op s.word, hword]
    -- the transpilation is the operation, or, to `x0`, an instruction that stores nothing
    suffices h : prog.at (State.run prog input zfree t).pc =
        immediateOp w op.zop (immI w) ∨ (rd w = 0 ∧ ∃ (a : SrcA) (v : ℕ),
          prog.at (State.run prog input zfree t).pc = instr OP_FLAG a (.imm v) .none 4 4) by
      rcases h with hat | ⟨h0, a, v, hat⟩
      · obtain ⟨ha, hb, hc⟩ := State.step_immediateOp prog (zfree t) _ w _ _
          (by cases op <;> decide) hat
        exact ⟨ha, hb, by rw [hc, hv]⟩
      · obtain ⟨ha, hb, hc⟩ := State.step_flag prog (zfree t) _ a v hat
        exact ⟨ha, hb, by rw [hc, h0, ite_eq_left rfl]⟩
    have hat := at_pc_of_translate htr hrel hcode hdecode
    cases op
    case addi =>
      by_cases h0 : rd w = 0
      · by_cases hs : rs1 w = 0
        · exact .inr ⟨h0, _, _, hat nop (fun ia => by simp [translate, h0, hs])⟩
        · exact .inr ⟨h0, _, _, hat (hint w) (fun ia => by simp [translate, h0, hs])⟩
      · exact .inl (hat _ (fun ia => by simp [translate, h0, IOp.zop]))
    case addiw =>
      by_cases h0 : rd w = 0 ∧ rs1 w = 0 ∧ immI w = 0
      · exact .inr ⟨h0.1, _, _, hat nop (fun ia => by simp [translate, h0])⟩
      · exact .inl (hat _ (fun ia => by simp only [translate, ite_eq_right h0, IOp.zop]; simp))
    all_goals exact .inl (hat _ (fun ia => by simp [translate]))

/-- **The simulation of the shifts by an immediate.** A step of the machine on a word of `P` that
decodes to one of them, or to a bit operation that takes the same immediate, goes on, and is
matched by one step of ZisK's run on its transpilation: the states stay related, and the machine
keeps its invariant. -/
theorem step_related_shift (op : ShOp) (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some (.shift op))
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    st = .running ∧ Related P s' (State.run prog input zfree (t + 1)) ∧ RvInv P s' := by
  have hword := hinv.word hcode
  obtain ⟨h1, -⟩ := decode_eq_shift hdecode
  have hrd : (s.word.extractLsb 11 7).toNat = rd w := by rw [extractLsb_toNat, hword]; rfl
  have hrs1 : (s.word.extractLsb 19 15).toNat = rs1 w := by rw [extractLsb_toNat, hword]; rfl
  refine step_related_write P prog input zfree pick s s' t hrel hinv w hcode
    (by rw [h1]; cases op <;> decide) (by rw [h1]; cases op <;> decide) (sailShInst op s.word)
    (sail_decode_shift op s.word (hword ▸ hdecode) _ hinv.ready.beginStep.misaB) (rd w)
    (reg_lt w 7) (sailShFun op s.word (s.x (rs1 w))) ?_ ?_ hstep
  · rw [interpret_execute_sailSh, hrd, hrs1, RvState.x_beginStep_set]
  · have hat := at_pc_of_translate htr hrel hcode hdecode
      (immediateOp w op.zop (shamt w)) (fun ia => by simp [translate])
    obtain ⟨ha, hb, hc⟩ := State.step_immediateOp prog (zfree t) _ w _ _
      (by cases op <;> decide) hat
    refine ⟨ha, hb, ?_⟩
    rw [hc, regVal_of_related hrel (r := rs1 w) (reg_lt w 15), ← hword, opResult_sailShFun]

/-- **The simulation of the operations on one register.** A step of the machine on a word of `P`
that decodes to one of them goes on, and is matched by one step of ZisK's run on its
transpilation: the states stay related, and the machine keeps its invariant. -/
theorem step_related_unary (op : UOp) (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some (.unary op))
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    st = .running ∧ Related P s' (State.run prog input zfree (t + 1)) ∧ RvInv P s' := by
  have hword := hinv.word hcode
  obtain ⟨h1, -⟩ := decode_eq_unary hdecode
  have hrd : (s.word.extractLsb 11 7).toNat = rd w := by rw [extractLsb_toNat, hword]; rfl
  have hrs1 : (s.word.extractLsb 19 15).toNat = rs1 w := by rw [extractLsb_toNat, hword]; rfl
  refine step_related_write P prog input zfree pick s s' t hrel hinv w hcode
    (by rw [h1]; cases op <;> decide) (by rw [h1]; cases op <;> decide)
    (sailUInst op (.Regidx (s.word.extractLsb 19 15)) (.Regidx (s.word.extractLsb 11 7)))
    (sail_decode_unary op s.word (hword ▸ hdecode) _ hinv.ready.beginStep.misaB) (rd w)
    (reg_lt w 7) (sailUFun op (s.x (rs1 w))) ?_ ?_ hstep
  · rw [interpret_execute_sailU, hrd, hrs1, RvState.x_beginStep_set]
  · have hat := at_pc_of_translate htr hrel hcode hdecode
    by_cases hz : op = .zextH
    -- `zext.h`: an `AND` with `0xFFFF`
    · subst hz
      obtain ⟨ha, hb, hc⟩ := State.step_zeroExtendH prog (zfree t) _ w
        (hat _ (fun ia => by simp [translate]))
      refine ⟨ha, hb, ?_⟩
      rw [hc, regVal_of_related hrel (r := rs1 w) (reg_lt w 15), opResult_zextH]
      rfl
    -- the others: the operation on 0 and `rs1`
    · obtain ⟨ha, hb, hc⟩ := State.step_singleSourceOp prog (zfree t) _ w op.zop
        (by cases op <;> first | exact absurd rfl hz | decide)
        (hat _ (fun ia => by cases op <;> first | exact absurd rfl hz | simp [translate]))
      refine ⟨ha, hb, ?_⟩
      rw [hc, regVal_of_related hrel (r := rs1 w) (reg_lt w 15), opResult_sailUFun op hz]

/-- The pc of the state a step starts from, with the next pc set, is the state's. -/
lemma RvState.pc_beginStep_set (s : RvState) (v : BitVec 64) :
    (s.beginStep.set .nextPC v).regs .PC = s.regs .PC := by
  rw [RvState.set_regs_ne _ _ _ _ (by decide), RvState.beginStep_regs _ _ (by decide)]

/-- **The simulation of `lui`.** A step of the machine on a word of `P` that decodes to `lui` goes
on, and is matched by one step of ZisK's run on its transpilation: the states stay related, and
the machine keeps its invariant. -/
theorem step_related_lui (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some .lui)
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    st = .running ∧ Related P s' (State.run prog input zfree (t + 1)) ∧ RvInv P s' := by
  have hword := hinv.word hcode
  have h1 := decode_eq_lui hdecode
  have hrd : (s.word.extractLsb 11 7).toNat = rd w := by rw [extractLsb_toNat, hword]; rfl
  refine step_related_write P prog input zfree pick s s' t hrel hinv w hcode
    (by rw [h1]) (by rw [h1]; decide) _ (sail_decode_lui s.word (hword ▸ hdecode) _) (rd w)
    (reg_lt w 7) (SailRV64.utype (s.word.extractLsb 31 12) (s.regs .PC) .LUI) ?_ ?_ hstep
  · rw [interpret_execute_utype, hrd, RvState.pc_beginStep_set]
  · obtain ⟨ha, hb, hc⟩ := State.step_copyImm prog (zfree t) _ w (u64 (immU w))
      (at_pc_of_translate htr hrel hcode hdecode _ (fun ia => by simp [translate, lui]))
    refine ⟨ha, hb, ?_⟩
    rw [hc, utype_lui_toNat, hword]

/-- **The simulation of `auipc`.** A step of the machine on a word of `P` that decodes to `auipc`
goes on, and is matched by one step of ZisK's run on its transpilation, which adds the offset to
the pc it is at: the states stay related, and the machine keeps its invariant. -/
theorem step_related_auipc (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some .auipc)
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    st = .running ∧ Related P s' (State.run prog input zfree (t + 1)) ∧ RvInv P s' := by
  have hword := hinv.word hcode
  have h1 := decode_eq_auipc hdecode
  have hrd : (s.word.extractLsb 11 7).toNat = rd w := by rw [extractLsb_toNat, hword]; rfl
  refine step_related_write P prog input zfree pick s s' t hrel hinv w hcode
    (by rw [h1]) (by rw [h1]; decide) _ (sail_decode_auipc s.word (hword ▸ hdecode) _) (rd w)
    (reg_lt w 7) (SailRV64.utype (s.word.extractLsb 31 12) (s.regs .PC) .AUIPC) ?_ ?_ hstep
  · rw [interpret_execute_utype, hrd, RvState.pc_beginStep_set]
  · obtain ⟨ha, hb, hc⟩ := State.step_copyImm prog (zfree t) _ w
      (u64 ((s.regs .PC).toNat + immU w))
      (at_pc_of_translate htr hrel hcode hdecode _
        (fun ia => by simp [translate, auipc]))
    refine ⟨ha, hb, ?_⟩
    rw [hc, utype_auipc_toNat, hword]

/-- **The simulation of the fences.** A step of the machine on a word of `P` that decodes to a
fence goes on, changing nothing but the pc, and is matched by one step of ZisK's run on its
transpilation, a `nop`: the states stay related, and the machine keeps its invariant. -/
theorem step_related_fence (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related P s (State.run prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some .fence)
    {st : RvStatus} (hstep : step RA0 (fiOf zfree t) pick s = (st, s')) :
    st = .running ∧ Related P s' (State.run prog input zfree (t + 1)) ∧ RvInv P s' := by
  have hword := hinv.word hcode
  have h1 := (decode_eq_fence hdecode).1
  refine step_related_write P prog input zfree pick s s' t hrel hinv w hcode
    (by rw [h1]) (by rw [h1]; decide) _ (sail_decode_fence s.word (hword ▸ hdecode) _) 0
    (by decide) 0 ?_ ?_ hstep
  -- the model: nothing changes
  · rw [RvState.setX_zero]
    refine interpret_execute_fence _ _ ?_
    rw [RvState.set_regs_ne _ _ _ _ (by decide), RvState.beginStep_regs _ _ (by decide)]
    exact hinv.ready.priv
  -- ZisK: a `nop`
  · obtain ⟨ha, hb, hc⟩ := State.step_flag prog (zfree t) _ _ _
      (at_pc_of_translate htr hrel hcode hdecode nop (fun ia => by simp [translate]))
    exact ⟨ha, hb, by rw [hc, ite_eq_left rfl]⟩

end Zisk.RiscV

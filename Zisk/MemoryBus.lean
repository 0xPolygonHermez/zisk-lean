import Mathlib.Algebra.BigOperators.Fin
import Zisk.Segments
import Zisk.Airs.Mem.Relays

/-!
# The Memory Bus

Main assumes its loads and stores on the memory bus; the memories prove their accesses there, Mem
the RAM's log and InputData the reads of the inputs; MemAlignByte and MemAlign relay: each of their
ops proves one access and assumes the words it reads and writes. The bus carries no predicate: it
is a counted bus, and System Soundness gives that the messages pushed there are the messages pulled
(`ziskSystem_memMsgPerm`).

So the bus resolves (`ziskSystem_resolve`, by `PilLean.resolve`): each access of Main is a tree of
ops whose leaves are messages the memories push, each used once, and the other messages they push
are reads of ops that only feed each other, which cannot write (`PilLean.closed_pulls_no_store`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-- An access, read back from its message. -/
def msgAccess (m : Array (ZMod p)) : MemAccess (ZMod p × ZMod p) :=
  ⟨decide (m[0]! = (MEMORY_STORE_OP : ZMod p)), m[1]!.val, m[2]!.val, (m[4]!, m[5]!)⟩

/-- An access whose address and step are below `p` is read back from its message. -/
lemma msgAccess_accessMsg {x : MemAccess (ZMod p × ZMod p)} (ha : x.addr < p) (hs : x.step < p) :
    msgAccess (accessMsg x) = x := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have h12 : (MEMORY_LOAD_OP : ZMod p) ≠ MEMORY_STORE_OP := fun h => by
    have := natCast_inj (p := p) (by simp [MEMORY_LOAD_OP]; omega)
      (by simp [MEMORY_STORE_OP]; omega) h
    simp [MEMORY_LOAD_OP, MEMORY_STORE_OP] at this
  obtain ⟨wr, a, s, v0, v1⟩ := x
  cases wr <;> simp_all [msgAccess, accessMsg, Nat.mod_eq_of_lt]

/-! ## The Whole System -/

section
variable {N M : ℕ} {hN : 0 < N} {hM : 0 < M} {prog : Program} {hprog : prog.Valid}
  {publics : ℕ → ZMod p}
  {w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)}

/-- The messages Main assumes on the memory bus. -/
abbrev mainMsgs (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)) :
    List (Array (ZMod p)) :=
  (w.instances (mainIndex (p := p) N M hN hM prog hprog)).flatMap (Main.msgs N)

/-- The accesses the memories prove. -/
abbrev memAccesses (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)) :
    List (MemAccess (ZMod p × ZMod p)) :=
  (w.instances (memIndex (p := p) N M hN hM prog hprog)).flatMap (Mem.accesses M) ++
    (w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).flatMap (InputData.accesses M)

/-- The messages the memories prove on the memory bus. -/
abbrev memMsgs (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)) :
    List (Array (ZMod p)) :=
  (memAccesses w).map (fun x => accessMsg (toBytes x)) ++
    (w.instances (romDataIndex (p := p) N M hN hM prog hprog)).flatMap (RomData.msgs M)

/-- What the ROM pulls from the memory bus. -/
abbrev romPulls (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)) :
    List (Array (ZMod p)) :=
  (w.instances (romIndex (p := p) N M hN hM prog hprog)).flatMap fun _ => prog.dataMsgs

/-- What the relays push on the memory bus: MemAlignByte's, then MemAlign's. -/
abbrev relayPushes (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (publics : ℕ → ZMod p) : List (Array (ZMod p)) :=
  (w.instances (memAlignByteIndex (p := p) N M hN hM prog hprog)).flatMap (MemAlignByte.pushes MEMORY_BUS_ID) ++
    (w.instances (memAlignIndex (p := p) N M hN hM prog hprog)).flatMap (MemAlign.pushes MEMORY_BUS_ID publics)

/-- What the relays pull from the memory bus: MemAlignByte's, then MemAlign's. -/
abbrev relayPulls (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (publics : ℕ → ZMod p) : List (Array (ZMod p)) :=
  (w.instances (memAlignByteIndex (p := p) N M hN hM prog hprog)).flatMap (MemAlignByte.pulls MEMORY_BUS_ID) ++
    (w.instances (memAlignIndex (p := p) N M hN hM prog hprog)).flatMap (MemAlign.pulls MEMORY_BUS_ID publics)

/-- What Main pulls of its registers. -/
abbrev mainRegPulls (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)) :
    List (Array (ZMod p)) :=
  (w.instances (mainIndex (p := p) N M hN hM prog hprog)).flatMap (Main.regPulls N)

/-- What Main pushes of its registers. -/
abbrev mainRegPushes (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p)) :
    List (Array (ZMod p)) :=
  (w.instances (mainIndex (p := p) N M hN hM prog hprog)).flatMap (Main.regPushes N)

/-- **The whole memory bus, as messages.** What the global terms, Main, the ROM and the relays pull
is what the memories, Main and the relays push, up to order, and fewer than `p` messages. This is
System Soundness on a counted bus: by their ledgers, Mem, InputData and RomData push their accesses,
Main pulls its own and pushes and pulls the points of its registers, the global terms pull the
registers' initial points, the ROM pulls the words of the program's data, the relays push their
accesses and pull their words, and nothing else is on the bus. -/
theorem ziskSystem_memBusPerm
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    (Main.regInitMsgs ++ (mainMsgs w ++ mainRegPulls w) ++ romPulls w ++
        relayPulls w publics).Perm (memMsgs w ++ mainRegPushes w ++ relayPushes w publics) ∧
      (Main.regInitMsgs ++ (mainMsgs w ++ mainRegPulls w) ++ romPulls w ++
        relayPulls w publics).length < p := by
  have one_ne := one_ne_neg_one (p := p) (by have := (Fact.out : 2 ^ 36 < p); omega)
  -- the global terms on the memory bus are the registers' initial points, pulled
  have hgpush : pushesOn MEMORY_BUS_ID
      ((ziskSystem (p := p) N M hN hM prog hprog).system.globalInteractions publics) = [] := by
    simp [pushesOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
      Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
      Mem.memoryStart, InputData.inputStart, RomData.romDataStart, publicOutputTerm,
      Main.regInit, one_ne.symm, MEMORY_BUS_ID, MAIN_CONTINUATION_BUS_ID,
      MEMORY_CONTINUATION_BUS_ID, ROM_DATA_CONTINUATION_BUS_ID, OPERATION_BUS_ID]
  have hgpull : pullsOn MEMORY_BUS_ID
      ((ziskSystem (p := p) N M hN hM prog hprog).system.globalInteractions publics) =
      Main.regInitMsgs := by
    simp [pullsOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
      Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
      Mem.memoryStart, InputData.inputStart, RomData.romDataStart, publicOutputTerm,
      Main.regInit, Main.regInitMsgs, Main.regPoint, System.globalEnv, MEMORY_BUS_ID,
      MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID, ROM_DATA_CONTINUATION_BUS_ID,
      OPERATION_BUS_ID]
  -- the AIRs that push and pull on the memory bus
  set pushers := [memIndex (p := p) N M hN hM prog hprog, inputDataIndex (p := p) N M hN hM prog hprog,
    romDataIndex (p := p) N M hN hM prog hprog, mainIndex (p := p) N M hN hM prog hprog,
    memAlignByteIndex (p := p) N M hN hM prog hprog, memAlignIndex (p := p) N M hN hM prog hprog] with hpushers
  set pullers := [mainIndex (p := p) N M hN hM prog hprog, romIndex (p := p) N M hN hM prog hprog,
    memAlignByteIndex (p := p) N M hN hM prog hprog, memAlignIndex (p := p) N M hN hM prog hprog] with hpullers
  have hpushN : pushers.Nodup := by
    simp [hpushers, memIndex, inputDataIndex, romDataIndex, mainIndex, memAlignByteIndex,
      memAlignIndex]
  have hpullN : pullers.Nodup := by
    simp [hpullers, mainIndex, romIndex, memAlignByteIndex, memAlignIndex]
  have hpush : ∀ j, j ∉ pushers → ∀ inst,
      ((ziskSystem (p := p) N M hN hM prog hprog).formal j).ledgerPushes MEMORY_BUS_ID publics inst =
        [] := by
    intro j hj inst
    simp only [hpushers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hj
    by_cases hr : j = romIndex (p := p) N M hN hM prog hprog
    · rw [hr]
      simp [FormalAir.ledgerPushes, (ziskSystem_formal_rom N M hN hM prog hprog).1,
        (ziskSystem_formal_rom N M hN hM prog hprog).2.1]
    · exact (ziskSystem_ledger_eq_nil N M hN hM prog hprog j (absurd · h1) (absurd · h4)
        (absurd · h5) (absurd · h6) (absurd · h2) (absurd · hr) (absurd · h3) publics inst).1
  have hpull : ∀ j, j ∉ pullers → ∀ inst,
      ((ziskSystem (p := p) N M hN hM prog hprog).formal j).ledgerPulls MEMORY_BUS_ID publics inst =
        [] := by
    intro j hj inst
    simp only [hpullers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨h1, h2, h3, h4⟩ := hj
    by_cases hm : j = memIndex (p := p) N M hN hM prog hprog
    · rw [hm]
      simp [FormalAir.ledgerPulls, (ziskSystem_formal_mem N M hN hM prog hprog).1,
        (ziskSystem_formal_mem N M hN hM prog hprog).2.2, Mem.pulls, MEMORY_BUS_ID,
        MEMORY_CONTINUATION_BUS_ID]
    by_cases hi : j = inputDataIndex (p := p) N M hN hM prog hprog
    · rw [hi]
      simp [FormalAir.ledgerPulls, (ziskSystem_formal_inputData N M hN hM prog hprog).1,
        (ziskSystem_formal_inputData N M hN hM prog hprog).2.2, InputData.pulls, MEMORY_BUS_ID,
        MEMORY_CONTINUATION_BUS_ID]
    by_cases hd : j = romDataIndex (p := p) N M hN hM prog hprog
    · rw [hd]
      simp [FormalAir.ledgerPulls, (ziskSystem_formal_romData N M hN hM prog hprog).1,
        (ziskSystem_formal_romData N M hN hM prog hprog).2.2, RomData.pulls, MEMORY_BUS_ID,
        ROM_DATA_CONTINUATION_BUS_ID]
    · exact (ziskSystem_ledger_eq_nil N M hN hM prog hprog j (absurd · hm) (absurd · h1)
        (absurd · h3) (absurd · h4) (absurd · hi) (absurd · h2) (absurd · hd) publics inst).2
  -- what each of them pushes and pulls there
  have hm : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (memIndex (p := p) N M hN hM prog hprog)).ledgerPushes MEMORY_BUS_ID publics =
      fun inst => (Mem.accesses M inst).map fun x => accessMsg (toBytes x) := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_mem N M hN hM prog hprog).1,
      (ziskSystem_formal_mem N M hN hM prog hprog).2.1, Mem.pushes]
  have hin : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (inputDataIndex (p := p) N M hN hM prog hprog)).ledgerPushes MEMORY_BUS_ID publics =
      fun inst => (InputData.accesses M inst).map fun x => accessMsg (toBytes x) := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_inputData N M hN hM prog hprog).1,
      (ziskSystem_formal_inputData N M hN hM prog hprog).2.1, InputData.pushes]
  have hrd : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (romDataIndex (p := p) N M hN hM prog hprog)).ledgerPushes MEMORY_BUS_ID publics =
      fun inst => RomData.msgs M inst := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_romData N M hN hM prog hprog).1,
      (ziskSystem_formal_romData N M hN hM prog hprog).2.1, RomData.pushes]
  have hnp : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (mainIndex (p := p) N M hN hM prog hprog)).ledgerPushes MEMORY_BUS_ID publics =
      Main.regPushes N := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_main N M hN hM prog hprog).1,
      (ziskSystem_formal_main N M hN hM prog hprog).2.1, Main.pushes, MEMORY_BUS_ID,
      MAIN_CONTINUATION_BUS_ID]
  have hn : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (mainIndex (p := p) N M hN hM prog hprog)).ledgerPulls MEMORY_BUS_ID publics =
      fun inst => Main.msgs N inst ++ Main.regPulls N inst := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_main N M hN hM prog hprog).1,
      (ziskSystem_formal_main N M hN hM prog hprog).2.2, Main.pulls, MEMORY_BUS_ID,
      MAIN_CONTINUATION_BUS_ID]
  have hr : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (romIndex (p := p) N M hN hM prog hprog)).ledgerPulls MEMORY_BUS_ID publics =
      fun _ => prog.dataMsgs := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_rom N M hN hM prog hprog).1,
      (ziskSystem_formal_rom N M hN hM prog hprog).2.2]
  have hbp : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (memAlignByteIndex (p := p) N M hN hM prog hprog)).ledgerPushes MEMORY_BUS_ID publics =
      MemAlignByte.pushes MEMORY_BUS_ID := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_memAlignByte N M hN hM prog hprog).1,
      (ziskSystem_formal_memAlignByte N M hN hM prog hprog).2.1]
  have hbl : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (memAlignByteIndex (p := p) N M hN hM prog hprog)).ledgerPulls MEMORY_BUS_ID publics =
      MemAlignByte.pulls MEMORY_BUS_ID := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_memAlignByte N M hN hM prog hprog).1,
      (ziskSystem_formal_memAlignByte N M hN hM prog hprog).2.2]
  have hap : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (memAlignIndex (p := p) N M hN hM prog hprog)).ledgerPushes MEMORY_BUS_ID publics =
      MemAlign.pushes MEMORY_BUS_ID publics := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_memAlign N M hN hM prog hprog).1,
      (ziskSystem_formal_memAlign N M hN hM prog hprog).2.1]
  have hal : ((ziskSystem (p := p) N M hN hM prog hprog).formal
      (memAlignIndex (p := p) N M hN hM prog hprog)).ledgerPulls MEMORY_BUS_ID publics =
      MemAlign.pulls MEMORY_BUS_ID publics := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_memAlign N M hN hM prog hprog).1,
      (ziskSystem_formal_memAlign N M hN hM prog hprog).2.2]
  obtain ⟨h, hlen⟩ := ziskSystem_matched accepts (bus := MEMORY_BUS_ID) (by simp)
  have e1 := System.Witness.pushed_perm_list w publics MEMORY_BUS_ID _ pushers hpushN hpush
  have e2 := System.Witness.pulled_perm_list w publics MEMORY_BUS_ID _ pullers hpullN hpull
  rw [hgpush, List.nil_append] at e1
  rw [hgpull] at e2
  simp only [hpushers, hpullers, List.flatMap_cons, List.flatMap_nil, List.append_nil] at e1 e2
  rw [hm, hin, hrd, hnp, hbp, hap] at e1
  rw [hn, hr, hbl, hal] at e2
  -- Main's pulls, its accesses then its registers
  have hmain := flatMap_append_perm (w.instances (mainIndex (p := p) N M hN hM prog hprog)) (Main.msgs N)
    (Main.regPulls N)
  have e2' : (w.pulled publics MEMORY_BUS_ID fun k =>
      ((ziskSystem (p := p) N M hN hM prog hprog).formal k).ledgerPulls MEMORY_BUS_ID publics).Perm
      (Main.regInitMsgs ++ (mainMsgs w ++ mainRegPulls w) ++ romPulls w ++
        relayPulls w publics) := by
    refine e2.trans ?_
    simp only [romPulls, relayPulls, List.append_assoc]
    exact List.Perm.append_left _
      ((hmain.append_right _).trans (List.Perm.of_eq (List.append_assoc _ _ _)))
  refine ⟨?_, ?_⟩
  · have e := (e2'.symm.trans h.symm).trans e1
    simp only [memMsgs, memAccesses, relayPushes, List.map_append, List.map_flatMap,
      List.append_assoc] at e ⊢
    exact e
  · rw [← e2'.length_eq]
    exact hlen

/-- **The ops of an accepted proof.** The byte ops of MemAlignByte and the accesses of MemAlign,
each meaning what it says, push and pull, up to order, what the relays push and pull. -/
theorem ziskSystem_ops
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ O : List (MemOp p), (∀ o ∈ O, o.Valid) ∧ (relayPushes w publics).Perm (O.map MemOp.push) ∧
      (relayPulls w publics).Perm (O.flatMap MemOp.pulls) := by
  have sound := (ziskSystem (p := p) N M hN hM prog hprog).soundness publics w accepts
  -- MemAlignByte's byte ops, instance by instance
  obtain ⟨Ob, hOb, hb1, hb2⟩ : ∃ O : List (ByteOp p), (∀ op ∈ O, op.Valid) ∧
      (w.instances (memAlignByteIndex (p := p) N M hN hM prog hprog)).flatMap
        (MemAlignByte.pushes MEMORY_BUS_ID) = O.map ByteOp.msg ∧
      (w.instances (memAlignByteIndex (p := p) N M hN hM prog hprog)).flatMap
        (MemAlignByte.pulls MEMORY_BUS_ID) = O.flatMap ByteOp.wordMsgs := by
    have spec := sound.2.1 (memAlignByteIndex (p := p) N M hN hM prog hprog)
    suffices ∀ L : List (Instance (ZMod p)), (∀ inst ∈ L, MemAlignByteSpec inst) →
        ∃ O : List (ByteOp p), (∀ op ∈ O, op.Valid) ∧
          L.flatMap (MemAlignByte.pushes MEMORY_BUS_ID) = O.map ByteOp.msg ∧
          L.flatMap (MemAlignByte.pulls MEMORY_BUS_ID) = O.flatMap ByteOp.wordMsgs from this _ spec
    intro L hL
    induction L with
    | nil => exact ⟨[], by simp, rfl, rfl⟩
    | cons inst L ih =>
      obtain ⟨O, hO, h1, h2⟩ := ih fun i hi => hL i (by simp [hi])
      obtain ⟨O', hO', h1', h2'⟩ := hL inst (by simp)
      refine ⟨O' ++ O, fun op hop => ?_, by simp [h1, h1'], by simp [h2, h2']⟩
      rcases List.mem_append.1 hop with h | h
      · exact hO' op h
      · exact hO op h
  -- MemAlign's accesses, instance by instance
  obtain ⟨Oa, hOa, ha1, ha2⟩ : ∃ O : List (AlignOp p), (∀ op ∈ O, op.Valid) ∧
      ((w.instances (memAlignIndex (p := p) N M hN hM prog hprog)).flatMap
        (MemAlign.pushes MEMORY_BUS_ID publics)).Perm (O.map AlignOp.msg) ∧
      ((w.instances (memAlignIndex (p := p) N M hN hM prog hprog)).flatMap
        (MemAlign.pulls MEMORY_BUS_ID publics)).Perm (O.flatMap AlignOp.wordMsgs) := by
    have spec := sound.2.1 (memAlignIndex (p := p) N M hN hM prog hprog)
    suffices ∀ L : List (Instance (ZMod p)), (∀ inst ∈ L, MemAlignSpec publics inst) →
        ∃ O : List (AlignOp p), (∀ op ∈ O, op.Valid) ∧
          (L.flatMap (MemAlign.pushes MEMORY_BUS_ID publics)).Perm (O.map AlignOp.msg) ∧
          (L.flatMap (MemAlign.pulls MEMORY_BUS_ID publics)).Perm (O.flatMap AlignOp.wordMsgs) from
      this _ spec
    intro L hL
    induction L with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons inst L ih =>
      obtain ⟨O, hO, h1, h2⟩ := ih fun i hi => hL i (by simp [hi])
      obtain ⟨O', hO', h1', h2'⟩ := hL inst (by simp)
      refine ⟨O' ++ O, fun op hop => ?_, by simpa using h1'.append h1,
        by simpa using h2'.append h2⟩
      rcases List.mem_append.1 hop with h | h
      · exact hO' op h
      · exact hO op h
  refine ⟨Ob.map .byte ++ Oa.map .align, fun o ho => ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_map] at ho
    rcases ho with ⟨op, hop, rfl⟩ | ⟨op, hop, rfl⟩
    · exact hOb op hop
    · exact hOa op hop
  · simp only [relayPushes]
    rw [hb1]
    simpa [List.map_append, List.map_map, Function.comp_def, MemOp.push] using
      (List.Perm.refl (Ob.map ByteOp.msg)).append ha1
  · simp only [relayPulls]
    rw [hb2]
    simpa [List.flatMap_append, List.flatMap_map, MemOp.pulls] using
      (List.Perm.refl (Ob.flatMap ByteOp.wordMsgs)).append ha2

/-- Whether a message on the memory bus is a register's point. -/
def isRegMsg (m : Array (ZMod p)) : Bool := m[0]! = (MEMORY_REG_OP : ZMod p)

omit [Fact (2 ^ 36 < p)] in
/-- A register's point is one. -/
@[simp] lemma isRegMsg_regPoint (r s v0 v1 : ZMod p) :
    isRegMsg (Main.regPoint r s v0 v1) = true := by
  simp [isRegMsg, Main.regPoint]

omit [Fact (2 ^ 36 < p)] in
/-- What a Main instance pulls of its registers are registers' points. -/
lemma isRegMsg_regPulls (N : ℕ) (inst : Instance (ZMod p)) :
    ∀ m ∈ Main.regPulls N inst, isRegMsg m = true := by
  intro m hm
  simp only [Main.regPulls, Main.rowRegPulls, Main.flushReloads, List.mem_append,
    List.mem_flatMap] at hm
  rcases hm with ⟨i, -, (hm | hm) | hm⟩ | hm <;> split_ifs at hm <;>
    first
      | (simp at hm; done)
      | (rw [List.mem_singleton] at hm; rw [hm]; simp)
      | (obtain ⟨r, -, rfl⟩ := List.mem_map.1 hm; simp)

omit [Fact (2 ^ 36 < p)] in
/-- What a Main instance pushes of its registers are registers' points. -/
lemma isRegMsg_regPushes (N : ℕ) (inst : Instance (ZMod p)) :
    ∀ m ∈ Main.regPushes N inst, isRegMsg m = true := by
  intro m hm
  simp only [Main.regPushes, Main.rowRegPushes, Main.flushPushes, List.mem_append,
    List.mem_flatMap] at hm
  rcases hm with ⟨i, -, (hm | hm) | hm⟩ | hm
  rotate_left 3
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hm; simp
  all_goals split_ifs at hm <;>
    first
      | (simp at hm; done)
      | (rw [List.mem_singleton] at hm; rw [hm]; simp)

/-- An op code that is not `MEMORY_REG_OP`, as a number below `p`, makes no register's point. -/
lemma isRegMsg_of_op {m : Array (ZMod p)} {k : ℕ} (hk : k < 2 ^ 36) (hk3 : k ≠ 3)
    (h : m[0]! = (k : ZMod p)) : isRegMsg m = false := by
  have hp := (Fact.out : 2 ^ 36 < p)
  simp only [isRegMsg, h, MEMORY_REG_OP, decide_eq_false_iff_not]
  intro e
  exact hk3 (natCast_inj (by omega) (by omega) e)

/-- An access to memory is no register's point. -/
lemma isRegMsg_accessMsgW (x : MemAccess (ZMod p × ZMod p)) (w : ZMod p) :
    isRegMsg (accessMsgW x w) = false := by
  cases hx : x.write
  · exact isRegMsg_of_op (k := 1) (by norm_num) (by norm_num) (by simp [accessMsgW, hx,
      MEMORY_LOAD_OP])
  · exact isRegMsg_of_op (k := 2) (by norm_num) (by norm_num) (by simp [accessMsgW, hx,
      MEMORY_STORE_OP])

/-- An access of 8 bytes to memory is no register's point. -/
lemma isRegMsg_accessMsg (x : MemAccess (ZMod p × ZMod p)) : isRegMsg (accessMsg x) = false :=
  isRegMsg_accessMsgW x 8

/-- The messages of the relays' ops are no registers' points. -/
lemma isRegMsg_memOp (o : MemOp p) :
    isRegMsg o.push = false ∧ ∀ m ∈ o.pulls, isRegMsg m = false := by
  have hop (wr : Bool) (m : Array (ZMod p)) (h : m[0]! = if wr then (MEMORY_STORE_OP : ZMod p)
      else (MEMORY_LOAD_OP : ZMod p)) : isRegMsg m = false := by
    cases wr
    · exact isRegMsg_of_op (k := 1) (by norm_num) (by norm_num) (by simpa [MEMORY_LOAD_OP] using h)
    · exact isRegMsg_of_op (k := 2) (by norm_num) (by norm_num) (by simpa [MEMORY_STORE_OP] using h)
  cases o with
  | align op =>
    have hw (wr : Bool) (a s : ZMod p) (v : ℕ) : isRegMsg (AlignOp.wordMsg wr a s v) = false :=
      hop wr _ (by simp [AlignOp.wordMsg, AlignOp.opCode])
    refine ⟨hop op.write _ (by simp [MemOp.push, AlignOp.msg, AlignOp.opCode]), fun m hm => ?_⟩
    simp only [MemOp.pulls, AlignOp.wordMsgs] at hm
    split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with rfl | rfl | rfl | rfl <;> exact hw _ _ _ _
  | byte op =>
    have hw (wr : Bool) (a s : ZMod p) (v : ZMod p × ZMod p) :
        isRegMsg (ByteOp.wordMsg wr a s v) = false :=
      hop wr _ (by simp [ByteOp.wordMsg, ByteOp.opCode])
    refine ⟨hop op.write _ (by simp [MemOp.push, ByteOp.msg, ByteOp.opCode]), fun m hm => ?_⟩
    simp only [MemOp.pulls, ByteOp.wordMsgs] at hm
    split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with rfl | rfl <;> exact hw _ _ _ _

/-- On the memory bus, the registers' points are those of the global terms and of Main's register
accesses and flushes; all the other messages are accesses to memory. -/
lemma ziskSystem_isRegMsg
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    (∀ m ∈ Main.regInitMsgs (p := p), isRegMsg m = true) ∧
      (∀ m ∈ mainRegPulls w, isRegMsg m = true) ∧ (∀ m ∈ mainRegPushes w, isRegMsg m = true) ∧
      (∀ m ∈ mainMsgs w, isRegMsg m = false) ∧ (∀ m ∈ romPulls w, isRegMsg m = false) ∧
      (∀ m ∈ memMsgs w, isRegMsg m = false) ∧
      (∀ m ∈ relayPushes w publics, isRegMsg m = false) ∧
      (∀ m ∈ relayPulls w publics, isRegMsg m = false) := by
  obtain ⟨O, -, hpush, hpull⟩ := ziskSystem_ops accepts
  have hinit : ∀ m ∈ Main.regInitMsgs (p := p), isRegMsg m = true := by
    simp [Main.regInitMsgs]
  have hrp : ∀ m ∈ mainRegPulls w, isRegMsg m = true := fun m hm => by
    obtain ⟨inst, -, hm⟩ := List.mem_flatMap.1 hm
    exact isRegMsg_regPulls N inst m hm
  have hrs : ∀ m ∈ mainRegPushes w, isRegMsg m = true := fun m hm => by
    obtain ⟨inst, -, hm⟩ := List.mem_flatMap.1 hm
    exact isRegMsg_regPushes N inst m hm
  have hmm : ∀ m ∈ mainMsgs w, isRegMsg m = false := by
    simp only [mainMsgs, List.mem_flatMap, Main.msgs, Main.rowMsgs, List.mem_map,
      forall_exists_index, and_imp]
    rintro m - - - - x - rfl
    exact isRegMsg_accessMsgW _ _
  have hrom : ∀ m ∈ romPulls w, isRegMsg m = false := by
    intro m hm
    obtain ⟨-, -, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨d, -, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
    by_cases hr : d.rom
    · exact isRegMsg_of_op (k := 4) (by norm_num) (by norm_num)
        (by simp [DataRow.wordMsg, DataRow.op, hr, MEMORY_ROM_INIT_OP])
    · exact isRegMsg_of_op (k := 2) (by norm_num) (by norm_num)
        (by simp [DataRow.wordMsg, DataRow.op, hr, MEMORY_STORE_OP])
  have hmems : ∀ m ∈ memMsgs w, isRegMsg m = false := by
    intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
      exact isRegMsg_accessMsg _
    · obtain ⟨inst, hinst, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
      have hi' := List.mem_range.1 (List.mem_filter.1 hi).1
      have hb := RomData.eval_bool (accepts.1 _ inst hinst) (x := RomData.addrChange)
        (by simp [romDataAir]) hi'
      simp only [RomData.addrChange,
        Air.eval_witness_cur _ _ (show i < (romDataAir M).N from hi')] at hb
      rcases hb with hb | hb
      · exact isRegMsg_of_op (k := 1) (by norm_num) (by norm_num) (by simp [RomData.rowMsg, hb])
      · exact isRegMsg_of_op (k := 4) (by norm_num) (by norm_num) (by
          simp [RomData.rowMsg, hb]; norm_num)
  have hrelay1 : ∀ m ∈ relayPushes w publics, isRegMsg m = false := by
    intro m hm
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 (hpush.subset hm)
    exact (isRegMsg_memOp o).1
  have hrelay2 : ∀ m ∈ relayPulls w publics, isRegMsg m = false := by
    intro m hm
    obtain ⟨o, -, hm⟩ := List.mem_flatMap.1 (hpull.subset hm)
    exact (isRegMsg_memOp o).2 m hm
  exact ⟨hinit, hrp, hrs, hmm, hrom, hmems, hrelay1, hrelay2⟩

/-- **The memory bus, as messages.** What Main, the ROM and the relays pull of the memory is what
the memories and the relays push, up to order, and fewer than `p` messages: the whole bus
(`ziskSystem_memBusPerm`), without the registers' points, which are apart by their op. -/
theorem ziskSystem_memMsgPerm
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    (mainMsgs w ++ romPulls w ++ relayPulls w publics).Perm (memMsgs w ++ relayPushes w publics) ∧
      (mainMsgs w ++ romPulls w ++ relayPulls w publics).length < p := by
  obtain ⟨h, hlen⟩ := ziskSystem_memBusPerm accepts
  obtain ⟨hinit, hrp, hrs, hmm, hrom, hmems, hrelay1, hrelay2⟩ := ziskSystem_isRegMsg accepts
  have keep := h.filter fun m => !isRegMsg m
  -- the registers' points go, everything else stays
  have hregs (L : List (Array (ZMod p))) (hL : ∀ m ∈ L, isRegMsg m = true) :
      L.filter (fun m => !isRegMsg m) = [] :=
    List.filter_eq_nil_iff.2 fun m hm => by simp [hL m hm]
  have hmem (L : List (Array (ZMod p))) (hL : ∀ m ∈ L, isRegMsg m = false) :
      L.filter (fun m => !isRegMsg m) = L :=
    List.filter_eq_self.2 fun m hm => by simp [hL m hm]
  simp only [List.filter_append, hregs _ hinit, hregs _ hrp, hregs _ hrs, hmem _ hmm,
    hmem _ hrom, hmem _ hmems, hmem _ hrelay1, hmem _ hrelay2, List.nil_append,
    List.append_nil] at keep
  refine ⟨keep, lt_of_le_of_lt ?_ hlen⟩
  simp only [List.length_append]
  omega

/-- **The registers on the memory bus.** The registers' points Main and the global terms pull are
those Main pushes, up to order: the whole bus (`ziskSystem_memBusPerm`), with only the registers'
points, which are apart by their op. -/
theorem ziskSystem_regPerm
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    (Main.regInitMsgs ++ mainRegPulls w).Perm (mainRegPushes w) := by
  obtain ⟨h, -⟩ := ziskSystem_memBusPerm accepts
  obtain ⟨hinit, hrp, hrs, hmm, hrom, hmems, hrelay1, hrelay2⟩ := ziskSystem_isRegMsg accepts
  have keep := h.filter fun m => isRegMsg m
  -- the registers' points stay, everything else goes
  have hregs (L : List (Array (ZMod p))) (hL : ∀ m ∈ L, isRegMsg m = true) :
      L.filter (fun m => isRegMsg m) = L :=
    List.filter_eq_self.2 fun m hm => hL m hm
  have hmem (L : List (Array (ZMod p))) (hL : ∀ m ∈ L, isRegMsg m = false) :
      L.filter (fun m => isRegMsg m) = [] :=
    List.filter_eq_nil_iff.2 fun m hm => by simp [hL m hm]
  simp only [List.filter_append, hregs _ hinit, hregs _ hrp, hregs _ hrs, hmem _ hmm,
    hmem _ hrom, hmem _ hmems, hmem _ hrelay1, hmem _ hrelay2, List.nil_append,
    List.append_nil] at keep
  exact keep

/-- **The memory bus, resolved.** Each access Main assumes, and each word of the program's data the
ROM pulls, is resolved by a tree of ops down to messages the memories push (`T`); those, with some
others `G`, are the memories' messages, up to order; and none of the others is a write: they are
reads of ops that only feed each other. -/
theorem ziskSystem_resolve
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ T : List (Array (ZMod p) × List (Array (ZMod p))), ∃ G : List (Array (ZMod p)),
      (T.map Prod.fst).Perm (mainMsgs w ++ romPulls w) ∧ (∀ x ∈ T, Tree x.1 x.2) ∧
      (memMsgs w).Perm (T.flatMap Prod.snd ++ G) ∧
      ∀ g ∈ G, g[0]! ≠ (MEMORY_STORE_OP : ZMod p) := by
  classical
  obtain ⟨h, hlen⟩ := ziskSystem_memMsgPerm accepts
  obtain ⟨O, hO, hpush, hpull⟩ := ziskSystem_ops accepts
  have h' : (mainMsgs w ++ romPulls w ++ O.flatMap MemOp.pulls).Perm
      (memMsgs w ++ O.map MemOp.push) :=
    ((List.Perm.append_left _ hpull.symm).trans h).trans (List.Perm.append_left _ hpush)
  obtain ⟨T, G, O', hT, hres, hMem, hsub, hcl, hG⟩ :=
    resolve MemOp.push MemOp.pulls MemOp.Valid (memMsgs w) O.length O le_rfl
      (mainMsgs w ++ romPulls w) hO h'
  refine ⟨T, G, hT, hres, hMem, fun g hg hs => ?_⟩
  -- the ops that only feed each other: fewer than `p`, as each pulls something
  have hOlen : ∀ L : List (MemOp p), L.length ≤ (L.flatMap MemOp.pulls).length := by
    intro L
    induction L with
    | nil => simp
    | cons o L ih =>
      have := List.length_pos_of_ne_nil (MemOp.pulls_ne_nil o)
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  have hlenO : O'.length < p := by
    have h1 := hsub.length_le
    have h2 := hOlen O
    have h3 := hpull.length_eq
    have h4 : (relayPulls w publics).length ≤
        (mainMsgs w ++ romPulls w ++ relayPulls w publics).length := by
      simp only [List.length_append]; omega
    omega
  -- an op that pulls a write pushes a write, one step before
  have hp2 : 2 < p := by have := (Fact.out : 2 ^ 36 < p); omega
  have hst : ∀ o ∈ O', ∀ q ∈ MemOp.pulls o, q[0]! = (MEMORY_STORE_OP : ZMod p) →
      (MemOp.push o)[0]! = (MEMORY_STORE_OP : ZMod p) ∧ q[2]! = (MemOp.push o)[2]! + 1 := by
    intro o _ q hq hs
    cases o with
    | align op =>
      simp only [MemOp.pulls, MemOp.push, AlignOp.wordMsgs] at hq ⊢
      rw [(AlignOp.msg_get op).1, (AlignOp.msg_get op).2.2.1]
      split_ifs at hq with h2 hw hw <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
        rcases hq with rfl | rfl | rfl | rfl <;>
        simp_all [AlignOp.opCode, (load_ne_store hp2)]
    | byte op =>
      simp only [MemOp.pulls, MemOp.push, ByteOp.wordMsgs] at hq ⊢
      rw [(ByteOp.msg_get op).1, (ByteOp.msg_get op).2.2.1]
      split_ifs at hq with hw <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
        rcases hq with rfl | rfl <;>
        simp_all [ByteOp.opCode, ByteOp.wordMsg, (load_ne_store hp2)]
  exact closed_pulls_no_store MemOp.push MemOp.pulls (fun q => q[0]! = (MEMORY_STORE_OP : ZMod p))
    (fun q => q[2]!) O' hlenO hcl hst g (hG g hg) hs

/-- **No two writes among the memories' messages share an address and a step**, by the clock of
Mem's log, with `M · 2³⁹ + 2⁴⁰ < p`. -/
theorem ziskSystem_memKeys (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    WriteKeys (memMsgs w) := by
  have hp34 : M * 2 ^ 38 + 2 ^ 34 < p :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (by norm_num)) (by norm_num)) hpM
  have hb := internal_addrs
  have haddr : ∀ inst ∈ w.instances (memIndex (p := p) N M hN hM prog hprog), ∀ i < M,
      inst.witness 6 i = 1 → Mem.addrVal inst i < 2 ^ 32 := by
    intro inst hinst i hi _
    obtain ⟨hb', hr, -⟩ := ziskSystem_mem_bounds accepts inst hinst
    have := Mem.addr_le hp34 hM (accepts.1 _ inst hinst) hb' hr i hi
    omega
  have hclock := ziskSystem_memClock N M hN hM prog hprog hpM publics w accepts haddr
  -- the accesses, their addresses below `2³²`
  have hbound : ∀ x ∈ (w.instances (memIndex (p := p) N M hN hM prog hprog)).flatMap (Mem.accesses M),
      x.addr < 2 ^ 32 := by
    intro x hx
    obtain ⟨inst, hinst, hx'⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨hi, hs⟩ := List.mem_filter.1 hi
    exact haddr inst hinst i (List.mem_range.1 hi) (by simpa using hs)
  have e : (w.instances (memIndex (p := p) N M hN hM prog hprog)).flatMap (Mem.entries M) =
      ((w.instances (memIndex (p := p) N M hN hM prog hprog)).flatMap (Mem.accesses M)).map Mem.entry := by
    rw [List.map_flatMap]; rfl
  rw [e, List.pairwise_map] at hclock
  have hp := (Fact.out : 2 ^ 36 < p)
  -- Mem's messages have distinct keys
  have hram : ((((w.instances (memIndex (p := p) N M hN hM prog hprog)).flatMap (Mem.accesses M)).map
      fun x => accessMsg (toBytes x)).map leafKey).Nodup := by
    rw [List.Nodup, List.map_map, List.pairwise_map]
    refine hclock.imp_of_mem fun {x y} hx hy hxy hk => ?_
    have hxa := hbound x hx
    have hya := hbound y hy
    simp only [Function.comp_apply, leafKey, accessMsg, toBytes, Prod.mk.injEq] at hk
    simp only [Array.getElem!_eq_getD, Array.getD] at hk
    simp at hk
    obtain ⟨ha, hs⟩ := hk
    have ha' : x.addr = y.addr := by
      rcases ha with ha | h8
      · exact natCast_inj (p := p) (by omega) (by omega) ha
      · exfalso
        have := natCast_inj (p := p) (m := 8) (n := 0) (by omega) (by omega) (by simpa using h8)
        omega
    exact hxy ha' hs
  -- InputData's are reads
  have hin : ((((w.instances (inputDataIndex (p := p) N M hN hM prog hprog)).flatMap
      (InputData.accesses M)).map fun x => accessMsg (toBytes x)).filter
        fun ℓ => ℓ[0]! = (MEMORY_STORE_OP : ZMod p)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ℓ hℓ hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hℓ
    obtain ⟨inst, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    simp only [accessMsg, toBytes, InputData.access, Bool.false_eq_true, ↓reduceIte] at hs
    exact load_ne_store (p := p) (by omega) (by simpa using hs)
  -- RomData's are initializations and loads
  have hrd : (((w.instances (romDataIndex (p := p) N M hN hM prog hprog)).flatMap (RomData.msgs M)).filter
      fun ℓ => ℓ[0]! = (MEMORY_STORE_OP : ZMod p)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ℓ hℓ hs
    obtain ⟨inst, hinst, hℓ⟩ := List.mem_flatMap.1 hℓ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hℓ
    have hi' := List.mem_range.1 (List.mem_filter.1 hi).1
    have hb := RomData.eval_bool (accepts.1 _ inst hinst) (x := RomData.addrChange)
      (by simp [romDataAir]) hi'
    simp only [RomData.addrChange,
      Air.eval_witness_cur _ _ (show i < (romDataAir M).N from hi')] at hb
    have hs' : inst.witness 0 i * 3 + 1 = ((2 : ℕ) : ZMod p) := by
      simpa [RomData.rowMsg, MEMORY_STORE_OP] using hs
    rcases hb with h | h <;> rw [h] at hs' <;> norm_num at hs'
    · have := natCast_inj (p := p) (m := 1) (n := 2) (by omega) (by omega) (by exact_mod_cast hs')
      omega
    · have := natCast_inj (p := p) (m := 4) (n := 2) (by omega) (by omega) (by exact_mod_cast hs')
      omega
  unfold WriteKeys
  rw [memMsgs, memAccesses, List.map_append, List.filter_append, List.filter_append, hin, hrd,
    List.append_nil, List.append_nil]
  exact hram.sublist ((List.filter_sublist).map _)

end

end Zisk

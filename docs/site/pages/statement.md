# The Statement, Unfolded

This page goes through [[Zisk.ziskSystem_run]] clause by clause, and lists every definition you have to read, and agree with, to believe it. It also says what you can safely skip.

{{decl Zisk.ziskSystem_run}}

| Clause | What it says |
|---|---|
| `[Fact p.Prime] [Fact (2 ^ 36 < p)]` | The field is `ZMod p` for a prime `p > 2³⁶`. The AIRs' own proofs need `2³⁶`, so the system is only built for such fields. |
| `M * 2 ^ 39 + 2 ^ 40 < p` | Room in the field. Mem's steps climb at most `2³⁸` per row and segments end below `2³⁸`; with this bound they cannot wrap around `p`. Goldilocks (`p ≈ 2⁶⁴`) meets it for `M ≤ 2²⁴`. |
| `0 < N`, `N ≤ MAX_STEPS`, `0 < M` | Row counts of Main instances, and of Mem's, InputData's and RomData's. |
| `prog.Valid` | [[Zisk.Program.Valid]]: program's instructions sit at distinct addresses below `2³²`, and each one is [[Zisk.Instr.Valid]]: a supported operation that is an instruction ([[Zisk.instructionOps]]) or one the machine runs itself ([[Zisk.mainOps]]), 64-bit immediates, 32-bit offsets and jumps, 1/2/4/8-byte indirect accesses, registers `r1` to `r39` only, each operand from one source and each value stored to one place. The first instruction makes no memory access, as ZisK's BIOS's does not. The data rows are valid ([[Zisk.DataRow.Valid]]), at distinct addresses, and fit in the ROM with the instructions. An instruction that stores its return address (`store_pc`) has it below `2³²`, as ZisK stores it as one 32-bit limb. |
| `w`, `accepts` | A witness for the ZisK system, which the verifier accepts with public inputs `publics`, holding the commitment of `prog`'s ROM. The system is the same for every program ([[Zisk.ziskSystem_system]]). |
| `prog.romCommitment` | [[Zisk.Program.romCommitment]]: the commitment made once per program in preprocessing, of its ROM's columns row by row, the rows past the program repeating its first. That the verifier holds it, and not another program's, is assumed, like holding the right system (the verification key). The verifier only checks that the proof opens it. |
| `∃ input, (∀ a, input a < 256) ∧ …` | Some input, in bytes. The prover chooses it and the verifier never sees it, so this is all a proof can say: the run on some input. A program that wants its input bound hashes it into a public output. |
| `∃ free, …` | Some free values: at each step, the word each of its loads of `a` and `b` sees at `FREE_INPUT_ADDR`, the first word of the input data ([[Zisk.withFree]]). The prover chooses them too, read after read: they are the results of free-input calls (`fcall_get` loads that word), which the program must check itself. |
| `∃ n ≤ MAX_STEPS, …pc = END_PC_ADDR ∧ …c = 0` | After `n` steps of [[Zisk.State.run]] from [[Zisk.State.boot]] `prog input`, whose memory holds the input in the input data's region and the program's data elsewhere, zeros where it has none ([[Zisk.bootMem]]), and whose registers are all 0, the run is at `END_PC_ADDR` with result `0`. `n` is the total number of Main rows. |
| `NoFail n prog input free` | [[Zisk.NoFail]]: none of those `n` steps fails ([[Zisk.State.Fails]]). A step fails if it runs a `HALT` ([[Zisk.Instr.halts]]), the instruction a program halts with on an error, such as a trap, and the one the machine runs where the program has no instruction ([[Zisk.Instr.fallback]]); if it makes a computed jump (`setPc`) from a result of `2³²` or more, since [[Zisk.nextPc]] jumps from the result's low 32 bits only; or if one of its memory accesses ([[Zisk.Instr.accesses]]) touches a byte outside the regions, the input data's, the ROM's and the RAM ([[Zisk.InRegions]]), or one of its writes ([[Zisk.Instr.writes]]) a byte outside the RAM ([[Zisk.InRam]]). No accepted proof has such a step: a `HALT`'s flag would be both 1 and 0, each row's instruction is looked up in the ROM, `set_pc * c[1] = 0`, and the memories hold only the regions' words, the ROM's and the input data's read-only ([[Zisk.ziskSystem_accessRegions]]). So a run that fails has no accepted proof. |
| `OutputsAgree n prog input free (publicOutput publics)` | [[Zisk.OutputsAgree]]: every `PUBOUT` among those `n` steps writes, to an index below 32, the public output the public inputs hold there. |
| `∀ i < NUM_PUBLIC_OUTPUTS, ∃ k < n, WritesOutput …` | [[Zisk.WritesOutput]]: every public output is written by some step. Together with the previous clause, the public outputs are exactly what the run writes. |

A program that does not reach `END_PC_ADDR` within `MAX_STEPS` steps has no accepted proof at all: the conclusion would be false for it.

## The Machine: What “The Run” Means

The run is defined by a small interpreter written for this proof. A state is a program counter, the last result `c`, a byte-addressed memory and registers ([[Zisk.State]]). A step reads the instruction at `pc` from the program, computes its operands, its result and its flag, stores the result, or its return address, if the instruction says so, and moves `pc` ([[Zisk.State.step]]).

{{decl Zisk.State.step source}}

- **Operands** ([[Zisk.Instr.srcA]], [[Zisk.Instr.srcB]]): an immediate of the instruction, the 8 bytes at an address ([[Zisk.load8]]), a register, the previous result `c`, or, for `b`, `indWidth` bytes loaded from `a + offset` ([[Zisk.loadN]]). The registers are `r1` to `r39`: RISC-V's `x1` to `x31`, and eight more the transpiler uses.
- **Result and flag** ([[Zisk.Instr.result]], [[Zisk.Instr.flag]]): for an external operation, [[Zisk.opResult]] and [[Zisk.opFlag]]; Main's own operations are `FLAG` (result 0, flag 1) and `COPYB` (result `b`, flag 0). The free-input calls `FCALL_PARAM`, `FCALL` and `FCALL_GET` run as `COPYB`: what else they do, in ZisK's emulator, is choose the free input, which no constraint checks. `HALT` stops the run with an error.
- **Store** ([[Zisk.Instr.storeValue]], [[Zisk.Instr.store]], [[Zisk.Instr.storeRegs]]): the value stored is the result, or, with `storePc`, the return address `pc + jmp2`. It goes as 8 bytes to a fixed address ([[Zisk.store8]]), or its low `indWidth` bytes to `a + offset` ([[Zisk.storeN]]), little-endian, or to a register.
- **Next pc** ([[Zisk.nextPc]]): a computed jump, a taken branch, or the next instruction.

[[Zisk.opResult]] and [[Zisk.opFlag]] are the semantics of the operations. They were written to match ZisK's emulator, operation by operation, and are the closest thing this proof has to an ISA specification. Their parts per AIR are [[Zisk.aluResult]], [[Zisk.wResult]], [[Zisk.extResult]], [[Zisk.mulResult]] and [[Zisk.divResult]].

{{decl Zisk.opResult source}}

## The Verifier: What “Accepts” Means

A system is a list of AIRs and some global bus terms ([[PilLean.System]]). A witness gives each AIR any number of instances ([[PilLean.System.Witness]]), and the verifier accepts it, with the public inputs `publics` and holding a commitment to the cached columns, when three things hold.

{{decl PilLean.System.Accepts source}}

- Every instance satisfies its AIR's polynomial constraints on every row ([[PilLean.System.Witness.ConstraintsHold]], [[PilLean.Air.ConstraintsHold]]).
- Every bus balances: for each message, the multiplicities of all interactions sum to zero, and each bus carries fewer interactions than `p` ([[PilLean.System.Witness.Balanced]], [[PilLean.BalancedInteractions]]). The interactions are every instance's bus terms evaluated on every row, plus the global terms evaluated on the public inputs.
- Every instance's cached columns open the commitment ([[PilLean.System.Witness.Opens]], [[PilLean.Air.Opens]]).

This is the verifier as an algebraic object. In ZisK, balance is what the LogUp argument establishes and the PIOP, the commitments and Fiat–Shamir make it hold with high probability.

## The AIRs

[[Zisk.ziskSystem]] builds the system from `prog`. The statement uses only its `.system` field ([[PilLean.FormalSystem.system]]), which is the list of AIRs and the global terms, and does not depend on `prog`: the program reaches the verifier only through the commitment of its ROM.

{{decl PilLean.FormalSystem.system source}}

The global terms are [[Zisk.Main.initialState]] and [[Zisk.Main.finalState]] on Main's continuation bus (the run starts at `BOOT_ADDR` with `c = 0`, and ends at `END_PC_ADDR` with `c = 0`), [[Zisk.Mem.memoryStart]] and [[Zisk.InputData.inputStart]] on the memory continuation bus (the RAM's log starts empty, and the inputs' reads at their first word), [[Zisk.RomData.romDataStart]] on RomData's continuation bus, one [[Zisk.publicOutputTerm]] per public output on the operation bus, and one [[Zisk.Main.regInit]] per register on the memory bus (every register starts with 0).

<!-- ## What You Do Not Need to Read

Most of the code is proof, and a mistake there makes the build fail rather than the theorem lie. In particular:

- **Every theorem.** Lean checks them all.
- **Channels and specs.** A channel ([[PilLean.Channel]]) gives a bus a meaning, such as [[Zisk.operation]] for the operation bus. Channels, AIR specs such as [[Zisk.MainSpec]], ledgers and the rank of the system are tools of the proof. They appear in [[Zisk.ziskSystem]] but not in `.system`, so they do not enter the statement. A wrong channel makes some soundness proof impossible; it cannot make a false statement provable.
- **The arguments.** `PilLean/Arguments` proves facts about lists, such as the offline memory check; they are theorems like any other. -->


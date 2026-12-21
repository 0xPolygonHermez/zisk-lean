# Reading the Code

This is a route through the code for anyone who wants to understand all of it. The proof has two
halves, which meet at the ZisK machine:

- **Part I, ZisK's arithmetization** (`ziskSystem_run`): if the verifier accepts a proof, the ZisK
  machine ran the program.
- **Part II, from ZisK to RISC-V** (`riscv_run`): if the ZisK machine ran the transpilation of an
  ELF file, the file's RISC-V program ran too, on sail-riscv's model.

So start with the machine, then read either part; neither needs the other. Each part has two
passes. The first reads only the *spec*: every definition, and the statement of every theorem,
with no proofs. That is enough to know what is claimed, and what each step contributes. The second
pass reads the proofs.

The proof is in [`Zisk/`](../Zisk), the framework it is built on in [`PilLean/`](../PilLean), and
small examples of the framework, one feature each, in [`Examples/`](../Examples).

> [!TIP]
> For the first pass, the [website](../README.md#the-website)'s Explorer shows any module with its proofs
> hidden: the module's own explanation, then each declaration with its docstring and its code,
> each theorem stopping at its statement. Click a name to see its proof and what it uses.
>
> For the second pass, open the file in an editor with the Lean extension: with the cursor inside a proof,
> the infoview shows the goal and the hypotheses at that point, which the text leaves out.

## Start Here: The ZisK Machine

What “the program ran” means for ZisK: a small interpreter, which plays the role of ZisK's ISA
specification.

- [`Memory.lean`](../Zisk/ISA/Memory.lean): the regions of memory (the input data's, the ROM's and
  the RAM), memory as bytes, reading and writing a value of a few bytes (`loadN`, `storeN`) or a
  word (`load8`, `store8`), and the memory a load sees (`withFree`).
- [`Instr.lean`](../Zisk/ISA/Instr.lean): an instruction (`Instr`), when it is valid
  (`Instr.Valid`), and the one the machine runs where the program has none (`Instr.fallback`).
- [`Program.lean`](../Zisk/ISA/Program.lean): a program's data (`DataRow`), a program (`Program`,
  `Program.Valid`) and the instruction at an address (`Program.at`).
- [`Machine.lean`](../Zisk/ISA/Machine.lean): the state (`State`), the memory the run starts with (`bootMem`),
  one step (`State.step`), and the outputs.
- [`Opcodes.lean`](../Zisk/ISA/Opcodes.lean) and [`Operations.lean`](../Zisk/ISA/Operations.lean): the
  op codes, and what each operation computes and says about the public outputs.
- [`Bios.lean`](../Zisk/ISA/Bios.lean): ZisK's BIOS, the instructions every program starts and
  ends with (`Zisk.bios`), and what a run does there (`bios_start`, `bios_output`, `bios_end`).
  Part I needs only that it is part of the program; Part II goes through it at the start and at
  the exit.

# Part I: ZisK's Arithmetization

From an accepted proof to a run of the ZisK machine: `ziskSystem_run`, in
[`Zisk/Correct.lean`](../Zisk/Correct.lean).

## Pass 1: The Spec

Steps 1 and 2 are the part of PIL Lean you have to trust, step 3 is the framework's method, and the
rest are ZisK. The machine, read above, is what the statement ends on.

**1. AIRs as data.** Read [`PilLean/IR/Expr.lean`](../PilLean/IR/Expr.lean) and
[`PilLean/IR/Air.lean`](../PilLean/IR/Air.lean).

- `Expr` is the constraint language. Its constants are integers, so an AIR does not depend on a
  field, and a column is read at a row offset: `witness c 1` is column `c` on the next row.
- `BusTerm` is the content of an interaction: a bus, a multiplicity and a message,
  added on every row or once per instance.
- `Air` is a table: its witness, fixed and cached columns, its air values, its constraints and its
  bus terms. A cached column is filled in by the prover but committed apart, once per program; the verifier holds the commitment, and every instance must open it.

To see how a PIL `airtemplate` becomes an AIR, read [`Examples/IsZero.lean`](../Examples/IsZero.lean) and [`Examples/Counter.lean`](../Examples/Counter.lean).

**2. What the verifier checks.** Read [`PilLean/Semantics/Air.lean`](../PilLean/Semantics/Air.lean),
[`PilLean/Semantics/Interaction.lean`](../PilLean/Semantics/Interaction.lean) and
[`PilLean/Semantics/System.lean`](../PilLean/Semantics/System.lean).

- `Instance` is one filled-in AIR.
- `Expr.eval` evaluates an expression on a row, in any ring.
- `Air.ConstraintsHold`: every constraint is zero on every row.
- `Air.interactions` lists what an instance puts on the buses: every row term on every row, then
  every instance term once.
- `BalancedInteractions`: on a bus, the multiplicities of each message add up to zero.
  would balance with no push.
- `System`, `System.Witness` and `System.Accepts`: a system is a list of AIRs and global terms; a
  witness has any number of instances of each AIR; the verifier accepts, when all constraints hold and every bus balances.

Steps 1 and 2 are the whole model of PIL and its verifier. The rest of `PilLean` is a method for
proving things about it.

**3. Meanings, and how they compose.** Read
[`PilLean/Security/Channel.lean`](../PilLean/Security/Channel.lean),
[`PilLean/Security/Air.lean`](../PilLean/Security/Air.lean) and [`PilLean/Security/System.lean`](../PilLean/Security/System.lean).

- `Channel` gives a bus a meaning: a predicate on its messages. Through `Channel.toRaw`, a push
  must establish it and a pull may assume it. A `Channel.counted` bus has no predicate: its
  meaning comes from counting.
- `Rank` and `Air.Soundness`: soundness of one AIR for a rank on messages. On any instance whose
  constraints hold, each push meets its requirement from the guarantees of lower rank, and all the
  guarantees give its spec.
- `FormalAir` is an AIR with its spec, its soundness proof for every rank that meets what it needs,
  and the ledger of each counted bus it uses.
- `FormalSystem`: AIRs on one channel assignment and one rank, with the proof that the rank meets
  what every AIR needs. The order of the AIRs does not matter.
- `System.Soundness`, and the two theorems that conclude it: `FormalSystem.soundness` and
  `FormalSystem.matched`.

Then read the examples. [`Examples/Doubling.lean`](../Examples/Doubling.lean) is the smallest system:
one AIR proves facts on a bus, another assumes them, and the system puts the two proofs together.
[`Examples/Liar.lean`](../Examples/Liar.lean)
shows why ranks are needed: without them, local soundness and balance prove nothing.
[`Examples/SharedBus.lean`](../Examples/SharedBus.lean) relies on some messages of a bus and proves
others, ranked apart.
[`Examples/Permutation.lean`](../Examples/Permutation.lean) is a counted bus: its meaning comes from
counting, and the ledgers give that one column is a permutation of another.
[`Examples/Segments.lean`](../Examples/Segments.lean) chains the segments of a run by counting on a
continuation bus, as ZisK's Main and Mem do.
[`Examples/FibonacciSq/`](../Examples/FibonacciSq) is a complete small system, from its AIRs to what
an accepted proof shows.

Two more examples isolate what most ZisK AIRs rely on.
[`Examples/Limbs.lean`](../Examples/Limbs.lean) turns equations in the field into equations on numbers,
by range-checking 16-bit limbs, and shows the false push an unchecked result allows.
[`Examples/Selector.lean`](../Examples/Selector.lean) shows why every selector must be boolean: an
`assumes` with selector `-1` is a push that nothing justifies.

**4. The statement.** Read `ziskSystem` in [`Zisk/System.lean`](../Zisk/System.lean). The statement uses
only its `.system`: the list of AIRs, built from the program, and the global terms. At this point
you have read every trusted definition except the AIRs themselves.

**5. The AIRs.** Each AIR is a transcription of ZisK's PIL, and checking it is a comparison. For
each one, put side by side its PIL, its Lean value, and the “Differences from ZisK” section of its
docstring. Smallest first:

| AIR | Lean | PIL |
|---|---|---|
| Range tables | `rangeTableAir`, `dualRangeAir` | quoted in [`PilLean/Std/RangeTable.lean`](../PilLean/Std/RangeTable.lean), [`Zisk/Airs/DualRange.lean`](../Zisk/Airs/DualRange.lean) |
| ROM | `romAir` | quoted in [`Zisk/Airs/Rom.lean`](../Zisk/Airs/Rom.lean) |
| BinaryAdd | `binaryAddAir` | [`binary_add.pil`](../Zisk/Airs/Binary/pil/binary_add.pil) |
| Binary | `binaryAir`, `binaryTableAir` | [`binary.pil`](../Zisk/Airs/Binary/pil/binary.pil), [`binary_table.pil`](../Zisk/Airs/Binary/pil/binary_table.pil) |
| BinaryExtension | `binaryExtensionAir`, `binaryExtensionTableAir` | [`binary_extension.pil`](../Zisk/Airs/Binary/pil/binary_extension.pil), [`binary_extension_table.pil`](../Zisk/Airs/Binary/pil/binary_extension_table.pil) |
| Arith | `arithAir`, `arithTableAir`, `arithRangeTableAir` | [`Arith/pil/`](../Zisk/Airs/Arith/pil) |
| Main | `mainAir` | quoted in [`Zisk/Airs/Main.lean`](../Zisk/Airs/Main.lean) |
| Mem | `memAir` | [`mem.pil`](../Zisk/Airs/Mem/pil/mem.pil) |
| InputData | `inputDataAir` | [`input_data.pil`](../Zisk/Airs/Mem/pil/input_data.pil) |
| RomData | `romDataAir` | [`rom_data.pil`](../Zisk/Airs/Mem/pil/rom_data.pil) |
| MemAlignByte | `memAlignByteAir` | [`mem_align_byte.pil`](../Zisk/Airs/Mem/pil/mem_align_byte.pil) |
| MemAlign | `memAlignAir`, `memAlignRomAir` | [`mem_align.pil`](../Zisk/Airs/Mem/pil/mem_align.pil), [`mem_align_rom.pil`](../Zisk/Airs/Mem/pil/mem_align_rom.pil) |

The tables' fixed columns are Lean functions written from ZisK's generators, so they are part of
the comparison too (`binaryTable`, `extOut`, `arithTableRows`).

**6. The intermediate specs.** These are not trusted: a wrong one would make a proof fail, not the
theorem lie. But they are the skeleton of the proof, and reading them first makes the proofs
readable.

- The operation bus: `operation`, `OpSpec` and `supportedOps`. A message promises the result of a
  supported operation on 32-bit limbs.
- Main: `MainSpec`, with `Main.RowReads` and `Main.LoadsFrom`. Every row is one step of the
  machine, from any memory and registers its loads agree with.
- Registers: `Link`, `LinkChain` and the statement of `chain_of_links` in
  [`PilLean/Arguments/Links.lean`](../PilLean/Arguments/Links.lean), and `RegsRow` in
  [`Zisk/Registers.lean`](../Zisk/Registers.lean).
- Memory, as lists: `MemAccess` and `LogFrom` in
  [`PilLean/Arguments/Memory.lean`](../PilLean/Arguments/Memory.lean), and the memories' own bounds
  (`MemBounds`, `InputBounds`).
- Segments: the statement of `chain_of_counts` in
  [`PilLean/Arguments/Chain.lean`](../PilLean/Arguments/Chain.lean).
- Relays: `MemOp`, `Tree` and the statement of `resolve` in
  [`PilLean/Arguments/Relay.lean`](../PilLean/Arguments/Relay.lean).
- The run: `Rows` and `RowStarts` in [`Zisk/Correct.lean`](../Zisk/Correct.lean).

## Pass 2: The Proofs

In the order in which they build on each other. Most long proofs name their steps in `--`
comments; read those first, then the steps you doubt.

**1. The framework.**

- `RawChannel.guarantees_of_pushes`: on a balanced bus, a pull's guarantee holds once every push
  of its message meets its requirement. It rests on `exists_push_of_pull`: a pull has a push of
  the same message.
- `FormalSystem.soundness`, by strong induction on the rank: if every interaction of rank below
  `n` gets its guarantee, every push of rank `n` meets its requirement, by its AIR's soundness, so
  by balance every interaction of rank `n` gets its guarantee too. Then all guarantees hold, and so
  every spec.
- `FormalSystem.matched`: on a counted bus, balance is counting (`pushesOn_perm_pullsOn`), and each
  AIR's ledger says what it pushes and pulls there.
- `fibonacciSq_correct` uses the framework end to end on something small.

**2. One AIR.** `binaryAddAir_soundness` is the template: `Air.soundness_of_rows` reduces
soundness to one row, and the row is arithmetic on two limbs and a carry. `romAir_soundness` is
the same for a table. `mainAir_step` is the largest proof of this kind: every row of Main is one
step of the machine.

**3. Arguments on lists.** No field and no AIR: lists and natural numbers.

- `chain_of_counts`: counting on a continuation bus makes segments one chain.
- `chain_of_links` and `keyed_chains`: counting on the memory bus makes each register's accesses
  one chain.
- `reads_of_log` and `loads_of_log`: the offline memory check.
- `steps_distinct`: steps do not wrap around the field.
- `resolve` and `closed_no_store`: relays resolve to what the roots hold.

**4. The system.**

- `ziskRank` and the `ranked` field of `ziskSystem`: the rank, and what each AIR needs of it.
- `ziskSystem_segments`, `ziskSystem_memLog`, `ziskSystem_inputs` and `ziskSystem_romData`: the
  arguments on lists, applied to Main's, Mem's, InputData's and RomData's segments.
- `ziskSystem_resolve`, `load_tree` and `store_tree`: every access of Main resolves through
  MemAlign and MemAlignByte to words the memories hold.
- `ziskSystem_regs`: every read of a register returns the last value written to it.

**5. The run.** `run_of_rows` is an induction on the rows: if row `t` starts from the run's state
after `t` steps and its loads read the run's memory, row `t + 1` does too. `ziskSystem_run`
assembles everything above.

**6. The arithmetic.** `arithAir_row`,
[`BinaryExtensionOps.lean`](../Zisk/Airs/Binary/BinaryExtensionOps.lean) and
[`BinaryRun.lean`](../Zisk/Airs/Binary/BinaryRun.lean) show that chunk and byte equations compute
the operations of `opResult`. They are long case analyses, and their module docstrings and
statements say more than their proofs. Leave them for last.

# Part II: From ZisK to RISC-V

From a run of the ZisK machine on the transpilation of an ELF file to a run of the file's RISC-V
program: `riscv_run`, in [`Zisk/RiscV/Correct.lean`](../Zisk/RiscV/Correct.lean). It joins Part
I's theorem to `riscv_run_of_translates`, which turns any run of ZisK on a transpilation into a
run of RISC-V. [`Zisk/RiscV/README.md`](../Zisk/RiscV/README.md) gives the shape of the proof, and
every place where ZisK and RISC-V differ; read it first, and keep it open. The RISC-V model is
sail-riscv's, generated to Lean, and riscv-lean's, proved equivalent to it: see
[Toolchain and Dependencies](../README.md#toolchain-and-dependencies).

## Pass 1: The Spec

Steps 1 to 3 are what you have to trust on this side, besides sail-riscv's model itself: what a
RISC-V run is, which programs the theorem is about, and what it leaves out. Step 4 is ZisK's
transpiler, which the theorem does not trust: it is a hypothesis about ZisK's code, met by the
model of it that step 5 reads.

**1. The RISC-V machine.** Read [`Zisk/RiscV/Machine.lean`](../Zisk/RiscV/Machine.lean). Sail's
model is a program of effects for each instruction and for the step; the machine answers them.

- `RvState`: every register of the model, memory as a total function of the address, and the
  word at the pc.
- `interpret`: Sail's sequential interpreter, but for ZisK's three points, which the module
  docstring lists: memory is total, the free input sits at its address, and a value the model
  leaves undefined is any value.
- `Zisk.RiscV.step` and `Zisk.RiscV.run`: Sail's step, but for how ZisK's runs end: a return to
  the initial return address (`RA0`) or the exit system call is a success, a trap is a failure.
- `IsStart`: where a run starts, as ZisK's BIOS leaves it.
- The regions Sail's model lets a program access are ZisK's (`ziskRegions`, in
  [`Sail/Mem.lean`](../Zisk/RiscV/Sail/Mem.lean)).

**2. The programs.** What “the file's RISC-V program” is.

- [`Transpiler/ElfFile.lean`](../Zisk/RiscV/Transpiler/ElfFile.lean): how the bytes of an ELF file
  are read (`collectElfPayload`), and what `elf2rom` checks of them (`elf2romError`).
- [`Transpiler/Elf.lean`](../Zisk/RiscV/Transpiler/Elf.lean): what is read, `ElfPayload`, its
  sections by permission, and when it is one the proof covers (`ElfPayload.WellFormed`).
- [`Transpiler/Program.lean`](../Zisk/RiscV/Transpiler/Program.lean) and
  [`Transpiler/ElfValid.lean`](../Zisk/RiscV/Transpiler/ElfValid.lean): a RISC-V program as ZisK
  loads it (`RvProgram`, `RvProgram.mem0`), and the one a payload is (`ElfPayload.toRv`).

**3. What the theorem leaves out.** Read
[`Simulation/Relation.lean`](../Zisk/RiscV/Simulation/Relation.lean) for `Breaks`, beside the
differences of the RISC-V README: what a program must not do, at any step, for the theorem to say
anything. It uses `decode`, in [`Decode.lean`](../Zisk/RiscV/Decode.lean): the words ZisK's
transpiler translates, as `Inst`; a word it does not decode is one the theorem leaves out. In the
same file, `InRegionsUntil` is the hypothesis still to be proved from the AIRs: ZisK's memory
accesses stay in its regions.

**4. The transpiler.** Read [`Transpiler/Translate.lean`](../Zisk/RiscV/Transpiler/Translate.lean):
the ZisK instructions ZisK's transpiler emits for each RISC-V instruction (`translate`), and that
the machine can run them (`translate_valid`). Then `Translates`, in
[`Transpiler/Program.lean`](../Zisk/RiscV/Transpiler/Program.lean): what it means for a ZisK program
to be the transpilation of a RISC-V program, which is all `riscv_run_of_translates` asks of it.

**5. The statements.** `elf2rom` and `transpileElf`: ZisK's transpiler of an ELF file, before its
ROM optimizer. Then `riscv_run_of_translates`, for any transpilation, and `riscv_run`, for the one
`elf2rom` builds. Every RISC-V ELF file `elf2rom` accepts has one (`exists_translation`).

## Pass 2: The Proofs

In the order in which they build on each other. The proofs about Sail's model are long, but
mechanical: they run the model a part at a time, with the tactics of
[`Sail/Interpret.lean`](../Zisk/RiscV/Sail/Interpret.lean) and
[`Sail/Decode.lean`](../Zisk/RiscV/Sail/Decode.lean), whose module docstrings explain them.

**1. The model, instruction by instruction.** [`Zisk/RiscV/Sail/`](../Zisk/RiscV/Sail).

- The decoder: on a word our decoder reads, Sail's decoder returns the same instruction
  (`sail_decode_reg`, `sail_decode_imm`, `sail_decode_load`, `sail_decode_jal`, and their kin).
- The step: on ZisK's profile, Sail's step fetches, decodes, executes and moves the pc, and nothing
  else ([`Sail/Step.lean`](../Zisk/RiscV/Sail/Step.lean)).
- What each kind of instruction does to the state:
  [`Sail/Exec.lean`](../Zisk/RiscV/Sail/Exec.lean),
  [`Sail/Access.lean`](../Zisk/RiscV/Sail/Access.lean) for the loads and stores, and
  [`Sail/Jumps.lean`](../Zisk/RiscV/Sail/Jumps.lean).

**2. The operations.** [`Zisk/RiscV/Alu/`](../Zisk/RiscV/Alu): the value a ZisK operation
computes is the value RISC-V computes for the instruction it translates (`opResult_sailRFun`,
`opResult_sailIFun`). This is where the transpiler's choice of operation is checked.

**3. One step.** [`Simulation/Basic.lean`](../Zisk/RiscV/Simulation/Basic.lean) and
[`Simulation/Imm.lean`](../Zisk/RiscV/Simulation/Imm.lean): a step of RISC-V and the one or two
steps of its transpilation keep the states related (`Related`), one theorem per kind of
instruction. `step_related_reg` is the template; the jumps and the memory accesses are the
delicate ones (`step_related_jalr`, `step_related_load`, `step_related_store`). The start is
`start_related`.

**4. The run.** In [`Zisk/RiscV/Correct.lean`](../Zisk/RiscV/Correct.lean): `step_related`
gathers the kinds, `step_failure` and the exits (`step_exit_success`) say what ZisK does where
RISC-V stops, and `simulate` and `simulate_spec` build the RISC-V run ZisK's follows, by
induction. `riscv_run_of_translates` puts it together with `ziskSystem_run`.

**5. The ELF file.** `elf2rom_ok`, in
[`Transpiler/ElfFile.lean`](../Zisk/RiscV/Transpiler/ElfFile.lean): what `elf2rom` accepts is a
well-formed payload, and its program is `transpileElf`'s. `transpileElf_translates`, in
[`Transpiler/ElfValid.lean`](../Zisk/RiscV/Transpiler/ElfValid.lean): that program is a
transpilation. `riscv_run` joins them to `riscv_run_of_translates`.

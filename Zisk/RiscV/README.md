# ZisK and RISC-V

ZisK proves runs of its own machine (`Zisk/ISA/`), but its users write RISC-V programs, which its
transpiler turns into ZisK programs. This folder links the two. The goal is one end-to-end theorem:
**if the verifier accepts a proof for the transpilation of a RISC-V program `P`, then `P`, run as
RISC-V on the same input, exits successfully with the outputs the proof publishes.**

That theorem is only as true as ZisK and RISC-V agree, and they do not agree everywhere: on traps,
on `ecall`, on where the registers live, on what a CSR is. [Where ZisK and RISC-V
Differ](#where-zisk-and-risc-v-differ), below, lists each disagreement and how the theorem handles
it. It is as much a part of the statement as the Lean code is.

## The Shape of the Proof

`riscv_run` is stated for the ZisK program ZisK's transpiler builds of the bytes of an ELF file
(below). It
composes ZisK's own theorem, `ziskSystem_run` (an accepted proof gives a run of ZisK's
machine that reaches `END_PC_ADDR`), with a simulation of the RISC-V run by ZisK's:

- **Start** (`start_exists`, `start_related`): the machine has a start, and it is related to ZisK's
  run once ZisK's BIOS has jumped to the program.
- **Step** (`step_related`): each RISC-V step that goes on is matched by the one or two ZisK steps
  of its transpilation, and the states stay related, unless ZisK's step halts. It is proved by the
  instruction our decoder reads, from one theorem per kind. Each takes a step with any status and
  says which it is: one that cannot fail goes on; a jump goes on, or fails where ZisK halts. The
  kinds:
  - the 49 register operations of the opcodes `OP` and `OP-32` that take one ZisK step
    (`step_related_reg`): the base ones, M's, and those of Zba, Zbb, Zbs and Zbkb;
  - the 4 `.uw` operations of Zba, which take two (`step_related_uw`);
  - `jal`, `jalr` and the branches (`step_related_jal`, `step_related_jalr`,
    `step_related_branch`), `jalr` in one ZisK step or two, when ZisK's jumps are from and to
    addresses below `2³²` (`JumpsUntil`), as an accepted proof's are (`jumpsUntil_of_run`). A
    target `4k + 2` traps (`interpret_try_step_trap`), and a step that lands at `TRAP_ADDR` fails;
    ZisK then lands where its program has no instruction (`Translates.holes`), and halts;
  - the loads and the stores (`step_related_load`, `step_related_store`), when ZisK's access is
    in its regions and its writes in its RAM (`InRegionsUntil`), as an accepted proof's are
    (`inRegionsUntil_of_noFail`).
  - the operations with an immediate (`step_related_imm`), the shifts by an immediate, Zbb's
    rotations and Zbs's bit operations by one included (`step_related_shift`), the operations on
    one register of Zbb and Zbkb (`step_related_unary`), `lui` and `auipc` (`step_related_lui`,
    `step_related_auipc`), and the fences, which do nothing on either side
    (`step_related_fence`);
  - `ecall`, which is an exit (below), or breaks.
- **Halt** (`step_halt`): on a word the transpiler makes a halt (`ebreak`, a reserved word), ZisK
  halts, whatever RISC-V does.
- **Failure** (`step_failure`): a RISC-V step that fails is matched by a ZisK step that halts or
  accesses memory outside ZisK's regions, neither of which ZisK can prove. It is proved from the
  same theorems as `step_related`.
- **Exit** (`step_exit_success`, `step_exit_error`): an exit with code 0 is matched by ZisK
  publishing the same output words and ending; an exit with another code, by ZisK never ending
  without failing first. The program returns to the BIOS (`publishesFrom_of_return`), or makes the
  exit system call, whose transpilation jumps to the BIOS's handler (`bios_exit_zero`,
  `bios_exit_halt`).
- **Run** (`simulate`, `simulate_spec`): the RISC-V run ZisK's follows, each of its steps matched
  with a step of ZisK's run, its free input ZisK's free value there (`simFree`). By induction, it
  has broken, or exited with code 0 and ZisK's outputs, or goes on related to ZisK's run. ZisK's
  run reaches `END_PC_ADDR` and stays there (`bios_end`), where the program has no code: so the
  RISC-V run cannot go on forever without breaking.

ZisK's run is a function of its input and free values, so the run `ziskSystem_run` gives is the one
the simulation follows. It ends, and no step of it fails (`NoFail`), so the RISC-V run cannot have
failed: it exited with code 0.

The start and the exits go through ZisK's BIOS (`Zisk/ISA/Bios.lean`), checked against the ROM rows
ZisK's `rom_layout.rs` builds: its theorems say what ZisK's run does there (`bios_start`,
`bios_output`, `bios_exit_zero`, `bios_exit_halt`, `bios_ecall_return`).

## The Transpiler of an ELF File

The simulation holds for any ZisK program that is the transpilation of the RISC-V program
(`Translates`) and valid (`Program.Valid`): `riscv_run_of_translates`, which will apply to ZisK's
own ROM once its optimizer is verified. `Transpiler/Elf.lean` builds one the way ZisK's transpiler
(`elf2rom`) does, from what it takes of an ELF file (`ElfPayload`: the entry, and the executable,
read-only and writable segments): `transpileElf`. It puts the BIOS, the translation of each word of
the code, with the internal addresses ZisK's counter hands out, and the data rows of the read-only
segments, merged and padded as `merge_ro_sections` does, and of the others, trimmed, merged and cut
as `normalize_rw_data_sections` does. The same payload is a RISC-V program (`ElfPayload.toRv`).

`Transpiler/ElfValid.lean` proves that, for every payload ZisK's transpiler accepts
(`ElfPayload.WellFormed`) whose program fits in the ROM (`ElfPayload.Fits`), `transpileElf` is the
transpilation of the payload's RISC-V program (`transpileElf_translates`), and valid
(`transpileElf_valid`): such a program exists (`exists_translation`).

`Transpiler/ElfFile.lean` reads the payload of the file's bytes as ZisK does
(`collect_elf_payload_from_bytes`, with the `elf` crate's parsing): `collectElfPayload`. With
`elf2rom`'s own checks of it (the entry, where the read-only segments are, the alignment of the
merged ones) and `transpileElf`, it is the whole transpiler: `elf2rom`. What it accepts is a payload
the proof covers, whose program fits in the ROM (`elf2rom_ok`). `riscv_run` assumes only that
`elf2rom` accepts the file, and is `riscv_run_of_translates` for its program.

It is ZisK's transpiler in its default build, for a program that makes no zkvmcall (no ZisK library
is merged), with these differences:

- **Before the ROM optimizer.** ZisK runs `optimize_rom` on the ROM it builds (simplification, jump
  threading, constant and address folding, constant indirect jumps). `transpileElf` is the ROM
  before it, which ZisK builds with `RomOptPasses::NONE`. The passes are to be verified on their
  own.
- **Readable code, whole instructions.** `elf2rom` rejects an executable segment that is not
  readable (see [12](#12-execute-only-code-is-not-readable)), which ZisK accepts with a warning. An
  executable segment must also hold whole instructions, a multiple of 4 bytes, which ZisK now
  checks too (it asked only for an even length).
- **Fitting in the ROM.** `elf2rom` rejects a program whose instructions and data rows do not fit
  in the ROM (`ElfPayload.Fits`), which ZisK leaves to the prover.
- **Words our decoder does not read.** An atomic, a CSR instruction or an illegal word gets no
  instruction, where ZisK translates the atomics and the CSR instructions, and counts their internal
  steps. A run reaches none of them without breaking (`Breaks`), and `Translates` asks nothing of
  them, so ZisK's own ROM is a transpilation too.

`riscv_run` assumes nothing of ZisK's run beyond the accepted proof. That the run accesses no
memory outside its regions, and writes none outside its RAM (`InRegionsUntil`), follows from
`ziskSystem_run`: such an access is a failure of ZisK's machine (`State.Fails`), which no accepted
proof shows, since the memory AIRs hold only the regions' words and `RomData` and `InputData` are
read-only (`ziskSystem_accessRegions`).

## Where ZisK and RISC-V Differ

Each difference either makes the theorem false for some programs, or is a convention the theorem
has to state. Each one is handled in one of four ways:

- **Profile**: sail-riscv's configuration for ZisK (above) makes RISC-V behave as ZisK does.
- **Machine**: `Machine.lean` states it as a convention of the execution environment, as any RISC-V
  platform states its own (where a program starts, how it ends).
- **Precondition**: the theorem assumes the program does not do it (`Breaks`, or `Translates`).
  Compiled programs normally do not, but the user carries the assumption.
- **Out of scope**: not handled yet. A program that does it is outside the theorem.

Under each difference, **In the Lean** says where the statement handles it, and **Status** says
whether we checked ZisK's side against its source, and where (paths in ZisK's repository).

### Summary

| # | Difference | Handled by | In the Lean | Could ZisK change it? |
|---|---|---|---|---|
| [1](#1-extensions-zisk-does-not-implement) | Extensions ZisK does not implement | Profile | `decode`, `Breaks` | Not needed |
| [2](#2-a-trap-ends-the-run) | A trap ends the run | Machine | `TRAP_ADDR`, `step` | Possibly: trap to a handler |
| [3](#3-ecall-overwrites-ra) | `ecall` overwrites `ra` | Precondition | `Breaks` | **Yes**: keep `ra`, use `mepc` |
| [4](#4-where-a-run-starts-and-how-it-ends) | Where a run starts and how it ends | Machine | `IsStart`, `step`, `bios` | Not needed: a convention |
| [5](#5-memory-three-regions) | Memory: three regions | Profile | `InRegionsUntil` | Not needed |
| [6](#6-zisks-registers-live-in-the-ram) | ZisK's registers live in the RAM | Precondition (or profile) | `Breaks` | **Yes**: keep them out of the program's RAM |
| [7](#7-csrs-are-plain-memory-cells) | CSRs are plain memory cells | Precondition | `Breaks` | Partly |
| [8](#8-zisks-calls-hijack-csr-numbers) | ZisK's calls hijack CSR numbers | Out of scope | `Breaks` | **Yes**: a custom extension, or `ecall` |
| [9](#9-the-free-input) | The free input | Machine | `interpret`, `Breaks` | Not needed: an input device |
| [10](#10-lrsc-keep-no-reservation) | `lr`/`sc` keep no reservation | Out of scope | `Breaks` | **Yes**: one reservation register |
| [11](#11-code-runs-only-from-what-was-transpiled) | Code runs only from what was transpiled | Precondition | `Breaks` | Partly |
| [12](#12-execute-only-code-is-not-readable) | Execute-only code is not readable | Precondition | `Translates`, `WellFormed.readable` | **Yes**: copy code into the ROM data |

### 1. Extensions ZisK does not implement

- **RISC-V**: an implementation chooses its extensions; an instruction of one it does not implement
  raises an illegal-instruction exception.
- **ZisK**: its transpiler, in its default build, translates RV64I, M, A, Zba, Zbb, Zbs, Zbkb,
  Zicsr and Zifencei. Compressed instructions (C) are behind a feature off by default: a word that
  starts with a 16-bit instruction is illegal as a whole, and becomes a halt with an error. The floats (F, D), Zbc, Zbkc, Zbkx and Zicond are behind
  features off by default too, but an instruction of theirs makes the transpiler fail (it panics),
  so no ROM comes out. A word of no instruction is reserved, and becomes a halt with an error.
- **Handled by**: the profile enables exactly these extensions, so RISC-V's illegal instruction and
  ZisK's halt are both a failure of the run (with 2).
- **In the Lean**: `decode` covers less than the profile for now (not A, not the CSR
  instructions); `Breaks` assumes away a program word it does not decode. A word ZisK reserves
  decodes to `.reserved`; on it, as on `ebreak` (`Inst.halts`), ZisK's run halts, whatever RISC-V
  does (`step_halt`): no accepted proof gets there.
- **Status**: verified (`transpilers/riscv/Cargo.toml`, features; `riscv_decoder.rs`,
  `riscv_interpreter.rs`; `riscv2zisk_context.rs`, `Reserved => halt_with_error`).

### 2. A trap ends the run

- **RISC-V**: an exception (a fault, an illegal instruction) traps: the hart jumps to the handler at
  `mtvec`, which may handle it and resume the program.
- **ZisK**: there is no trap; a fault or an illegal instruction is a halt with an error, a run that
  cannot be proved.
- **Handled by**: the machine. It points `mtvec` outside every region, and a step that traps ends
  the run in failure. A program that relies on a trap handler (to emulate misaligned accesses, say)
  is not one ZisK can run.
- **In the Lean**: `IsStart` sets `mtvec` to `TRAP_ADDR`; `step` reports a failure when the pc
  lands there. Sail's exception handler, in machine mode, sends the pc to `mtvec`
  (`interpret_exception_handler`), so a step that traps ends there (`interpret_try_step_trap`): a
  jump to a target that is not a multiple of 4 does.
- **Could ZisK change it?** Possibly: ZisK already keeps `mtvec` in a CSR cell; a trap could jump
  there, as RISC-V does. Whether it is worth it depends on whether programs need handlers.
- **Status**: verified for halts (`halt_with_error`); the machine's convention is ours.

### 3. `ecall` overwrites `ra`

- **RISC-V**: `ecall` raises an environment-call exception and changes no general register; the
  handler returns with `mret` to `mepc`.
- **ZisK**: `ecall` jumps to the BIOS's handler and stores the return address `pc + 4` in `ra`
  (`x1`), which the program loses.
- **Handled by**: a precondition, for now: the program makes no `ecall` but the exit system call
  (`a7 = 93`), which does not return, so `ra` does not matter. The machine ends the run there.
- **In the Lean**: `Breaks` assumes away any other `ecall`; `step` ends the run at the exit call.
- **Could ZisK change it?** **Yes**: store the return address where RISC-V does (`mepc`, a CSR
  cell), or in one of ZisK's own registers (`r32`–`r39`), and leave `ra` alone. Then every `ecall`
  is RISC-V's, and the precondition goes.
- **Status**: verified (`riscv2zisk_context.rs`, `ecall`; `Transpiler/Translate.lean`, `ecall`,
  checked against the Rust).

### 4. Where a run starts and how it ends

- **RISC-V**: the standard says neither; a platform does (a reset address, a boot loader, a test
  device that stops the simulation).
- **ZisK**: its BIOS starts the program at its entry with `a0` = the input's address, `a1` = the
  output's, `ra` = a return address into the BIOS; the run ends in success when the program returns
  there, or makes the exit system call (`ecall`, `a7 = 93`) with `a0 = 0`; the output is the words
  at `OUTPUT_ADDR`.
- **Handled by**: the machine, as conventions of the execution environment.
- **In the Lean**: `IsStart` and `step` on the RISC-V side; on ZisK's side, the BIOS (`bios`) and
  its theorems (`bios_start`, `bios_output`, `bios_exit_zero`, `bios_exit_halt`).
- **Status**: verified (`core/src/rom_layout.rs`: `store("reg", 10)`, `store("reg", 11)`,
  `store_pc("reg", 1)`, `CAUSE_EXIT = 93`).

### 5. Memory: three regions

- **RISC-V**: a platform declares its memory regions and what each allows (PMAs).
- **ZisK**: the input (read-only), the ROM (read-only: the program's code and constants) and the RAM
  (read and write); an access outside them, or against them, cannot be proved.
- **Handled by**: the profile declares exactly these regions, with these permissions, so an access
  outside them is an access fault (a failure, with 2) on both sides.
- **In the Lean**: `step_failure` matches a RISC-V access fault with a ZisK access outside the
  regions, or a ZisK write to the input or the ROM, either of which is a failure of ZisK's machine
  (`State.Fails`) and so has no accepted proof (`ziskSystem_accessRegions`).
- **Status**: verified (`core/src/mem.rs`; `config/zisk_profile.py` and the generated
  `sail_model_init`, which sets `pma_regions`).

### 6. ZisK's registers live in the RAM

- **RISC-V**: the registers are not memory.
- **ZisK**: its registers `r0`–`r39` have slots at the start of the system area, in the RAM
  (`SYS_ADDR`); the CSRs and the output follow.
- **Handled by**: a precondition: the program accesses none of the system area but the output. Or,
  better, the profile: leave the system area out of the regions, so an access there faults on the
  RISC-V side too.
- **In the Lean**: `Breaks` assumes away a load or store that touches the system area
  (`TouchesSystemArea`); `Related` leaves the system area out of the memory it compares.
- **Could ZisK change it?** **Yes**: put the system area outside the program's RAM, or make the
  memory machines refuse program accesses there.
- **Status**: the layout is verified (`core/src/mem.rs`); what ZisK does when a program accesses a
  register slot is to verify.

### 7. CSRs are plain memory cells

- **RISC-V**: each CSR has a meaning: `mstatus`, `mtvec`, the counters (`cycle`, `instret`, `time`),
  read-only and WARL fields.
- **ZisK**: a CSR is an 8-byte cell at `CSR_ADDR + 8·csr`; `csrrw` and friends read and write it,
  with none of those meanings (`cycle` reads what the cell holds).
- **Handled by**: a precondition: the program accesses no CSR (bar reading `marchid`, which ZisK's
  BIOS sets to ZisK's ID, as the profile does).
- **In the Lean**: `decode` has no CSR instruction yet, so `Breaks` assumes away all of them,
  `marchid` included.
- **Could ZisK change it?** Partly: give the CSRs programs use (`cycle`, `instret`) their meaning,
  or refuse the others.
- **Status**: verified (`riscv2zisk_context.rs`, `csrrw`: a store to `CSR_ADDR + csr·8`).

### 8. ZisK's calls hijack CSR numbers

- **RISC-V**: vendor-specific instructions go in the opcode space reserved for them (custom-0 to
  custom-3), or through `ecall`.
- **ZisK**: precompiles (hashes, elliptic curves, big integers, DMA) and the free-input calls
  (`fcall`) are accesses to particular CSR numbers (from `0x800`; `0x8C0`, `0x8F0`, `0xFFE`), some
  followed by instructions that carry more operands.
- **Handled by**: out of scope: the first theorem is about programs that make no such call.
- **In the Lean**: as for 7: they are CSR instructions, which `decode` does not cover, and `Breaks`
  assumes away.
- **Could ZisK change it?** **Yes**: a custom extension (an `Xzisk` in custom opcode space), which
  RISC-V tools and models can describe; or calls through `ecall`, as SP1 does. Either gives the
  calls a standard place.
- **Status**: verified (`riscv2zisk_context.rs`: `CSR_PRECOMPILED`, `CSR_FCALL_ADDR_START = 0x8C0`,
  `CSR_FCALL_PARAM_ADDR_START = 0x8F0`, `CSR_FCALL_GET_ADDR = 0xFFE`).

### 9. The free input

- **RISC-V**: nothing to say: it is a device.
- **ZisK**: an 8-byte load of `FREE_INPUT_ADDR` returns a value the prover chooses, at each read
  (the answer of the last `fcall`, in an honest run).
- **Handled by**: the machine: such a read returns the step's free input, a value the theorem
  quantifies over, as ZisK's own theorem (`ziskSystem_run`) does. It is how RISC-V platforms
  describe a device register.
- **In the Lean**: `interpret` (through `handle`) answers that read with the step's free input;
  `Breaks` assumes away a read of only part of it (`PartlyFreeInput`), which ZisK does not define.
- **Status**: verified (`core/src/mem.rs`; `Zisk/ISA/Memory.lean`, `FREE_INPUT_ADDR`).

### 10. `lr`/`sc` keep no reservation

- **RISC-V**: `lr` makes a reservation; `sc` succeeds only if it holds, and must fail without one
  (an `sc` with no `lr` before it, for one).
- **ZisK**: `lr` is a plain load; `sc` always stores and writes 0 (success) to `rd`.
- **Handled by**: out of scope for now (the atomics come after the base instructions). sail-riscv's
  Lean leaves its reservation functions undefined (axioms), so the machine will have to give them a
  meaning. One is already defined: the reset cancels the reservation, so our build of the model
  (`sail-riscv-zisk-lean`) makes `cancel_reservation` do nothing, as no reservation is kept.
- **In the Lean**: `decode` has no atomics, so `Breaks` assumes them away.
- **Could ZisK change it?** **Yes**: one reservation, an address, set by `lr`, checked and cleared
  by `sc`. Compiled code pairs `lr` and `sc`, so it is a corner case, but a cheap one.
- **Status**: verified (`riscv2zisk_context.rs`: `LrD => load_op`, `sc_w`: the store, then 0 to
  `rd`).

### 11. Code runs only from what was transpiled

- **RISC-V**: any executable address can run, whatever bytes it holds.
- **ZisK**: only the instructions the transpiler made of the program's code exist; the ROM's other
  bytes (constants), the BIOS and ZisK's library are not the program's code.
- **Handled by**: the profile makes the RAM and the input not executable, so a jump there faults on
  both sides. Within the ROM region, a precondition: the program jumps only to its code.
- **In the Lean**: `Breaks` assumes away running a word that is not the program's code
  (`RvProgram.code`), but returning to the BIOS. ZisK's machine cuts a computed jump's target to
  its low 32 bits (`nextPc`), and adds `jalr`'s offset as integers. A `jalr` to `2³² + a`, for an
  address `a` of the program, would run `a` on ZisK's machine but fault on RISC-V, and one below 0
  would land at a negative address rather than near `2⁶⁴`. Neither has an accepted proof, and this
  takes no precondition: both are failures of ZisK's machine (`State.Fails`), which no step of the
  run `ziskSystem_run` gives makes (`NoFail`). A computed jump from a result of `2³²` or more fails,
  as Main's constraint `set_pc * c[1] = 0` forbids it; and a step where the program has no
  instruction runs a `HALT` (`Instr.fallback`), as Main looks each row's instruction up in the ROM.
  The program's addresses are below `2³²` (`Translates.addrs`), so ZisK's jumps are from and to
  addresses below `2³²` (`jumpsUntil_of_run`), where `jalr` lands where RISC-V does
  (`step_related_jalr`).
- **Could ZisK change it?** Partly: the regions are fixed by the profile, not by the program, so
  the ROM's constants stay executable to RISC-V.
- **Status**: the transpiler's side is verified (`Transpiler/Translate.lean`); the rest follows from
  the ROM machine (`Zisk/Airs/Rom.lean`), which holds only the program's instructions.

### 12. Execute-only code is not readable

- **RISC-V**: a load from the code reads its bytes, if the region is readable (the ROM is).
- **ZisK**: the transpiler copies a code segment's bytes into the ROM's data only when the segment
  is readable; an execute-only one reads as nothing.
- **Handled by**: a precondition: the program's code segments are readable.
- **In the Lean**: not in `Breaks`: `Translates` asks that ZisK's ROM data hold every byte of the
  program, its code included, which a program with an execute-only segment does not meet. For an
  ELF file, `ElfPayload.WellFormed.readable` asks that its executable segments be readable too,
  and `elf2rom` rejects a file whose executable segments are not.
  ZisK prefers them execute-only, which saves the data rows of the code (it warns about the others),
  so its usual programs are not covered yet.
- **Could ZisK change it?** **Yes**: copy every code segment's bytes into the ROM's data, at the
  cost of those rows; or the theorem could assume a program reads none of its code, which `Breaks`
  would have to say.
- **Status**: verified (`transpilers/riscv/src/elf_extraction.rs`: a segment `PF_X | PF_R` goes into
  `exec` and `ro`, one `PF_X` alone into `exec` only).

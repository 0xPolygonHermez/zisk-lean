# ZisK and RISC-V

ZisK proves runs of its own machine (`Zisk/ISA/`), but its users write RISC-V programs, which its
transpiler turns into ZisK programs. This folder links the two. The goal is one end-to-end theorem:
**if the verifier accepts a proof for the transpilation of a RISC-V program `P`, then `P`, run as
RISC-V on the same input, exits successfully with the outputs the proof publishes.**

That theorem is only as true as ZisK and RISC-V agree, and they do not agree everywhere: on traps,
on `ecall`, on where the registers live, on what a CSR is. [Where ZisK and RISC-V
Differ](#where-zisk-and-risc-v-differ), below, lists each disagreement and how the theorem handles
it.

## The Shape of the Proof

`riscv_run` is stated for the ZisK program ZisK's transpiler builds of the bytes of an ELF file
(below). It composes ZisK's own theorem, `ziskSystem_run` (an accepted proof gives a run of ZisK's
machine that reaches `END_PC_ADDR`), with a simulation of the RISC-V run by ZisK's: the states of
the two runs are related (`Related`), step after step.

```text
RISC-V             s₀ ─add──▶ s₁ ───────add.uw──────▶ s₂ ─ecall: exit 0──▶ s₃
                   ┆          ┆                       ┆                    ┆
ZisK    z₀ ─BIOS─▶ zₜ ──────▶ zₜ₊₁ ─AND─▶ zₜ₊₂ ─ADD─▶ zₜ₊₃ ──────────────▶ zₜ₊₄ ─BIOS─▶ END_PC_ADDR
```

RISC-V's run is on top, ZisK's below, and `┆` joins related states. ZisK's BIOS runs before the
program and after it, some RISC-V instructions take two ZisK steps, and a system call other than
the exit takes three, through the BIOS's handler. The simulation has five parts:

- **Start** (`start_exists`, `start_related`): the machine has a start, and it is related to ZisK's
  run once ZisK's BIOS has jumped to the program.
- **Step** (`step_related`): each RISC-V step that goes on is matched by the one or two ZisK steps
  of its transpilation, or the three of a system call other than the exit
  (`ecall_return_related`), and the states stay related, unless ZisK's step halts. It is proved by the
  instruction our decoder reads, from one theorem per kind. Each takes a step with any status and
  says which it is: one that cannot fail goes on; a jump goes on, or fails where ZisK halts.
- **Halt** (`step_halt`): on a word the transpiler makes a halt, ZisK halts, whatever RISC-V does.
- **Failure** (`step_failure`): a RISC-V step that fails is matched by a ZisK step that fails, which ZisK cannot prove.
- **Exit** (`step_exit_success`, `step_exit_error`): an exit with code 0 is matched by ZisK
  publishing the same output words and ending; an exit with another code, by ZisK never ending
  without failing first. The program returns to the BIOS, or makes the
  exit system call, whose transpilation jumps to the BIOS's handler.
- **Run** (`simulate`, `simulate_spec`): the RISC-V run ZisK's follows, each of its steps matched
  with a step of ZisK's run, its free input ZisK's free value there. By induction, it
  has broken, or exited with code 0 and ZisK's outputs, or goes on related to ZisK's run. ZisK's
  run reaches `END_PC_ADDR` and stays there (`bios_end`), where the program has no code: so the
  RISC-V run cannot go on forever without breaking.

## The Transpiler of an ELF File

The simulation works for any valid ZisK program that is a transpilation of the RISC-V program. To
connect it to real files, this folder rebuilds ZisK's transpiler in Lean, in three steps:

- **Reading the file** (`Transpiler/ElfFile.lean`): from the bytes of an ELF file, it takes what
  ZisK takes, the entry point, the code and the data, parsing them as ZisK does. It then makes
  ZisK's own checks: where the entry is, where the read-only data sits, and how it is aligned.
- **Building the program** (`Transpiler/Elf.lean`): it lays the ZisK program out as ZisK does: the
  BIOS, the translation of each word of code, and the read-only data. An instruction that takes two
  ZisK steps gets its second at an internal address, handed out as ZisK hands them out.
- **Checking it** (`Transpiler/ElfValid.lean`): whenever the file is one ZisK accepts and its
  program fits in the ROM, the program built is valid and is a transpilation of the file's RISC-V
  program.

It is ZisK's transpiler in its default build, for a program that does not call ZisK's library (no
zkvmcalls). It differs from it in four ways:

- **No ROM optimizer.** After building the ROM, ZisK optimizes it: it simplifies instructions,
  shortcuts chains of jumps, and folds constants and addresses. The Lean transpiler stops before
  that, at the ROM ZisK builds with the optimizer turned off.
- **Readable code, in whole instructions.** Code that can be run but not read is rejected, where
  ZisK accepts it with a warning (see [11](#11-execute-only-code-is-not-readable)). Code must also
  be a whole number of 4-byte instructions; ZisK now checks this too.
- **A program that fits.** A program too large for the ROM is rejected, where ZisK leaves it to the
  prover to fail.
- **Words left out.** CSR instructions and illegal words get no ZisK instruction, where ZisK
  translates the CSR instructions. A program that reaches one of them is
  outside what the theorem covers (see [10](#10-code-runs-only-from-what-was-transpiled)), and the
  proof asks nothing of those words, so ZisK's own ROM still counts as a transpilation.

Finally, `riscv_run` assumes nothing of ZisK's run beyond the accepted proof. In particular, the
run never touches memory outside ZisK's regions, nor writes outside its RAM: such an access is a
failure of ZisK's machine, and no accepted proof shows one, since the memory AIRs hold only the
regions' words, and the ROM and the input are read-only (see [5](#5-memory-three-regions)).

## Where ZisK and RISC-V Differ

Each difference either makes the theorem false for some programs, or is a convention the theorem
has to state. Each one is handled in one of four ways:

- **Profile**: sail-riscv's configuration for ZisK (above) makes RISC-V behave as ZisK does.
- **Machine**: `Machine.lean` states it as a convention of the execution environment, as any RISC-V
  platform states its own (where a program starts, how it ends).
- **Precondition**: the theorem assumes the program does not do it (`Breaks`, or `Translates`).
  Compiled programs normally do not, but the user carries the assumption.
- **Out of scope**: not handled yet. A program that does it is outside the theorem.

### Summary

| # | Difference | Handled by | In the Lean | Could ZisK change it? |
|---|---|---|---|---|
| [1](#1-extensions-zisk-does-not-implement) | Extensions ZisK does not implement | Profile | `decode`, `Breaks` | Not needed |
| [2](#2-a-trap-ends-the-run) | A trap ends the run | Machine | `TRAP_ADDR`, `Zisk.RiscV.step` | Possibly: trap to a handler |
| [3](#3-a-system-call-exits-or-returns) | A system call exits, or returns | Machine | `Zisk.RiscV.step`, `ecall_return_related` | Done: `ecall` keeps `ra`, uses `mepc` |
| [4](#4-where-a-run-starts-and-how-it-ends) | Where a run starts and how it ends | Machine | `IsStart`, `Zisk.RiscV.step`, `Zisk.bios` | Not needed: a convention |
| [5](#5-memory-three-regions) | Memory: three regions | Profile | `step_failure`, `State.Fails` | Not needed |
| [6](#6-zisks-registers-live-in-the-ram) | ZisK's registers live in the RAM | Precondition (or profile) | `Breaks` | **Yes**: keep them out of the program's RAM |
| [7](#7-csrs-are-plain-memory-cells) | CSRs are plain memory cells | Precondition | `Breaks` | Partly |
| [8](#8-zisks-calls-hijack-csr-numbers) | ZisK's calls hijack CSR numbers | Out of scope | `Breaks` | **Yes**: a custom extension, or `ecall` |
| [9](#9-the-free-input) | The free input | Machine | `interpret`, `Breaks` | Not needed: an input device |
| [10](#10-code-runs-only-from-what-was-transpiled) | Code runs only from what was transpiled | Precondition | `Breaks` | Partly |
| [11](#11-execute-only-code-is-not-readable) | Execute-only code is not readable | Precondition | `Translates`, `WellFormed.readable` | **Yes**: copy code into the ROM data |

### 1. Extensions ZisK does not implement

- **RISC-V**: an implementation chooses its extensions; an instruction of one it does not implement
  raises an illegal-instruction exception.
- **ZisK**: its transpiler, in its default build, translates RV64I, M, Zba, Zbb, Zbs, Zbkb, Zicsr
  and Zifencei. The atomics (A) are behind a feature off by default: each is illegal, and becomes a
  halt with an error; ZisK's guest toolchain lowers a program's atomics to plain loads and stores.
  Compressed instructions (C) are behind a feature off by default too: a word that
  starts with a 16-bit instruction is illegal as a whole, and becomes a halt with an error. The floats (F, D), Zbc, Zbkc, Zbkx and Zicond are behind
  features off by default too, but an instruction of theirs makes the transpiler fail (it panics),
  so no ROM comes out. A word of no instruction is reserved, and becomes a halt with an error.
- **Handled by**: the profile enables these extensions, so RISC-V's illegal instruction and ZisK's
  halt are both a failure of the run (with 2). It enables A too, which ZisK no longer translates:
  on an atomic, ZisK's run halts whatever RISC-V does, so the theorem needs nothing of it.
- **In the Lean**: `decode` covers less than the profile for now (not the CSR instructions);
  `Breaks` assumes away a program word it does not decode. A word ZisK reserves, and an atomic,
  decode to `.reserved`; on it, as on `ebreak` (`Inst.halts`), ZisK's run halts, whatever RISC-V
  does (`step_halt`): no accepted proof gets there.
- **Status**: verified (`transpilers/riscv/Cargo.toml`, features; `riscv_decoder.rs`,
  `riscv_interpreter.rs`; `riscv2zisk_context.rs`, `Reserved => halt_with_error`, and the atomics
  without its atomic feature).

### 2. A trap ends the run

- **RISC-V**: an exception (a fault, an illegal instruction) traps: the hart jumps to the handler at
  `mtvec`, which may handle it and resume the program.
- **ZisK**: there is no trap; a fault or an illegal instruction is a halt with an error, a run that
  cannot be proved.
- **Handled by**: the machine. It points `mtvec` outside every region, and a step that traps ends
  the run in failure. A program that relies on a trap handler (to emulate misaligned accesses, say)
  is not one ZisK can run.
- **In the Lean**: `IsStart` sets `mtvec` to `TRAP_ADDR`; `Zisk.RiscV.step` reports a failure when the pc lands there. Sail's exception handler, in machine mode, sends the pc to `mtvec`, so a step that traps ends there: a jump to a target that is not a multiple of 4 does.
- **Could ZisK change it?** Possibly: ZisK already keeps `mtvec` in a CSR cell; a trap could jump
  there, as RISC-V does. Whether it is worth it depends on whether programs need handlers.
- **Status**: verified for halts (`halt_with_error`); the machine's convention is ours.

### 3. A system call exits, or returns

- **RISC-V**: `ecall` raises an environment-call exception and changes no general register; the
  execution environment answers it, and its handler returns with `mret` to `mepc`.
- **ZisK**: `ecall` stores its own address in `mepc`'s cell (`MEPC_ADDR`), as RISC-V does, and
  jumps to the BIOS's handler. The exit system call (`a7 = 93`) ends the run; any other does
  nothing, and the handler returns to 4 past the address in `mepc`'s cell, as a RISC-V handler
  advances `mepc` before `mret`. No general register changes. A RISC-V trap also writes `mcause`,
  `mtval` and `mstatus`, which ZisK does not, but no program sees the difference, as none accesses
  a CSR (see [7](#7-csrs-are-plain-memory-cells)).
- **Handled by**: the machine, as the execution environment's answer: the exit system call ends
  the run, and any other does nothing, the program going on at the next instruction.
- **In the Lean**: `Zisk.RiscV.step` answers `ecall` so; `ecall_return_related` matches a system
  call other than the exit with ZisK's three steps (the `ecall`, then the handler's two,
  `bios_ecall_return`).
- **Could ZisK change it?** Done: ZisK used to store the return address in `ra` (`x1`), which the
  program lost, and the theorem assumed it made no system call but the exit.
- **Status**: the change is not in ZisK yet (branch `feat/ecall-mepc`: `riscv2zisk_context.rs`,
  `ecall`; `rom_layout.rs`, the handler); `Transpiler/Translate.lean`, `ecall`, and `Zisk.bios`
  follow it.

### 4. Where a run starts and how it ends

- **RISC-V**: the standard says neither; a platform does (a reset address, a boot loader, a test
  device that stops the simulation).
- **ZisK**: its BIOS starts the program at its entry with `a0` = the input's address, `a1` = the
  output's, `ra` = a return address into the BIOS; the run ends in success when the program returns
  there, or makes the exit system call (`ecall`, `a7 = 93`) with `a0 = 0`; the output is the words
  at `OUTPUT_ADDR`.
- **Handled by**: the machine, as conventions of the execution environment.
- **In the Lean**: `IsStart` and `Zisk.RiscV.step` on the RISC-V side; on ZisK's side, the BIOS (`Zisk.bios`) and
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

### 10. Code runs only from what was transpiled

- **RISC-V**: any executable address can run, whatever bytes it holds.
- **ZisK**: only the instructions the transpiler made of the program's code exist; the ROM's other
  bytes (constants), the BIOS and ZisK's library are not the program's code.
- **Handled by**: the profile makes the RAM and the input not executable, so a jump there faults on
  both sides. Within the ROM region, a precondition: the program jumps only to its code.
- **In the Lean**: `Breaks` assumes away running a word that is not the program's code
  (`RvProgram.code`), but returning to the BIOS. ZisK's machine adds `jalr`'s
  offset as integers (`Zisk.nextPc`), where RISC-V adds modulo `2⁶⁴`: a target below 0, or of `2⁶⁴`
  or more, is not RISC-V's. This takes no precondition: ZisK's program has no instruction there, so
  the next step runs a `HALT` (`Instr.fallback`), a failure of ZisK's machine (`State.Fails`), which
  no step of the run `ziskSystem_run` gives makes (`NoFail`). The program's addresses are below `2³²`
  (`Translates.addrs`), so ZisK's jumps land between 0 and `2³²` (`jumpsUntil_of_run`), where `jalr`
  lands where RISC-V does (`step_related_jalr`). In the circuit, a jump is computed from the low 32
  bits of the result only; Main's constraint `set_pc * c[1] = 0` makes them all of it.
- **Could ZisK change it?** Partly: the regions are fixed by the profile, not by the program, so
  the ROM's constants stay executable to RISC-V.
- **Status**: the transpiler's side is verified (`Transpiler/Translate.lean`); the rest follows from
  the ROM machine (`Zisk/Airs/Rom.lean`), which holds only the program's instructions.

### 11. Execute-only code is not readable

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

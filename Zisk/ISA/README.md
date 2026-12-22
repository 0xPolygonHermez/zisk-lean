# The ZisK Machine

What “the program ran” means for ZisK. This folder is a small interpreter, which plays the role of
ZisK's ISA specification: the instructions, what each operation computes, and what one step does. The definitions are part of what you have to trust: if the machine were wrong, the theorems would be about the wrong machine.

## The Machine in Brief

A state (`State`) is what the machine keeps from one instruction to the next: the program counter,
the last result `c`, the memory, and the registers `r1` to `r39`. One step (`State.step`):

1. **Fetch**: take the instruction at the program counter (`Program.at`). Where the program has
   none, it is a `HALT` (`Instr.fallback`).
2. **Read** the operands `a` and `b` (`Instr.srcA`, `Instr.srcB`). Each is an immediate, a word of
   memory, a register or the last result; `b` may also be loaded from an address relative to `a`.
3. **Compute** the result `c` and a flag (`Instr.result`, `Instr.flag`).
4. **Store** `c`, or a return address, to memory or to a register, if the instruction does
   (`Instr.storeValue`, `Instr.store`, `Instr.storeRegs`).
5. **Jump** (`Zisk.nextPc`): by the first offset if the flag is set, by the second if not; or, for a
   computed jump, to `c` plus the first. This is for a computed jump with the flag clear, the only
   kind the AIRs can prove; with the flag set, `Zisk.nextPc` also adds the difference of the offsets.

A run (`State.run`) repeats the step from `State.boot`: at `BOOT_ADDR`, with the program's data and
the input in memory, and every register 0. It is over when it reaches `END_PC_ADDR`.

### Memory

Memory is bytes at byte addresses, and has three regions:

| Region | From | Size | The program |
|---|---|---|---|
| Input data | `INPUT_ADDR` = `0x2000_0000` | 2 GB | only reads it |
| ROM | `ROM_ADDR` = `0xA800_0000` | 128 MB | only reads it |
| RAM | `RAM_ADDR` = `0xC000_0000` | 2 GB | reads and writes it |

The first word of the input data, at `FREE_INPUT_ADDR`, is the *free input*: each load of it returns
a value the prover chooses, so a run takes those values as a parameter (`withFree`).

### Steps That Fail

`State.step` is total: it gives a next state whatever happens. What must not happen is said apart, by
`State.Fails`. A step fails if it

- Runs a `HALT`, which includes leaving the program.
- Accesses a byte outside the three regions.
- Writes a byte outside the RAM.

No accepted proof shows such a step: the run `ziskSystem_run` gives has none (`NoFail`).

### Outputs

The program publishes its 32 outputs with the operation `PUBOUT`. `OutputsAgree` says that a run
writes nothing but the given outputs, and `WritesOutput` that a step writes one of them.

## Reading the Files

In this order, each builds on the ones before:

- [`Memory.lean`](Memory.lean): the regions of memory, memory as bytes, reading and writing a value
  of a few bytes (`loadN`, `storeN`) or a word (`load8`, `store8`), and the memory a load sees
  (`withFree`).
- [`Opcodes.lean`](Opcodes.lean) and [`Operations.lean`](Operations.lean): the op codes, and what
  each operation computes (`opResult`), the flag it returns (`opFlag`), and what it says about the
  public outputs (`OpPublic`).
- [`Instr.lean`](Instr.lean): an instruction (`Instr`), and when it is valid (`Instr.Valid`).
- [`Program.lean`](Program.lean): a program's data (`DataRow`), a program (`Program`), when it is
  valid (`Program.Valid`), and the instruction at an address (`Program.at`).
- [`Machine.lean`](Machine.lean): the state, the step, the run, its failures and its outputs.

That is the whole machine. Two more files build on it, and `ziskSystem_run` needs neither to be
stated:

- [`Bios.lean`](Bios.lean): ZisK's BIOS (`Zisk.bios`), the instructions ZisK puts around every
  program, and what a run does there (`bios_start`, `bios_output`, `bios_end`). `ziskSystem_run`
  holds for any valid program, with or without it; `riscv_run` goes through it at the start and at
  the exit.
- [`InstrBuilder.lean`](InstrBuilder.lean): a shorter way to write an instruction (`Zisk.instr`), used by
  the BIOS and the transpiler. It needs no trust.

## What It Leaves Out

- **Precompiles.** An instruction runs one of the operations of `instructionOps`, or one the machine
  runs itself (`mainOps`); ZisK's precompiles are not among them.
- **What a free-input call computes.** `FCALL_PARAM`, `FCALL` and `FCALL_GET` run as `COPYB`: the
  answer is any value, as the prover may give any.

How this machine differs from RISC-V is in [the RISC-V README](../RiscV/README.md), and how ZisK's
AIRs prove its runs in [the AIRs' README](../Airs/README.md).

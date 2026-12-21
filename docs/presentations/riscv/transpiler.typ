#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *

= The Transpiler

== What It Emits

#cols(columns: (1.35fr, 1fr), gutter: 1.2em)[
  #block[
    #set text(size: 0.76em)
    #table(
      columns: (auto, 1fr),
      stroke: 0.4pt + palette.frost-stroke,
      inset: 5pt,
      [*RISC-V*], [*ZisK* ($a$, $b$ → result; where it goes)],
      [`add rd, rs1, rs2`], [`ADD`: `rs1`, `rs2` → `rd`],
      [`addi rd, rs1, imm`], [`ADD`: `rs1`, the immediate as 64 bits → `rd`],
      [`lui rd, imm`], [`COPYB`: the immediate → `rd`],
      [`beq rs1, rs2, off`], [`EQ`: `rs1`, `rs2`; jump `off` on the flag, else 4],
      [`jal rd, off`], [`FLAG`; jump `off`, `pc + 4` → `rd`],
      [`lb rd, imm(rs1)`], [`SIGNEXTEND_B`: `rs1`, the byte at `rs1 + imm` → `rd`],
      [`sd rs2, imm(rs1)`], [`COPYB`: `rs1`, `rs2` → the 8 bytes at `rs1 + imm`],
      [`ecall`], [`COPYB`: jump to `ECALL_HANDLER_ADDR`, `pc + 4` → `ra`],
      [`add.uw rd, rs1, rs2`], [`AND`: `rs1`, `0xFFFFFFFF` → `r32`; \ then, at an internal address, `ADD`: `rs2`, `r32` → `rd`],
    )
  ]
][
  #definition-block([`translate`], [
    The ZisK instructions of one RISC-V instruction, at their ROM addresses, as ZisK's `riscv2zisk_context.rs` emits them.
  ])

  #corollary-note([Internal addresses], [
    A translation of two instructions puts the second at an *odd* ROM address, which no RISC-V instruction has. A counter over the whole ROM hands them out.
  ])

  #corollary-note([`x0`], [
    Read as the immediate 0, written to nowhere (`regA`, `regDst`).
  ])
]

== What a Transpilation Is

#cols(columns: (1.75fr, 1fr), gutter: 1.4em)[
  ```lean
  structure Translates (P : RvProgram) (prog : Program) :
          Prop where
      code : ∀ a w inst, P.code a = some w → decode w = some inst →
          ∃ ia, ∀ e ∈ translate w a ia inst, prog.atNat e.1 = e.2
      data : ∀ a, prog.dataByte a = P.data a
      bios : ∀ e ∈ bios P.entry, prog.atNat e.1 = e.2
      addrs : ∀ r < prog.size, prog.addr r < 2 ^ 32
      holes : ∀ r < prog.size,
          prog.addr r % 4 ≠ 2 ∧ prog.addr r ≠ TRAP_ADDR.toNat
  ```
][
  #definition-block([A ZisK program is a transpilation of $P$ if it holds], [
    - the translation of each instruction our decoder reads;
    - $P$'s bytes, as its data;
    - ZisK's BIOS;
    - no instruction above $2^32$, nor where a RISC-V jump fails.
  ])

  #corollary-note([Why a relation, not a function], [
    The simulation (`riscv_run_of_translates`) holds for *any* valid transpilation. It will apply to ZisK's own ROM once its optimizer is verified.
  ])
]

== From the Bytes of an ELF File

#align(center, elf-flow)

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #definition-block([Reading the file], [
    `collectElfPayload` reads the entry and the executable, read-only and writable segments, as ZisK does with the `elf` crate.
  ])
][
  #definition-block([Building the ROM], [
    `transpileElf`: the BIOS, every word of code translated, and the data rows, merged, padded and cut as ZisK does. `elf2rom` adds ZisK's checks.
  ])
][
  #theorem-box([What it accepts is covered], [
    `elf2rom_ok`: a well-formed payload that fits in the ROM. `transpileElf_translates`, `transpileElf_valid`: its program is a valid transpilation.
  ])
]

== Our Transpiler and ZisK's

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([ZisK's default build, no ZisK library, with these differences], [
    - *Before the ROM optimizer.* ZisK then simplifies, threads jumps and folds constants and addresses (`optimize_rom`). Ours is the ROM before it, which ZisK builds with `RomOptPasses::NONE`.
    - *Readable code, whole instructions.* `elf2rom` rejects an executable segment that is not readable, or not a multiple of 4 bytes.
    - *Fits in the ROM.* Checked, where ZisK leaves it to the prover.
  ])
][
  #example-panel([Words our decoder does not read], [
    An atomic, a CSR instruction, an illegal word: ZisK translates the first two, we emit nothing. A run reaches none of them without breaking, and `Translates` asks nothing of them.

    So ZisK's own ROM is still a transpilation.
  ])

  #corollary-note([The optimizer], [
    Its passes are to be verified on their own, as programs from ROMs to ROMs.
  ])
]

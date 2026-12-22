#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *

= Where ZisK and RISC-V Differ

== Four Ways to Handle a Difference

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Profile], [
    Sail's configuration for ZisK makes RISC-V behave as ZisK does: its extensions, its memory regions.
  ])

  #definition-block([Machine], [
    A convention of the execution environment, as every RISC-V platform states its own: where a run starts, how it ends, the free input.
  ])
][
  #definition-block([Precondition], [
    The theorem assumes the program does not do it (`Breaks`, or `Translates`). Compiled programs normally do not, but the user carries the assumption.
  ])

  #definition-block([Out of scope], [
    Not handled yet: a program that does it is outside the theorem.
  ])
]

#corollary-note([Part of the statement], [
  The theorem is only as good as this list is complete. Each difference is checked against ZisK's source, with the file it comes from (`Zisk/RiscV/README.md`).
])

== The Twelve Differences

#block[
  #set text(size: 0.8em)
  #table(
    columns: (auto, 1fr, auto, 1.1fr),
    stroke: 0.4pt + palette.frost-stroke,
    inset: 5pt,
    [*\#*], [*Difference*], [*Handled by*], [*Could ZisK change it?*],
    [1], [Extensions ZisK does not implement], [profile], [not needed],
    [2], [A trap ends the run], [machine], [possibly: trap to a handler],
    [3], [`ecall` overwrites `ra`], [precondition], [*yes*: keep `ra`, use `mepc`],
    [4], [Where a run starts and how it ends], [machine], [not needed: a convention],
    [5], [Memory: three regions], [profile], [not needed],
    [6], [ZisK's registers live in the RAM], [precondition], [*yes*: keep them out of the program's RAM],
    [7], [CSRs are plain memory cells], [precondition], [partly],
    [8], [ZisK's calls hijack CSR numbers], [out of scope], [*yes*: a custom extension, or `ecall`],
    [9], [The free input], [machine], [not needed: an input device],
    [10], [`lr`/`sc` keep no reservation], [out of scope], [*yes*: one reservation register],
    [11], [Code runs only from what was transpiled], [precondition], [partly],
    [12], [Execute-only code is not readable], [precondition], [*yes*: copy code into the ROM data],
  )
]

== What ZisK Could Change

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #example-panel([`ecall` keeps `ra` (3)], [
    Store the return address in `mepc`, or in one of ZisK's own registers (`r32`–`r39`). Then every `ecall` is RISC-V's.
  ])

  #example-panel([Registers out of the RAM (6)], [
    Put ZisK's system area outside the program's RAM, or make the memory machines refuse program accesses there.
  ])
][
  #example-panel([Calls in their own place (8)], [
    Precompiles and `fcall` as a custom extension in RISC-V's custom opcode space, or through `ecall`. RISC-V tools and models can describe either.
  ])

  #example-panel([A reservation for `lr`/`sc` (10)], [
    One address, set by `lr`, checked and cleared by `sc`. A corner case for compiled code, but a cheap one.
  ])
][
  #example-panel([Readable code (12)], [
    Copy every code segment's bytes into the ROM's data, at the cost of those rows.
  ])

  #corollary-note([Why 12 matters now], [
    ZisK prefers execute-only code segments, so its *usual programs* are not covered yet. `elf2rom` rejects them.
  ])
]

#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *

= Status and Next Steps

== Where It Stands

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Done], [
    - The machine: Sail's model with ZisK's start, effects and ends.
    - The decoder walk, the execution and the values, for RV64I without CSRs, M, Zba, Zbb, Zbs, Zbkb and the fences.
    - The simulation of every instruction our decoder reads; the BIOS; the exits.
    - The transpiler, from the bytes of an ELF file, proved to build a valid transpilation.
    - The end-to-end theorem, `riscv_run`.
  ])
][
  #example-panel([Not covered yet], [
    - The A extension and the CSR instructions (`Breaks` assumes them away).
    - Precompiles and `fcall`.
    - Compressed instructions: off in ZisK's default build.
    - Execute-only code (difference 12).
  ])

  #corollary-note([Size], [
    About 13,500 lines in `Zisk/RiscV/`, on top of ZisK's theorem. Almost 6,000 of them are about Sail's model alone.
  ])
]

== Lessons from the Proofs

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #example-panel([The specification is big], [
    Sail's step refreshes interrupts, looks for triggers, counts instructions. On ZisK's profile, the proof shows all of it does nothing.
  ])

  #example-panel([Disagreements are part of the statement], [
    Twelve of them, each checked against ZisK's source. A reader has to review them with the theorem.
  ])
][
  #example-panel([Unprovable is as good as equal], [
    A failing RISC-V step needs no ZisK counterpart, only that the matching ZisK step has no proof.
  ])

  #example-panel([Bounds, again], [
    ZisK computes in $ZZ$ and $NN$, RISC-V modulo $2^64$. Every agreement needs a bound: jumps below $2^32$, accesses in the regions.
  ])
][
  #example-panel([A relation, not a function], [
    Stating the simulation for any `Translates` keeps the transpiler's details, and its optimizer, out of the simulation.
  ])

  #example-panel([Specify the end yourself], [
    Sail has no notion of a run that ends. The machine says where it does, and that is part of what you trust.
  ])
]

== Possible Next Steps

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #definition-block([Close the gap], [
    - Prove `InRegionsUntil` from ZisK's memory AIRs: the ROM and the input are read-only, an access outside the regions has no proof.
  ])
][
  #definition-block([ZisK's real ROM], [
    - Verify the ROM optimizer's passes.
    - Execute-only code.
  ])
][
  #definition-block([Coverage], [
    - The A extension, the CSR instructions.
    - Precompiles and `fcall`, ideally in a standard place (§8).
  ])
]

#formula-display[
  Discussion: which of ZisK's differences are worth changing in ZisK itself?
]

#ending-slide[Questions?]

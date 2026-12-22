#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *

= Status and Next Steps

== Where pil-lean Stands

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Framework (done)], [
    - IR for expressions, AIRs, bus terms (row and instance scope), global terms.
    - Semantics: evaluation with wrap-around, constraints, interactions, acceptance.
    - Channels, balance, and the push/pull lemma (adapted from Clean).
    - Local AIR soundness; system soundness, by ranks on messages.
    - *Counting*: pushes equal pulls; counted channels.
    - *Arguments*: chains of segments and of register accesses; the offline memory check; relays.
    - Cached columns, opened against a commitment.
  ])
][
  #example-panel([ZisK (done)], [
    - Binary, BinaryAdd, BinaryExtension and Arith, with their tables; the ROM, with the program's data.
    - Main: control flow, registers, direct and indirect accesses, continuations, public outputs.
    - *Memory*: Mem, InputData, RomData, MemAlign and MemAlignByte.
    - End-to-end theorem, with no failing step; seven example programs.
  ])

  #corollary-note([Not modelled yet], [
    Main's lanes, precompiles, airgroups, and proof values: InputData and RomData are always on.
  ])
]

== Lessons from the Proofs

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #example-panel([Multiplicities are values, not keywords], [
    Only $m = -1$ is a pull. Selectors of `assumes` terms must be boolean, or the term carries a proof obligation.
  ])

  #example-panel([Field size shows up everywhere], [
    Every "this field equation is an integer equation" needs a bound: chunks, limbs, op codes, $p c$. The proofs make each bound explicit.
  ])
][
  #example-panel([Specs are contracts], [
    BinaryAdd promises a sum only for 32-bit operands; Main's operands are 32-bit by induction along the run.
  ])

  #example-panel([Tables must say what they contain], [
    The binary table's meaning includes _which_ op codes it holds; otherwise a lookup with any op proves nothing.
  ])
][
  #example-panel([Not every bus has a meaning], [
    Memory and continuations carry no predicate: no AIR could prove one. Balance still *counts* their messages.
  ])

  #example-panel([A bus bounds less than it seems], [
    Relays that only feed each other can read at *any* step: Mem needs its own checks, not only Main's.
  ])
]

== Possible Next Steps

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #definition-block([Coverage], [
    - Main's *lanes*: several instructions per row, as in ZisK.
    - The *precompiles*: Keccak-f, SHA-256, big integers, ...
    - Airgroups, proof values.
  ])
][
  #definition-block([Trust base], [
    - Generate the IR from `pilout` automatically, instead of transcribing by hand.
    - Connect balance to LogUp.
  ])
][
  #definition-block([Scale], [
    - Reusable lemmas for common gadgets (chunks, carries, byte decompositions).
    - More automation for the per-row bookkeeping.
  ])
]

#formula-display[
  Discussion: which of these matters most for us?
]

#ending-slide[Questions?]

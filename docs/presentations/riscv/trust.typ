#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *

= What You Have to Trust

== The Reference: Sail's RISC-V Model

#cols(columns: (1.1fr, 1fr), gutter: 1.4em)[
  #definition-block([What "run as RISC-V" means], [
    *sail-riscv* is RISC-V International's formal model of the ISA, written in Sail: the reference the RISC-V architectural tests compare against. Sail generates Lean from it (`LeanRV64D`).

    We build it for *ZisK's profile* (`sail-riscv-zisk-lean`): the extensions ZisK implements and its memory regions.
  ])

  #corollary-note([Not ours], [
    A RISC-V semantics we wrote ourselves would be one more thing to review. This one is RISC-V's own.
  ])
][
  #example-panel([Two Lean models of RISC-V], [
    - *`LeanRV64D`*, generated: the one the theorem is stated with. *Trusted*, as it is the specification.
    - *`riscv-lean`*, polished by hand: each instruction as a short program on bit vectors. *Not trusted*: proved equal to the generated model, instruction by instruction.
  ])

  #corollary-note([Size], [
    The generated decoder alone is a chain of some 400 clauses. The proof has to go through all of it (§6).
  ])
]

== What You Have to Trust

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Trusted (must be reviewed)], [
    - *Sail's model*, generated into Lean, with ZisK's profile.
    - *The machine around it* (`Zisk/RiscV/Machine.lean`, 170 lines): what answers the model's effects, the start, where a run ends.
    - *`elf2rom`*: ZisK's transpiler written in Lean, down to reading the ELF bytes.
    - *`Breaks`*: what the theorem assumes a program does not do.
    - Everything `ziskSystem_run` trusts: the AIRs, acceptance, ZisK's machine.
  ])
][
  #theorem-box([Axioms (pinned by `Zisk/Axioms.lean`)], [
    - Lean's three standard axioms.
    - *73 functions* Sail's model leaves undefined: the floats, the reservations of `lr`/`sc`, the terminal, random bits. Functions, not propositions: the theorem holds *whatever they compute*.
    - *`bv_decide`*'s native computations: a SAT certificate checked by compiled code.
  ])

  #corollary-note([No hypothesis on the run], [
    That ZisK's run stays in its memory regions is proved, not assumed: an access outside them is a failure of ZisK's machine, and `ziskSystem_run` shows the run has none.
  ])
]

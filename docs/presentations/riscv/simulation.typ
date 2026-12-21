#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *

= The Simulation

== The Shape of the Proof

#align(center, ladder)

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #definition-block([Start], [
    Once the BIOS has jumped to the entry, ZisK's state is related to every RISC-V start (`start_exists`, `start_related`).
  ])
][
  #definition-block([Step], [
    Each RISC-V step is matched by the *one or two* ZisK steps of its transpilation, and the states stay related (`step_related`).
  ])
][
  #definition-block([End], [
    An exit with code 0 is matched by the BIOS publishing the output words and reaching `END_PC_ADDR`.
  ])
]

== One Step, Every Kind of Instruction

#cols(columns: (1.5fr, 1fr), gutter: 1.2em)[
  #block[
    #set text(size: 0.78em)
    #table(
      columns: (1fr, auto, auto),
      stroke: 0.4pt + palette.frost-stroke,
      inset: 5pt,
      [*RISC-V*], [*ZisK steps*], [*Theorem*],
      [49 register operations: base, M, Zba, Zbb, Zbs, Zbkb], [1], [`step_related_reg`],
      [`add.uw`, `sh1add.uw`, `sh2add.uw`, `sh3add.uw`], [2], [`step_related_uw`],
      [immediates, shifts, one register, `lui`, `auipc`, fences], [1], [`step_related_imm`, …],
      [loads, stores, any alignment], [1], [`step_related_load`, `_store`],
      [`jal`, branches], [1], [`step_related_jal`, `_branch`],
      [`jalr`], [1, or 2 if the offset is odd], [`step_related_jalr`],
      [`ecall` with `a7 = 93`], [exit], [`step_exit_success`, `_error`],
      [`ebreak`, reserved words], [ZisK halts], [`step_halt`],
    )
  ]
][
  #theorem-box([`step_related`], [
    If $s$ and $z_t$ are related, the program does not break at $s$, ZisK's step from $z_t$ does not halt, and RISC-V's step from $s$ goes on to $s'$, then $s'$ is related to $z_(t+1)$ or $z_(t+2)$.
  ])

  #corollary-note([By cases], [
    One theorem per kind, by the instruction our decoder reads. Each takes a step *with any status* and says which it is.
  ])
]

== When RISC-V Fails, ZisK Cannot Prove

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #theorem-box([`step_failure`], [
    A RISC-V step that fails is matched by a ZisK step that *halts*, or that accesses memory *outside its regions*. Neither has an accepted proof.
  ])

  #example-panel([A jump to $4k + 2$], [
    *RISC-V*: with no compressed instructions, the jump traps; the handler sends the pc to `mtvec` = `TRAP_ADDR`, and the run fails.

    *ZisK*: the jump lands at $4k + 2$, where the transpilation has no instruction (`Translates.holes`). The machine runs its fallback, a `HALT`.
  ])
][
  #definition-block([The other failures], [
    - A load or store fault: ZisK's access is outside its regions, which `InRegionsUntil` rules out.
    - `ebreak` and reserved words: the transpiler makes them a `HALT`, whatever RISC-V does (`step_halt`).
  ])

  #corollary-note([Unprovable is enough], [
    We never need RISC-V's failure to *look like* ZisK's. We only need ZisK's matching step to have no proof.
  ])
]

== Exits Go Through the BIOS

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #theorem-box([`step_exit_success`], [
    An exit with code 0 is matched by ZisK's run publishing the RISC-V machine's 32 output words at `OUTPUT_ADDR` as its public outputs, and reaching `END_PC_ADDR`.
  ])

  #definition-block([Two ways to exit with code 0], [
    - *Return* to the BIOS (pc = `RA0`): ZisK is at `BIOS_RETURN_ADDR`, which publishes and ends (`publishesFrom_of_return`).
    - *The exit system call*: its transpilation jumps to the BIOS's handler, which sees `a7 = 93`, `a0 = 0`, and does the same (`bios_exit_zero`).
  ])
][
  #theorem-box([`step_exit_error`], [
    An exit with another code is matched by ZisK's run *never* reaching `END_PC_ADDR` without failing first: the handler halts (`bios_exit_halt`).
  ])

  #corollary-note([The outputs agree], [
    The output words are in the RAM, outside the system area, where related states have the same bytes (`output_related`).
  ])
]

== Following ZisK's Run

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Which RISC-V run?], [
    RISC-V's run depends on its free inputs; ZisK's on its input and free values. `ziskSystem_run` gives *one* ZisK run, and we follow it (`simulate`):
    - RISC-V step $k$ is matched with the next ZisK step if the states are related there, and with the one after otherwise;
    - its free input is ZisK's free value at that step (`simFree`).
  ])
][
  #theorem-box([`simulate_spec`], [
    Along that run, after $k$ steps, the RISC-V machine
    + has *broken* before; or
    + has *exited with code 0*, its output words the public outputs; or
    + *goes on*, related to ZisK's run at a step at least $t_0 + k$.
  ])

  #proof-block[
    Induction on $k$, with `step_related`, `step_failure` and the exits for the step.
  ]
]

== Closing the Argument

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([From Theorem 1], [
    ZisK's run reaches `END_PC_ADDR` at some step $n$, stays there (`bios_end`), and *no step fails* (`NoFail`).
  ])

  #proof-block[
    Take $k = n + 1$ in `simulate_spec`.
    - *Goes on*: related to ZisK at a step $>= n$, so at `END_PC_ADDR`, where the program has no code. It breaks (`breaks_of_end`).
    - *Failed* before: ZisK would have halted, or left its regions. `NoFail` and `InRegionsUntil` rule both out.
    - *Exited with code $!= 0$*: ZisK could not end without failing. It did.

    What is left: *exit 0 with the public outputs*, or *breaks*.
  ]
][
  #theorem-box([Theorems 1 and 2 (`riscv_run_of_translates`)], [
    For any valid transpilation `prog` of a RISC-V program $P$: if the verifier accepts a proof for `prog`, then on some input $P$, run as RISC-V, exits with code 0 with the public outputs, or breaks before.
  ])

  #corollary-note([Termination for free], [
    The RISC-V run cannot go on forever: ZisK's run has *ended*, and RISC-V's follows it step by step.
  ])
]

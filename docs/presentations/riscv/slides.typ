#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "@preview/codly:1.3.0": *
#import "@preview/codly-languages:0.1.10": codly-languages

#show: lecture-hall-theme.with(
  aspect-ratio: "16-9",
  config-common(
    breakable: false,
  ),
  footer: [],
  config-info(
    title: [From a ZisK Proof to a RISC-V Run],
    subtitle: [Verifying ZisK against the RISC-V specification],
    author: [Héctor Masip-Ardevol],
    institution: [ZisK],
    // date: datetime(year: 2026, month: 10, day: 12),
  ),
)

#set text(font: text-font, size: 17pt)
#show raw: set text(font: code-font, size: 0.92em)

#show: codly-init.with()

// Code blocks: codly frames them; Typst highlights Lean natively
#show raw.where(block: true): set text(size: 10.5pt)

#title-slide()

== Contents

// codly configuration emits (invisible) content, so it must sit inside a slide
#codly(
  languages: codly-languages,
  zebra-fill: palette.corollary-bg,
  stroke: 0.6pt + palette.frost-stroke,
  number-format: n => text(fill: palette.muted-ink, str(n)),
)

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([What we will see], [
    + *ZisK's machine.* Where both halves of the proof meet.
    + *The question.* What a proof says about a RISC-V program.
    + *What you have to trust.* Sail, the machine, the transpiler.
    + *Two machines.* RISC-V, ZisK, and related states.
    + *The simulation.* One or two ZisK steps per RISC-V step.
    + *One instruction up close.* Decoder, values, jumps, memory.
    + *The transpiler.* From an ELF file to a ZisK program.
    + *Where ZisK and RISC-V differ.*
    + *Status and next steps.*
  ])
][
  #example-panel([What we take as given], [
    ZisK's own theorem (Theorem 1, `ziskSystem_run`): an accepted proof gives a run of *ZisK's machine* that ends. We use it as a black box.

    It is proved in the same repository, from ZisK's AIRs. How is not the subject here.
  ])

  #corollary-note([Machine-checked], [
    Everything shown here is proved in Lean.
  ])
]

#include "zisk-machine.typ"
#include "question.typ"
#include "trust.typ"
#include "machines.typ"
#include "simulation.typ"
#include "instruction.typ"
#include "transpiler.typ"
#include "differences.typ"
#include "status.typ"

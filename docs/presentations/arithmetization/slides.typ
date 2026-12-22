#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *
#import "@preview/codly:1.3.0": *
#import "@preview/codly-languages:0.1.10": codly-languages

#show: lecture-hall-theme.with(
  aspect-ratio: "16-9",
  config-common(
    breakable: false,
  ),
  footer: [],
  config-info(
    title: [Formal Verification of AIR Systems],
    subtitle: [Introduction to security notions with Lean],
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
  languages: (..codly-languages, pil: (name: [PIL], color: palette.gold)),
  zebra-fill: palette.corollary-bg,
  stroke: 0.6pt + palette.frost-stroke,
  number-format: n => text(fill: palette.muted-ink, str(n)),
)

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([What we will see], [
    + *ZisK's machine.* What proofs are about.
    + *The question.* What does "this AIR is correct" mean, formally?
    + *The model.* An AIR as data, and what it means for a trace to satisfy it.
    + *Meaning for buses.* Channels with a predicate: guarantees and requirements. Counted channels: balance used to count.
    + *One AIR.* Local soundness, with some examples.
    + *Many AIRs.* Why balance alone is not enough, and how ranking the messages fixes it.
    + *ZisK, end to end.* Main, continuations, public outputs.
    + *Memory.* ZisK's memories, the offline memory check, and the run.
    + *Status and next steps.*
  ])
][
  #example-panel([What we will _not_ see], [
    - *Completeness*: that an honest prover can always build a witness the verifier accepts. We prove soundness only.
    - The PIOP: STARK, LogUp, Fiat–Shamir. We take *bus balance* as something the verifier checks.

    #v(0.3em)
    Everything shown here is *machine-checked*: the repo builds with Lean 4 + Mathlib and contains no `sorry`. The theorems of this talk use only Lean's standard axioms.
  ])
]

#include "zisk-machine.typ"
#include "question.typ"
#include "model.typ"
#include "channels.typ"
#include "air.typ"
#include "system.typ"
#include "zisk.typ"
#include "memory.typ"
#include "status.typ"

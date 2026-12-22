#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *

= The Question

== What Are We Trying to Prove?

#cols(columns: (1.1fr, 1fr), gutter: 1.4em)[
  The verifier checks polynomial identities and bus balance. It never sees what the program *meant*.

  #theorem-box([Soundness (informal)], [
    If the verifier accepts a proof with public inputs $pub$, then the *intended statement about $pub$* holds.

    For ZisK: "Some input $x$ makes a program $P$ run to completion with public output $y$".
  ])

  Under-constrained circuits are exactly the failures of this implication: the verifier accepts, the statement is false.
][
  #example-panel([Two halves of the gap], [
    *Cryptographic:* accepting ⇒ a witness exists that satisfies all constraints and balances every bus. _(PIOP soundness — out of scope.)_

    #glass-divider(width: 90%)

    *Arithmetization:* such a witness ⇒ the intended statement. _(This is pil-lean.)_
  ])

  #corollary-note([Not covered yet], [
    Completeness (an honest prover can always produce a proof) is not modelled.
  ])
]

== Lean in One Slide

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([A proof assistant], [
    Lean is a programming language whose types can be *propositions*. A proof is a program of that type, and a small kernel checks it.

    - *Definitions* are ordinary functional programs: an AIR, a trace, evaluation.
    - *Statements* are types: "for every trace, constraints ⇒ spec".
    - *Proofs* can be ugly, automated, refactored; the kernel checks them either way.
  ])
][
  #theorem-box([What you have to trust], [
    Not the proofs, only:
    + the *definitions* (does the model match PIL?),
    + the *statements* (do they say what we want?),
    + the Lean kernel and Mathlib's foundations.
  ])

  #corollary-note([Consequence for this talk], [
    The interesting part to review is the *model and the statements*. That is what the rest of the talk is about.
  ])
]

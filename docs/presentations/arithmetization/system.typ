#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *

= From AIRs to a System

== System Soundness

#definition-block([A Sound System], [
  A system is *sound* when every witness $w$ the verifier accepts (i.e., every instance satisfies its AIR's constraints and opens the commitment, and every bus is balanced) with public inputs $pub$ meets:
  + every *guarantee*: whatever any AIR, or global term, assumed from a bus is true,
  + every *spec*: every instance of every AIR satisfies its Spec, and
  + on every *counted* bus, the messages pushed are the messages pulled, up to order,
  for any number of instances of each AIR.
])

#corollary-note([The question], [
  Every AIR is locally sound, and the verifier checks that every bus balances. Is that enough for the system to be sound?
])

== Local Soundness + Balance Is _Not_ Enough

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #align(center, scale(92%, reflow: true, circular))

  #theorem-box([The Liar AIR], [
    On every row, pull $[x]$ and push $[x]$ with a multiplicity $"mul"$ the prover picks.
    - Its guarantees give its requirements, for *any* predicate: its push needs $P(x)$, which its pull gives it.
    - A *Consumer* pulls $[y]$. With $x = y = 4$ and $"mul" = 2$, the bus balances: $-1 - 1 + 2 = 0$.
    - The verifier accepts, and the Consumer believes $4$ is prime.
  ])
][
  #definition-block([What went wrong], [
    The guarantee justifying the Liar's push came from its own pull. Truth was never _produced_, only passed around in a circle, and *amplified*: one unfounded fact became two, and the Consumer got one.
  ])

  #corollary-note([Fix], [
    *Well-foundedness*: every guarantee must be backed by a push whose proof does *not depend on that guarantee*, through any chain of pushes and pulls. *Ranking* the messages is how we ensure it.
  ])
]

== Ranking the Messages

#cols(columns: (1.1fr, 1fr), gutter: 1.4em)[
  #definition-block([Rank], [
    A number for every message on every bus. A push of $v$ may be justified only by the guarantees of messages of *strictly lower rank*: that is what AIR soundness asks.
  ])

  #definition-block([Formal System], [
    A channel per bus, *one rank*, a commitment, a list of AIRs, and global terms that meet their requirements outright. Each AIR is sound for every rank that has what it needs (`ranks`); the system proves that its rank does (`ranked`).
  ])

  #corollary-note([Why the Liar AIR fails], [
    Its push of $[x]$ needs the guarantee of its pull of $[x]$: the same message, so the same rank, never a lower one. It is sound for *no* rank (`liarAir_not_sound`).
  ])
][
  #example-panel([ZisK's rank], [
    #set text(size: 0.9em)
    #table(
      columns: (auto, 1fr),
      stroke: none,
      inset: (x: 4pt, y: 5pt),
      [*2*], [multiplications and divisions],
      [*1*], [every other operation],
      [*0*], [every message on another bus: tables, ranges, the ROM],
    )
  ])

  #corollary-note([Messages, not AIRs], [
    Arith pushes divisions on the operation bus, and pulls from the *same bus* the comparison that checks the remainder. No order of the AIRs or of the buses allows that; a rank on messages does. The order of the AIRs in the system does not matter.
  ])
]

== The Main Theorem

#theorem-box([Theorem (System Soundness, `FormalSystem.soundness`)], [
  Every formal system is *sound*.
])

#cols(columns: (1.15fr, 1fr), gutter: 1.4em)[
  #proof-block[
    *Phase 1*, by strong induction on the rank $n$: every interaction of rank $n$ gets its *guarantee*. Take a pull of $v$. By *balance*, someone pushes $v$: the same message, so also of rank $n$. If it is a *global term*, it meets its requirement outright. If it is an instance of an AIR, local soundness gives the requirement from guarantees of rank *below* $n$, which hold by induction. That requirement is the pull's guarantee.
  ]
][
  #proof-block[
    *Phase 2*: now every guarantee holds, on every bus. So every instance meets its *Spec*, and its *ledger* holds.

    *Counted buses*: multiplicities are $0$, $plus.minus 1$, so balance gives more: pushes and pulls are the same messages.
  ]
]

== Counted Buses in the System

#cols(columns: (1.05fr, 1fr), gutter: 1.4em)[
  ```lean
  theorem matched (fs : FormalSystem F) ...
          (constraints : w.ConstraintsHold publics)
          (balanced : w.Balanced publics)
          (opens : w.Opens fs.commitment)
          (hguar : ...)   -- every guarantee holds
          (h_bus : bus ∈ fs.countedBuses) :
          (w.pushed publics bus fun k =>
                  (fs.formal k).ledgerPushes bus publics).Perm
              (w.pulled publics bus fun k =>
                  (fs.formal k).ledgerPulls bus publics) ∧ ...
  ```
  #corollary-note([System soundness, third part], [
    A system's counted buses are those its AIRs count, and every AIR that uses one must count it: nothing reaches it outside the ledgers. Then what the global terms and every instance push is what they pull.
  ])
][
  #set text(size: 0.82em)
  #table(
    columns: (auto, 1fr),
    stroke: 0.4pt + palette.frost-stroke,
    inset: 6pt,
    [*Bus*], [*The matching gives*],
    [main continuation], [the Main segments are $0, dots, n - 1$, chained from `BOOT` to `END`],
    [memory continuations], [the segments of each memory are one chain; Mem's form *one log*],
    [memory], [each access of Main resolves to words the memories hold; each *register*'s accesses form one chain],
  )
  #v(0.3em)
  #corollary-note([Two kinds of reasoning], [
    *Predicates*: local, AIR by AIR, then the rank.

    *Counting*: a ledger per AIR, matched by balance; chains and the log follow from the matching.
  ])
]

#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *

= From AIRs to a System

== System Soundness

#definition-block([A Sound System], [
  A system is *sound* when every witness $w$ the verifier accepts (i.e., every instance satisfies its AIR's constraints and every bus is balanced) with public inputs $pub$ meets:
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
    - It is *locally sound* for *any* predicate: its push needs $P(x)$, which its pull gives it.
    - A *Consumer* pulls $[y]$. With $x = y = 4$ and $"mul" = 2$, the bus balances: $-1 - 1 + 2 = 0$.
    - The verifier accepts, every proof goes through, and the Consumer believes $4$ is prime.
  ])
][
  #definition-block([What went wrong], [
    The guarantee justifying the Liar's push came from its own pull. Truth was never _produced_, only passed around in a circle, and *amplified*: one unfounded fact became two, and the Consumer got one.
  ])

  #corollary-note([Fix], [
    *Well-foundedness*: every guarantee must be backed by a push whose proof does *not depend on that guarantee*, through any chain of pushes and pulls. *Ordering* the AIRs is how we ensure it.
  ])
]

== Ordering the AIRs

#definition-block([Formal System], [
  A channel per bus, a list of formally-sound AIRs, global terms whose requirements hold outright. Each AIR declares:
  - $R_k$, the buses it *relies on* (guarantees it uses).
  - $Q_k$, the buses where its requirements *may depend* on guarantees.
  // On other buses, its interactions meet their requirements from the constraints alone (e.g. pure pulls).
])

#theorem-box([Ordered], [
  If AIR $i$ relies on bus $b$ and AIR $j$ may add requirements to $b$, then $j < i$.
])

#corollary-note([Why the Liar AIR fails], [
  Its pushes on $b$ are proved from its own pulls on $b$, so $b in R_k$ and $b in Q_k$. Taking $i = j = k$, Ordered asks for $k < k$, which is impossible.
])

== The Main Theorem

#theorem-box([Theorem (System Soundness)], [
  An *ordered* formal system is *sound*.
])

#cols(columns: (1.15fr, 1fr), gutter: 1.4em)[
  #proof-block[
    *Phase 1*, by strong induction on the AIR index $k$: every instance of AIR $k$ meets its *requirements* and its *Spec*. Its local soundness needs the guarantees it relies on. A pull of $v$ on such a bus is matched, by *balance*, by a push of $v$, whose requirement is the pull's guarantee. That push came from a *global term* (true outright), from an AIR whose requirements need no guarantee (constraints alone), or from an *earlier* AIR (induction: this is where *Ordered* is used).
  ]
][
  #proof-block[
    *Phase 2*: now every requirement in the witness holds, so by balance every pull gets its guarantee, on every bus. That includes the pulls of *global terms* and on buses no AIR relies on (e.g., the padding, and the counted buses, where it says nothing).

    *Counted buses*: multiplicities are $0$, $plus.minus 1$, so balance gives more: pushes and pulls are the same messages. No order is needed.
  ]
]

== Counted Buses in the System

#cols(columns: (1.05fr, 1fr), gutter: 1.4em)[
  ```lean
  theorem matched (fs : FormalSystem F) ...
          (constraints : w.ConstraintsHold)
          (balanced : w.Balanced publics)
          (h_bus : bus ∈ fs.countedBuses) :
          (w.pushed publics bus fun k =>
                  (fs.formal k).ledgerPushes bus).Perm
              (w.pulled publics bus fun k =>
                  (fs.formal k).ledgerPulls bus) ∧ ...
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
    [memory continuation], [the Mem segments form *one log* from the empty memory],
    [memory], [Main's accesses are a *permutation* of Mem's log],
  )
  #v(0.3em)
  #corollary-note([Two kinds of reasoning], [
    *Predicates*: local, AIR by AIR, then ordering.

    *Counting*: a ledger per AIR, matched by balance; chains and the log follow from the matching.
  ])
]

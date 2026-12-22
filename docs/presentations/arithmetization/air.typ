#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *

= Soundness of One AIR

== Local Soundness

#theorem-box([Definition (AIR Soundness)], [
  For every instance whose constraints hold and whose cached columns open the commitment:
  $
    "guarantees of rank below" x & ==> "requirement of" x, quad "for each of its interactions" x \
            "all its guarantees" & ==> "specification"
  $
  A *guarantee* is "what I looked up is true"; a *requirement*, "what I publish is true".
])

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #example-panel([Rank], [
    A number for every message. A push may be justified only by *lower* messages: this is what will make a system of AIRs sound.
  ])
][
  #example-panel([Specification], [
    Anything the AIR establishes beyond its pushes, e.g. "row $i+1$ continues row $i$" for Main.
  ])
][
  #example-panel([Locality], [
    The statement is about a *whole instance*: offsets and air values span rows. A helper splits it into per-row proofs when possible.
  ])
]

== In Lean: AIR Soundness

```lean
abbrev Rank (F : Type) := ℕ → Array F → ℕ   -- the rank of a message on a bus

-- the interactions of the instance that `sel` selects get their guarantees
def Guarantees (channels : Channels F) (air : Air) (publics : ℕ → F) (inst : Instance F)
        (sel : Interaction F → Prop := fun _ => True) : Prop :=
    ∀ x ∈ air.interactions publics inst, sel x → x.Guarantees (channels x.busId) publics

def Soundness (channels : Channels F) (air : Air) (rank : Rank F)
        (Spec : (ℕ → F) → Instance F → Prop) (commitment : Commitment := fun _ _ => 0) : Prop :=
    ∀ (publics : ℕ → F) (inst : Instance F),
        air.ConstraintsHold publics inst → air.Opens commitment inst →
        (∀ x ∈ air.interactions publics inst,
            air.Guarantees channels publics inst (fun y => rank y.busId y.msg < rank x.busId x.msg) →
            x.Requirements (channels x.busId) publics) ∧
        (air.Guarantees channels publics inst → Spec publics inst)
```

== Counted Buses: the AIR's Ledger

#cols(columns: (1.05fr, 1fr), gutter: 1.4em)[
  ```lean
  structure Ledger ... (air : Air) ... where
      buses : List ℕ := []
      pushes : ℕ → (ℕ → F) → Instance F → List (Array F)
      pulls : ℕ → (ℕ → F) → Instance F → List (Array F)
      holds : ∀ bus ∈ buses, ∀ publics inst,
          air.ConstraintsHold publics inst →
          air.Opens commitment inst →
          air.Guarantees channels publics inst →
          let xs := air.interactions publics inst
          UnitMultsOn bus xs ∧
          (pushesOn bus xs).Perm (pushes bus publics inst) ∧
          (pullsOn bus xs).Perm (pulls bus publics inst)
  ```
][
  #definition-block([Ledger], [
    On each counted bus it uses, an AIR declares what an instance *pushes* and *pulls* there, in its own terms, and proves it from its constraints and its guarantees.
  ])

  #corollary-note([Still local], [
    The ledger is about one instance, like the requirements. It may use every guarantee: a counted bus has no predicate, so nothing is ever justified by it, and it needs no rank.
  ])
]

== Splitting Soundness into Rows

// The picture of an instance: one band per row, or for its once-per-instance terms
#let trace-band(label, tint) = block(
  width: 100%,
  height: 1.45em,
  fill: tint.transparentize(86%),
  stroke: 0.7pt + tint,
  radius: 3pt,
  inset: (x: 0.6em),
  align(horizon, text(size: 0.68em, fill: tint, weight: "semibold", label)),
)
// The case of the proof that covers the bands beside it: a bracket and a tag
#let trace-case(tag, tint) = grid.cell(
  stroke: (left: 1.5pt + tint),
  inset: (left: 0.5em),
  align: horizon,
  lecture-tag(tag, color: tint),
)

#cols(columns: (1fr, 1.15fr), gutter: 1.4em)[
  #theorem-box([Splitting a Soundness Proof], [
    An AIR is sound if, for every instance whose constraints hold:
    + *rows:* on every row $i$, each interaction of row $i$ meets its requirement, given the guarantees of lower rank.
    + *instance terms:* so does each once-per-instance interaction.
    + *spec:* the specification holds, given all the guarantees.
    Each case may use the constraints and guarantees of the *whole instance*, not only of its row.
  ])
][
  #set align(top)
  #text(size: 0.7em, weight: "semibold", fill: palette.muted-ink, tracking: 0.06em)[ONE INSTANCE]
  #v(-0.3em)
  #grid(
    columns: (1fr, 7.2em),
    column-gutter: 0.6em,
    row-gutter: 0.55em,
    stack(
      spacing: 0.3em,
      trace-band([row 0], palette.accent),
      trace-band([row 1], palette.accent),
      align(center, text(fill: palette.accent)[$dots.v$]),
      trace-band([row $N - 1$], palette.accent),
    ),
    trace-case([rows], palette.accent),

    trace-band([instance-scope terms, e.g. padding: once], palette.gold), trace-case([instance terms], palette.gold),
  )
  #v(0.3em)
  #text(
    size: 0.72em,
    fill: palette.muted-ink,
  )[It only reorganises the goal: an instance's interactions are its row-scope terms on every row, then its instance-scope terms once.]
]

// #v(0.4em)
// #cols(columns: (1fr, 1fr), gutter: 0.9em)[
//   #corollary-note([Row-local: tables, BinaryAdd, Binary], [
//     Row $i$'s requirements follow from row $i$'s constraints and lookups. Padding is the only once-per-instance term, and $0 + 0 = 0$ holds anyway.
//   ])
// ][
//   #corollary-note([Not row-local: Main], [
//     Its constraints read the *previous row* and the segment's air values, so its spec relates rows: #box[$p c_(i+1) = "next_pc"_i$]. And a row is one step only *given the memory its loads read*.
//   ])
// ]

== Some Shapes of AIR

// One shape of AIR: the shape, the AIR, what it relies on and the idea of its proof
#let shape-card(shape, air, relies, idea, tint: palette.accent) = block(
  width: 100%,
  height: 100%,
  fill: palette.panel-fill,
  stroke: (paint: palette.frost-stroke, thickness: 1pt),
  radius: 6pt,
  inset: (x: 0.9em, top: 0.9em, bottom: 0.8em),
  clip: true,
)[
  #set align(top + left)
  #block(width: 100%, stroke: (top: 2.5pt + tint), inset: (top: 0.6em))[
    #text(size: 0.62em, weight: "bold", fill: tint, tracking: 0.08em, upper(shape))
  ]
  #v(-0.1em)
  #text(size: 1.15em, weight: "bold", fill: palette.ink, air)
  #v(0.5em)
  #text(size: 0.6em, weight: "semibold", fill: palette.muted-ink, tracking: 0.06em)[RELIES ON]
  #v(-0.45em)
  #relies.map(r => lecture-tag(r, color: if r == [nothing] { palette.muted-ink } else { tint })).join(h(0.25em))
  #v(0.4em)
  #set text(size: 0.74em, fill: palette.ink)
  #set par(leading: 0.55em)
  #idea
]

#grid(
  columns: (1fr, 1fr, 1fr, 1fr),
  rows: 14.5em,
  column-gutter: 0.8em,
  shape-card([Table], [RangeTable], ([nothing],))[
    Pushes *fixed columns*: sound whatever multiplicity the prover picks.
  ],
  // shape-card([Pure constraints], [BinaryAdd], ([range],))[
  //   The arithmetic is in the *constraints*: carries over 16-bit chunks.
  // ],
  shape-card([Built on a table], [Binary], ([binary table],))[
    Proves an operation *byte by byte*, looking each byte up in a table.
  ],
  shape-card([Sorted log], [Memory], ([range],))[
    Checks each memory access against the one *before it* in the log.
  ],
  shape-card([Consumer], [Main], ([range], [ROM], [operations]), tint: palette.gold)[
    Depends on the rest. Its loads and continuations only *count*.
  ],
)
#v(0.7em)
// The spectrum: a gradient bar with one numbered badge under each card
#let spectrum = gradient.linear(palette.accent, palette.gold)
#box(width: 100%, {
  place(horizon, block(width: 100%, height: 4pt, radius: 2pt, fill: spectrum))
  grid(
    columns: (1fr, 1fr, 1fr, 1fr),
    column-gutter: 0.7em,
    ..range(4).map(k => {
      let tint = spectrum.sample(k * 100% / 4)
      align(center, circle(radius: 0.8em, fill: palette.bg, stroke: 2pt + tint, align(center + horizon, text(
        size: 0.85em,
        weight: "bold",
        fill: tint,
        str(k + 1),
      ))))
    }),
  )
})
#v(0.2em)
#grid(
  columns: (1fr, auto, 1fr),
  text(size: 0.7em, fill: palette.accent, weight: "semibold")[relies on less],
  text(
    size: 0.7em,
    fill: palette.muted-ink,
  )[a push may use only guarantees of lower rank],
  align(right, text(size: 0.7em, fill: palette.gold, weight: "semibold")[relies on more]),
)

== Example 1 — A Table: RangeTable

#cols(columns: (1fr, 1.1fr), gutter: 1.4em)[
  #definition-block([The AIR], [
    - fixed `RANGE` $= ["lo", "lo"+1, dots, "hi", "hi", "hi", dots]$
    - witness `mul`
    - `lookup_proves(range_bus, [RANGE], mul)`
  ])

  #corollary-note([Relies on], [Nothing. Spec: none.])
][
  #theorem-box([Soundness], [
    Every push $["RANGE"(i)]$ satisfies $"lo" <= "RANGE"(i) <= "hi"$, provided $"lo" <= "hi" < p$.
  ])

  #proof-block[
    The message is a fixed column, a known function of $i$, and $"lo" <= "lo" + min(i, "hi" - "lo") <= "hi"$. The multiplicity is irrelevant: the requirement has to hold for _any_ value the prover picks.
  ]
]

#formula-display[
  *Lesson:* tables are sound because their messages are fixed columns. Their multiplicity is a free witness, and it does not matter.
]

== In Lean: RangeTable, from PIL to a Theorem

```pil
airtemplate RangeTable(const int N, const int min, const int max) {
    col fixed RANGE = [min..max-1, max...];
    col witness mul;
    lookup_proves(rangeBusId(min, max), [RANGE], mul);
}
```

```lean
def rangeTableAir (min max N : ℕ) : Air where
    name := "RangeTable"
    N := N
    witness := ["mul"]
    fixed := [{ name := "RANGE", value := fun i => (rangeValue min max i : ℤ) }]
    busTerms := [lookupProves (rangeBusId min max) [.fixed 0 0] (.witness 0 0)]

theorem rangeTableAir_soundness (min max N : ℕ) (channels : Channels (ZMod p))
        (rank : Rank (ZMod p))   -- any rank: its pushes use no guarantee
        (h_channel : channels (rangeBusId min max) = (rangeChannel min max).toRaw)
        (h_le : min ≤ max) (hp : max < p) :
        (rangeTableAir min max N).Soundness channels rank fun _ _ => True := by
    ...
```

== Example 2 — Pure Constraints: BinaryAdd

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([The AIR], [
    For $i in {0, 1}$:
    $ "cout"_i dot (1 - "cout"_i) = 0 $
    $ a_i + b_i + "cout"_(i-1) = "cout"_i dot 2^32 + c_(2i+1) dot 2^16 + c_(2i) $
    with every 16-bit chunk $c_j$ range-checked, and
    `proves_operation(ADD, a, b, c)`.
  ])
][
  #theorem-box([Soundness], [
    Relying on the range bus: if the operand limbs are $< 2^32$, then the result limbs are $< 2^32$ and #box[$c = (a + b) mod 2^64$].
  ])

  #proof-block[
    Carries are bits; chunks are $< 2^16$. Each limb equation has both sides $< 2^33 < p$, so the *field* equation is an *integer* equation. Then it is schoolbook addition with carries.
  ]
]

#corollary-note([Why the channel is conditional], [
  BinaryAdd does not range-check $a$, $b$. So it can only promise the sum _for 32-bit operands_; making sure operands are 32-bit is the caller's job. The channel states that contract explicitly.
])

== Example 3 — Built on a Table: Binary

#cols(columns: (1fr, 1.05fr), gutter: 1.4em)[
  #definition-block([The AIR], [
    Eight lookups into the binary table, one per byte $k$:
    $ ["pos"_k, "op"_k, a_k, b_k, "cin"_k, c_k, "flags"_k] $
    with $"cin"_0 = 0$, $"cin"_k = "cout"_(k-1)$, and $"pos"$ marking the last byte. The flags carry $"cout"_k$. Then `proves_operation(op, a, b, c, flag: cout)`.

    In 32-bit mode the low four bytes run the operation, and the high four look up the sign extension.
  ])

  #corollary-note([Padding], [
    A padding term assumes `padding_size` copies of #box[$0 + 0 = 0$]: true for any multiplicity.
  ])
][
  #theorem-box([Soundness], [
    Relying on the binary table bus: $c$ and the flag are what `op` gives on $a$ and $b$, for 25 operations on 64 bits (additions, subtractions, comparisons, minimums, bitwise operations, ...) and 12 on 32 bits.
  ])

  #proof-block[
    The table says `op` is one of its operations, and that $c_k$, $"cout"_k$ are what it gives on byte $k$. Bitwise operations work byte by byte. Additions and comparisons are a *carry chain* from the low byte up: in a comparison, the highest byte that differs decides, and the sign bit overrides it if it is signed.
  ]
]

// == Example 4 — A Consumer: Main

// #cols(columns: (1fr, 1fr), gutter: 1.4em)[
//   #definition-block([The AIR (simplified ZisK Main)], [
//     Row $i$ runs step $c_i = "op"_i (a_i, b_i)$:
//     - `lookup_assumes(ROM, [pc, op])`
//     - `assumes_operation(op, a, b, c)`
//     - range checks on the 16-bit chunks of $a, b$
//     - chaining, off the last row: \ #box[$a' = b$], #h(0.3em) #box[$b' = c$], #h(0.3em) #box[$p c' = p c + 1$]
//     - pull state $[p c, a, b]$ on the first row, push $[p c + 1, b, c]$ on the last.
//   ])
// ][
//   #theorem-box([Spec (MainSpec), from constraints + guarantees], [
//     + every row computes what `OpSpec` says for its op;
//     + consecutive rows chain;
//     + $p c$ increments by one per row;
//     + row $i$ runs `program(pc)`.
//   ])

//   #proof-block[
//     Range checks give 32-bit operands, which discharges the condition of the operation channel. The rest is reading the constraints with the selectors $L_1$, $L_N$ evaluated on each row.
//   ]
// ]

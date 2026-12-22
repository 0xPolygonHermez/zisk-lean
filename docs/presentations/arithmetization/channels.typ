#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *

= Giving Buses a Meaning

== A Bus Means Nothing Until We Say What It Means

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  The AIRs only ever exchange tuples of field elements. *Correctness lives in what we decide those tuples mean.*

  #definition-block([Channel], [
    A *channel* is an arity $n$ and a predicate:
    $ P(pub, v) quad "for" v in F^n $
    stating what a message on the bus *means*. A proof assigns a channel to every bus id.
  ])
][
  #example-panel([Examples of Predicates], [
    #set text(size: 0.9em)
    - *range*$["lo", "hi"]$: #h(0.2em) $[x]$ means $"lo" <= x <= "hi"$.
    - *binary table*: #h(0.2em) $["pos", "op", a, b, "cin", c, "flags"]$: a row of the table, what the byte operation op gives on the bytes $a$, $b$ and a carry.
    - *rom*: #h(0.2em) $[p c, "op", dots]$: the program has this instruction at $p c$.
    - *operation*: #h(0.2em) $["op", a, b, c, "flag"]$: $c$ and flag are what op gives on $a, b$, if $a, b$ are 32-bit limbs.
  ])

  // #corollary-note([Not always], [
  //   Some buses get *no* predicate at all: the memory bus and the continuation buses. They are *counted* instead, as we will see.
  // ])
]

== Guarantees and Requirements

#align(center, bus-flow)

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([The Discipline], [
    For an interaction $(b, m, v)$ on a channel with predicate $P$:

    *Requirement* (what you must prove):
    $ m != -1 and m != 0 ==> P(v) $
    *Guarantee* (what you may assume):
    $ m = -1 ==> P(v) $
  ])
][
  #corollary-note([Pushes and pulls are decided by the _value_ of $m$], [
    Not by the PIL keyword. An `assumes` with selector $2$ has $m = -2$: it is a *push in disguise* and must establish $P$. A `proves` whose multiplicity the prover sets to $-1$ is a pull: it no longer establishes $P$, so balance needs someone else's push of $v$, and nothing false gets through.
  ])
]

== In Lean: Channels

```lean
structure Channel (F : Type) where
    name : String
    arity : ℕ
    Predicate : (ℕ → F) → Vector F arity → Prop   -- on (publics, message)

def Channel.toRaw (channel : Channel F) : RawChannel F where
    name := channel.name
    arity := channel.arity
    Guarantees publics mult msg := mult = -1 → channel.Predicate publics msg
    Requirements publics mult msg := mult ≠ -1 → mult ≠ 0 → channel.Predicate publics msg

def rangeChannel (min max : ℕ) : Channel (ZMod p) where
    name := "range"
    arity := 1
    Predicate _ v := min ≤ v[0].val ∧ v[0].val ≤ max
```

#corollary-note([Reading it], [
  `Prop` is the type of statements, so a predicate is a function into `Prop`. `ZMod p` is $FF_p$, and `v[0].val` is the canonical representative in $[0, p)$ of the message's first element.
])

== Why Balance Transfers Truth

#cols(columns: (1.05fr, 1fr), gutter: 1.4em)[
  #theorem-box([Lemma (Every Pull has a Push)], [
    If a bus is balanced, then for every interaction with multiplicity $-1$ and message $v$ there is another interaction with message $v$ and multiplicity $in.not {0, -1}$.
  ])

  #proof-block[
    Suppose not: every non-zero entry for $v$ is $-1$. With $k >= 1$ such entries, balance gives $-k = 0$ in $F$. But $k <$ total interactions $< "char"(F)$, so $k = 0$: contradiction.
  ]
][
  #theorem-box([Corollary (Channel Consistency)], [
    If a bus is balanced and every push meets its requirement, then every interaction meets its guarantee.
  ])

  #corollary-note([Read it as], [
    "Every lookup hits a row of the table, and the table's rows are true." This is the only bridge between AIRs. Everything else is local.
  ])
]

== Not Every Bus Can Have a Predicate

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([What a Predicate Needs], [
    Someone must *prove* it: every push must establish the predicate from its own constraints and the guarantees it relies on.
  ])

  #example-panel([Same values], [
    AIR $A$ produces values in its own order; AIR $S$ holds them *sorted*, to check something on neighbouring pairs. We want: _$S$ holds exactly $A$'s values_. A message $[x]$ means nothing alone: what matters is that *every* value appears in $S$ *as often as* in $A$, no more, no less.
  ])
][
  #example-panel([Exactly once], [
    A long computation is split into pieces: piece $k$ pulls the state it starts from and pushes the state it ends in. We want: _the pieces form one chain $0, dots, n - 1$, each exactly once_. That is about *which pieces exist*, not about any one message.
  ])

  #corollary-note([What this means], [
    These buses get *no predicate*: a pull is guaranteed nothing, a push owes nothing. They are *counted* instead: their pushes are exactly their pulls, and what that means is proved from it.
  ])
]

== Balance Still Says Something: How Many

#cols(columns: (0.95fr, 1.05fr), gutter: 1.4em)[
  #definition-block([Two ways to use balance], [
    - *Quality*: every pull has a push, so what is pulled is true. This is all the guarantee argument uses, and it needs predicates.
    - *Quantity*: every message is pushed exactly as many times as it is pulled. This needs no predicate at all.
  ])

  #theorem-box([Lemma], [
    On a balanced bus where every multiplicity is $0$, $1$ or $-1$, each message is pushed exactly as often as it is pulled.
  ])
][
  #set text(size: 0.85em)
  #table(
    columns: (1.2fr, 1fr),
    stroke: 0.4pt + palette.frost-stroke,
    inset: 6pt,
    [*Cheat*], [*Why the counts differ*],
    [piece 1 twice], [its start is pushed once, pulled twice],
    [a piece missing], [the next piece's start is pulled, never pushed],
    [an *extra value* in $S$], [pushed, never pulled],
    [a value of $A$ missing from $S$], [pulled, never pushed],
    [a value of $A$ twice in $S$], [pushed twice, pulled once],
  )
  #v(0.3em)
  #corollary-note([Guarantees cannot say], [
    Which instances exist, how many, or that nothing extra was added. Counting can.
  ])
]

== Two Kinds of Channel

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Channel with a predicate], [
    - A message *means* $P(pub, v)$.
    - A push must *establish* it, a pull may *assume* it.
    - Any multiplicities.
    - Balance carries truth *one message at a time*: every pull has a push.
    - Reasoning: *local*, AIR by AIR, plus a *rank* on the messages.
  ])
][
  #definition-block([Counted channel], [
    - A single message means *nothing*.
    - Multiplicities are $0$, $1$ or $-1$ only.
    - Balance says the messages pushed *are* the messages pulled, as a multiset: both directions, and how many.
    - Its meaning is a property of the *whole* bus, proved from that matching.
    - Reasoning: *global*, over the whole witness. No rank needed.
  ])
]

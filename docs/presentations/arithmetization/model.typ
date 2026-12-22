#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *

= Modelling an AIR

== An AIR Is Data

#cols(columns: (1fr, 1.15fr), gutter: 1.4em)[
  #definition-block([Expressions], [
    $
      e ::= & c in ZZ | "witness"(j, k) | "fixed"(j, k) | "cached"(j, k) \
            & | "airval"(j) | "pub"(j) \
            & | e + e | e - e | e dot e | -e
    $
    - $k in ZZ$ is the *row offset*.
    - Constants are integers, so the IR is *field-agnostic*: we pick the field only when we evaluate.
  ])
][
  #definition-block([AIR], [
    An AIR is a record with:
    - A number of rows $N$.
    - Witness columns.
    - Fixed columns, given as functions $"row" -> ZZ$.
    - Cached columns: the prover's, but *committed once per program*, apart from the proof.
    - Air values (one value per instance).
    - A list of *constraints* (expressions that must vanish).
    - A list of *bus terms*.
  ])

  #corollary-note([Why "data"?], [
    Because the AIR is a value so that we can reason and state theorems _about_ it.
  ])
]

== In Lean: Expressions and AIRs

#cols(columns: (1fr, 1.25fr), gutter: 1.2em)[
  ```lean
  inductive Expr where
      | const (c : ℤ)
      | witness (col : ℕ) (offset : ℤ)
      | fixed (col : ℕ) (offset : ℤ)
      | cached (col : ℕ) (offset : ℤ)
      | airval (idx : ℕ)
      | pub (idx : ℕ)
      | add (a b : Expr)
      | sub (a b : Expr)
      | mul (a b : Expr)
      | neg (a : Expr)
  ```

  #corollary-note([Reading it], [
    `inductive` lists every way to build an expression: the grammar of the previous slide, one constructor per case.
  ])
][
  ```lean
  structure BusTerm where
      scope : BusScope := .row   -- row | instance
      kind : BusKind   -- proves | assumes
      busId : ℕ
      mult : Expr := 1
      msg : List Expr

  structure Air where
      name : String
      N : ℕ
      witness : List String
      fixed : List FixedColumn := []
      cached : List CachedColumn := []
      airvals : List String := []
      constraints : List Expr := []
      busTerms : List BusTerm := []
  ```
]

== Bus Terms

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([A Bus Term], [
    $
      (#h(0.15em) "scope", #h(0.3em) "kind", #h(0.3em) "bus" b, #h(0.3em) "multiplicity" mu, #h(0.3em) "message" (e_1, dots, e_n) #h(0.15em))
    $
    - *kind* $in {$ `proves`, `assumes` $}$, with sign $+1, -1$.
    - *scope* $in {$ row, instance $}$: added once per row, or once per instance.
  ])

  Evaluated on a row, a term becomes an *interaction*: a bus, a multiplicity and a message. The semantics slides make this precise.
][
  #example-panel([Example: STD Helpers], [
    #set text(size: 0.88em)
    #table(
      columns: (auto, 1fr),
      stroke: none,
      inset: (x: 4pt, y: 5pt),
      [`lookup_proves(b, v, mul)`], [proves, row, $mu =$ mul],
      [`lookup_assumes(b, v, sel)`], [assumes, row, $mu =$ sel],
      [`direct_update_*`], [same, instance scope],
      [`range_check(e, lo, hi)`], [assumes $[e]$ on the range bus of $["lo", "hi"]$],
      [`proves_operation(op, a, b, c)`], [proves $["op", a, b, c]$ on the operation bus],
    )
  ])
]

== Semantics: Evaluating an Expression

#cols(columns: (1fr, 1.15fr), gutter: 1.4em)[
  #definition-block([Instance], [
    An *instance* of an AIR over a ring $F$ is:
    - A trace $w : "col" times "row" -> F$.
    - Cached columns $kappa : "col" times "row" -> F$.
    - Air values $alpha : "idx" -> F$.

    Fixed columns are not part of it: they come with the AIR, as functions $f_j : "row" -> ZZ$. Nor are the public inputs $pub : "idx" -> F$: the whole proof shares them.
  ])

  #corollary-note([Field], [
    Evaluation works in any commutative ring. Later, the examples fix $F = FF_p$ and add the bounds on $p$ that their proofs need.
  ])
][
  #definition-block([Value of $e$ on row $i < N$], [
    $
                    sem(c)_i & = c quad "(an integer, cast into" F")" \
      sem("witness"(j, k))_i & = w(j, #h(0.2em) (i + k) mod N) \
        sem("fixed"(j, k))_i & = f_j ((i + k) mod N) \
       sem("cached"(j, k))_i & = kappa(j, #h(0.2em) (i + k) mod N) \
          sem("airval"(j))_i & = alpha_j \
             sem("pub"(j))_i & = pub_j \
         sem(e_1 star e_2)_i & = sem(e_1)_i star sem(e_2)_i quad (star in {+, -, dot}) \
                   sem(-e)_i & = -sem(e)_i
    $
    Rows *wrap around*: offset $+1$ on row $N - 1$ reads row $0$.
  ])
]

== Semantics: Constraints and Interactions

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Constraints], [
    A *constraint* is an expression $c$ that must vanish on every row.
  ])

  #formula-display[
    *ConstraintsHold:* #h(0.4em) #box[$forall c in "constraints", #h(0.3em) forall i < N, #h(0.4em) sem(c)_i = 0$]
  ]
][
  #definition-block([Interactions], [
    A bus term $t = ("scope", "kind", b, s, (e_1, dots, e_n))$ evaluates on row $i$ to the interaction
    $ sem(t)_i = (b, #h(0.3em) "sign"("kind") dot sem(mu)_i, #h(0.3em) (sem(e_1)_i, dots, sem(e_n)_i)) $
    i.e. bus, multiplicity, message.

    An instance adds
    $
      "interactions" = & [#h(0.2em) sem(t)_0 | t "an instance term" #h(0.2em)] \
                 union & [#h(0.2em) sem(t)_i | i < N, #h(0.3em) t "a row term" #h(0.2em)]
    $
    as multisets.
  ])
]

== Semantics: When Does the Verifier Accept?

#cols(columns: (1.15fr, 1fr), gutter: 1.4em)[
  #definition-block([System and Witness], [
    A *system* is a list of AIRs plus *global bus terms*, which read only the public inputs and are evaluated once.

    A *witness* $w$ gives, for each AIR, a list of instances: the prover chooses *how many*, including zero.
  ])

  #definition-block([Interactions of a Witness], [
    $
      "interactions"(w) = & [#h(0.2em) sem(t)_0 | t "a global term" #h(0.2em)] \
                    union & [#h(0.2em) x | x in "interactions"("inst"), #h(0.3em) "inst" in w #h(0.2em)]
    $
  ])
][
  #definition-block([Balance], [
    Bus $b$ is *balanced* when, among the interactions on $b$:
    $ forall v, quad sum_("message" v) "mult" = 0 $
    and there are fewer than $"char"(F)$ of them.
  ])

  #theorem-box([Accepts($pub$, $w$, commitment)], [
    + Every instance satisfies its AIR's constraints.
    + Every bus is *balanced*.
    + Every instance's cached columns *open the commitment*: they are the committed ones.
  ])

  #corollary-note([What the commitment is for], [
    It binds the *program*: ZisK's ROM is made of cached columns, and the verifier holds their commitment.
  ])
]

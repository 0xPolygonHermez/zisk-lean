#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *

= ZisK, End to End

== The ZisK System

#align(center, scale(86%, reflow: true, zisk-system))

#cols(columns: (1.6fr, 1fr), gutter: 1.2em)[
  #example-panel([Setting], [
    Over $FF_p$, $p$ prime, $M dot 2^39 + 2^40 < p$. Any *valid* program, with ZisK's operations but the precompiles. Main runs in segments of $N$ rows; Mem, InputData and RomData in segments of $M$ rows. Not drawn: the *range tables*, which many AIRs use.
  ])
][
  #corollary-note([Legend], [
    Blue: pushes. Gold: pulls, and both ways. Gold pills: buses with a predicate. Grey pills: *counted* buses. Dotted: global terms.
  ])
]

== Main: One Instruction per Row

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([A row:], [
    - *Operands*: $a$, $b$ are an immediate, a *word of memory*, a *register*, or the previous result $c$; $b$ may also be 1 to 8 bytes at $a$ plus an offset.
    - *Operation*: external ones are pulled from the operation bus; FLAG, COPYB and a few more are run by Main itself.
    - *Store*: $c$, or the return address, to memory or to a register.
    - *Control flow*: jumps, branches on the flag, computed jumps (only with $"flag" = 0$ and $c_1 = 0$):
    $ p c' = s dot (c_0 + j_1) + (1 - s)(p c + j_2) + "flag" dot (j_1 - j_2) $
  ])
][
  #theorem-box([MainSpec: every row is one step _for its memory_], [
    If the row's loads read the state's *memory* and *registers*, and the previous result is 32-bit limbs, the row takes the state to the next by one step of the machine (`State.step`).
  ])

  #corollary-note([Why conditional], [
    Main cannot know what memory or a register holds. Whether its loads read the *run's* is proved later, for the whole system.
  ])
]

== Continuations

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([ZisK's protocol], [
    Each segment, once per instance:
    - pulls $["seg", 0, "step", p c_"start", c_"prev"]$;
    - pushes $[("seg" + 1)(1 - "last"), "last", ("step" + N)(1 - "last"), p c_"next", c_"last"]$.
    Global terms: push $[0, 0, 0, "BOOT", 0]$, pull $[0, 1, 0, "END", 0]$. The bus is *counted*.
  ])

  #corollary-note([The range check], [
    $"seg" <= 2^36 \/ N - 1$: no wrap-around for $"seg" + 1$, and the run is at most $2^36$ steps.
  ])
][
  #theorem-box([Counting (`chain_of_counts`)], [
    The Main segments of an accepted proof are $0, 1, dots, n - 1$, one each, each starting where the one before ended, from `BOOT` with $c = 0$, the last ending at `END` with $c = 0$.
  ])

  #example-panel([The step], [
    Each segment hands on the step it ends at. As every segment has $N$ rows, segment $k$ starts at step $k dot N$: so row $j$ of segment $k$ is step $k dot N + j$ of the run.
  ])
]

== Public Outputs

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([As in ZisK's `zisk.pil`], [
    For each output $i < 32$, a global term proves on the operation bus
    $ ["PUBOUT", i, 0, "out"_i, "out"_i] $
    where $"out"_i = (pub_(2i), pub_(2i+1))$. A program writes output $i$ by running `PUBOUT` with operands $i$, $v$.
  ])
][
  #theorem-box([Two directions], [
    + *Consistency* (guarantees): every `PUBOUT` the run executes writes the public value, since its pull's guarantee is that of the global push.
    + *Completeness of outputs* (counting): every output is written. The global push needs a matching pull; only a Main row can pull it.
  ])
]

== The Segments Form One Chain

#theorem-box([Theorem (`chain_of_counts`, framework)], [
  Segments each pull "segment $k$ starts with $b$" and push their successor's start, or the end. A global term pushes the start of segment 0. If every message is pushed as many times as it is pulled, the segments are exactly $0, 1, dots, n - 1$: one each, each starting where the one before ended.
])

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #proof-block[
    Segment 0's start is pushed once (the global term), so pulled once. If segment $k$ is unique, its push is the only push of segment $k + 1$'s start, so that is pulled at most once. A segment $k + 1$ needs a segment $k$ before it: no gaps.
  ]
][
  #example-panel([Used for every AIR with segments], [
    - *Main* (`ziskSystem_segments`): from `BOOT_ADDR` to `END_PC_ADDR`.
    - *Mem* (`ziskSystem_memSegments`), *InputData*, *RomData*: no range check on the segment number, as in ZisK (`chain_of_counts_mod`). Wrapping around $p$ would need $p$ segments: more interactions than a balanced bus has.
  ])
]

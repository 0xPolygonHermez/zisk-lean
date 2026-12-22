#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *

= Memory

== Memory in ZisK: Main Asks, Mem Answers

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Main's side], [
    ```pil
    mem_load(addr: a_offset_imm0,
        mem_step: main_step_to_mem_step(STEP, 0), value: a, sel: a_src_mem);
    mem_load(addr: b_offset_imm0,
        mem_step: main_step_to_mem_step(STEP, 1), value: b, sel: b_src_mem);
    mem_store(addr: store_offset,
        mem_step: main_step_to_mem_step(STEP, 2), value: c, sel: store_mem);
    ```
    Memory step $= 1 + 4 dot "STEP" + "slot"$: every access has its own step.
  ])
][
  #definition-block([Mem's side], [
    One row per access, *sorted by address, then by step*, each checked against the access before it:
    ```pil
    permutation_proves(MEMORY_ID,
        [mem_op, addr, step, ...value], sel: is_access);
    ```
  ])

  #corollary-note([A permutation, not a lookup], [
    A lookup would let Mem hold rows nobody asked for. A *phantom write* would change what later reads return.
  ])
]

== Mem: a Sorted, Consistent Log

#cols(columns: (1.1fr, 1fr), gutter: 1.2em)[
  ```pil
  // sorted: a new address is higher, the same address later
  is_access * (addr_changes * (delta_addr - delta_step) + delta_step
      - (l_increment + 2**22 * h_increment + 1)) === 0;
  (1 - addr_changes) * (addr - previous_addr) === 0;

  // a read returns the access before at the same address,
  // or 0 at a new address
  is_access * rd * (value[i] - (1 - addr_changes) * previous_value[i]) === 0;

  // padding repeats the access before it
  is_padding * (addr - padding_addr) === 0;
  ```
][
  #example-panel([`loopProg`, address 0], [
    #set text(size: 0.85em)
    #table(
      columns: (auto, auto, auto, auto),
      stroke: none,
      inset: (x: 6pt, y: 3pt),
      [*step*], [*op*], [*value*], [*checked against*],
      [3], [write], [10], [new address],
      [10], [read], [10], [write \@3 #sym.checkmark],
      [13], [read], [10], [read \@10 #sym.checkmark],
      [15], [write], [9], [—],
      [17], [read], [9], [write \@15 #sym.checkmark],
      [22], [read], [9], [read \@17 #sym.checkmark],
    )
  ])

  #corollary-note([The $-1$ trick], [
    The first access of the log compares against address $-1$, so it is always a new address, even at address $0$.
  ])
]

== The Offline Memory Check

#theorem-box([Theorem (`reads_of_log`, framework)], [
  Let $R$ be a log sorted by address then step, where each read returns the value of the access just before it at its address, or $v_0$ at a new address. If $R$ is a permutation of a machine's accesses $A$, then every read of the machine returns
  - the value of the *latest earlier access* to its address, with nothing in between; or
  - $v_0$, if there is no earlier access to its address.
])

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #proof-block[
    Find the read in $R$. The entry just before it is at the same address, and then it is the latest earlier access to it, since $R$ is sorted; or at a lower address, and then nothing touched this address before.
  ]
][
  #corollary-note([Pure], [
    `PilLean/Arguments/Memory.lean`: accesses are natural numbers, values of any type. No field, no bus, no AIR.
  ])
]

== From the Log to the Run

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Two worlds], [
    - The *run's memory*: what the machine really holds before step $t$, defined by the program.
    - The *claimed accesses*: what Main's rows say they loaded and stored, chosen by the prover.
    Mem's log only makes the claims consistent *with each other*.
  ])

  #example-panel([The bridge (`hstep`)], [
    If a row's loads read the run's memory, its claimed store is the run's store: the ROM fixes where and whether, `MainSpec` fixes what ($c$).
  ])
][
  #theorem-box([Theorem (`loads_of_log`, framework)], [
    A machine running row by row, reads before writes, whose rows write what they claim once their reads are right: if its accesses are a log from the start, *every read returns the run's memory*.
  ])

  #proof-block[
    Strong induction on the step of a read. The access before it is a write the run made, or a read that was right by induction, or there is none and the word is still $0$.
  ]
]

== The Memory Proof, Layer by Layer

#block[
  #set text(size: 0.86em)
  #table(
    columns: (auto, auto, 1fr, auto),
    stroke: 0.4pt + palette.frost-stroke,
    inset: 6pt,
    [], [*Theorem*], [*Says*], [*File*],
    [G], [`ziskSystem_run`], [the run reaches `END` with $c = 0$; outputs written], [`Zisk/Correct`],
    [F], [`run_of_rows`], [row $t$ of the proof is step $t$ of the run], [`Zisk/Correct`],
    [E], [`loads_of_log`], [every load reads the run's memory], [`Arguments/Memory`],
    [D], [`reads_of_logFrom`], [every read returns its predecessor's value], [`Arguments/Memory`],
    [C], [`ziskSystem_memPerm`], [Main's accesses are Mem's log, each once], [`Zisk/MemoryBus`],
    [B], [`ziskSystem_memLog`], [Mem's segments form one log from the start], [`Zisk/Segments`],
    [A], [`memAir_segment`], [one Mem segment continues the log], [`Zisk/Airs/Mem`],
  )
]

== Bounds Through the Bus

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([No range checks on `addr`, `step`], [
    As in ZisK: every access in Mem's log is one Main makes (the permutation), so
    - its address is an instruction's 32-bit offset: $< 2^32$;
    - its step is $1 + 4 dot "STEP" + "slot" < 2^38$.
    With increments $< 2^38$, "previous $+$ increment $+ 1$" stays below $p > 2^39$: the log's order is an order of *integers*.
  ])
][
  #example-panel([ZisK also checks], [
    - each segment's first and last address against its *region*, which keeps regions apart: we have one region;
    - `segment_last_step`, a second bound on the clock: ours comes from the bus.
  ])

  #corollary-note([Each lemma states its bound], [
    $p > 2^36$ for the system, $p > 2^39$ for memory; the final theorem takes the larger.
  ])
]

== Our Mem and ZisK's

#block[
  #set text(size: 0.84em)
  #table(
    columns: (1fr, 0.9fr, 1.3fr),
    stroke: 0.4pt + palette.frost-stroke,
    inset: 6pt,
    [*ZisK*], [*Ours*], [*Why*],
    [`base_address`, `bytes` in messages], [none], [one region at address 0, aligned 8-byte words],
    [`distance_base`, `distance_end`], [none], [they keep regions apart; the bus bounds our addresses],
    [`last_step_chunks`], [none], [the bus bounds every step already],
    [`delta_step + (1 - wr)`: reads may share a step], [strict steps], [every access of our Main has its own slot],
    [padding: reads of the last word, cancelled by a lookup with `-padding_size`],
    [unselected repeats (`is_access`)],
    [counting needs multiplicities in $\{0, 1, -1\}$],

    [`read_same_addr` column], [inline product], [our IR does not model degree limits],
  )
]

== The End-to-End Theorem

#theorem-box([Theorem (`ziskSystem_run`)], [
  Let $p > 2^39$ prime, $0 < N <= "MAX_STEPS"$, $0 < M$, and a valid program. If the verifier accepts with public inputs $pub$, there is $n <= "MAX_STEPS"$ such that
  + the run from `BOOT_ADDR`, with $c = 0$ and an *empty memory*, is at `END_PC_ADDR` with $c = 0$ after $n$ steps;
  + every `PUBOUT` among those steps writes, to an index $i < 32$, the public output $"out"_i$;
  + every public output is written, at some step $< n$.
])

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #example-panel([What it does _not_ depend on], [
    - how many Main and Mem instances, or how big;
    - how many BinaryAdd / Binary instances, or their padding;
    - the multiplicities of any table.
  ])
][
  #corollary-note([How], [
    System soundness gives every row's spec. Counting joins the segments and the memory log. The induction on memory steps makes every row a step of the run.
  ])
]

== Programs: What a Proof Says

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Four example programs], [
    - `sumProg`: $c = 2 + 3$, written to output 0.
    - `maxProg`: LTU(3, 7), branch on the flag, write the larger.
    - `jumpProg`: a computed jump to an address it computed.
    - `loopProg`: $10 + 9 + dots + 1$, with the counter and the sum *in memory*.
  ])

  #theorem-box([E.g. `loopProg_outputs`], [
    Every accepted proof of `loopProg` has #box[$"out"_0 = 55$] and #box[$"out"_i = 0$] for $i > 0$.
  ])
][
  #proof-block[
    The run is simulated over $NN$, with memory as a list of writes, and checked by `decide` in the kernel: 65 steps for `loopProg`. While its program counters stay non-negative it is the machine's run, and `ziskSystem_run` turns what it outputs into the public outputs.
  ]

  #corollary-note([Registers], [
    `loopProg` keeps what ZisK keeps in registers in memory words: memory *is* our register file for now.
  ])
]

== What We Trust, Precisely

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Trusted (must be reviewed)], [
    - The *IR transcription* of each PIL AIR (hand-written today).
    - The *channel predicates*. A counted bus trusts nothing.
    - The *final statement*: the machine, the run, the public-output layout.
    - The model of *acceptance*: constraints + balance + shared publics.
  ])
][
  #theorem-box([Hypotheses of the theorem], [
    - $p$ prime, $p > 2^39$;
    - $0 < N <= "MAX_STEPS"$ rows per Main segment, $0 < M$ per Mem segment;
    - a valid program: distinct addresses, modelled ops, 64-bit immediates, 32-bit store offsets;
    - total interactions per bus $< p$ (inside "balanced").
  ])

  #corollary-note([Not trusted], [
    Every proof: about 5,700 lines for ZisK and 1,500 for small examples, on a 2,700-line framework, all kernel-checked.
  ])
]

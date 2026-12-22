#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *

= Memory

== Memory in ZisK: Main Asks, the Memories Answer

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Main's side], [
    ```pil
    mem_load(addr: a_offset_imm0,
        mem_step: a_mem_step, value: a, sel: a_src_mem);
    mem_load(addr: addr1, mem_step: b_mem_step,
        bytes: b_src_ind * (ind_width - 8) + 8,
        value: b, sel: b_src_mem + b_src_ind);
    mem_store(addr: addr2, mem_step: store_mem_step,
        bytes: store_ind * (ind_width - 8) + 8,
        value: store_value, sel: store_mem + store_ind);
    ```
    Memory step $= 1 + 4 dot "STEP" + "slot"$: every access has its own step.
  ])
][
  #definition-block([The memories' side], [
    Aligned 8-byte words, in three regions:
    - *Mem*, the RAM: a log of its accesses;
    - *InputData*, the input: every read of an address returns the same value, which the prover chose;
    - *RomData*, the program's read-only data, which the ROM's data rows set.
    ```pil
    permutation_proves(MEMORY_ID, [mem_op, addr * bytes,
        step, bytes, ...value], sel: is_access);
    ```
  ])

  #corollary-note([A permutation, not a lookup], [
    A lookup would let Mem hold rows nobody asked for: a *phantom write* would change what later reads return.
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
  #example-panel([`dataProg`, the word at `RAM_ADDR`], [
    #set text(size: 0.85em)
    #table(
      columns: (auto, auto, auto, auto),
      stroke: none,
      inset: (x: 6pt, y: 3pt),
      [*step*], [*op*], [*value*], [*checked against*],
      [3], [write], [37], [new address],
      [5], [read], [37], [write \@3 #sym.checkmark],
      [7], [write], [42], [—],
      [10], [read], [42], [write \@7 #sym.checkmark],
    )
    Step 3 is where the ROM writes the program's data. The program then adds 5 to the word, and outputs it.
  ])

  #corollary-note([The $-1$ trick], [
    The first access of the log compares against the address *before* the region's first word, so it is always at a new address.
  ])
]

== The Offline Memory Check

#theorem-box([Theorem (`reads_of_log`, framework)], [
  Let $R$ be a log sorted by address then step, where each read returns the value of the access just before it at its address, or the initial value there at a new address. If $R$ is a permutation of a machine's accesses $A$, then every read of the machine returns
  - the value of the *latest earlier access* to its address, with nothing in between; or
  - the *initial value*, if there is no earlier access to its address.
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
    The log only makes the claims consistent *with each other*.
  ])

  #example-panel([The bridge (`hstep`)], [
    If a row's loads read the run's memory, its claimed store is the run's store: the ROM fixes where and whether, `MainSpec` fixes what ($c$).
  ])
][
  #theorem-box([Theorem (`reads_of_rows`, framework)], [
    A machine running row by row, whose rows write what they claim once their reads are right: if its accesses are a log from the start, *every read returns the run's memory*.
  ])

  #proof-block[
    Strong induction on the row. The access before a read is a write the run made, or a read that was right by induction, or there is none and the word still holds what the run started with.
  ]
]

== Any Address, Any Width: Relays

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([MemAlign and MemAlignByte], [
    The memories hold *aligned words*. An access of 1, 2, 4 or 8 bytes at any address is proved by a *relay*, on the same bus:
    - it *pushes* the access Main pulls;
    - it *pulls* the one or two words that hold it, and, for a write, the words with the new bytes in them, one step later.
  ])

  #corollary-note([Relays may feed relays], [
    MemAlign's word address is not range-checked, as in ZisK: a word it pulls may itself be unaligned, and pushed by another relay.
  ])
][
  #theorem-box([Theorem (`resolve`, framework)], [
    On a counted bus, each access Main pulls is the root of a finite *tree* of relays, whose leaves are messages the memories push. What is left over is relays that only feed each other.
  ])

  #proof-block[
    A load's leaves are reads at its step, and its bytes are theirs. A store's leaves are reads, and one or two writes that hold what it stores. The relays that only feed each other *cannot write*: a write would push the steps up around a cycle (`closed_pulls_no_store`).
  ]
]

== Registers

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Registers live on the memory bus], [
    `r1` to `r39`, with their own op. Each access is a *link*:
    - it pulls the register, with its value, at its step;
    - it pushes it at the step of the access *before*, which a range check makes strictly earlier.
    At the end of a segment, a *flush* pushes the last access of every register, and reloads it for the next segment.
  ])
][
  #theorem-box([Counting (`ziskSystem_regs`)], [
    The links of each register form *one chain*, in order of their steps, from the global term that starts it at 0. So every read of a register returns the last value written to it, or 0.
  ])

  #corollary-note([No log, no extra AIR], [
    A register's accesses are checked where they happen, in Main. Mem never sees them.
  ])
]

== The Memory Proof, Layer by Layer

#block[
  #set text(size: 0.84em)
  #table(
    columns: (auto, auto, 1fr, auto),
    stroke: 0.4pt + palette.frost-stroke,
    inset: 6pt,
    [], [*Theorem*], [*Says*], [*File*],
    [H], [`ziskSystem_run`], [the run reaches `END` with $c = 0$, and no step fails; outputs written], [`Zisk/Correct`],
    [G], [`run_of_rows`], [row $t$ of the proof is step $t$ of the run], [`Zisk/Correct`],
    [F], [`reads_of_rows`], [every load reads the run's memory], [`Arguments/Memory`],
    [E], [`reads_of_logFrom`], [every read returns its predecessor's value], [`Arguments/Memory`],
    [D], [`ziskSystem_trees`], [each access of Main is a tree of relays, down to words of the memories], [`Zisk/Correct`],
    [C], [`ziskSystem_regs`], [every register read returns the last value written], [`Zisk/Registers`],
    [B], [`ziskSystem_memLog`], [Mem's segments form one log from the start], [`Zisk/Segments`],
    [A], [`memAir_segment`], [one Mem segment continues the log], [`Zisk/Airs/Mem`],
  )
]

== Keeping the Log Honest

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Mem's three checks, as in ZisK], [
    - *Increments*: from each access to the next, the address or the step grows by at most $2^38$, in a 22-bit and a 16-bit chunk.
    - *Region*: each segment starts and ends inside the RAM. Addresses only go up in a segment, so all of them are in it.
    - *Last step*: the step a segment hands on is below $2^38$.
    With $M$ rows per segment and $M dot 2^39 + 2^40 < p$, nothing wraps around: the log's order is an order of *integers*.
  ])
][
  #example-panel([Why not bound the steps through the bus?], [
    Every write in the log comes from a store of Main, or from the ROM's data, so its step is bounded. But a *read* may be pulled by relays that only feed each other, at *any* step.
  ])

  #corollary-note([What the proof does], [
    It keeps the accesses below step $2^39$, which are all the writes and all of Main's reads, and shows that the ones it drops change nothing (`Mem.keptAccesses`).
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
    [`delta_step + (1 - wr)`: a read may share its step with the access before it], [strictly later steps], [every access of our Main has its own slot, and the log's order stays strict],
    [padding: reads of the last word, cancelled by a lookup with `-padding_size`],
    [unselected repeats (`is_access`)],
    [counting needs multiplicities in $\{0, 1, -1\}$],

    [four *lanes* per row], [one access per row], [a simpler AIR: nothing the proof needs],
    [*dual mode*: a second read in the same row], [none], [same],
  )
]

#corollary-note([The rest is ZisK's], [
  The region checks, the last step's bound, the increments and the continuation messages, with ZisK's parameters. `Zisk/Airs/README.md` lists the differences of every AIR.
])

== The End-to-End Theorem

#theorem-box([Theorem (`ziskSystem_run`)], [
  Let $p$ be prime, $0 < N <= "MAX_STEPS"$, $0 < M$, $M dot 2^39 + 2^40 < p$, and a valid program. If the verifier, holding the commitment of the program's ROM, accepts with public inputs $pub$, there are an *input*, in bytes, *free values*, and $n <= "MAX_STEPS"$ such that
  + the run on them from `BOOT_ADDR` is at `END_PC_ADDR` with $c = 0$ after $n$ steps;
  + *no step fails* (`NoFail`): none halts, accesses memory outside the regions, or writes outside the RAM;
  + every `PUBOUT` among those steps writes, to an index $i < 32$, the public output $"out"_i$;
  + every public output is written, at some step $< n$.
])

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #example-panel([What it does _not_ depend on], [
    - how many instances of each AIR there are;
    - their padding;
    - the multiplicities of any table.
  ])
][
  #corollary-note([How], [
    System soundness gives every row's spec. Counting chains the segments and the registers, and resolves the memory bus. Induction on the rows makes each one a step of the run.
  ])
]

== Programs: What a Proof Says

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Some example programs], [
    - `maxProg`: LTU(3, 7), branch on the flag, write the larger.
    - `jumpProg`: a jump to an address it computed.
    - `guardProg`: a check that would `HALT` if it failed.
    - `dataProg`: adds a word of its read-only data to one of its RAM, in place.
    - `regProg`: a computation in registers.
    - `echoProg`: outputs two words of its *input*.
  ])

  #theorem-box([E.g. `dataProg_outputs`], [
    Every accepted proof of `dataProg` has #box[$"out"_0 = 42$] and #box[$"out"_i = 0$] for $i > 0$.
  ])
][
  #proof-block[
    The run is simulated over $NN$, with memory and registers as lists of writes, and checked by `decide` in the kernel: 35 steps for `dataProg`. While its program counters stay non-negative it is the machine's run, and `ziskSystem_run` turns what it outputs into the public outputs.
  ]

  #corollary-note([When the input is not known], [
    No run can be computed for `echoProg`. Its theorem says that there is *some* input whose words are the outputs.
  ])
]

== What We Trust, Precisely

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Trusted (must be reviewed)], [
    - The *IR transcription* of each PIL AIR (hand-written today).
    - The *channel predicates*. A counted bus trusts nothing.
    - The *final statement*: the machine, the run, the public-output layout.
    - The model of *acceptance*: constraints + balance + opening the commitment.
    - The *commitment*: that it is the program's.
  ])
][
  #theorem-box([Hypotheses of the theorem], [
    - $p$ prime, $M dot 2^39 + 2^40 < p$;
    - $0 < N <= "MAX_STEPS"$ rows per Main segment, $0 < M$ per memory segment;
    - a valid program (`Program.Valid`): distinct addresses, valid instructions and data, and a first instruction that makes no memory access;
    - total interactions per bus $< p$ (inside "balanced").
  ])

  #corollary-note([Not trusted], [
    The proofs, all kernel-checked. The code is about 27,000 lines for ZisK's arithmetization and 2,700 for small examples, on a 5,100-line framework.
  ])
]

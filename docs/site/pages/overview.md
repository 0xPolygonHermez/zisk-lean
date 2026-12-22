# Formal Verification of ZisK in Lean4

This site explains a machine-checked proof that part of ZisK's constraint system is sound: if the verifier accepts a proof for a program, the program really ran to its end under the outputs the proof claims. Each section pairs a plain explanation with the Lean statements it is about. Click any name to see its statement, its proof and what it relies on.

## The Result

Everything in the repository builds up to one theorem. If the verifier accepts the ZisK system of a valid program, then there are an input and free values such that the program, run from its boot address on them, stops at `END_PC_ADDR` within `MAX_STEPS` steps with no step failing ([[Zisk.State.Fails]]), and the public outputs are exactly what it writes on the way. That holds however many segments the prover splits the run into.

{{decl Zisk.ziskSystem_run}}

The [Map of the Theorems](#map) draws how the main theorems build up to it.

The hypotheses are few. The program must be valid ([[Zisk.Program.Valid]]: its instructions sit at distinct addresses and use only supported operations that are instructions, the first makes no memory access, and its data rows are valid). The field must be large enough for the row counts the prover uses: `M · 2³⁹ + 2⁴⁰ < p` for `M` rows per Mem instance.

The theorem depends only on Lean's three standard axioms ([`propext`](https://leanprover-community.github.io/mathlib4_docs/find/?pattern=propext#doc), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/find/?pattern=Classical.choice#doc), [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/find/?pattern=Quot.sound#doc)).

## How Big It Is

{{stats}}

About a third of those lines are the spec: definitions, and the statements of theorems. The rest are proofs, and these are the longest. The repository's [reading guide](https://github.com/0xPolygonHermez/zisk-lean/blob/main/docs/READING.md) has a route through the code, spec first.

{{longest 10}}

## What You Have to Trust

A proof in Lean removes the need to trust the proof, but not the statement. You still have to read the definitions the statement uses and agree that they say what ZisK means.

<figure class="fig">
<svg viewBox="0 0 760 290" role="img" aria-label="Four trusted inputs feed the Lean-checked proof, which yields ziskSystem_run">
<defs><marker id="ov-tip" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto"><path class="tip" d="M0,0 L8,4 L0,8 z"/></marker></defs>
<rect class="trusted" x="10" y="10" width="300" height="56" rx="8"/>
<text x="24" y="34" class="title">The AIRs</text>
<text x="24" y="53" class="sub">20 AIRs hand-copied from ZisK's PIL</text>
<rect class="trusted" x="10" y="78" width="300" height="56" rx="8"/>
<text x="24" y="102" class="title">The verifier</text>
<text x="24" y="121" class="sub">constraints hold, every bus balances</text>
<rect class="trusted" x="10" y="146" width="300" height="56" rx="8"/>
<text x="24" y="170" class="title">The machine</text>
<text x="24" y="189" class="sub">State.step, opResult, load8, store8</text>
<rect class="trusted" x="10" y="214" width="300" height="56" rx="8"/>
<text x="24" y="238" class="title">Lean itself</text>
<text x="24" y="257" class="sub">the kernel and three standard axioms</text>
<path class="wire" d="M310,38 C350,38 350,140 388,140" marker-end="url(#ov-tip)"/>
<path class="wire" d="M310,106 C340,106 350,140 388,140" marker-end="url(#ov-tip)"/>
<path class="wire" d="M310,174 C340,174 350,140 388,140" marker-end="url(#ov-tip)"/>
<path class="wire dashed" d="M310,242 C350,242 350,140 388,140" marker-end="url(#ov-tip)"/>
<rect class="proved" x="390" y="96" width="190" height="88" rx="8"/>
<text x="485" y="128" text-anchor="middle" class="title">The proof</text>
<text x="485" y="148" text-anchor="middle" class="sub">every theorem and lemma,</text>
<text x="485" y="164" text-anchor="middle" class="sub">checked by Lean</text>
<path class="wire" d="M580,140 L612,140" marker-end="url(#ov-tip)"/>
<rect class="proved" x="614" y="112" width="136" height="56" rx="8"/>
<text x="682" y="137" text-anchor="middle" class="code">ziskSystem_run</text>
<text x="682" y="155" text-anchor="middle" class="sub">the program ran</text>
</svg>
<figcaption>Amber: what a reader has to check against ZisK by hand. Green: what Lean checks. "The Statement, Unfolded" lists every amber definition.</figcaption>
</figure>

- **The AIRs.** Each AIR is a Lean value ([[PilLean.Air]]) copied by hand from ZisK's PIL: its columns, constraints and bus terms. If a copy differs from ZisK, the theorem is about a different circuit. Some AIRs deviate on purpose; [Scope and Deviations](#scope) lists every case and why.
- **The verifier.** “Accepts” means every instance satisfies its AIR's constraints and every bus balances ([[PilLean.System.Accepts]]). Balance is what LogUp gives ZisK. The polynomial commitments, FRI and Fiat–Shamir that make balance hold are not modelled: they are assumed.
- **The machine.** “The program ran” is defined by [[Zisk.State.step]], a small interpreter written for this proof, and the operation semantics in [[Zisk.opResult]], written from ZisK's emulator. They play the role of the ISA specification.
- **Lean.** The kernel, and the axioms listed above.

[The Statement, Unfolded](#statement) walks through each group and lists the exact definitions involved.

## How the Proof Is Put Together

The proof follows the order in which the facts become available.

1. **Each AIR is sound on its own.** For every AIR there is a theorem like [[Zisk.mainAir_soundness]]: whenever an instance satisfies its constraints, and what it assumes from other AIRs is true, what it proves to other AIRs is true. See [The Framework](#framework).
2. **The AIRs compose.** The system *ranks* every message, and each AIR proves its facts only from facts of lower rank ([[Zisk.ziskRank]]): the tables at 0, the operations at 1, the multiplications and divisions, which use Binary's comparisons, at 2. Under that condition local soundness becomes global ([[PilLean.FormalSystem.soundness]]), so in an accepted proof every bus carries true messages.
3. **Counting chains the segments.** Main and Mem run in segments. Counting messages on their continuation buses shows the segments form a single chain from the start ([[PilLean.chain_of_counts]], [[Zisk.ziskSystem_segments]]). See [Arguments on Lists](#arguments) and [The ZisK System](#system). <!-- On *counted* buses, such as memory and continuations, what is pushed is exactly what is pulled ([[PilLean.FormalSystem.matched]]). -->
4. **The memories hold a valid log.** Mem's accesses, chained, form one memory log sorted by address and step ([[Zisk.ziskSystem_memLog]]). No address repeats a step ([[PilLean.steps_distinct]]). InputData's reads at one address all return one value, the input there ([[Zisk.ziskSystem_inputs]]), and RomData's return the program's data ([[Zisk.ziskSystem_romData]]). See [Memory](#memory).
5. **The memory bus resolves.** Every access Main makes is a tree of MemAlign and MemAlignByte operations whose leaves are words the memories hold ([[Zisk.ziskSystem_resolve]]). Operations that feed only each other cannot write ([[PilLean.closed_no_store]]).
6. **Rows are steps of the run.** Row by row, every load returns the memory the run holds at that point ([[PilLean.reads_of_rows]]). By induction every row is one step of the run ([[Zisk.run_of_rows]]). See [From Rows to a Run](#run).

The following graph shows how the main theorems depend on each other. An arrow from A to B means B's proof uses A, possibly through lemmas that are not shown.

{{graph PilLean.FormalSystem.soundness PilLean.FormalSystem.matched Zisk.mainAir_soundness Zisk.memAir_soundness Zisk.memAlignAir_soundness Zisk.memAlignByteAir_soundness PilLean.chain_of_counts Zisk.ziskSystem_segments PilLean.steps_distinct Zisk.ziskSystem_memLog PilLean.resolve Zisk.ziskSystem_resolve Zisk.load_tree Zisk.store_tree PilLean.reads_of_rows Zisk.run_of_rows Zisk.ziskSystem_run}}

<!-- ## What is Covered

Covered: a simplified Main (one instruction per row, no registers), the program ROM, the ALU operations through Binary, BinaryAdd, BinaryExtension and Arith with their tables, and memory through Mem, MemAlign, MemAlignByte and their tables, on one memory region. Loads and stores of 1, 2, 4 or 8 bytes at any address work, directly or indirectly, as do continuations for both Main and Mem.

Not covered yet: Main's registers and lanes, the ROM data and the free reads of the input data, the precompiles, and a PIL front end that would remove the hand transcription. [Scope and Deviations](#scope) has the full list. -->

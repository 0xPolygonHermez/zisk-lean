# AGENTS.md

Guidance for coding agents working on the formal verification of ZisK and on PIL Lean, its
framework. See `README.md` for what the project is.

## Checks

Run this before finishing a change; CI (`.github/workflows/ci.yml`) runs the same.

```sh
lake build --wfail   # warnings fail, including `sorry`
```

- `PilLean/Axioms.lean` and `Zisk/Axioms.lean` pin the axioms of the main theorems with
  `#guard_msgs`: the framework's, and ZisK's final theorem. If a theorem
  there starts to depend on `sorryAx` or a new axiom, the build fails: fix the proof, never the
  expected message. The rest relies on `--wfail` to catch a `sorry`.
- A statement may be left as `sorry` while work is in progress, but not on `main`.
- CI also extracts the declarations for the website and runs `docs/site/check.py`, which fails if
  a page of `docs/site/pages/` cites a declaration that no longer exists, or if a name in backticks
  in a guide (`README.md`, `docs/READING.md`, and the READMEs of `PilLean/`, `Zisk/ISA/`,
  `Zisk/Airs/` and `Zisk/RiscV/`) names none, or a relative link there leads nowhere.
  When you rename or delete a declaration, fix the pages and the guides that cite it (see
  `docs/site/README.md`).
- To try a statement without touching the repo, write a scratch file outside it and run
  `lake env lean <file>`.

## Layering

Three libraries, and imports go one way: `PilLean` → `Zisk`, and `PilLean` → `Examples`. The
framework never imports ZisK or the examples, and ZisK never imports the examples.

Within `PilLean`: `IR` → `Semantics` → `Security` → `Std`.

- `IR/`: AIRs as data. No field: constants are integers. Nothing about proofs.
- `Semantics/`: what the verifier checks: evaluation, interactions, balance, `System.Accepts`.
  It never mentions channels.
- `Security/`: what a proof adds: channels (`Channel.lean`), ranks and soundness of one AIR
  (`Air.lean`), and soundness of a system (`System.lean`).
- `Std/`: the PIL std library helpers, and the range table with its proof. `Utils/`: arithmetic
  lemmas.
- `Arguments/`: proof arguments that need no AIR and no field, on lists only: chains of segments by
  counting (`Chain.lean`), and the offline memory check (`Memory.lean`). They import only Mathlib,
  so any layer may use them.

`Zisk/` is the goal: ZisK's buses, AIRs and system (namespace `Zisk`). Its AIRs follow ZisK's PIL,
quoted in each file's docstring, and may deviate from it where a variant is more efficient or
easier to verify: say so in the docstring, and why. `Zisk/ISA/` is the machine the proof is about:
op codes, what operations compute, programs, and the machine's step. It knows nothing of AIRs or
channels; whatever is about the machine goes there, whatever is about an AIR stays with the AIR.
`Zisk/RiscV/` is RISC-V, and ZisK's transpiler from it to `Zisk/ISA/`'s instructions; it knows
nothing of AIRs either.

`Examples/` are small and self-contained, one feature of the framework each (namespace
`Examples.<Name>`). They double as tests of the framework.

Code outside `PilLean` sits outside its namespace: start each file with `open PilLean`.

## Vocabulary

Use these words consistently, in code and docstrings.

- A *bus term* (`BusTerm`, syntax) evaluates on a row to an *interaction* (`Interaction`, values):
  bus, multiplicity `mult`, message.
- *Pull* and *push* are decided by the value of `mult`, not by the PIL keyword: a pull has
  `mult = -1`; any other non-zero multiplicity is a push.
- A `Channel` has one `Predicate`. Its `toRaw` gives a pull the predicate as a *guarantee* and
  obliges a push to establish it as a *requirement* (`RawChannel.Guarantees`, `Requirements`).
- A *rank* (`Rank`) numbers every message. `Air.Soundness` is for a rank: a push may use only
  the guarantees of the AIR's own interactions of strictly lower rank; the spec may use them all.
  The rank belongs to the system (`FormalSystem.rank`). An AIR states what it needs of it in
  `FormalAir.ranks`, as a named `…Ranks` definition (`BinaryRanks`, `ArithRanks`), and the system
  proves it (`FormalSystem.ranked`). The order of the AIRs in a system does not matter.
- A *counted* bus has multiplicities `0`, `1` and `-1` only, and its meaning comes from counting,
  not from a predicate (`Channel.counted`). An AIR counts it by declaring its *ledger* there
  (`FormalAir.ledger`: its `buses`, `pushes` and `pulls`, and the proof `holds`); every other AIR
  that uses the bus must count it too (`FormalSystem.counted`). System Soundness gives that on
  every counted bus the messages pushed are the messages pulled, up to order
  (`FormalSystem.matched`).

## Adding an AIR

1. Define it in `Zisk/Airs/<Machine>/<Name>.lean`, with its PIL in `Zisk/Airs/<Machine>/pil/`, or
   in its example's folder, quoting its PIL. Name the columns with
   small `def`s (`a i`, `cout i`, …) rather than raw indices.
2. Give each bus it uses a `Channel`, or reuse one, in a file of its own if several AIRs share it.
3. Prove `<name>Air_soundness` for *every* channel assignment that gives its buses their meaning
   (hypotheses like `h_op : channels OPERATION_BUS_ID = operation.toRaw`). Use
   `Air.soundness_of_rows` when the argument is per row.
   Prove it for every rank, assuming only what the pushes need: that the guarantees they use
   have lower rank than the messages they push. An AIR whose pushes follow from its constraints
   alone needs nothing.
4. Wrap it in a `FormalAir`, with that assumption as `ranks` (a `…Ranks` definition), or nothing.
   On every counted bus it uses, give its ledger: what an instance pushes and pulls there.
5. Add it to its system (`Zisk/System.lean`, `Examples/<Name>/System.lean`), then repair the
   `ranked` and `arity` fields; if the AIR needs something new of the rank, adjust the rank
   (`ziskRank`). Add a ZisK AIR to the diagram and the tables of `Zisk/Airs/README.md`, with
   its differences from ZisK.

## Style

- Every definition and theorem has a docstring: full sentences, stating what it means rather than
  how it is proved. Module docstrings explain the idea of the file.
- Inside long proofs, short `--` comments name the steps (`-- the range guarantees of the four
  chunks`). Match the comment density of the surrounding code.
- `theorem` is for the results a reader should know: the soundness of each AIR (`…_soundness`),
  the framework's main theorems, the arguments on lists, the system-level results, and anything
  the website, the READMEs or `docs/READING.md` cite. Everything else, helpers and intermediate steps, is a `lemma`.
  When a page starts citing a lemma, make it a theorem.
- Use `omit [Fact p.Prime] … in` for instance variables a declaration does not use.
- `autoImplicit` is off: declare every variable.

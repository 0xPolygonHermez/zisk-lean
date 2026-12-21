#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *

= The Question

== The Goal

#cols(columns: (1.1fr, 1fr), gutter: 1.4em)[
  #theorem-box([Soundness for RISC-V (informal)], [
    If ZisK's transpiler accepts an ELF file, and the verifier accepts a proof for the ZisK program it builds, then on some input the file's RISC-V program, *run as RISC-V*,
    - *exits with code 0*, and
    - its output words are the proof's *public outputs*;

    unless, at some step before, it does something ZisK and RISC-V *disagree on*.
  ])
][
  #example-panel([Three questions it raises], [
    - What does "run as RISC-V" mean? #h(1fr) _Sail's model: §4._
    - Which programs does "unless" leave out? #h(1fr) _§8._
    - What is "the program it builds"? #h(1fr) _The transpiler: §7._
  ])

  #corollary-note([Same shape as ZisK's theorem], [
    "On some input": a proof does not reveal its input, so the theorem can only say one exists.
  ])
]

== In Lean: `riscv_run`

```lean
theorem riscv_run [Fact (2 ^ 36 < p)] (file : List (Fin 256)) (prog : Program)
        (h : elf2rom file = .ok prog)
        (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (hN_max : N ≤ MAX_STEPS) (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
        (publics : ℕ → ZMod p)
        (w : (ziskSystem N M hN hM prog (elf2rom_valid h)).system.Witness (ZMod p))
        (accepts : (ziskSystem N M hN hM prog (elf2rom_valid h)).system.Accepts
            publics w prog.romCommitment)
        (hregions : ∀ input free, InRegionsUntil prog input free MAX_STEPS) :
        ∃ E : ElfPayload, collectElfPayload file = .ok E ∧ ∃ hE : E.WellFormed,
        ∃ input : ℕ → ℕ, (∀ a, input a < 256) ∧
            ∃ (free : ℕ → BitVec 64) (pick : (n : ℕ) → 0 < n → Fin n) (s0 : RvState) (n : ℕ),
                IsStart (BitVec.ofNat 64 E.entry) RA0 ((E.toRv hE).mem0 input) s0 ∧
                (((run RA0 free pick n s0).1 = .exit 0 ∧
                    ∀ i < NUM_PUBLIC_OUTPUTS,
                        (readBytes (run RA0 free pick n s0).2.mem (OUTPUT_ADDR + 8 * i) 8).toNat =
                            publicOutput publics i) ∨
                ∃ k < n, Breaks (E.toRv hE) (run RA0 free pick k s0).2)
```

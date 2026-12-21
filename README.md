# Formal Verification of ZisK

> [!CAUTION]
> This is work in progress, and it has not been audited. The model covers a simplified ZisK, so
> the proofs say nothing yet about the security of ZisK as it runs today: see [Status](#status)
> for what is left out. Definitions and statements may still change.

A machine-checked proof, in [Lean 4](https://lean-lang.org/), that ZisK is sound: if
ZisK's final verifier accepts a proof for a RISC-V program, the program really ran to the outputs the proof claims. The proof is meant to cover every layer in between:

- **RISC-V to ZisK**: the transpiler turns a RISC-V ELF file into a ZisK program that does the
  same, instruction by instruction, on the official RISC-V model
  [sail-riscv](https://github.com/riscv/sail-riscv).
- **ZisK's Arithmetization**: every trace that satisfies ZisK's AIRs, with their buses balanced,
  is a run of the ZisK machine.
- **The proof system**: Arguments describe bus behavior, the prover proves the constraints, and the
  recursion compresses it all into the final proof.

Today it covers the first two layers on a simplified ZisK: the full structure of the argument, on
a reduced set of AIRs, with bus balance assumed. [Status](#status) says what is done and what is
left.

## The Result

Everything builds up to one theorem:

```lean
theorem riscv_run_of_translates [Fact (2 ^ 36 < p)] (P : RvProgram) (prog : Program)
    (htr : Translates P prog) (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (hN_max : N ≤ MAX_STEPS)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (hprog : prog.Valid) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment)
    (hregions : ∀ input free, InRegionsUntil prog input free MAX_STEPS) :
    ∃ input : ℕ → ℕ, (∀ a, input a < 256) ∧
      ∃ (free : ℕ → BitVec 64) (pick : (n : ℕ) → 0 < n → Fin n) (s0 : RvState) (n : ℕ),
        IsStart (BitVec.ofNat 64 P.entry) RA0 (P.mem0 input) s0 ∧
        (((run RA0 free pick n s0).1 = .exit 0 ∧
          ∀ i < NUM_PUBLIC_OUTPUTS,
            (readBytes (run RA0 free pick n s0).2.mem (OUTPUT_ADDR + 8 * i) 8).toNat =
              publicOutput publics i) ∨
        ∃ k < n, Breaks P (run RA0 free pick k s0).2)
```

If ZisK's transpiler turns a RISC-V program into a ZisK program, and the verifier holding the
commitment of a valid program accepts the ZisK system, then there is a series of inputs such that the program, run from its boot address on them and its data, stops at the end address within a bounded number of steps without failing; and the public outputs are exactly what it writes on the way.

The arithmetization part is built using **PIL Lean**, a framework for formally verifying the soundness of AIRs written in [PIL](https://github.com/0xPolygonHermez/pil2-compiler). See its [README](PilLean/README.md) for details.

## Building

Install Lean with [elan](https://github.com/leanprover/elan) and then:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

The build also checks the trust base: [`Zisk/Axioms.lean`](Zisk/Axioms.lean) and
[`PilLean/Axioms.lean`](PilLean/Axioms.lean) fail it any of the main theorems depend on anything but Lean's standard axioms.

## Documentation

The [`docs/`](docs) directory contains several resources, each serving a different purpose:

- [The website](#the-website): A browsable reference for exploring the proof, with explanatory prose alongside the Lean statements and one-click navigation to every declaration.
- [The reading guide](docs/READING.md): A guided tour through the codebase for readers who want to understand the entire verification, starting with the specification and moving on to the proofs.
- [The presentations](docs/presentations): Two self-contained talks, aimed at an audience familiar with zkVMs but not necessarily with Lean: one on the verification of ZisK's machine, one on how it extends to the RISC-V programs users write.

### The Website

The [`docs/site`](docs/site) directory contains an interactive website documenting the proof. It provides the recommended entry point for exploring the verification, connecting the high-level explanations directly to their formal Lean definitions and proofs.


You can browse the hosted version [here](https://0xpolygonhermez.github.io/zisk-lean/). 

To build and serve the website locally, run the following commands after `lake build`:
```sh
lake env lean --run docs/site/Extract.lean docs/site/data/decls.json
python3 docs/site/serve.py     # Then open http://localhost:8000
```

**We strongly recommend starting with the website** to get an overview of the verification and explore the formalization interactively.

## Status

**Build and trusted axioms.** `lake build` succeeds with no `sorry`. CI runs it on every push, with warnings treated as errors. The main theorems for `ziskSystem_run` and the framework rely only on Lean's standard axioms (`propext`, `Classical.choice`, and `Quot.sound`). `riscv_run` additionally trusts the operations that sail-riscv's model leaves undefined, as well as the native computations performed by `bv_decide`. [`Zisk/Axioms.lean`](Zisk/Axioms.lean) and [`PilLean/Axioms.lean`](PilLean/Axioms.lean) check these assumptions as part of the build.

**RISC-V execution: core correspondence proved, integration gaps remain.**

- **Proved:** `riscv_run`, from the bytes of an ELF file to its execution on sail-riscv's model. `Zisk/RiscV/` covers RV64IM, including `fence`, `ecall` and `ebreak`, as well as the bit-manipulation extensions enabled in ZisK's default build (Zba, Zbb, Zbs and Zbkb). Its decoder agrees with ZisK's transpiler instruction by instruction, and `elf2rom` reads and validates ELF files consistently with ZisK.
- **Remaining:** the hypothesis that ZisK's memory accesses stay within their designated regions, which remains to be proved from the memory AIRs; ZisK's ROM optimizer, which runs after the ROM currently covered by the proof; programs that call ZisK's library (zkvmcalls, including precompiles and free-input calls); load-reserved/store-conditional reservations; and execute-only code segments. ZisK prefers execute-only code, whereas the current proof requires code to be readable.

  [`Zisk/RiscV/README.md`](Zisk/RiscV/README.md) documents every known difference between ZisK and RISC-V, together with how the theorem handles each one.

**ZisK's arithmetization: proved for a simplified ZisK.**

- **Proved:** `ziskSystem_run` for a simplified Main (one instruction per row), the program ROM, the Binary, BinaryAdd, BinaryExtension and Arith operations and their tables, and memory through Mem (RAM), InputData (program inputs), RomData (read-only program data, tied to the program by the ROM's data rows, with read-write data stored in RAM), MemAlign and MemAlignByte and their tables. Continuations are also covered for Main, Mem, InputData and RomData.
- **Remaining:** Main's lanes, the proof values `enable_input_data` and `enable_rom_data`, and the precompiles' AIRs. The precompile AIRs are currently transcribed manually from their PIL definitions; a PIL frontend is not yet available.

**The cryptographic proof system: not yet modelled.**

Bus balance is currently assumed, rather than established through LogUp. The rest of the proof system is also outside the scope of the current formalization: the PIOP, commitments, Fiat–Shamir transformation, STARK construction, recursion and final verifier.

## Toolchain and Dependencies

| Dependency | Pin | What for |
|---|---|---|
| [Lean](https://github.com/leanprover/lean4) | `leanprover/lean4:v4.36.0` (`lean-toolchain`) | The Lean 4 theorem prover itself |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `leanprover-community/mathlib4:v4.36.0` | Modular arithmetic and tactics the proofs use |
| [LeanRV64D](https://github.com/0xPolygonHermez/sail-riscv-zisk-lean) | `0xPolygonHermez/sail-riscv-zisk-lean:4a596b5` | [sail-riscv](https://github.com/riscv/sail-riscv), the official RISC-V model, generated to Lean on ZisK's profile |
| [RISCV](https://github.com/0xPolygonHermez/riscv-lean/tree/zisk-lean-4.36) | `0xPolygonHermez/riscv-lean:9d2c9fc` | [riscv-lean](https://github.com/opencompl/riscv-lean), the hand-polished RISC-V model, proven equivalent to the official one |
| [Sail](https://github.com/rems-project/lean-sail) | `rems-project/lean-sail:v10` | [Sail](https://github.com/rems-project/sail)'s Lean library, which the generated model imports |
| [ZisK](https://github.com/0xPolygonHermez/zisk/releases/tag/v1.5.0) | `0xPolygonHermez/zisk:v1.5.0` | Not a Lake dependency: the ZisK the model follows |

## Acknowledgements

This work was motivated by [zisk-fv](https://github.com/eth-act/zisk-fv), a Lean 4 formal verification of ZisK's zkVM circuit against the [Sail RISC-V specification](https://github.com/riscv/sail-riscv), covering RV64IM. Its soundness theorem establishes that every accepted step of the modeled ZisK circuit corresponds to a valid RISC-V step. The project has already uncovered bugs in ZisK v0.17.0. We are grateful to its authors for their work and inspiration.

[sp1-lean](https://github.com/succinctlabs/sp1-lean), Succinct's Lean formalization of SP1, which also builds on the Lean version of sail-riscv, was another valuable reference.

We also thank [OpenVM-FV](https://github.com/openvm-org/openvm-fv) for its contributions to zkVM formal verification, and [CLEAN](https://github.com/Verified-zkEVM/clean) for inspiration and foundational ideas.

## License

This repository is licensed under one of the following options:

- The Apache License, Version 2.0 (see [LICENSE-APACHE](LICENSE-APACHE) or
  http://www.apache.org/licenses/LICENSE-2.0)
- The MIT License (see [LICENSE-MIT](LICENSE-MIT) or http://opensource.org/licenses/MIT)

You may choose either license at your discretion. The dependencies keep their own licenses.

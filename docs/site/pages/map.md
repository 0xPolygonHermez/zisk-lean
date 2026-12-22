# Map of the Theorems

The main theorems of the proof, and which each one's proof relies on. Click a theorem to read it, its **+n** to show the `n` theorems below it, and its **−** to fold them back.

{{map Zisk.RiscV.riscv_run Zisk.RiscV.riscv_run_of_translates Zisk.RiscV.elf2rom_ok Zisk.ziskSystem_run Zisk.ziskSystem_system PilLean.FormalSystem.soundness}}

{{plan optimizer | The ROM optimizer preserves the run | after: Zisk.RiscV.riscv_run_of_translates | before: e2e}}
{{plan lanes | The real Main, with its lanes | before: Zisk.ziskSystem_run}}
{{plan precompiles | The precompiles' AIRs (Keccak-f, SHA-256, …) | before: Zisk.ziskSystem_run}}
{{plan zkvmcalls | zkvmcalls and the ZisK library, transpiled | after: precompiles | before: Zisk.RiscV.riscv_run}}
{{plan logup | LogUp: the verifier's sums give bus balance | before: e2e}}
{{plan stark | The STARK, its recursion and the final verifier | after: logup | before: e2e}}
{{plan e2e | End to end: the final proof verifies, so the ELF ran | after: Zisk.RiscV.riscv_run}}

## Reading the Map

- **A node is a theorem**: a declaration stated with `theorem`, which the repository keeps for the results a reader should know.
- **An arrow from `b` up to `a`** says that the proof of `a` relies on `b`.
- **The colours are the layers of the proof**, bottom up. Click a layer to hide it or show it again.
- **Show all** draws every theorem; **Reset** goes back to the headline results.
- **Dashed nodes are results still to prove**, where they will attach.

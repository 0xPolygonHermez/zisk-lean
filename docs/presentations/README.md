# Presentations

Two talks on the verification of ZisK:

- **[`arithmetization/`](arithmetization): Formal Verification of AIR Systems.** The whole verification of ZisK's machine, from the question it answers down to how its proof goes: what is proved, what you have to trust, how PIL Lean models AIRs and their soundness, and how ZisK's AIRs compose into a proof that a program ran (`ziskSystem_run`).
- **[`riscv/`](riscv): From an Accepted Proof to a RISC-V Run.** What a proof says about the RISC-V program the user wrote (`riscv_run`): ZisK's machine, Sail's RISC-V model, the simulation of a RISC-V run by ZisK's, the transpiler from an ELF file, and where ZisK and RISC-V differ.

They are one of three ways into the project, each for a different use:

- These talks, to understand the argument in one sitting.
- The [website](../site/README.md), to look things up: prose beside the Lean statements, and every
  declaration one click away.
- The [reading guide](../READING.md), to study the code itself, spec first and proofs after.

## Compiling

The slides are written in [Typst](https://typst.app) with the [Touying](https://touying-typ.github.io) slide framework, and built with `make`.

### On Linux

Typst, one of:

```sh
sudo snap install typst              # Ubuntu and other distributions with snap
sudo pacman -S typst                 # Arch
cargo install --locked typst-cli     # anywhere, with a Rust toolchain
```

or a prebuilt binary from [Typst's releases](https://github.com/typst/typst/releases), put on your
`PATH`.

`make` and the DejaVu fonts, which most distributions install already:

```sh
sudo apt install make fonts-dejavu-core                          # Debian, Ubuntu
sudo dnf install make dejavu-sans-fonts dejavu-sans-mono-fonts   # Fedora
sudo pacman -S make ttf-dejavu                                   # Arch
```

### On macOS

```sh
brew install typst
```

`make` comes with the Xcode command line tools (`xcode-select --install`), and the fonts with macOS.

### Building

From this directory:

```sh
# All talks. The first compile downloads the necessary packages
make

# One specific talk
make riscv

# Live preview
make watch-riscv
```

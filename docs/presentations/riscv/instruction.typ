#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *

= One Instruction Up Close

== The Square for a Register Operation

#align(center, square)

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #definition-block([1\. Sail decodes it], [
    The word at the pc, which the ROM holds, decodes to the instruction our decoder read (`sail_decode_reg`).
  ])
][
  #definition-block([2\. Sail executes it], [
    It writes `rd` with RISC-V's value of the operation, `sailRFun`, and moves the pc 4 bytes on (`interpret_execute_sailR`).
  ])
][
  #definition-block([3\. ZisK agrees], [
    The transpiled instruction computes the same value (`opResult_sailRFun`), writes the same register, moves the pc by 4.
  ])
]

== Walking Sail's Decoder

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([A chain of some 400 clauses], [
    One per encoding, tried in order: a guard on the word's bits, then the instruction, or nothing if its extension is off.

    A proof walks the chain from its head:
    - every clause before the instruction's *decodes nothing*: its guard fails, or its extension is off (tactic `sail_walk`);
    - the instruction's own clause *decodes it*: its guard holds, and its body reads the word's fields (tactic `sail_decode`).
  ])
][
  #example-panel([Where the walk is not plain], [
    - The prefetches of Zicbop come before `ori`, and their guard holds on some `ori` to `x0`. Zicbop is off, so they decode nothing (`skip_zicbop`).
    - RV32's `zext.h` matches some words of `pack` from `x0`. On RV64 it decodes nothing (`skip_rv32`).
  ])

  #corollary-note([Why this matters], [
    These are the overlaps where a *hand-written* decoder could go wrong. Sail's is the specification, so the proof has to face them.
  ])
]

== The Same Value, Two Kinds of Arithmetic

#cols(columns: (1.6fr, 1fr), gutter: 1.4em)[
  ```lean
  theorem opResult_sailRFun (op : ROp)
          (hop : op ∈ regOps) (x y : BitVec 64) :
          opResult op.zop x.toNat y.toNat = (sailRFun op x y).toNat

  -- Zbs's bset, one of the cases
  lemma opResult_bset (x y : BitVec 64) :
          opResult OP_BSET x.toNat y.toNat =
              (SailRV64.zbs_rtype y x .BSET).toNat := by
      ...
      · exact congrArg BitVec.toNat (by
              revert h; unfold bitMask; bv_decide)
  ```
][
  #definition-block([Two sides], [
    - ZisK's operations (`opResult`) are functions on natural numbers, as its AIRs compute them.
    - RISC-V's (`sailRFun`, through `riscv-lean`) are on 64-bit vectors.
  ])

  #corollary-note([Where the transpiler is checked], [
    The op code the transpiler chooses for each RISC-V instruction is checked here, one operation at a time. Bitwise identities are left to `bv_decide`, a SAT solver.
  ])
]

== `jalr`: Where $2^32$ Matters

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Two targets], [
    *RISC-V*: $("rs1" + "imm") and not 1$, modulo $2^64$.

    *ZisK*: the result $c$, *cut to 32 bits*, plus the offset, as integers:
    $ p c' = (c mod 2^32) + j_1 quad (in ZZ) $
    They agree when the jump is from and to addresses below $2^32$ (`JumpsUntil`).
  ])

  #corollary-note([Odd offset: two steps], [
    `jalr` with an even offset is one ZisK step (`AND` with the mask). With an odd one, an `ADD` comes first, at an internal address.
  ])
][
  #theorem-box([`jumpsUntil_of_run`], [
    A run that reaches `END_PC_ADDR` without failing, as `ziskSystem_run` gives, jumps only from results below $2^32$ and lands below $2^32$.
  ])

  #proof-block[
    A computed jump from $c >= 2^32$ is a failure of ZisK's machine (`State.Fails`): Main's constraint `set_pc * c[1] = 0` forbids it. And it lands at the program's addresses, all below $2^32$ (`Translates.addrs`).
  ]
]

== Loads, Stores and the Free Input

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Sail's side], [
    - A *misaligned* access is split into aligned pieces, read or written in order (`interpret_split_misaligned`): the bytes are the same.
    - It checks that the access is in a region, writable for a store. In machine mode, no address translation.
    - An 8-byte read of `FREE_INPUT_ADDR` is the free input (our machine's answer).
  ])
][
  #definition-block([Agreement], [
    The same bytes on both sides, read (`loadN_withFree_eq`) or written (`writeBytes_toNat_eq`).
  ])

  #corollary-note([Again, a bound], [
    ZisK's address is a sum of integers; RISC-V's is a sum modulo $2^64$. They are the same address when ZisK's access is inside its regions (`InRegionsUntil`).
  ])

  #corollary-note([Assumed away], [
    A read of *part* of the free input, which ZisK does not define (`PartlyFreeInput`, in `Breaks`).
  ])
]

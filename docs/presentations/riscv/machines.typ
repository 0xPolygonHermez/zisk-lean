#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *

= Two Machines

== The Reference: Sail's RISC-V Model

#cols(columns: (1.1fr, 1fr), gutter: 1.4em)[
  #definition-block([What "run as RISC-V" means], [
    *sail-riscv* is RISC-V International's formal model of the ISA, written in Sail: the reference the RISC-V architectural tests compare against. Sail generates Lean from it.

    We build it for *ZisK's profile*: the extensions ZisK implements and its memory regions.
  ])

  #corollary-note([Not ours], [
    A RISC-V semantics we wrote ourselves would be one more thing to review. This one is RISC-V's own.
  ])
][
  #example-panel([Two Lean models of RISC-V], [
    - *`LeanRV64D`*, generated: the one the theorem is stated with. *Trusted*, as it is the specification.
    - *`riscv-lean`*, polished by hand: each instruction as a short program on bit vectors. *Not trusted*: proved equal to the generated model, instruction by instruction.
  ])
]

== Sail's Model Is a Program of Effects

#cols(columns: (0.85fr, 1.15fr), gutter: 1.2em)[
  #definition-block([No state of its own], [
    Each instruction, and the step itself, is a program in a *free monad* of effects: registers, memory, undefined values, errors. Nothing happens until something *answers* them.
  ])

  #example-panel([Our machine (Interpreter)], [
    Registers, and a memory of bytes. Three answers are ZisK's:
    - Memory is *total*: a byte nobody wrote has a value, not an error.
    - An 8-byte read of `FREE_INPUT_ADDR` returns the step's *free input*.
    - An undefined value is *any* value.
  ])
][
  ```lean
  def handle (fi : BitVec 64) : (eff : InstructionEffect) → RvM eff.ret
      | .regRead r _ => do return (← get).regs r
      | .regWrite r _ v => modify fun s =>
              { s with regs := Function.update s.regs r v }
      | .memRead req => do
          let s ← get
          let a := req.address.toNat
          let value :=
              if a = FREE_INPUT_ADDR ∧ req.size = 8
              then BitVec.ofNat _ fi.toNat
              else readBytes s.mem a req.size
          return .ok (value, 0)
      | .memWrite req v _ => do
          let a := req.address.toNat
          modify fun s =>
              { s with mem := writeBytes s.mem a req.size v }
          return .ok ()
      ...
  ```
]

== Where a Run Starts and How It Ends

#cols(columns: (1.2fr, 1fr), gutter: 1.4em)[
  ```lean
  def step (ra0 fi : BitVec 64) (pick : …) (s : RvState) : RvStatus × RvState :=
      if s.regs .PC = ra0 then (.exit 0, s)
      else if s.word = ECALL ∧ s.regs .x17 = SYS_EXIT then
          (.exit (s.regs .x10), s)
      else
          match interpret fi pick (try_step 0 false) s with
          | .ok _ s' =>
              if s'.regs .PC = TRAP_ADDR then (.failure, s')
              else (.running, s')
          | .error _ s' => (.failure, s')
  ```

  #corollary-note([`try_step`], [
    Sail's own step, untouched. Only where a run *ends* is ours: the Sail model has no notion of it.
  ])
][
  #definition-block([The end], [
    - *Success*: back at the return address `ra0`, or about to make the exit system call, whose code is `a0`.
    - *Failure*: the step traps, or the model fails. A trap jumps to `mtvec`, which the start points outside every region.
  ])

  #definition-block([The start], [
    Sail's initialisation and reset, then ZisK's conventions: pc at the entry, `a0` and `a1` at the input and the output, `ra` at the BIOS's return address, the other registers 0, `mtvec` at `TRAP_ADDR`, no interrupt.
  ])
]

== ZisK's BIOS

#cols(columns: (1fr, 1.1fr), gutter: 1.4em)[
  #definition-block([The same around every program], [
    ZisK's machine runs the program inside a few instructions of its own, the same for every program but for its entry: they start it, end it, and handle its system calls.
  ])

  #corollary-note([Checked against ZisK], [
    The BIOS is ZisK's `rom_layout.rs`, row by row. Its theorems say what ZisK's run does there: `bios_start`, `bios_output`, `bios_exit_zero`, `bios_exit_halt`, `bios_end`.
  ])
][
  #example-panel([The BIOS], [
    #set text(size: 0.85em)
    #table(
      columns: (auto, 1fr),
      stroke: none,
      inset: (x: 4pt, y: 4pt),
      [`BOOT_ADDR`], [jump over the end instruction],
      [`END_PC_ADDR`], [the end: the run stays here],
      [`ENTRY_EXIT_JMP_ADDR`],
      [`marchid`, `mtvec`; `a0` := input, `a1` := output; call the entry with `ra` := `BIOS_RETURN_ADDR`],

      [`BIOS_RETURN_ADDR`], [publish the 32 words at `OUTPUT_ADDR`, jump to the end],
      [`ECALL_HANDLER_ADDR`], [exit with `a0 = 0`: publish and end; with another code: halt],
    )
  ])
]

== Related States

#cols(columns: (1.1fr, 1fr), gutter: 1.4em)[
  ```lean
  structure Related (s : RvState) (z : State) : Prop where
      pc : ((s.regs .PC).toNat : ℤ) = z.pc
      regs : ∀ i, 1 ≤ i → i < 32 → (s.x i).toNat = z.regs i
      mem : ∀ a, InRegions a → ¬ InSystemArea a →
          (s.mem a).toNat = z.mem a

  structure RvInv (P : RvProgram) (s : RvState) : Prop where
      ready : s.Ready
      mtvec : s.regs .mtvec = TRAP_ADDR
      rom : ∀ a, ROM_ADDR ≤ a → a < ROM_ADDR + ROM_SIZE →
          (s.mem a).toNat = P.data a
  ```

  #corollary-note([Not the system area], [
    ZisK keeps its own registers there, in the RAM. A RISC-V program has no business there (difference 6, §8).
  ])
][
  #definition-block([Related], [
    The same pc, the same registers, the same bytes in ZisK's three regions: input, ROM and RAM.
  ])

  #definition-block([The invariant of a RISC-V run], [
    Ready to step (machine mode, no interrupt enabled or pending, ZisK's regions, M and B on), traps go to `TRAP_ADDR`, and the ROM holds the program's bytes.
  ])
]

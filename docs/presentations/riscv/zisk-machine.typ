#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *

= ZisK's Machine

== One Machine in the Middle

#align(center, pivot)

#v(2em)

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([ZisK's machine], [
    ZisK's instruction set, written as a Lean function: a state, and the step that runs one instruction.

    It is what "the program ran" *means*.
  ])
][
  #example-panel([Both halves of the proof meet here], [
    - *The arithmetization*: An accepted proof gives a run of ZisK's machine.
    - *The simulation*: A run of ZisK's machine on a transpiled program is a run of the RISC-V program.
  ])
]

== How a Machine Is Specified

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([1\. A state], [
    Everything the machine remembers from one step to the next: a program counter, registers, memory.
  ])

  #definition-block([2\. Operations], [
    What each instruction computes from the state, and where it puts the result.
  ])
][
  #definition-block([3\. A transition function], [
    From a state, the next one: run the instruction at the program counter. A *run* is this step, again and again, from a start state.
  ])

  #definition-block([4\. An ending], [
    Which states end the run *well*, and which steps *fail*. The steps never stop: the ending is a property of the states the run reaches.
  ])
]

#corollary-note([Two machines, one recipe], [
  ZisK's machine and RISC-V's are both specified this way. Relating them means relating their runs, and how they end.
])

== A State and a Step

#cols(columns: (1.5fr, 1.5fr), gutter: 1.2em)[
  ```lean
  structure State where
      pc : ℤ        -- the address of the next instruction
      c : ℕ         -- the result of the last instruction
      mem : ℕ → ℕ   -- the byte at each address
      regs : ℕ → ℕ  -- the registers

  def State.step (prog : Program) (f : ℕ × ℕ) (s : State) :
          State :=
      let ins := prog.at s.pc
      let a := ins.srcA s.c (withFree s.mem f.1) s.regs
      let b := ins.srcB a s.c (withFree s.mem f.2) s.regs
      let c := ins.result a b
      let v := ins.storeValue s.pc.toNat c
      ⟨nextPc ins s.pc c (ins.flag a b), c,
          ins.store a s.mem v, ins.storeRegs s.regs v⟩

  def State.run (prog : Program) (input : ℕ → ℕ)
          (free : ℕ → ℕ × ℕ) : ℕ → State
      | 0 => State.boot prog input
      | t + 1 =>
          State.step prog (free t) (State.run prog input free t)
  ```
][
  #definition-block([A step], [
    Run the instruction at the pc on its operands $a$ and $b$, store its result if it does, and move on.
  ])

  #definition-block([A run], [
    From the boot address, with $c = 0$, the registers 0, and the *input* and the program's data in memory. Loads may also see a *free value* chosen by the prover.
  ])
]

== One Instruction

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([An instruction says], [
    - *What it reads*: two operands, $a$ and $b$. Each is a constant, a word of memory, a register, or the last result $c$; $b$ can also be the 1 to 8 bytes at $a$ plus an offset.
    - *What it computes*: an operation on $a$ and $b$, which gives the new $c$ and a flag.
    - *What it stores*: $c$, or the return address $p c + j_2$, to memory or to a register, or nothing.
    - *Where it goes next*: by two offsets, $j_1$ and $j_2$.
  ])
][
  #definition-block([Where it goes next], [
    - Flag clear: $p c + j_2$, the next instruction.
    - Flag set: $p c + j_1$, a branch taken.
    - A computed jump: $(c mod 2^32) + j_1$.
  ])

  #example-panel([Example: `add rd, rs1, rs2`], [
    $c := a + b$, with $a$ the register `rs1` and $b$ the register `rs2`. It stores $c$ to `rd`, and goes to $p c + 4$.
  ])
]

== Programs, Runs and Failures

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([A program], [
    Instructions at addresses, and data: the read-only data in the ROM, and the RAM's first contents. Where the program has no instruction, the machine halts.
  ])

  #definition-block([Memory], [
    Three regions: the input (read-only), the ROM (read-only: code and constants) and the RAM (read-write).
  ])
][
  #definition-block([How a run ends], [
    - *Success*: it reaches `END_PC_ADDR`, and stays there.
    - *Failure*: it halts, makes a computed jump from a result of $2^32$ or more, accesses memory outside the regions, or writes outside the RAM.
  ])

  #theorem-box([What no accepted proof shows], [
    A failure. ZisK's AIRs cannot prove a `HALT`, such a jump, or such an access: the runs ZisK proves have none (`NoFail`).
  ])
]

== ZisK Proves Its Own Machine

#align(center, pipeline)

#cols(columns: (1.15fr, 1fr), gutter: 1.4em)[
  #theorem-box([Theorem], [
    If the verifier accepts a proof for a valid ZisK program, then on some input ZisK's machine runs from `BOOT_ADDR` to `END_PC_ADDR`, no step fails, and the outputs it writes are the public outputs.
  ])

  #corollary-note([Proved from the AIRs], [
    The verifier checks constraints and the balance of the buses. That is enough for the rows of an accepted proof to be the steps of a run.
  ])
][
  #corollary-note([Nobody (yet!) writes for ZisK's machine], [
    Users write Rust and compile it to RISC-V. The program ZisK proves is what its transpiler, made of the ELF file. The user cares about what *their* program does.
  ])
]

== The Goal

#cols(columns: (1.1fr, 1fr), gutter: 1.4em)[
  #theorem-box([Soundness for RISC-V (informal)], [
    If ZisK's transpiler accepts an ELF file, and the verifier accepts a proof for the ZisK program it builds, then on some input the file's RISC-V program, *run as RISC-V*:
    - *exits with code 0*, and
    - its output words are the proof's *public outputs*;

    unless, at some step before, it does something ZisK and RISC-V *disagree on*.
  ])
][
  #example-panel([Three questions it raises], [
    - What does "run as RISC-V" mean?
    - Which programs does "unless" leave out?
    - What is "the program it builds"?
  ])
]

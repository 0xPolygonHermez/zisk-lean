#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *

= ZisK's Machine

== One Machine in the Middle

#align(center, pivot)

#v(2em)

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([ZisK's machine], [
    ZisK's instruction set, written as a Lean function: a state, and the step that runs one instruction. It is what "the program ran" *means*.

    It knows nothing of AIRs, and nothing of RISC-V.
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
  ZisK's machine and RISC-V's (Sail's model) are both specified this way. Relating them means relating their runs, and how they end.
])

== A State and a Step

#cols(columns: (1.5fr, 1fr), gutter: 1.2em)[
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
    From `BOOT_ADDR`, with $c = 0$, the registers 0, and the *input* and the program's data in memory. Loads may also see a *free value* at `FREE_INPUT_ADDR`, chosen by the prover.
  ])

  #corollary-note([No hidden state], [
    A run is a function of the program, the input and the free values.
  ])
]

== One Instruction

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Its parts (`Instr`)], [
    - *Operand $a$*: an immediate, a word of memory, a register, or $c$.
    - *Operand $b$*: the same, or the 1 to 8 bytes at $a$ plus an offset.
    - *Operation*: an op code. `FLAG` and `COPYB` the machine runs itself; the others give a result and a flag (`opResult`, `opFlag`).
    - *Store*: the result, or the return address $p c + j_2$, to memory or a register.
    - *Jump*: two offsets, $j_1$ and $j_2$.
  ])
][
  #formula-display[
    $
      p c' = & s dot ((c mod 2^32) + j_1) \
             & + (1 - s)(p c + j_2) + "flag" dot (j_1 - j_2)
    $
  ]

  In $ZZ$, with $s = 1$ for a computed jump. Otherwise: $p c + j_1$ if the flag is set, $p c + j_2$ if not.

  #example-panel([`add rd, rs1, rs2`, transpiled], [
    `ADD`, with $a$ the register `rs1` and $b$ the register `rs2`, storing to `rd`, and jumping by $j_1 = j_2 = 4$.
  ])

  #corollary-note([ZisK's own format], [
    The instruction as ZisK's ROM holds it. A transpiled program is a list of these.
  ])
]

== Programs, Runs and Failures

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([A program], [
    Instructions at addresses, and data: the read-only data in the ROM, and the RAM's first contents. Where the program has no instruction, the machine runs a `HALT` (`Instr.fallback`).
  ])

  #definition-block([Memory], [
    Three regions: the input (read-only), the ROM (read-only: code and constants) and the RAM (`Zisk/ISA/Memory.lean`).
  ])
][
  #definition-block([How a run ends], [
    - *Success*: it reaches `END_PC_ADDR`, and stays there.
    - *Failure* (`State.Fails`): it runs a `HALT`, makes a computed jump from a result of $2^32$ or more, accesses memory outside the regions, or writes outside the RAM.
  ])

  #theorem-box([What no accepted proof shows], [
    A failure. ZisK's AIRs cannot prove a `HALT`, such a jump, or such an access: the runs ZisK proves have none (`NoFail`).
  ])
]

== ZisK Proves Its Own Machine

#align(center, pipeline)

#cols(columns: (1.15fr, 1fr), gutter: 1.4em)[
  #theorem-box([`ziskSystem_run`], [
    If the verifier accepts a proof for a valid ZisK program, then on some input ZisK's machine runs from `BOOT_ADDR` to `END_PC_ADDR`, no step fails, and the outputs it writes are the public outputs.
  ])

  #corollary-note([Proved from the AIRs], [
    The verifier checks constraints and the balance of the buses. That is enough for the rows of an accepted proof to be the steps of a run.
  ])
][
  #corollary-note([Nobody writes for ZisK's machine], [
    Users write Rust and compile it to RISC-V. The program ZisK proves is what its transpiler, `elf2rom`, made of the ELF file. The user cares about what *their* program does.
  ])
]

import LeanRV64D
import Zisk.ISA.Memory
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# ZisK's RISC-V

What a RISC-V program means when ZisK runs it.

Sail's model does not act on a state: each instruction, and the step itself, is a program of
effects in a free monad: register reads and writes, memory reads and writes,
choices of values the model leaves undefined, and errors. The machine is what answers them
(`interpret`): a register file of every register of the model, a memory of bytes, and, at the free
input's address, the free input. It follows the sequential interpreter of Sail's Lean library but
for three points, which are ZisK's:

* Memory is a total function of the address, not a finite map in which a byte nobody wrote is an
  error.
* An 8-byte read of `FREE_INPUT_ADDR` returns the free input of the step, not memory.
* A value the model leaves undefined is any value.

A step (`step`) is Sail's RISC-V step, but for where ZisK's run ends, which the Sail model
has no notion of, and for the system calls, which the execution environment answers:

* **Success**: when the program has returned to its initial `ra` (the pc is there),
  or is about to execute the exit system call: `ecall` with `a7 = 93`,
  whose exit code is `a0`.
* **Any other system call**: `ecall` with another `a7` does nothing, and the program goes on at
  the next instruction, as after a handler that returns with `mret`.
* **Failure**: when a step traps (a fault, an illegal instruction), or the model fails (an
  assertion, an internal error). A trap jumps to `mtvec`, which the start points at `TRAP_ADDR`,
  outside every region.

Sail's `ecall` traps; the machine answers it before Sail's step, so that trap is never taken.

The start (`IsStart`) is Sail's RISC-V initialisation, for any values of what it leaves undefined,
then ZisK's conventions: the pc at the program's entry, `a0` and `a1` at the input and the output,
`ra` at the BIOS's return address, the other registers 0, `mtvec` at `TRAP_ADDR`, and no interrupt
enabled or pending.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

/-! ## The State -/

/-- The state of the machine. -/
structure RvState where
  /-- The value of each register. -/
  regs : (r : Register) → RegisterType r
  /-- The byte at each address. -/
  mem : ℕ → BitVec 8

/-- The `size` bytes of `mem` from `addr`, as one value, little-endian. -/
def readBytes (mem : ℕ → BitVec 8) (addr size : ℕ) : BitVec (8 * size) :=
  BitVec.ofNat (8 * size) (∑ i ∈ Finset.range size, (mem (addr + i)).toNat * 256 ^ i)

/-- `mem` with the `size` bytes of `v` at `addr`, little-endian. -/
def writeBytes (mem : ℕ → BitVec 8) (addr size : ℕ) (v : BitVec (8 * size)) : ℕ → BitVec 8 :=
  fun a => if addr ≤ a ∧ a < addr + size then BitVec.ofNat 8 (v.toNat / 256 ^ (a - addr)) else mem a

/-! ## The Effects -/

/-- The machine's monad. -/
abbrev RvM := EStateM (Sail.Error exception) RvState

/-- What one effect of the model does on the machine, with `fi` the free input of the step. A
register is read and written in the register file; memory is read and written in `mem`, but an
8-byte read of `FREE_INPUT_ADDR` returns `fi`. The rest of effects do nothing -/
def handle (fi : BitVec 64) : (eff : InstructionEffect) → RvM eff.ret
  | .regRead r _ => do return (← get).regs r
  | .regWrite r _ v => modify fun s => { s with regs := Function.update s.regs r v }
  | .memRead req => do
    let s ← get
    let value :=
      if req.address.toNat = FREE_INPUT_ADDR ∧ req.size = 8 then BitVec.ofNat _ fi.toNat
      else readBytes s.mem req.address.toNat req.size
    return .ok (value, 0)
  | .memWrite req v _ => do
    modify fun s => { s with mem := writeBytes s.mem req.address.toNat req.size v }
    return .ok ()
  | .memWriteAnnounce _ => pure ()
  | .barrier _ => pure ()
  | .cacheOp _ => pure ()
  | .tlbOp _ => pure ()
  | .clockCycle => pure ()
  | .getCycleCount => (pure (0 : ℕ) : RvM ℕ)
  | .translationStart _ => pure ()
  | .translationEnd _ => pure ()
  | .archException _ => pure ()
  | .returnException => pure ()
  | .printMessage _ => pure ()

/-- A program of the model, run on the machine. -/
def interpret (fi : BitVec 64) (pick : (n : ℕ) → 0 < n → Fin n) {α : Type} (m : SailM α) :
    RvM α :=
  FreeM.liftM (fun
    | .inl (.error err) => throw err
    | .inl (.ok eff) => handle fi eff
    | .inr choice =>
      let c : ℕ := choice
      if h : 0 < c then pure (pick c h) else throw .Unreachable) m

/-! ## The Start -/

/-- Where a trap goes, outside of every ZisK memory region. -/
def TRAP_ADDR : BitVec 64 := 0x4

/-- ZisK's conventions for the start of a program at `entry` that returns to `ra0`, as writes of
the model's registers: the other registers 0, then `ra` = `ra0`, `a0` the input's address, `a1` the
output's, the pc at `entry`, `mtvec` at `TRAP_ADDR` (direct mode), and no interrupt enabled or
pending (`mie` = `mip` = 0). The registers start at 0 as ZisK's do. -/
def ziskStart (entry ra0 : BitVec 64) : SailM Unit := do
  for i in List.range 32 do
    wX (.Regno i) 0
  wX (.Regno 1) ra0
  wX (.Regno 10) (BitVec.ofNat 64 INPUT_ADDR)
  wX (.Regno 11) (BitVec.ofNat 64 OUTPUT_ADDR)
  writeReg .PC entry
  writeReg .nextPC entry
  writeReg .mtvec TRAP_ADDR
  writeReg .mie 0
  writeReg .mip 0

/-- `s` is a start of the program at `entry`, returning to `ra0`, with memory `mem0`. -/
def IsStart (entry ra0 : BitVec 64) (mem0 : ℕ → BitVec 8) (s : RvState) : Prop :=
  ∃ (pick : (n : ℕ) → 0 < n → Fin n) (regs0 : (r : Register) → RegisterType r),
    interpret 0 pick (do sail_model_init (); init_model ""; ziskStart entry ra0)
      ⟨regs0, mem0⟩ = .ok () s

/-! ## The Step -/

/-- How a run stands. -/
inductive RvStatus where
  /-- It goes on. -/
  | running
  /-- It ended in the exit system call, or by returning to its initial `ra` (code 0): a success
  when the code is 0, a failure with that code otherwise. -/
  | exit (code : BitVec 64)
  /-- It failed. -/
  | failure

/-- The encoding of `ecall`. -/
def ECALL : BitVec 32 := 0x00000073

/-- The exit system call's number, in `a7`. -/
def SYS_EXIT : BitVec 64 := 93

/-- The instruction word at the pc of `s`. -/
def RvState.word (s : RvState) : BitVec 32 := readBytes s.mem (s.regs .PC).toNat 4

/-- One step of the machine from `s`, with `fi` the step's free input and `pick` the values of
what the model leaves undefined. It ends the run when the program has returned to `ra0`, or is
about to make the exit system call; any other system call does nothing, and goes on at the next
instruction. Otherwise it runs Sail's RISC-V step, `try_step`, and the run fails if it traps or
the model fails. -/
noncomputable def step (ra0 : BitVec 64) (fi : BitVec 64) (pick : (n : ℕ) → 0 < n → Fin n) (s : RvState) :
    RvStatus × RvState :=
  if s.regs .PC = ra0 then (.exit 0, s)
  else if s.word = ECALL then
    if s.regs .x17 = SYS_EXIT then (.exit (s.regs .x10), s)
    else (.running, { s with regs := Function.update s.regs .PC (s.regs .PC + 4) })
  else
    match interpret fi pick (try_step 0 false) s with
    | .ok _ s' => if s'.regs .PC = TRAP_ADDR then (.failure, s') else (.running, s')
    | .error _ s' => (.failure, s')

/-- The first `n` steps of the machine from `s`, the `k`-th with the free input `free k`, or until
the run ends. -/
noncomputable def run (ra0 : BitVec 64) (free : ℕ → BitVec 64) (pick : (n : ℕ) → 0 < n → Fin n) :
    ℕ → RvState → RvStatus × RvState
  | 0, s => (.running, s)
  | n + 1, s =>
    match run ra0 free pick n s with
    | (.running, s') => step ra0 (free n) pick s'
    | r => r

end Zisk.RiscV

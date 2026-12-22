import Zisk.Programs.Eval
import Zisk.Correct

/-!
# What a Program Outputs

What every accepted proof of a concrete program shows: its public outputs.

`outputs_of_run` is for a program that reads no input: its run over the naturals gives every public
output. `outputs_of_pubs` is for a program that writes words of its input: each public output is
what one of its `PUBOUT`s writes, on the input of the run.
-/

namespace Zisk

open PilLean

open PilLean.Utils

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-- What every accepted proof of a program shows: if its run over the naturals stays in range and
reads no input for `n` steps and then stops, and every `PUBOUT` on the way writes `out i` to index
`i`, then the public output `i` is `out i`, whatever the input. -/
theorem outputs_of_run {prog : Program} (hprog : prog.Valid) {n : ℕ} (out : ℕ → ℕ)
    (hrange : InRange prog n) (hno : ReadsNoInput prog n)
    (hfix : stepNat prog ((stepNat prog)^[n] (boot prog)) = (stepNat prog)^[n] (boot prog))
    (hout : ∀ k ≤ n, PuboutOk prog out ((stepNat prog)^[k] (boot prog)))
    (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (hM : 0 < M)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = out i := by
  intro i hi
  have hp : 2 ^ 40 < p := lt_of_le_of_lt (Nat.le_add_left _ _) hpM
  -- some step of the run writes the public output `i` to index `i`
  obtain ⟨input, -, free, _, -, -, -, -, -, hwrite⟩ :=
    ziskSystem_run N M hN hM hN_max hpM prog hprog publics w accepts
  obtain ⟨k, -, s, hs, he, hop, hA, hB⟩ := hwrite i hi
  -- that step is a step of the natural run, which reads no input
  rw [run_eqFrom input free hprog.data hrange hno hfix k] at hs
  subst hs
  have hm := hout (min k n) (min_le_right _ _)
  obtain ⟨ea, eb⟩ := operands_inputMem input (free k) (hno (min k n) (min_le_right _ _))
  simp only [toStateFrom, prog.at_natCast_int, ea, eb] at he hop hA hB
  rw [← hB, hm he hop, hA]

/-- **What a program that writes its input outputs.** If every `PUBOUT` of a valid program writes
a value known before the run, and no instruction stores into the input data's region, then every
accepted proof of it shows, for some input in bytes: each public output `i` is what a `PUBOUT` of
the program to index `i` writes on that input. -/
theorem outputs_of_pubs {prog : Program} (hprog : prog.Valid)
    (hpub : ∀ r < prog.size, (prog.instr r).pubStatic = true)
    (hkeep : ∀ r < prog.size, (prog.instr r).keepsInput = true)
    (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (hM : 0 < M)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ input : ℕ → ℕ, (∀ a, input a < 256) ∧ ∀ i < NUM_PUBLIC_OUTPUTS, ∃ r < prog.size,
      (prog.instr r).external = true ∧ (prog.instr r).op = OP_PUBOUT ∧ (prog.instr r).aImm = i ∧
        publicOutput publics i = (prog.instr r).pubValue input := by
  obtain ⟨input, hin, free, _, -, -, -, -, -, hwrite⟩ :=
    ziskSystem_run N M hN hM hN_max hpM prog hprog publics w accepts
  refine ⟨input, hin, fun i hi => ?_⟩
  obtain ⟨k, -, s, hs, he, hop, hA, hB⟩ := hwrite i hi
  -- the step runs one of the program's instructions: the fallback is not external
  rcases prog.at_cases' s.pc with ⟨r, hr, -, e⟩ | ⟨-, e⟩
  swap
  · rw [e] at he; exact absurd he (by decide)
  rw [e] at he hop hA hB
  refine ⟨r, hr, he, hop, ?_, ?_⟩
  all_goals
    have hp := hpub r hr
    simp only [Instr.pubStatic, he, hop, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hp
    obtain ⟨ha, hb⟩ := hp
    simp only [Instr.srcA, ha, ↓reduceIte] at hA hB
  · exact hA
  · -- its value: an immediate, or a word of the input, which the run keeps
    rw [← hB, Instr.pubValue]
    rcases hb with hb | ⟨hm, hx⟩
    · simp [Instr.srcB, hb]
    · have hb' : (prog.instr r).bSrcImm = false := by
        have := (hprog.instr r hr).bSrc
        cases h : (prog.instr r).bSrcImm
        · rfl
        · simp [this h] at hm
      simp only [Instr.srcB, hb', hm, Bool.false_eq_true, ↓reduceIte]
      exact load8_of_inInput _ hx fun a ha => hs ▸ run_keepsInput input free hkeep k ha

end Zisk

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PilLean.Utils.ByteRuns

/-!
# Memory

The machine's memory is bytes at byte addresses, `mem : ℕ → ℕ`.

ZisK's memory has three regions: the input data, which the program only reads; the ROM, which
holds its instructions and its read-only data; and the RAM, which it reads and writes. Each is held
by a memory machine of its own, and an access outside them has no machine to prove it.

The regions are ZisK's: addresses have 33 bits, and the RAM ends past `2³²`. The sizes of the input
data and of the RAM are their windows (`INPUT_WINDOW_SIZE`, `RAM_WINDOW_SIZE`), the address ranges
of their memory machines, which is what a proof can use. ZisK reserves less of them by default
(for the RAM, `RAM_SIZE`).

An instruction reads and writes a value of `w` bytes from an address, little-endian (`loadN`,
`storeN`); a word is 8 of them (`load8`, `store8`). The lemmas say what reading back after a write
gives: the value written (`load8_store8_self`), or what was there, when the two do not overlap. A
load sees the memory with a free value in the free input's word (`withFree`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

/-! ## The Memory Map -/

/-- The first byte of the input data. -/
def INPUT_ADDR : ℕ := 0x2000_0000

/-- The word of free input, the first of the input data. -/
def FREE_INPUT_ADDR : ℕ := INPUT_ADDR

/-- The bytes of the input data: 2 GB . -/
def INPUT_WINDOW_SIZE : ℕ := 0x8000_0000

/-- The first byte of the ROM. -/
def ROM_ADDR : ℕ := 0xA800_0000

/-- The bytes of the ROM: 128 MB. -/
def ROM_SIZE : ℕ := 0x0800_0000

/-- The first byte of the RAM. -/
def RAM_ADDR : ℕ := 0xC000_0000

/-- The bytes of the RAM: 2 GB. -/
def RAM_WINDOW_SIZE : ℕ := 0x8000_0000

/-- The bytes of the RAM ZisK reserves: 512 MB -/
def RAM_SIZE : ℕ := 0x2000_0000

/-- The bytes of the stack, the first part of the RAM: 4 MB. -/
def STACK_SIZE : ℕ := 0x40_0000

/-- The first byte of the system area. -/
def SYS_ADDR : ℕ := RAM_ADDR + STACK_SIZE

/-- The bytes of the system area: 64 KB. -/
def SYS_SIZE : ℕ := 0x1_0000

/-- The CSRs' slots, in the system area: 8 bytes each. -/
def CSR_ADDR : ℕ := SYS_ADDR + 0x8000

/-- The slot of `mtvec`, CSR `0x305`. -/
def MTVEC_ADDR : ℕ := CSR_ADDR + 0x305 * 8

/-- The slot of `mepc`, CSR `0x341`: where `ecall` keeps the address after it, which the BIOS's
handler returns to. -/
def MEPC_ADDR : ℕ := CSR_ADDR + 0x341 * 8

/-- The slot of `marchid`, CSR `0xF12`. -/
def ARCH_ID_CSR_ADDR : ℕ := CSR_ADDR + 0xF12 * 8

/-- The first byte of the output, after the system area: the words a successful run publishes. -/
def OUTPUT_ADDR : ℕ := SYS_ADDR + SYS_SIZE

/-- Whether the byte at `a` is in one of the regions: the input data, the ROM or the RAM. -/
def InRegions (a : ℕ) : Prop :=
  (INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE) ∨
    (ROM_ADDR ≤ a ∧ a < ROM_ADDR + ROM_SIZE) ∨ (RAM_ADDR ≤ a ∧ a < RAM_ADDR + RAM_WINDOW_SIZE)

/-- Whether the byte at `a` is in the RAM, the one region a program writes. -/
def InRam (a : ℕ) : Prop := RAM_ADDR ≤ a ∧ a < RAM_ADDR + RAM_WINDOW_SIZE

/-! ## Bytes -/

/-- The number of the `w` bytes of `mem` from the byte address `a`. -/
def loadN (mem : ℕ → ℕ) (a w : ℕ) : ℕ := ∑ k ∈ Finset.range w, mem (a + k) * 256 ^ k

/-- `mem` with the low `w` bytes of `v` written from the byte address `a`. -/
def storeN (mem : ℕ → ℕ) (a v w : ℕ) : ℕ → ℕ :=
  fun x => if a ≤ x ∧ x < a + w then v / 256 ^ (x - a) % 256 else mem x

/-- The word of the 8 bytes of `mem` from the byte address `a`. -/
def load8 (mem : ℕ → ℕ) (a : ℕ) : ℕ := loadN mem a 8

/-- `mem` with the word `v` written to the 8 bytes from the byte address `a`. -/
def store8 (mem : ℕ → ℕ) (a v : ℕ) : ℕ → ℕ := storeN mem a v 8

/-- Storing `w` bytes keeps every byte a byte. -/
lemma storeN_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a v w x : ℕ) : storeN mem a v w x < 256 := by
  unfold storeN
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · exact h x

/-- A word of bytes is below `2⁶⁴`. -/
lemma load8_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) : load8 mem a < 2 ^ 64 := by
  rw [load8, loadN, ← bytesN_eq_sum (fun k => mem (a + k)) 8]
  exact bytesN_lt fun k _ => h _

/-- The `w ≤ 8` bytes from `a` of a memory of bytes are a 64-bit word. -/
lemma loadN_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) {w : ℕ} (hw : w ≤ 8) :
    loadN mem a w < 2 ^ 64 := by
  rw [loadN, ← bytesN_eq_sum (fun k => mem (a + k)) w]
  exact (bytesN_lt fun k _ => h _).trans_le
    (by rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) hw)

/-- Storing a word keeps every byte a byte. -/
lemma store8_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a v x : ℕ) : store8 mem a v x < 256 :=
  storeN_lt h a v 8 x

/-- The word just stored is read back. -/
lemma load8_store8_self (mem : ℕ → ℕ) (a : ℕ) {v : ℕ} (hv : v < 2 ^ 64) :
    load8 (store8 mem a v) a = v := by
  have e : load8 (store8 mem a v) a = bytesN (fun k => v / 256 ^ k % 256) 8 := by
    rw [load8, loadN, bytesN_eq_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    rw [store8, storeN, ite_eq_left (show a ≤ a + k ∧ a + k < a + 8 by omega), Nat.add_sub_cancel_left]
  rw [e, bytesN_bytes, Nat.mod_eq_of_lt (by norm_num; omega)]

/-- A word stored elsewhere leaves the word at `b` alone. -/
lemma load8_store8_of_disjoint (mem : ℕ → ℕ) {a b : ℕ} (v : ℕ) (h : a + 8 ≤ b ∨ b + 8 ≤ a) :
    load8 (store8 mem a v) b = load8 mem b := by
  unfold load8 loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [store8, storeN, ite_eq_right (show ¬ (a ≤ b + k ∧ b + k < a + 8) by omega)]

/-- A value stored elsewhere leaves the word at `b` alone. -/
lemma load8_storeN_of_disjoint (mem : ℕ → ℕ) {a b w : ℕ} (v : ℕ) (h : a + w ≤ b ∨ b + 8 ≤ a) :
    load8 (storeN mem a v w) b = load8 mem b := by
  unfold load8 loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [storeN, ite_eq_right (show ¬ (a ≤ b + k ∧ b + k < a + w) by omega)]

/-- The word of bytes from `a` as `bytesN`. -/
lemma load8_eq_bytesN (mem : ℕ → ℕ) (a : ℕ) : load8 mem a = bytesN (fun k => mem (a + k)) 8 := by
  rw [load8, loadN, bytesN_eq_sum]

/-- Byte `o` of the word from `a` is the byte at `a + o`. -/
lemma load8_byte {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) {o : ℕ} (ho : o < 8) :
    load8 mem a / 256 ^ o % 256 = mem (a + o) := by
  rw [load8_eq_bytesN]
  have := bytesN_window (x := fun k => mem (a + k)) (n := 8) (o := o) (w := 1)
    (fun k _ => h _) (by omega)
  simpa [bytesN, Nat.add_assoc] using this

/-- Storing the byte `c` at `a + o` changes the word from `a` by its byte `o`. -/
lemma load8_storeN_byte {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) {o c : ℕ} (ho : o < 8)
    (hc : c < 256) :
    load8 (storeN mem (a + o) c 1) a + load8 mem a / 256 ^ o % 256 * 256 ^ o =
      load8 mem a + c * 256 ^ o := by
  rw [load8_eq_bytesN, load8_eq_bytesN]
  have := bytesN_replace (x := fun k => mem (a + k)) (y := fun k => storeN mem (a + o) c 1 (a + k))
    (n := 8) (o := o) (w := 1) (fun k _ => h _) (by omega) (by
      intro k _ hk
      simp only [storeN]
      rw [ite_eq_right (show ¬ (a + o ≤ a + k ∧ a + k < a + o + 1) by omega)])
  rw [pow_one] at this
  rw [this]
  congr 2
  simp [bytesN, storeN, Nat.mod_eq_of_lt hc]

/-- The memory a load sees. -/
def withFree (mem : ℕ → ℕ) (v : ℕ) : ℕ → ℕ := store8 mem FREE_INPUT_ADDR v

/-- A load of the word at `MEPC_ADDR` sees memory: the free input's word is elsewhere. -/
lemma load8_withFree_mepc (mem : ℕ → ℕ) (v : ℕ) :
    load8 (withFree mem v) MEPC_ADDR = load8 mem MEPC_ADDR :=
  load8_store8_of_disjoint mem v (.inl (by
    unfold FREE_INPUT_ADDR INPUT_ADDR MEPC_ADDR CSR_ADDR SYS_ADDR RAM_ADDR STACK_SIZE; norm_num))

end Zisk

import Zisk.RiscV.Transpiler.Program

/-!
# ZisK's Transpilation of an ELF File

What ZisK's transpiler makes of an ELF file: of the file's loaded segments, by their permissions
(`ElfPayload`, read of the file's bytes in `ElfFile.lean`), it builds the ZisK program the proof is
about (`transpileElf`). The same payload is
also a RISC-V program (`ElfPayload.toRv`, in `ElfValid.lean`): its code is the words of the
executable segments, its memory the bytes of all the segments (`ElfPayload.memByte`).

The program is built in this order:

* The BIOS's first two instructions, at `BOOT_ADDR` and `END_PC_ADDR`.
* The translation of each word of each executable segment, in order (`transpileCode`). A
  translation of two steps continues at an *internal address*, odd, which a counter over the whole
  ROM hands out: `ROM_ADDR + 1`, then `ROM_ADDR + 3`, and so on.
* The rest of the BIOS.
* The data rows of the read-only segments in the ROM, sorted, merged when the padding of one to
  32 bytes would reach the next, and padded to 32 bytes (`romBlocks`).
* The data rows of the other data segments, which are in the RAM, trimmed of their zero bytes at
  both ends, widened to 32-byte blocks, merged where they meet, and cut where 1 KiB of zeros or more
  lies inside (`ramBlocks`).

Each data row holds a 32-byte block, those of the ROM first.

What it leaves out, or does otherwise:

* ZisK's ROM optimizer is not run: this is the ROM before it. Its passes are to be verified on their
  own.
* The program makes no zkvmcall, so no ZisK library is merged; there are no floats and no
  compressed instructions.
* A word `decode` does not read (a CSR instruction, an illegal word) gets no instruction: ZisK's
  machine runs its fallback there, a `HALT`. ZisK translates the CSR instructions, and its counter
  of internal addresses counts their internal steps too; this one does not. The run of a program
  never reaches these words without breaking (`Breaks`).
* The bytes of a data row are read from the program's memory (`ElfPayload.byte`), not from the
  merged segments. They are the same: the segments do not overlap, and a merge keeps their bytes,
  the non-zero byte winning where a widened block meets another segment.
* The code is read from the executable segments. ZisK puts the bytes of the readable ones
  (`PF_X | PF_R`) in its memory, and not those of the others, which it prefers, as they take no data
  rows; a RISC-V machine has them all. The bytes of the others are the program's execute-only code
  (`ElfPayload.ExecOnly`), which a run does not load from without breaking (`Breaks`).
-/

open PilLean

namespace Zisk.RiscV

/-! ## The Payload -/

/-- A loaded segment of an ELF file. -/
structure DataSection where
  /-- The address of the first byte. -/
  addr : ℕ
  /-- The bytes. -/
  bytes : List (Fin 256)

/-- The address after the last byte of a segment. -/
def DataSection.limit (s : DataSection) : ℕ := s.addr + s.bytes.length

/-- The `i`-th byte of a segment, or 0 after its end. -/
def DataSection.byte (s : DataSection) (i : ℕ) : ℕ := (s.bytes.getD i 0).val

/-- Whether the byte at `a` is in the segment. -/
def DataSection.has (s : DataSection) (a : ℕ) : Bool :=
  decide (s.addr ≤ a ∧ a < s.addr + s.bytes.length)

/-- Two segments do not overlap. -/
def DataSection.Disjoint (s t : DataSection) : Prop := s.limit ≤ t.addr ∨ t.limit ≤ s.addr

/-- Whether a segment is in the ROM, as `elf2rom` sorts the read-only ones. -/
def DataSection.inRom (s : DataSection) : Bool :=
  decide (ROM_ADDR ≤ s.addr ∧ s.addr + s.bytes.length ≤ ROM_ADDR + ROM_SIZE)

/-- The words of an executable segment, at their addresses, as ZisK reads them without
compressed instructions: four bytes at a time from the start, little-endian. -/
def DataSection.words (s : DataSection) : List (ℕ × ℕ) :=
  (List.range (s.bytes.length / 4)).map fun k => (s.addr + 4 * k, loadN s.byte (4 * k) 4)

/-- What ZisK's transpiler takes of an ELF file. -/
structure ElfPayload where
  /-- Address of the program's entry point. -/
  entry : ℕ
  /-- The executable segments. -/
  exec : List DataSection
  /-- The read-only segments. -/
  readOnly : List DataSection
  /-- The writable segments. -/
  writable : List DataSection

namespace ElfPayload

variable (E : ElfPayload)

/-- The byte at `a` of the program's memory: of the data segment that holds it, or 0. -/
def byte (a : ℕ) : ℕ :=
  match (E.readOnly ++ E.writable).find? (·.has a) with
  | some s => s.byte (a - s.addr)
  | none => 0

/-- The byte at `a` of the RISC-V program's memory: of the executable segment that holds it, or of
the program's memory. -/
def memByte (a : ℕ) : ℕ :=
  match E.exec.find? (·.has a) with
  | some s => s.byte (a - s.addr)
  | none => E.byte a

/-- The byte at `a` is in an executable segment that is not readable: ZisK's memory does not hold
it. -/
def ExecOnly (a : ℕ) : Prop := ∃ s ∈ E.exec, s ∉ E.readOnly ∧ s.has a

/-- The words of the code, at their addresses, in the order the transpiler reads them. -/
def codeWords : List (ℕ × ℕ) := E.exec.flatMap DataSection.words

/-- The word of the code at `a`, if any. -/
def code (a : ℕ) : Option ℕ := (E.codeWords.find? (·.1 = a)).map Prod.snd

/-- The data segments in the RAM: the read-only ones outside the ROM, and the writable ones. -/
def ramSections : List DataSection := E.readOnly.filter (!·.inRom) ++ E.writable

end ElfPayload

/-! ## The Data Rows -/

namespace ElfPayload

variable (E : ElfPayload)

/-- A size rounded up to whole 32-byte blocks. -/
def roundUp32 (n : ℕ) : ℕ := (n + 31) / 32 * 32

/-- The merge of the read-only segments of the ROM, sorted by address, each as its address and its
size. -/
def mergeRo : List (ℕ × ℕ) → List (ℕ × ℕ)
  | c :: n :: rest =>
    if n.1 = c.1 + c.2 ∨ n.1 < c.1 + roundUp32 c.2 then mergeRo ((c.1, n.1 - c.1 + n.2) :: rest)
    else c :: mergeRo (n :: rest)
  | l => l
termination_by l => l.length

/-- The read-only segments in the ROM, sorted by address. -/
def romSections : List DataSection :=
  (E.readOnly.filter (·.inRom)).mergeSort fun s t => decide (s.addr ≤ t.addr)

/-- The addresses of the data rows in the ROM. -/
def romBlocks : List ℕ :=
  (mergeRo (E.romSections.map fun s => (s.addr, s.bytes.length))).flatMap fun m =>
    (List.range (roundUp32 m.2 / 32)).map (m.1 + 32 * ·)

/-- A segment in the RAM trimmed of its zero bytes at both ends and widened to 32-byte blocks, no
lower than the RAM, as the bounds `[start, stop)`; nothing for a segment of zeros. -/
def expand (s : DataSection) : Option (ℕ × ℕ) :=
  let first := s.bytes.findIdx (· != 0)
  let last := s.bytes.length - 1 - s.bytes.reverse.findIdx (· != 0)
  let start := max ((s.addr + first) / 32 * 32) RAM_ADDR
  let stop := (s.addr + last) / 32 * 32 + 32
  if first < s.bytes.length ∧ start < stop then some (start, stop) else none

/-- Bounds `[start, stop)` sorted by `start`, those that meet or overlap merged. -/
def mergeRw : List (ℕ × ℕ) → List (ℕ × ℕ)
  | c :: n :: rest =>
    if n.1 ≤ c.2 then mergeRw ((c.1, max c.2 n.2) :: rest) else c :: mergeRw (n :: rest)
  | l => l
termination_by l => l.length

/-- The least run of zero bytes cut out of a segment in the RAM: 1 KiB. -/
def MIN_CARVE_ZEROS : ℕ := 1024

/-- Whether the 32 bytes from `b` are zeros. -/
def zeroBlock (b : ℕ) : Bool := (List.range 32).all fun i => E.byte (b + i) = 0

/-- The length of the run of `true`s around the `j`-th of `zs`, when it is `true`. -/
def zeroRun (zs : List Bool) (j : ℕ) : ℕ :=
  ((zs.take (j + 1)).reverse.takeWhile id).length + ((zs.drop (j + 1)).takeWhile id).length

/-- The 32-byte blocks between the bounds `iv` that are not in a run of zero blocks of
`MIN_CARVE_ZEROS` bytes or more. -/
def keptBlocks (iv : ℕ × ℕ) : List ℕ :=
  let n := (iv.2 - iv.1) / 32
  let zs := (List.range n).map fun j => E.zeroBlock (iv.1 + 32 * j)
  ((List.range n).filter fun j =>
    !(E.zeroBlock (iv.1 + 32 * j) && decide (MIN_CARVE_ZEROS / 32 ≤ zeroRun zs j))).map
    (iv.1 + 32 * ·)

/-- The addresses of the data rows in the RAM. -/
def ramBlocks : List ℕ :=
  (mergeRw ((E.ramSections.filterMap expand).mergeSort fun x y => decide (x.1 ≤ y.1))).flatMap
    E.keptBlocks

/-- The data row at the block `b`: its four words, of the program's memory. -/
def row (rom : Bool) (b : ℕ) : DataRow :=
  ⟨b, rom, loadN E.byte b 8, loadN E.byte (b + 8) 8, loadN E.byte (b + 16) 8,
    loadN E.byte (b + 24) 8⟩

/-- The data rows: of the ROM, then of the RAM. -/
def dataRows : List DataRow := E.romBlocks.map (E.row true) ++ E.ramBlocks.map (E.row false)

end ElfPayload

/-! ## What the Transpiler Accepts -/

namespace ElfPayload

variable (E : ElfPayload)

/-- The payload is one ZisK's transpiler accepts, and the proof covers. -/
structure WellFormed : Prop where
  /-- The executable segments are in the ROM, with whole words at 4-aligned addresses. -/
  exec : ∀ s ∈ E.exec, ROM_ADDR ≤ s.addr ∧ s.limit ≤ ROM_ADDR + ROM_SIZE ∧ s.addr % 4 = 0 ∧
    s.bytes.length % 4 = 0
  /-- No two executable segments overlap. -/
  exec_disjoint : E.exec.Pairwise DataSection.Disjoint
  /-- No data segment is empty. -/
  nonempty : ∀ s ∈ E.readOnly ++ E.writable, 0 < s.bytes.length
  /-- No two data segments overlap. -/
  disjoint : (E.readOnly ++ E.writable).Pairwise DataSection.Disjoint
  /-- The read-only segments in the ROM, merged, start 8-aligned, and end in it once padded to 32
  bytes (`elf2rom` checks both). -/
  rom : ∀ o ∈ mergeRo (E.romSections.map fun s => (s.addr, s.bytes.length)),
    o.1 % 8 = 0 ∧ o.1 + roundUp32 o.2 ≤ ROM_ADDR + ROM_SIZE
  /-- The other data segments are in the RAM. -/
  ram : ∀ s ∈ E.ramSections, RAM_ADDR ≤ s.addr ∧ s.limit ≤ RAM_ADDR + RAM_WINDOW_SIZE
  /-- The program starts at a word of its code. -/
  entry : ∃ w, E.code E.entry = some w

end ElfPayload

/-! ## The Instructions -/

/-- The first internal address. -/
def FIRST_INTERNAL_ADDR : ℕ := ROM_ADDR + 1

/-- The translation of the words `ws`, at their addresses, with `ia` the next internal address. -/
def transpileCode : List (ℕ × ℕ) → ℕ → List (ℕ × Instr)
  | [], _ => []
  | (a, w) :: ws, ia =>
    match decode w with
    | some inst =>
      translate w a ia inst ++ transpileCode ws (ia + 2 * ((translate w a ia inst).length - 1))
    | none => transpileCode ws ia

namespace ElfPayload

variable (E : ElfPayload)

/-- The instructions of the program. -/
def instrs : List (ℕ × Instr) :=
  (bios E.entry).take 2 ++ transpileCode E.codeWords FIRST_INTERNAL_ADDR ++ (bios E.entry).drop 2

/-- The program fits in the ROM. -/
def Fits : Prop := E.instrs.length + E.dataRows.length ≤ MAX_PROGRAM_ROWS

end ElfPayload

/-- **The transpiler.** The ZisK program ZisK's transpiler builds of an ELF file. -/
def transpileElf (E : ElfPayload) : Program := Program.ofList E.instrs E.dataRows

end Zisk.RiscV

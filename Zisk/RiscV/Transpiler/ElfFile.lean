import Zisk.RiscV.Transpiler.ElfValid

/-!
# Reading an ELF File

ZisK's transpiler from the bytes of an ELF file (`elf2rom`). It reads the file's loaded segments, by
their permissions (`collectElfPayload`), makes `elf2rom`'s own checks of them (`elf2romError`), and
builds the program of them (`transpileElf`).

The file must be a little-endian ELF64 file. It is read in this order: its identification, its
header, and the bounds of its tables of sections and of segments (`headerError`); then each loaded
segment, checked in the order of the table against the segments before it (`segmentsError`), and
kept of the file's bytes, zero-filled to its size in memory (`ProgramHeader.toSection`).

What `elf2rom` accepts is a payload the proof covers, and its program is the one `transpileElf`
builds of it, which fits in the ROM (`elf2rom_ok`).

Not as ZisK does it:

* An executable segment must be readable too (`PF_X | PF_R`), which ZisK does not ask
  (`ElfPayload.WellFormed.readable`).
* The program must fit in the ROM (`ElfPayload.Fits`), which ZisK leaves to the prover.
* Offsets and sizes are natural numbers: one that would overflow 64 bits is rejected by the bound of
  the file it then exceeds, for a file of fewer than `2⁶⁴` bytes.
* The errors are strings without addresses, which the proof does not look at.
-/

open PilLean

namespace Zisk.RiscV

/-! ## ZisK's Constants -/

/-- The alignment of an instruction. -/
def INSTRUCTION_ALIGN : ℕ := 4

/-- The alignment of a segment that holds no instructions. -/
def SEGMENT_ALIGN : ℕ := 2

/-! ## The ELF Format -/

/-- The machine of a RISC-V file. -/
def EM_RISCV : ℕ := 0xF3

/-- The type of an executable file, statically linked. -/
def ET_EXEC : ℕ := 2

/-- The type of a loaded segment. -/
def PT_LOAD : ℕ := 1

/-- The number of segments that says the true one is in the first section header. -/
def PN_XNUM : ℕ := 0xFFFF

/-- The bytes of the file header of an ELF64 file. -/
def EHDR_SIZE : ℕ := 64

/-- The bytes of a section header of an ELF64 file. -/
def SHDR_SIZE : ℕ := 64

/-- The bytes of a program header of an ELF64 file. -/
def PHDR_SIZE : ℕ := 56

/-- The `i`-th byte of a file, or 0 past its end. -/
def fileByte (f : List (Fin 256)) (i : ℕ) : ℕ := (f.getD i 0).val

/-- The little-endian integer of the `n` bytes of a file from the offset `o`. -/
def readLE (f : List (Fin 256)) (o n : ℕ) : ℕ := loadN (fileByte f) o n

/-- The fields of an ELF64 file header the transpiler reads. -/
structure ElfHeader where
  /-- The type of file. -/
  type : ℕ
  /-- The machine. -/
  machine : ℕ
  /-- The entry point. -/
  entry : ℕ
  /-- The offset of the program header table, or 0. -/
  phoff : ℕ
  /-- The offset of the section header table, or 0. -/
  shoff : ℕ
  /-- The bytes of a program header. -/
  phentsize : ℕ
  /-- The number of program headers. -/
  phnum : ℕ
  /-- The bytes of a section header. -/
  shentsize : ℕ
  /-- The number of section headers. -/
  shnum : ℕ

/-- The file header of an ELF64 file. -/
def ElfHeader.read (f : List (Fin 256)) : ElfHeader where
  type := readLE f 16 2
  machine := readLE f 18 2
  entry := readLE f 24 8
  phoff := readLE f 32 8
  shoff := readLE f 40 8
  phentsize := readLE f 54 2
  phnum := readLE f 56 2
  shentsize := readLE f 58 2
  shnum := readLE f 60 2

/-- The fields of an ELF64 program header the transpiler reads. -/
structure ProgramHeader where
  /-- The type of segment. -/
  type : ℕ
  /-- Its permissions. -/
  flags : ℕ
  /-- The offset of its bytes in the file. -/
  offset : ℕ
  /-- Its address in memory. -/
  vaddr : ℕ
  /-- Its bytes in the file. -/
  filesz : ℕ
  /-- Its bytes in memory. -/
  memsz : ℕ

/-- The program header at the offset `o` of an ELF64 file. -/
def ProgramHeader.read (f : List (Fin 256)) (o : ℕ) : ProgramHeader where
  type := readLE f o 4
  flags := readLE f (o + 4) 4
  offset := readLE f (o + 8) 8
  vaddr := readLE f (o + 16) 8
  filesz := readLE f (o + 32) 8
  memsz := readLE f (o + 40) 8

/-- The number of program headers: `e_phnum`, or, if it is `PN_XNUM`, the `sh_info` of the first
section header. -/
def phnum (f : List (Fin 256)) (h : ElfHeader) : ℕ :=
  if h.phnum = PN_XNUM then readLE f (h.shoff + 44) 4 else h.phnum

/-- The number of section headers: `e_shnum`, or, if it is 0, the `sh_size` of the first one. -/
def shnum (f : List (Fin 256)) (h : ElfHeader) : ℕ :=
  if h.shnum = 0 then readLE f (h.shoff + 32) 8 else h.shnum

/-- The program headers of an ELF64 file, in order. -/
def programHeaders (f : List (Fin 256)) : List ProgramHeader :=
  let h := ElfHeader.read f
  (List.range (phnum f h)).map fun i => ProgramHeader.read f (h.phoff + PHDR_SIZE * i)

/-! ## Reading the File -/

/-- Why a file is rejected before its segments are read. -/
def headerError (f : List (Fin 256)) : Option String :=
  let h := ElfHeader.read f
  if f.length < 4 then some "File too short to be an ELF file"
  else if f.take 4 ≠ [0x7F, 0x45, 0x4C, 0x46] then some "File is not a valid ELF file"
  else if f.length < 16 then some "ELF identification out of the file"
  else if fileByte f 6 ≠ 1 then some "unsupported ELF version"
  else if fileByte f 4 ≠ 2 then some "ELF is not 64-bit (ELFCLASS64 required)"
  else if fileByte f 5 ≠ 1 then some "ELF is not little-endian"
  else if f.length < EHDR_SIZE then some "ELF header out of the file"
  -- the table of sections
  else if h.shoff ≠ 0 ∧ h.shnum = 0 ∧ f.length < h.shoff + SHDR_SIZE then
    some "first section header out of the file"
  else if h.shoff ≠ 0 ∧ h.shentsize ≠ SHDR_SIZE then some "bad section header size"
  else if h.shoff ≠ 0 ∧ f.length < h.shoff + SHDR_SIZE * shnum f h then
    some "section header table out of the file"
  -- the table of segments
  else if h.phoff ≠ 0 ∧ h.phnum = PN_XNUM ∧ f.length < h.shoff + SHDR_SIZE then
    some "first section header out of the file"
  else if h.phoff ≠ 0 ∧ h.phentsize ≠ PHDR_SIZE then some "bad program header size"
  else if h.phoff ≠ 0 ∧ f.length < h.phoff + PHDR_SIZE * phnum f h then
    some "program header table out of the file"
  -- a RISC-V executable, with a program header table
  else if h.machine ≠ EM_RISCV then some "ELF machine is not EM_RISCV"
  else if h.type ≠ ET_EXEC then some "ELF type is not ET_EXEC (statically linked executable)"
  else if h.phoff = 0 then some "ELF has no program header table"
  else none

namespace ProgramHeader

variable (ph : ProgramHeader)

/-- The segment is loaded, and not empty: the transpiler skips the others. -/
def loads : Bool := decide (ph.type = PT_LOAD ∧ ¬(ph.memsz = 0 ∧ ph.filesz = 0))

/-- The segment is executable (`PF_X`). -/
def isExec : Bool := ph.flags.testBit 0

/-- The segment is writable (`PF_W`). -/
def isWrite : Bool := ph.flags.testBit 1

/-- The segment is readable (`PF_R`). -/
def isRead : Bool := ph.flags.testBit 2

/-- The address after the segment's last byte in memory. -/
def limit : ℕ := ph.vaddr + ph.memsz

/-- The segment is in the ROM. -/
def inRom : Bool := decide (ROM_ADDR ≤ ph.vaddr ∧ ph.limit ≤ ROM_ADDR + ROM_SIZE)

/-- The segment is in the part of the RAM ZisK reserves. -/
def inRam : Bool := decide (RAM_ADDR ≤ ph.vaddr ∧ ph.limit ≤ RAM_ADDR + RAM_SIZE)

/-- The segment overlaps the range `[r.1, r.2)`. -/
def overlaps (r : ℕ × ℕ) : Bool := decide (ph.vaddr < r.2 ∧ r.1 < ph.limit)

/-- Why a loaded segment is rejected before it is checked against the segments before it. -/
def errorBefore : Option String :=
  if 2 ^ 64 ≤ ph.limit then some "PT_LOAD segment overflows the address space"
  else if ph.isWrite ∧ ph.isExec then
    some "PT_LOAD segment is both writable and executable (W^X violation)"
  else if ph.vaddr % (if ph.isExec then INSTRUCTION_ALIGN else SEGMENT_ALIGN) ≠ 0 then
    some "PT_LOAD segment virtual address is not aligned"
  else if ¬ph.inRom ∧ ¬ph.inRam then some "PT_LOAD segment is outside ZisK addressable space"
  else none

/-- Why a loaded segment is rejected after it is checked against the segments before it.
The check that an executable segment is readable is the proof's, not ZisK's. -/
def errorAfter (f : List (Fin 256)) : Option String :=
  if ph.memsz < ph.filesz then some "PT_LOAD segment has p_filesz greater than p_memsz"
  else if f.length < ph.offset + ph.filesz then some "PT_LOAD segment data out of the file"
  else if ph.isExec then
    if ¬ph.inRom then some "Executable PT_LOAD segment is outside the ROM window"
    else if ph.memsz ≠ ph.filesz then some "Executable PT_LOAD segment has a zero-fill tail"
    else if ph.filesz % INSTRUCTION_ALIGN ≠ 0 then
      some "Executable PT_LOAD segment does not hold whole instructions"
    else if ¬ph.isRead then
      some "Executable PT_LOAD segment is not readable (PF_X without PF_R)"
    else if ROM_SIZE < ph.memsz then some "Read-only PT_LOAD segment larger than ROM_SIZE"
    else none
  else if ph.isWrite then
    if ¬ph.inRam then some "Writable PT_LOAD segment is outside RAM"
    else if RAM_SIZE < ph.memsz then some "Writable PT_LOAD segment larger than RAM_SIZE"
    else none
  else if ROM_SIZE < ph.memsz then some "Read-only PT_LOAD segment larger than ROM_SIZE"
  else none

/-- The segment as the transpiler keeps it: its bytes in the file, then zeros up to its size in
memory. -/
def toSection (f : List (Fin 256)) : DataSection :=
  ⟨ph.vaddr, (f.drop ph.offset).take ph.filesz ++ List.replicate (ph.memsz - ph.filesz) 0⟩

/-- Two segments do not overlap in memory. -/
def Apart (a b : ProgramHeader) : Prop := a.limit ≤ b.vaddr ∨ b.limit ≤ a.vaddr

end ProgramHeader

/-- Why one of the program headers is rejected, if one is, with `loaded` the ranges of the loaded
segments before them. -/
def segmentsError (f : List (Fin 256)) : List ProgramHeader → List (ℕ × ℕ) → Option String
  | [], _ => none
  | ph :: phs, loaded =>
    if ph.loads then
      match ph.errorBefore with
      | some e => some e
      | none =>
        if loaded.any ph.overlaps then some "overlapping PT_LOAD segments"
        else
          match ph.errorAfter f with
          | some e => some e
          | none => segmentsError f phs ((ph.vaddr, ph.limit) :: loaded)
    else segmentsError f phs loaded

/-- The payload of the program headers `phs`. -/
def ElfPayload.ofSegments (f : List (Fin 256)) (entry : ℕ) (phs : List ProgramHeader) :
    ElfPayload :=
  let loads := phs.filter (·.loads)
  { entry
    exec := (loads.filter (·.isExec)).map (·.toSection f)
    readOnly := (loads.filter fun ph => ph.isExec && ph.isRead || !ph.isExec && !ph.isWrite).map
      (·.toSection f)
    writable := (loads.filter fun ph => !ph.isExec && ph.isWrite).map (·.toSection f) }

/-- **ZisK's reading of an ELF file**: the payload of its bytes, or why it rejects them. -/
def collectElfPayload (f : List (Fin 256)) : Except String ElfPayload :=
  match headerError f with
  | some e => .error e
  | none =>
    match segmentsError f (programHeaders f) [] with
    | some e => .error e
    | none => .ok (ElfPayload.ofSegments f (ElfHeader.read f).entry (programHeaders f))

/-! ## The Transpiler -/

/-- Why `elf2rom` rejects a read-only segment -/
def roError (s : DataSection) : Option String :=
  if s.inRom ∨ (RAM_ADDR ≤ s.addr ∧ s.limit ≤ RAM_ADDR + RAM_SIZE) then none
  else some "Data section is out of ROM and RAM bounds"

/-- Why the entry of a payload is rejected. -/
def entryError (E : ElfPayload) : Option String :=
  if E.entry = 0 then some "The ELF has no entry point"
  else if E.entry % INSTRUCTION_ALIGN ≠ 0 then some "The entry point is not instruction aligned"
  else if ¬E.exec.any (fun s => decide (s.addr ≤ E.entry ∧ E.entry < s.limit)) then
    some "The entry point does not fall within any loaded executable (PF_X) segment"
  else none

/-- Why `elf2rom` rejects a payload. -/
def elf2romError (E : ElfPayload) : Option String :=
  match entryError E with
  | some e => some e
  | none =>
    match E.readOnly.findSome? roError with
    | some e => some e
    | none =>
      if (ElfPayload.mergeRo (E.romSections.map fun s => (s.addr, s.bytes.length))).any
          (fun o => decide (o.1 % 8 ≠ 0)) then
        some "The RO data section is not aligned to 8 bytes"
      else if (ElfPayload.mergeRo (E.romSections.map fun s => (s.addr, s.bytes.length))).any
          (fun o => decide (ROM_ADDR + ROM_SIZE < o.1 + ElfPayload.roundUp32 o.2)) then
        some "The RO data section, padded to 32 bytes, ends past the ROM"
      else if MAX_PROGRAM_ROWS < E.instrs.length + E.dataRows.length then
        some "The program does not fit in the ROM"
      else none

/-- **ZisK's transpiler**: the ZisK program of the bytes of an ELF file. -/
def elf2rom (f : List (Fin 256)) : Except String Program :=
  match collectElfPayload f with
  | .error e => .error e
  | .ok E =>
    match elf2romError E with
    | some e => .error e
    | none => .ok (transpileElf E)

/-! ## What the Transpiler Accepts -/

namespace ProgramHeader

variable {ph : ProgramHeader} {f : List (Fin 256)}

/-- What the checks of a segment before the overlaps give: an executable segment is 4-aligned. -/
lemma errorBefore_eq_none (h : ph.errorBefore = none) (hx : ph.isExec) :
    ph.vaddr % INSTRUCTION_ALIGN = 0 := by
  unfold errorBefore at h
  split_ifs at h with h1 h2 h3
  simpa [hx] using h3

/-- What the checks of a segment after the overlaps give: it is in the file; an executable one is
in the ROM, of whole instructions, without a zero-filled tail, and readable; a writable one is in
the RAM. -/
lemma errorAfter_eq_none (h : ph.errorAfter f = none) :
    ph.filesz ≤ ph.memsz ∧ ph.offset + ph.filesz ≤ f.length ∧
    (ph.isExec → ph.inRom ∧ ph.memsz = ph.filesz ∧ ph.filesz % INSTRUCTION_ALIGN = 0 ∧ ph.isRead) ∧
    (ph.isExec = false → ph.isWrite → ph.inRam) := by
  unfold errorAfter at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 <;>
    first
    | exact ⟨by omega, by omega,
        fun _ => ⟨by simpa using h4, by omega, by omega, by simpa using h7⟩, fun hx => by simp_all⟩
    | exact ⟨by omega, by omega, fun hx => by simp_all, fun _ _ => by simpa using h10⟩
    | exact ⟨by omega, by omega, fun hx => by simp_all, fun _ hw => by simp_all⟩

/-- A segment in the file has its size in memory. -/
lemma toSection_length (h1 : ph.filesz ≤ ph.memsz) (h2 : ph.offset + ph.filesz ≤ f.length) :
    (ph.toSection f).bytes.length = ph.memsz := by
  simp only [toSection, List.length_append, List.length_take, List.length_drop,
    List.length_replicate]
  omega

end ProgramHeader

/-- What the checks of the program headers give when they pass: each loaded segment passes its
checks, none overlaps a range before them, and no two overlap. -/
lemma segmentsError_eq_none {f : List (Fin 256)} :
    ∀ {phs : List ProgramHeader} {loaded : List (ℕ × ℕ)}, segmentsError f phs loaded = none →
      (∀ ph ∈ phs, ph.loads → ph.errorBefore = none ∧ ph.errorAfter f = none) ∧
      (∀ ph ∈ phs, ph.loads → ∀ r ∈ loaded, ph.overlaps r = false) ∧
      (phs.filter (·.loads)).Pairwise ProgramHeader.Apart
  | [], _, _ => by simp
  | ph :: phs, loaded, h => by
    unfold segmentsError at h
    by_cases hl : ph.loads
    · simp only [hl, ↓reduceIte] at h
      rcases hb : ph.errorBefore with _ | e
      · rw [hb] at h
        dsimp only at h
        by_cases hov : loaded.any ph.overlaps
        · simp only [hov, ↓reduceIte] at h
          exact absurd h (Option.some_ne_none _)
        simp only [hov, Bool.false_eq_true, ↓reduceIte] at h
        rcases ha : ph.errorAfter f with _ | e
        · rw [ha] at h
          obtain ⟨A, B, C⟩ := segmentsError_eq_none h
          simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hov
          refine ⟨?_, ?_, ?_⟩
          · intro ph' hph' hl'
            rcases List.mem_cons.1 hph' with rfl | hph'
            · exact ⟨hb, ha⟩
            · exact A ph' hph' hl'
          · intro ph' hph' hl' r hr
            rcases List.mem_cons.1 hph' with rfl | hph'
            · exact hov r hr
            · exact B ph' hph' hl' r (List.mem_cons_of_mem _ hr)
          · rw [List.filter_cons_of_pos hl, List.pairwise_cons]
            refine ⟨fun b hb' => ?_, C⟩
            obtain ⟨hbm, hbl⟩ := List.mem_filter.1 hb'
            have := B b hbm hbl _ List.mem_cons_self
            simp only [ProgramHeader.overlaps, decide_eq_false_iff_not, not_and, not_lt] at this
            unfold ProgramHeader.Apart
            by_cases hlt : b.vaddr < ph.limit
            · exact .inr (this hlt)
            · exact .inl (by omega)
        · rw [ha] at h
          exact absurd h (by simp)
      · rw [hb] at h
        exact absurd h (by simp)
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨A, B, C⟩ := segmentsError_eq_none h
      refine ⟨fun ph' hph' hl' => ?_, fun ph' hph' hl' => ?_, ?_⟩
      · rcases List.mem_cons.1 hph' with rfl | hph'
        · exact absurd hl' hl
        · exact A ph' hph' hl'
      · rcases List.mem_cons.1 hph' with rfl | hph'
        · exact absurd hl' hl
        · exact B ph' hph' hl'
      · rwa [List.filter_cons_of_neg hl]

/-- What reading a file gives when it accepts it: the payload of its program headers, which pass
their checks. -/
lemma collectElfPayload_ok {f : List (Fin 256)} {E : ElfPayload} (h : collectElfPayload f = .ok E) :
    ∃ phs, segmentsError f phs [] = none ∧ E = ElfPayload.ofSegments f (ElfHeader.read f).entry phs
    := by
  unfold collectElfPayload at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · exact ⟨_, by assumption, (Except.ok.inj h).symm⟩

/-- What `elf2rom`'s checks give: a read-only segment not in the ROM is in the RAM ZisK reserves. -/
lemma roError_eq_none {s : DataSection} (h : roError s = none) :
    s.inRom = false → RAM_ADDR ≤ s.addr ∧ s.limit ≤ RAM_ADDR + RAM_SIZE := by
  unfold roError at h
  split_ifs at h with h1
  intro hr
  simpa [hr] using h1

/-- What the checks of the entry give: it is an instruction-aligned address of an executable
segment. -/
lemma entryError_eq_none {E : ElfPayload} (h : entryError E = none) :
    E.entry % INSTRUCTION_ALIGN = 0 ∧ ∃ s ∈ E.exec, s.addr ≤ E.entry ∧ E.entry < s.limit := by
  unfold entryError at h
  split_ifs at h with h1 h2 h3
  simp only [List.any_eq_true, decide_eq_true_eq] at h3
  exact ⟨by omega, by simpa [List.any_eq_true] using h3⟩

/-- What `elf2rom`'s checks give: the entry is a 4-aligned address of an executable segment, the
read-only segments are where they may be, the merged ones of the ROM are 8-aligned and end in it
once padded, and the program fits in the ROM. -/
lemma elf2romError_eq_none {E : ElfPayload} (h : elf2romError E = none) :
    E.entry % INSTRUCTION_ALIGN = 0 ∧ (∃ s ∈ E.exec, s.addr ≤ E.entry ∧ E.entry < s.limit) ∧
    (∀ s ∈ E.readOnly, roError s = none) ∧
    (∀ o ∈ ElfPayload.mergeRo (E.romSections.map fun s => (s.addr, s.bytes.length)),
      o.1 % 8 = 0 ∧ o.1 + ElfPayload.roundUp32 o.2 ≤ ROM_ADDR + ROM_SIZE) ∧
    E.Fits := by
  unfold elf2romError at h
  rcases he : entryError E with _ | e
  · rcases hro : E.readOnly.findSome? roError with _ | e
    · simp only [he, hro] at h
      split_ifs at h with h4 h5 h6
      simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, not_not,
        not_lt] at h4 h5
      exact ⟨(entryError_eq_none he).1, (entryError_eq_none he).2,
        List.findSome?_eq_none_iff.1 hro, fun o ho => ⟨h4 o ho, h5 o ho⟩,
        by unfold ElfPayload.Fits; omega⟩
    · simp only [he, hro] at h
      exact absurd h (Option.some_ne_none _)
  · simp only [he] at h
    exact absurd h (Option.some_ne_none _)

/-- The payload of program headers that pass their checks and `elf2rom`'s is one the proof
covers, and its program fits in the ROM. -/
lemma ofSegments_wellFormed {f : List (Fin 256)} {entry : ℕ} {phs : List ProgramHeader}
    (hseg : segmentsError f phs [] = none)
    (herr : elf2romError (ElfPayload.ofSegments f entry phs) = none) :
    (ElfPayload.ofSegments f entry phs).WellFormed ∧ (ElfPayload.ofSegments f entry phs).Fits := by
  obtain ⟨A, -, C⟩ := segmentsError_eq_none hseg
  obtain ⟨he4, ⟨s0, hs0, hs0e⟩, hro, hal, hfit⟩ := elf2romError_eq_none herr
  -- every loaded segment is in the file, at its size in memory
  have hld : ∀ ph ∈ phs.filter (·.loads), ph.errorBefore = none ∧ ph.errorAfter f = none :=
    fun ph hph => A ph (List.mem_filter.1 hph).1 (List.mem_filter.1 hph).2
  have hlen : ∀ ph ∈ phs.filter (·.loads), (ph.toSection f).bytes.length = ph.memsz := fun ph hph =>
    have := ProgramHeader.errorAfter_eq_none (hld ph hph).2
    ProgramHeader.toSection_length this.1 this.2.1
  have hlim : ∀ ph ∈ phs.filter (·.loads), (ph.toSection f).limit = ph.limit := fun ph hph => by
    unfold DataSection.limit ProgramHeader.limit
    rw [hlen ph hph]
    rfl
  -- an executable segment
  have hex : ∀ s ∈ (ElfPayload.ofSegments f entry phs).exec, ∃ ph ∈ phs.filter (·.loads),
      ph.isExec ∧ ph.isRead ∧ s = ph.toSection f ∧ ROM_ADDR ≤ s.addr ∧
        s.limit ≤ ROM_ADDR + ROM_SIZE ∧ s.addr % 4 = 0 ∧ s.bytes.length % 4 = 0 := by
    intro s hs
    simp only [ElfPayload.ofSegments, List.mem_map, List.mem_filter] at hs
    obtain ⟨ph, ⟨⟨hph, hl⟩, hx⟩, rfl⟩ := hs
    have hm : ph ∈ phs.filter (·.loads) := List.mem_filter.2 ⟨hph, hl⟩
    have hb := ProgramHeader.errorBefore_eq_none (hld ph hm).1 hx
    obtain ⟨-, -, hxa, -⟩ := ProgramHeader.errorAfter_eq_none (hld ph hm).2
    obtain ⟨hrom, hms, hfs, hr⟩ := hxa hx
    have hlm := hlim ph hm
    have hln := hlen ph hm
    simp only [ProgramHeader.inRom, decide_eq_true_eq] at hrom
    unfold INSTRUCTION_ALIGN at hb hfs
    refine ⟨ph, hm, hx, hr, rfl, hrom.1, by rw [hlm]; exact hrom.2, hb, by rw [hln]; omega⟩
  refine ⟨⟨fun s hs => ?_, ?_, fun s hs => ?_, fun s hs => ?_, ?_, hal,
    fun s hs => ?_, ?_⟩, hfit⟩
  -- `exec`
  · obtain ⟨-, -, -, -, -, h1, h2, h3, h4⟩ := hex s hs
    exact ⟨h1, h2, h3, h4⟩
  -- `exec_disjoint`
  · simp only [ElfPayload.ofSegments, List.pairwise_map]
    refine (C.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab => ?_
    unfold DataSection.Disjoint
    rw [hlim a (List.mem_of_mem_filter ha), hlim b (List.mem_of_mem_filter hb)]
    exact hab
  -- `readable`
  · obtain ⟨ph, hm, hx, hr, rfl, -⟩ := hex s hs
    simp only [ElfPayload.ofSegments, List.mem_map, List.mem_filter]
    exact ⟨ph, ⟨List.mem_filter.1 hm, by simp [hx, hr]⟩, rfl⟩
  -- `nonempty`
  · simp only [ElfPayload.ofSegments, List.mem_append, List.mem_map, List.mem_filter] at hs
    obtain ⟨ph, ⟨hm, -⟩, rfl⟩ | ⟨ph, ⟨hm, -⟩, rfl⟩ := hs <;>
    · replace hm := List.mem_filter.2 hm
      rw [hlen ph hm]
      have := (List.mem_filter.1 hm).2
      have h1 := (ProgramHeader.errorAfter_eq_none (hld ph hm).2).1
      simp only [ProgramHeader.loads, decide_eq_true_eq] at this
      omega
  -- `disjoint`
  · simp only [ElfPayload.ofSegments, ← List.map_append, List.pairwise_map]
    have : Std.Symm ProgramHeader.Apart := ⟨fun _ _ h => h.symm⟩
    refine List.Pairwise.imp_of_mem (R := ProgramHeader.Apart) (fun {a b} ha hb hab => ?_) ?_
    · unfold DataSection.Disjoint
      rw [hlim a ((List.mem_append.1 ha).elim List.mem_of_mem_filter List.mem_of_mem_filter),
        hlim b ((List.mem_append.1 hb).elim List.mem_of_mem_filter List.mem_of_mem_filter)]
      exact hab
    · refine List.pairwise_append.2 ⟨C.sublist List.filter_sublist,
        C.sublist List.filter_sublist, fun a ha b hb => ?_⟩
      refine C.forall (List.mem_of_mem_filter ha) (List.mem_of_mem_filter hb) ?_
      rintro rfl
      have h1 := (List.mem_filter.1 ha).2
      have h2 := (List.mem_filter.1 hb).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h1 h2
      rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp_all
  -- `ram`
  · have hsz : RAM_SIZE ≤ RAM_WINDOW_SIZE := by unfold RAM_SIZE RAM_WINDOW_SIZE; norm_num
    simp only [ElfPayload.ramSections, List.mem_append, List.mem_filter, Bool.not_eq_true'] at hs
    rcases hs with ⟨hs, hr⟩ | hs
    · have := roError_eq_none (hro s hs) hr
      omega
    · simp only [ElfPayload.ofSegments, List.mem_map, List.mem_filter, Bool.and_eq_true,
        Bool.not_eq_true'] at hs
      obtain ⟨ph, ⟨⟨hph, hl⟩, hx, hw⟩, rfl⟩ := hs
      have hm : ph ∈ phs.filter (·.loads) := List.mem_filter.2 ⟨hph, hl⟩
      have := (ProgramHeader.errorAfter_eq_none (hld ph hm).2).2.2.2 hx hw
      simp only [ProgramHeader.inRam, decide_eq_true_eq] at this
      rw [hlim ph hm]
      exact ⟨this.1, by omega⟩
  -- `entry`: the word at the entry
  · obtain ⟨-, -, -, -, -, -, -, h3, h4⟩ := hex s0 hs0
    have hentry : (ElfPayload.ofSegments f entry phs).entry = entry := rfl
    rw [hentry] at he4 hs0e
    unfold INSTRUCTION_ALIGN at he4
    unfold DataSection.limit at hs0e
    have hmem : (entry, loadN s0.byte (4 * ((entry - s0.addr) / 4)) 4) ∈
        (ElfPayload.ofSegments f entry phs).codeWords := by
      refine ElfPayload.mem_codeWords.2 ⟨s0, hs0, (entry - s0.addr) / 4, ?_, ?_, rfl⟩
      · omega
      · omega
    have : ((ElfPayload.ofSegments f entry phs).codeWords.find?
        (fun x => decide (x.1 = (ElfPayload.ofSegments f entry phs).entry))).isSome :=
      List.find?_isSome.2 ⟨_, hmem, by simp [ElfPayload.ofSegments]⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
    exact ⟨x.2, by simp only [ElfPayload.code, hx, Option.map_some]⟩

/-- **What ZisK's transpiler accepts, the proof covers.** If `elf2rom` accepts an ELF file, the
payload it reads of it is one the proof covers (`ElfPayload.WellFormed`), its program fits in the
ROM, and the program `elf2rom` returns is the one `transpileElf` builds of it. -/
theorem elf2rom_ok {f : List (Fin 256)} {prog : Program} (h : elf2rom f = .ok prog) :
    ∃ E, collectElfPayload f = .ok E ∧ ∃ _ : E.WellFormed, E.Fits ∧ prog = transpileElf E := by
  unfold elf2rom at h
  split at h
  · exact absurd h (by simp)
  · rename_i E hE
    split at h
    · exact absurd h (by simp)
    · rename_i herr
      obtain ⟨phs, hseg, rfl⟩ := collectElfPayload_ok hE
      obtain ⟨hwf, hfit⟩ := ofSegments_wellFormed hseg herr
      exact ⟨_, hE, hwf, hfit, (Except.ok.inj h).symm⟩

/-- The program of an ELF file ZisK's transpiler accepts is valid. -/
theorem elf2rom_valid {f : List (Fin 256)} {prog : Program} (h : elf2rom f = .ok prog) :
    prog.Valid := by
  obtain ⟨E, -, hE, hfit, rfl⟩ := elf2rom_ok h
  exact transpileElf_valid hE hfit

end Zisk.RiscV

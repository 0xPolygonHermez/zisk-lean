# ZisK's AIRs

The tables an accepted proof fills in, each a transcription of ZisK's PIL, with the proof of what
it establishes. Each AIR is proved sound alone, against the meaning of its buses;
[`Zisk/System.lean`](../System.lean) puts them together (`ziskSystem`), and
[`Zisk/Correct.lean`](../Correct.lean) concludes that the [ZisK machine](../ISA/README.md) ran the
program.

## How The AIRs Fit Together

Main runs the program, one instruction per row. It proves little by itself: it takes from the other
AIRs, over the buses, the instruction, the result of its operation, and the words it loads and
stores.

```mermaid
flowchart LR
  subgraph ops [Operations]
    BinaryAdd
    Binary
    BinaryExtension
    Arith
  end
  subgraph mems [Memories]
    Mem["Mem (RAM)"]
    InputData
    RomData
  end
  subgraph relays [Relays]
    MemAlignByte
    MemAlign
  end

  BinaryTable -.-> Binary
  BinaryExtensionTable -.-> BinaryExtension
  ArithTables["ArithTable<br>ArithRangeTable"] -.-> Arith
  MemAlignRom -.-> MemAlign

  Binary -- "remainder checks" --> Arith
  ops -- operations --> Main
  ROM -- instructions --> Main
  ROM -- "initial data" --> Mem
  ROM -- "initial data" --> RomData
  mems -- "aligned words" --> Main
  mems -- "aligned words" --> relays
  relays -- "other accesses" --> Main
```

The buses get their meaning in two ways:

- **By a predicate.** An operation message promises a correct result, a ROM message an instruction of the program, a table's message a row of the table. The AIR that pushes proves it, and the one that pulls may use it. As Arith both pulls and pushes operations, a *rank* keeps this from being circular: multiplications and divisions are above every other operation.
- **By counting.** The memory and continuation buses are *counted*: they carry no predicate, and what the proof uses is that the messages pushed are the messages pulled. That chains the segments of Main and of each memory, chains the accesses to each register, and resolves each access of Main, through the relays, to words the memories hold.

## AIR by AIR

Checking an AIR against ZisK's is a comparison. The table below lists each AIR, what it proves, its Lean counterpart, and its PIL file.

| AIR | What it proves | Lean | PIL |
|---|---|---|---|
| Range tables | a value is in a range, or a pair in two | `rangeTableAir`, `dualRangeAir` | quoted in [`RangeTable.lean`](../../PilLean/Std/RangeTable.lean), [`DualRange.lean`](DualRange.lean) |
| ROM | the program's instructions, and its data | `romAir` | quoted in [`Rom.lean`](Rom.lean) |
| BinaryAdd | 64-bit additions | `binaryAddAir` | [`binary_add.pil`](Binary/pil/binary_add.pil) |
| Binary | additions, subtractions, comparisons and bitwise operations, 64-bit and 32-bit | `binaryAir`, `binaryTableAir` | [`binary.pil`](Binary/pil/binary.pil), [`binary_table.pil`](Binary/pil/binary_table.pil) |
| BinaryExtension | shifts, rotations, sign extensions and bit manipulation | `binaryExtensionAir`, `binaryExtensionTableAir` | [`binary_extension.pil`](Binary/pil/binary_extension.pil), [`binary_extension_table.pil`](Binary/pil/binary_extension_table.pil) |
| Arith | multiplications and divisions | `arithAir`, `arithTableAir`, `arithRangeTableAir` | [`Arith/pil/`](Arith/pil) |
| Main | each row is one step of the machine | `mainAir` | quoted in [`Main.lean`](Main.lean) |
| Mem | the accesses to the RAM, as a log | `memAir` | [`mem.pil`](Mem/pil/mem.pil) |
| InputData | the reads of the input | `inputDataAir` | [`input_data.pil`](Mem/pil/input_data.pil) |
| RomData | the reads of the read-only data | `romDataAir` | [`rom_data.pil`](Mem/pil/rom_data.pil) |
| MemAlignByte | accesses of one byte | `memAlignByteAir` | [`mem_align_byte.pil`](Mem/pil/mem_align_byte.pil) |
| MemAlign | accesses of 1, 2, 4 or 8 bytes, at any byte | `memAlignAir`, `memAlignRomAir` | [`mem_align.pil`](Mem/pil/mem_align.pil), [`mem_align_rom.pil`](Mem/pil/mem_align_rom.pil) |

The tables' fixed columns are Lean functions written from ZisK's generators, so they are part of
the comparison too.

## Where They Differ from ZisK's

**Variants**: the constraints are not ZisK's.

| AIR | ZisK | Here |
|---|---|---|
| Mem, RomData, MemAlignByte | padding rows reach the bus, and terms of multiplicity `padding_size` cancel them | a column turns the bus terms of padding rows off, since a counted bus takes only the multiplicities 0, 1 and -1 |
| Mem | a read may share its step with the access before it | every access has a strictly later step |
| Main | the registers are flushed every `2²²` steps, four times per segment | they are flushed once, at the end of the segment |
| Main | a register access and a memory access share one bus term | they are two terms, with the same messages |

**Restrictions**: a part of ZisK's AIR is left out.

| AIR | Left out |
|---|---|
| Main, Binary, BinaryAdd, BinaryExtension, Mem, RomData | lanes: here every row holds one instruction, operation or access |
| Main | precompiles |
| BinaryAdd | additions with a shift (`SH3ADD`), which Binary proves instead |
| Mem | the dual mode, a second read in the same row |
| InputData, RomData | the flags that turn them off: here they are always on |
| InputData | the `continuous_addresses` option |
| ROM | the `stack_enabled` columns |

**Presentation**: the same content, written differently.

| AIR | Difference |
|---|---|
| BinaryTable, BinaryExtensionTable | the same rows, in another order |
| ArithTable | the rows are listed, not generated; they were checked against ZisK's generator outside Lean |
| ArithRangeTable | its lookup has the selector fixed to 1, as Arith calls it |
| MemAlignRom | its size is fixed to `2⁸`, the least ZisK allows |
| ROM | ZisK's custom-commit columns are the model's cached columns |

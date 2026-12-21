// Diagrams for the RISC-V talk. Styling lives here, content in the section files.
#import "@preview/fletcher:0.5.8" as fletcher: diagram, edge, node
#import "../template.typ": palette

// A box: a program, a file, a proof
#let box-node(pos, label, name: none, tint: palette.accent) = node(
  pos,
  label,
  name: name,
  fill: tint.transparentize(88%),
  stroke: 0.8pt + tint,
  corner-radius: 4pt,
  inset: 7pt,
)

// A state of a machine, drawn as a small circle with its name
#let state-node(pos, label, name: none, tint: palette.accent) = node(
  pos,
  text(size: 0.85em, label),
  name: name,
  shape: circle,
  fill: tint.transparentize(85%),
  stroke: 0.8pt + tint,
  inset: 4pt,
)

// A step of a machine
#let step-edge(..args, tint: palette.accent) = edge(..args, "-|>", stroke: 0.9pt + tint)

// Two states related to each other
#let related-edge(..args) = edge(
  ..args,
  "-",
  stroke: (paint: palette.muted-ink, thickness: 0.7pt, dash: "dashed"),
)

// What a theorem covers, drawn as a bar under the pipeline
#let span-edge(..args, tint: palette.gold) = edge(..args, "|-|", stroke: 1pt + tint)

// From the user's program to a verified proof, and what each theorem relates
#let pipeline = {
  set text(size: 0.8em)
  diagram(
    spacing: (19mm, 9mm),
    box-node((0, 0), [Rust program], name: <rust>, tint: palette.muted-ink),
    box-node((1, 0), [*ELF file* \ RISC-V code], name: <elf>),
    box-node((2, 0), [*ZisK program* \ the ROM], name: <rom>),
    box-node((3, 0), [proof], name: <proof>, tint: palette.muted-ink),
    box-node((4, 0), [verifier \ accepts], name: <ok>, tint: palette.gold),
    step-edge(<rust>, <elf>, text(size: 0.85em)[compiler], tint: palette.muted-ink),
    step-edge(<elf>, <rom>, text(size: 0.85em)[`elf2rom`]),
    step-edge(<rom>, <proof>, text(size: 0.85em)[prover], tint: palette.muted-ink),
    step-edge(<proof>, <ok>, text(size: 0.85em)[verifier], tint: palette.muted-ink),
    span-edge((2, 0.75), (4, 0.75), text(size: 0.9em)[Theorem 1: a run of *ZisK's machine*], label-side: right),
    span-edge(
      (1, 1.45),
      (4, 1.45),
      text(size: 0.9em)[Theorems 1 and 2: a run of *the RISC-V program*],
      label-side: right,
      tint: palette.accent,
    ),
  )
}

// The simulation: RISC-V's run above, ZisK's below, related states joined. The BIOS runs before
// and after the program; one RISC-V step (a `.uw` operation) takes two ZisK steps.
#let ladder = {
  set text(size: 0.78em)
  let zisk = palette.gold
  diagram(
    spacing: (17mm, 15mm),
    // RISC-V
    node((-1.2, 0), text(fill: palette.accent, weight: "semibold")[RISC-V]),
    state-node((1, 0), $s_0$, name: <s0>),
    state-node((2, 0), $s_1$, name: <s1>),
    state-node((4, 0), $s_2$, name: <s2>),
    state-node((5, 0), $s_3$, name: <s3>),
    step-edge(<s0>, <s1>, text(size: 0.9em)[`add`]),
    step-edge(<s1>, <s2>, text(size: 0.9em)[`add.uw`]),
    step-edge(<s2>, <s3>, text(size: 0.9em)[`ecall`: exit 0]),
    // ZisK
    node((-1.2, 1), text(fill: zisk, weight: "semibold")[ZisK]),
    state-node((-0.2, 1), $z_0$, name: <z0>, tint: zisk),
    state-node((1, 1), $z_t$, name: <zt>, tint: zisk),
    state-node((2, 1), $z_(t+1)$, name: <z1>, tint: zisk),
    state-node((3, 1), $z_(t+2)$, name: <z2>, tint: zisk),
    state-node((4, 1), $z_(t+3)$, name: <z3>, tint: zisk),
    state-node((5, 1), $z_(t+4)$, name: <z4>, tint: zisk),
    box-node((6.8, 1), text(size: 0.9em)[`END_PC_ADDR`], name: <end>, tint: zisk),
    step-edge(<z0>, <zt>, text(size: 0.9em)[BIOS], label-side: right, tint: zisk),
    step-edge(<zt>, <z1>, tint: zisk),
    step-edge(<z1>, <z2>, text(size: 0.9em)[`AND`], label-side: right, tint: zisk),
    step-edge(<z2>, <z3>, text(size: 0.9em)[`ADD`], label-side: right, tint: zisk),
    step-edge(<z3>, <z4>, tint: zisk),
    step-edge(<z4>, <end>, text(size: 0.9em)[BIOS: publish], label-side: right, tint: zisk),
    // related states
    related-edge(<s0>, <zt>),
    related-edge(<s1>, <z1>),
    related-edge(<s2>, <z3>),
    related-edge(<s3>, <z4>),
  )
}

// One instruction: the RISC-V step and ZisK's, and the relation before and after
#let square = {
  set text(size: 0.8em)
  let zisk = palette.gold
  diagram(
    spacing: (80mm, 20mm),
    state-node((0, 0), $s$, name: <s>),
    state-node((1, 0), $s'$, name: <s1>),
    state-node((0, 1), $z_t$, name: <z>, tint: zisk),
    state-node((1, 1), $z_(t+1)$, name: <z1>, tint: zisk),
    step-edge(<s>, <s1>, [Sail: fetch, *decode*, *execute*]),
    step-edge(<z>, <z1>, [ZisK: the *translated* instruction], label-side: right, tint: zisk),
    related-edge(<s>, <z>, [`Related`], label-side: right),
    related-edge(<s1>, <z1>, [`Related`], label-side: left),
  )
}

// From the bytes of an ELF file to the ZisK program, and the RISC-V program it is the
// transpilation of
#let elf-flow = {
  set text(size: 0.78em)
  diagram(
    spacing: (30mm, 16mm),
    box-node((0, 0), [file bytes \ `List (Fin 256)`], name: <bytes>, tint: palette.muted-ink),
    box-node((1, 0), [`ElfPayload` \ entry, segments], name: <payload>),
    box-node((2.2, 0), [ZisK `Program`], name: <prog>, tint: palette.gold),
    box-node((1, 1), [`RvProgram`], name: <rv>),
    step-edge(<bytes>, <payload>, [`collectElfPayload`]),
    step-edge(<payload>, <prog>, [checks, `transpileElf`]),
    step-edge(<payload>, <rv>, [`toRv`], label-side: left),
    edge(
      <rv>,
      <prog>,
      "-|>",
      stroke: (paint: palette.gold, thickness: 0.9pt, dash: "dashed"),
      [`Translates`],
      label-side: right,
    ),
  )
}

// ZisK's machine in the middle: what the AIRs prove of it, and what the simulation proves of it
#let pivot = {
  set text(size: 0.85em)
  diagram(
    spacing: (38mm, 10mm),
    box-node(
      (0, 0),
      [*An accepted proof* \ #text(size: 0.85em)[constraints, balance]],
      name: <proof>,
      tint: palette.muted-ink,
    ),
    box-node((1, 0), [*A run of* \ *ZisK's machine*], name: <zisk>, tint: palette.gold),
    box-node((2, 0), [*A run of the* \ *RISC-V program*], name: <rv>),
    step-edge(<proof>, <zisk>, [Theorem 1], tint: palette.gold),
    step-edge(<zisk>, <rv>, [Theorem 2]),
    node((0.5, 0.35), text(size: 0.85em, fill: palette.muted-ink)[the AIRs]),
    node((1.5, 0.35), text(size: 0.85em, fill: palette.muted-ink)[the simulation]),
  )
}

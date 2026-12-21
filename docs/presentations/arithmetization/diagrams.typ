// Diagrams for the pil-lean talk. Styling lives here, content in slides.typ.
#import "@preview/fletcher:0.5.8" as fletcher: diagram, edge, node
#import "../template.typ": palette

// An AIR box
#let air-node(pos, label, name: none, tint: palette.accent) = node(
  pos,
  label,
  name: name,
  fill: tint.transparentize(88%),
  stroke: 0.8pt + tint,
  corner-radius: 4pt,
  inset: 7pt,
)

// A bus, drawn as a rounded pill
#let bus-node(pos, label, name: none) = node(
  pos,
  text(size: 0.8em, fill: palette.gold, weight: "semibold", label),
  name: name,
  fill: palette.light-gold,
  stroke: (paint: palette.gold, thickness: 0.7pt, dash: "dashed"),
  corner-radius: 9pt,
  inset: 5pt,
)

// A bus with no predicate: what it means comes from counting its messages, over the whole system
#let counted-node(pos, label, name: none) = node(
  pos,
  text(size: 0.8em, fill: palette.muted-ink, weight: "semibold", label),
  name: name,
  fill: palette.corollary-bg,
  stroke: (paint: palette.muted-ink, thickness: 0.7pt, dash: "dashed"),
  corner-radius: 9pt,
  inset: 5pt,
)

// A global term (part of the proof as a whole, not of an AIR)
#let global-node(pos, label, name: none) = node(
  pos,
  text(size: 0.8em, label),
  name: name,
  fill: palette.corollary-bg,
  stroke: (paint: palette.muted-ink, thickness: 0.6pt, dash: "dotted"),
  corner-radius: 3pt,
  inset: 5pt,
)

#let push-edge(..args) = edge(..args, "-|>", stroke: 0.9pt + palette.accent)
#let pull-edge(..args) = edge(..args, "<|-", stroke: (paint: palette.gold, thickness: 0.9pt))
#let bad-edge(..args) = edge(..args, "-|>", stroke: (paint: red.darken(20%), thickness: 0.9pt, dash: "dashed"))

// Push/pull through a bus
#let bus-flow = diagram(
  spacing: (52mm, 8mm),
  label-sep: 6pt,
  air-node((0, 0), [*Provider AIR* \ #text(size: 0.8em)[`proves` (push)]], name: <p>),
  bus-node((1, 0), [bus $b$, meaning $P_b$], name: <b>),
  air-node((2, 0), [*Consumer AIR* \ #text(size: 0.8em)[`assumes` (pull)]], name: <c>, tint: palette.gold),
  push-edge(<p>, <b>, text(size: 0.75em)[must *establish* $P_b (v)$], label-side: right),
  edge(
    <b>,
    <c>,
    "-|>",
    stroke: (paint: palette.gold, thickness: 0.9pt),
    text(size: 0.75em)[may *assume* $P_b (v)$],
    label-side: right,
  ),
)

// The circularity problem: a liar that amplifies a guarantee it never had, and a consumer that
// believes it
#let circular = diagram(
  spacing: (16mm, 7mm),
  air-node(
    (0, 0),
    [*Liar AIR* \ #text(size: 0.8em)[pull $[x]$, push $[x] times "mul"$]],
    name: <l>,
    tint: red.darken(20%),
  ),
  bus-node((1.6, 0), [bus: $P(x) =$ "$x$ is prime"], name: <b>),
  air-node((1.6, 1.65), [*Consumer AIR* \ #text(size: 0.8em)[pull $[y]$]], name: <c>, tint: palette.gold),
  edge(<l>, <b>, "-|>", bend: 30deg, stroke: 0.9pt + red.darken(20%), text(size: 0.72em)[push $[x]$: needs $P(x)$]),
  edge(<b>, <l>, "-|>", bend: 30deg, stroke: 0.9pt + red.darken(20%), text(size: 0.72em)[pull $[x]$: gets $P(x)$], label-pos: 0.7),
  edge(
    <b>,
    <c>,
    "-|>",
    stroke: (paint: palette.gold, thickness: 0.9pt),
    text(size: 0.72em)[pull $[y]$: gets $P(y)$],
    label-side: left,
  ),
)

// The ZisK example system, left to right: providers, their buses, operators, the operation bus,
// Main and its continuation bus; below Main, the memory bus, Mem and Mem's continuation bus.
#let zisk-system = {
  set text(size: 0.7em)
  let pull = (paint: palette.gold, thickness: 0.9pt)
  diagram(
    spacing: (7mm, 4.5mm),
    // providers
    air-node((0, 0), [RangeTables \ #text(size: 0.85em)[16-bit, 22-bit, segments]], name: <rt>),
    air-node((0, 1), [BinaryTable \ #text(size: 0.85em)[bytes: xor, and, ltu, lt, eq]], name: <bt>),
    air-node((0, 2), [Rom \ #text(size: 0.85em)[the program]], name: <rom>),
    // their buses
    bus-node((1, 0), [range], name: <brange>),
    bus-node((1, 1), [binary table], name: <bbt>),
    bus-node((1, 2), [rom], name: <brom>),
    // operators
    air-node((2, 0), [BinaryAdd \ #text(size: 0.85em)[add]], name: <badd>),
    air-node((2, 1), [Binary \ #text(size: 0.85em)[xor, and, ltu, lt, eq]], name: <bin>),
    bus-node((3, 0.5), [operation], name: <bop>),
    global-node((3, -0.75), [global pushes \ $["PUBOUT", i, 0, "out"_i]$], name: <gpub>),
    // main and its continuations
    air-node((4, 1), [*Main* \ #text(size: 0.85em)[one instruction per row]], name: <main>, tint: palette.gold),
    counted-node((5, 1), [main \ continuation], name: <bcont>),
    global-node((6, 0.2), [global push \ $[0, 0, "BOOT", 0, 0]$], name: <gin>),
    global-node((6, 1.8), [global pull \ $[0, 1, "END", 0, 0]$], name: <gout>),
    // memory
    counted-node((4, 2.3), [memory], name: <bmem>),
    air-node((4, 3.5), [*Mem* \ #text(size: 0.85em)[sorted log of accesses]], name: <mem>),
    counted-node((5, 3.5), [memory \ continuation], name: <bmc>),
    global-node((6, 3.5), [global push \ $[0, 1, 0, 0, 0, 0]$], name: <gms>),
    // edges
    push-edge(<rt>, <brange>),
    push-edge(<bt>, <bbt>),
    push-edge(<rom>, <brom>),
    pull-edge(<badd>, <brange>),
    pull-edge(<bin>, <bbt>),
    push-edge(<badd>, <bop>),
    push-edge(<bin>, <bop>),
    push-edge(<gpub>, <bop>),
    pull-edge(<main>, <bop>),
    edge(<brange>, (1, -1.35), (4, -1.35), <main>, "-|>", stroke: pull),
    edge(<brange>, (1.5, 0), (1.5, 3.5), <mem>, "-|>", stroke: pull),
    edge(<brom>, (3.5, 2), (3.5, 1.2), <main>, "-|>", stroke: pull),
    edge(<main>, <bcont>, "<|-|>", stroke: pull),
    edge(<gin>, (5, 0.2), <bcont>, "-|>", stroke: 0.9pt + palette.accent),
    edge(<bcont>, (5, 1.8), <gout>, "-|>", stroke: pull),
    push-edge(<mem>, <bmem>),
    edge(<bmem>, <main>, "-|>", stroke: pull),
    edge(<mem>, <bmc>, "<|-|>", stroke: pull),
    push-edge(<gms>, <bmc>),
  )
}

// A box with a title, for the pivot diagram
#let box-node(pos, label, name: none, tint: palette.accent) = node(
  pos,
  label,
  name: name,
  fill: tint.transparentize(88%),
  stroke: 0.8pt + tint,
  corner-radius: 4pt,
  inset: 7pt,
)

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
    box-node((2, 0), [*A run of the* \ *RISC-V program*], name: <rv>, tint: palette.muted-ink),
    edge(<proof>, <zisk>, [Theorem 1], "-|>", stroke: 0.9pt + palette.gold),
    edge(<zisk>, <rv>, [Theorem 2], "-|>", stroke: (paint: palette.muted-ink, thickness: 0.9pt, dash: "dashed")),
    node((0.5, 0.75), text(size: 0.85em, fill: palette.muted-ink)[this talk: the AIRs]),
    node((1.5, 0.75), text(size: 0.85em, fill: palette.muted-ink)[the simulation, proved separately]),
  )
}

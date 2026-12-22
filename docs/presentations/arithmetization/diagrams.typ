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

// The ZisK system: the tables, the operations and the ROM give Main what it needs through buses with
// a predicate; the memories and the relays through the memory bus, which is counted.
#let zisk-system = {
  set text(size: 0.7em)
  let pull = (paint: palette.gold, thickness: 0.9pt)
  let sub(body) = text(size: 0.85em, body)
  diagram(
    spacing: (9mm, 5mm),
    // tables, operations, and their buses
    air-node((0, 0), [Tables \ #sub[binary, extension, arith]], name: <tables>),
    bus-node((1, 0), [table buses], name: <btab>),
    air-node((2, 0), [BinaryAdd, Binary, \ BinaryExtension, Arith], name: <ops>),
    bus-node((3, 0), [operation], name: <bop>),
    global-node((3, -1.1), [public outputs \ $["PUBOUT", i, 0, "out"_i, "out"_i]$], name: <gpub>),
    // the ROM
    air-node((2, 1.3), [ROM \ #sub[instructions, data]], name: <rom>),
    bus-node((3, 1.3), [rom], name: <brom>),
    // Main and its continuations
    air-node((4, 0), [*Main* \ #sub[one instruction per row]], name: <main>, tint: palette.gold),
    counted-node((5, 0), [main \ continuation], name: <bcont>),
    global-node((5, -1.1), [start at `BOOT_ADDR`], name: <gin>),
    global-node((5, 1.1), [end at `END_PC_ADDR`], name: <gout>),
    // memory
    counted-node((4, 2.7), [memory], name: <bmem>),
    air-node((2, 2.7), [Mem, InputData, RomData \ #sub[aligned words]], name: <mems>),
    counted-node((1, 2.7), [memory \ continuations], name: <bmc>),
    global-node((0, 2.7), [start of each \ memory], name: <gms>),
    air-node((5, 2.7), [MemAlign, \ MemAlignByte \ #sub[relays]], name: <relays>),
    global-node((4, 3.9), [registers start at 0], name: <greg>),
    // edges
    push-edge(<tables>, <btab>),
    edge(<btab>, <ops>, "-|>", stroke: pull),
    push-edge(<ops>, <bop>, shift: 3pt),
    edge(<bop>, <ops>, "-|>", stroke: pull, shift: 3pt),
    push-edge(<gpub>, <bop>),
    edge(<bop>, <main>, "-|>", stroke: pull),
    push-edge(<rom>, <brom>),
    edge(<brom>, <main>, "-|>", stroke: pull),
    edge(<main>, <bcont>, "<|-|>", stroke: pull),
    push-edge(<gin>, <bcont>),
    edge(<bcont>, <gout>, "-|>", stroke: pull),
    push-edge(<mems>, <bmem>),
    edge(<bmem>, <main>, "<|-|>", stroke: pull),
    edge(<bmem>, <rom>, "-|>", stroke: pull),
    edge(<bmem>, <relays>, "<|-|>", stroke: pull),
    edge(<mems>, <bmc>, "<|-|>", stroke: pull),
    push-edge(<gms>, <bmc>),
    edge(<bmem>, <greg>, "-|>", stroke: pull),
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

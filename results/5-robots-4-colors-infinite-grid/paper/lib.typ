// Drawing helpers for robot configurations.
#let cellsize = 9pt
#let robotcolors = (
  A: rgb("#e74c3c"),
  B: rgb("#3498db"),
  C: rgb("#2ecc71"),
  D: rgb("#f1c40f"),
)

#let robot(ch, size: cellsize) = circle(
  radius: size * 0.42,
  fill: robotcolors.at(ch),
  stroke: 0.4pt + black,
  inset: 0pt,
  align(center + horizon, text(size: size * 0.55, weight: "bold", fill: if ch == "D" { black } else { white }, ch)),
)

#let cellbox(ch, size: cellsize) = box(
  width: size,
  height: size,
  stroke: 0.25pt + luma(200),
  align(center + horizon, if ch != "." { robot(ch, size: size) }),
)

#let lab(s, size: cellsize) = box(width: auto, height: size, inset: (right: 2pt), align(right + horizon, text(size: 5.5pt, fill: luma(90), s)))

// one configuration; rows are strings, top row first, "." = empty node
#let conf(rows, ylabels: none, xlabels: none, size: cellsize) = {
  let w = rows.at(0).len()
  let cells = ()
  for (i, r) in rows.enumerate() {
    if ylabels != none { cells.push(lab(ylabels.at(i), size: size)) }
    for ch in r.clusters() { cells.push(cellbox(ch, size: size)) }
  }
  if xlabels != none {
    if ylabels != none { cells.push([]) }
    for x in xlabels { cells.push(box(width: size, align(center, text(size: 5.5pt, fill: luma(90), x)))) }
  }
  grid(columns: if ylabels != none { (auto,) + (size,) * w } else { (size,) * w }, ..cells)
}

// a sequence of configurations, labelled by round
#let strip(items, cols: 9, ylabels: none, xlabels: none, prefix: "t+") = {
  let frames = items.enumerate().map(((i, it)) => {
    let first = calc.rem(i, cols) == 0
    stack(
      dir: ttb,
      spacing: 3pt,
      conf(it.rows, ylabels: if first { ylabels } else { none }, xlabels: if first { xlabels } else { none }),
      align(center, text(size: 7pt, if it.t == "0" { "t" } else { prefix + it.t })),
    )
  })
  grid(columns: cols, column-gutter: 7pt, row-gutter: 8pt, align: bottom, ..frames)
}

// one rule: the view (center and 4 neighbours) and the action
#let rule(n, w, c, e, s, mv, col) = {
  let rows = ("." + n + ".", w + c + e, "." + s + ".")
  let small = 7pt
  let g = grid(
    columns: (small,) * 3,
    ..rows.map(r => r.clusters()).flatten().enumerate().map(((i, ch)) => {
      let corner = i in (0, 2, 6, 8)
      box(width: small, height: small, stroke: if corner { none } else { 0.25pt + luma(180) },
        fill: if i == 4 { luma(235) } else { none },
        align(center + horizon, if ch != "." { robot(ch, size: small) }))
    }),
  )
  box(inset: 3pt, stack(dir: ltr, spacing: 4pt, g, align(horizon, text(size: 8pt)[#mv #h(2pt) #box(baseline: 25%, robot(col, size: small))])))
}

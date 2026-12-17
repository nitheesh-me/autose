// Shared look for the issue figures: two lanes, "the claim" above and "the code" below,
// the same input on the left, the step where they part highlighted.
#import "@preview/fletcher:0.5.8" as fletcher: diagram, node, edge

#let ink = rgb("#1f2328")
#let ok = rgb("#1a7f37")
#let bad = rgb("#cf222e")
#let soft = rgb("#f6f8fa")

#let setup(body) = {
  set page(width: auto, height: auto, margin: 10pt, fill: white)
  set text(font: "DejaVu Sans", size: 9pt, fill: ink)
  body
}

#let box-node(pos, body, stroke: ink, fill: soft, name: none) = node(
  pos, align(center, body), stroke: 0.7pt + stroke, fill: fill, corner-radius: 3pt,
  inset: 6pt, width: 34mm, name: name,
)

// `input`: content shown once on the left. `expected` / `actual`: arrays of step contents.
// The last step of `actual` is drawn as the failure.
#let lanes(title: none, claim: none, input: none, expected: (), actual: ()) = setup[
  #if title != none [#text(weight: "bold", size: 10pt, title) \ ]
  #if claim != none [#text(style: "italic", fill: rgb("#57606a"), claim) \ ]
  #v(2pt)
  #diagram(
    spacing: (6mm, 7mm),
    edge-stroke: 0.7pt + ink,
    mark-scale: 70%,
    {
      box-node((0, 0.5), input, name: <in>)
      node((1, 0), text(weight: "bold", fill: ok, size: 8pt)[DR says])
      node((1, 1), text(weight: "bold", fill: bad, size: 8pt)[code does])
      for (i, s) in expected.enumerate() {
        box-node((i + 2, 0), s, stroke: ok)
        if i > 0 { edge((i + 1, 0), (i + 2, 0), "-|>") }
      }
      for (i, s) in actual.enumerate() {
        let last = i == actual.len() - 1
        box-node((i + 2, 1), s, stroke: if last { bad } else { ink },
                 fill: if last { rgb("#ffebe9") } else { soft })
        if i > 0 { edge((i + 1, 1), (i + 2, 1), "-|>") }
      }
      edge(<in>, (2, 0), "-|>", stroke: ok)
      edge(<in>, (2, 1), "-|>")
    },
  )
]

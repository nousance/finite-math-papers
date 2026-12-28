#import "../template/article.typ": sans, tcell, aside, teal, ink

#figure(kind: image, supplement: [Figure], caption: [
  Each square shows the full adjacency matrix, with the same 80 vertices outlined. Count each edge once and keep the diagonal zero. The first two constructions give rank at most 80. On the right, a graph of rank 80 has been reordered to put a nonsingular block $U$ first. The last square is then forced.
])[
  #let inside = rgb("#c5e2dd")
  #let outside = rgb("#e4f1ef")
  #let forced = rgb("#f7e0b5")
  #let tile(w, h, body, fill: white) = rect(
    width: w, height: h, fill: fill, stroke: 0.45pt + rgb("#80999d"),
    inset: 0pt, align(center + horizon, body),
  )
  #let panel(title, sizes, cells, tag) = {
    set par(justify: false)
    align(center)[
      #tcell(title)
      #v(2pt)
      #grid(columns: sizes, align: center, ..sizes.map(s => text(8pt, fill: aside, sans(str(int(s / 1pt))))))
      #v(-2pt)
      #block(width: 100pt, height: 100pt)[
        #grid(columns: sizes, rows: sizes, align: center + horizon, ..cells)
        #place(top + left, rect(width: 80pt, height: 80pt, stroke: 1.15pt + ink))
      ]
      #v(3pt)
      #text(size: 9.3pt, tag)
    ]
  }
  #let free(w, h, outer: false) = tile(w, h, text(8.2pt, fill: teal, sans[free]), fill: if outer {outside} else {inside})
  #let zero(w, h) = tile(w, h, text(9pt, fill: aside)[$0$])
  #let a = 80pt
  #let b = 40pt
  #let c = 20pt
  #grid(columns: (1fr, 1fr, 1fr), align: center,
    panel([Edges within 80], (a,c), (
      free(a,a), zero(c,a),
      zero(a,c), zero(c,c),
    ), [3,160 free edges]),
    panel([Edges meeting 40], (b,b,c), (
      free(b,b), free(b,b), free(c,b, outer: true),
      free(b,b), zero(b,b), zero(c,b),
      free(b,c, outer: true), zero(b,c), zero(c,c),
    ), [2,380 + 800 free edges]),
    panel([Any graph of rank 80], (a,c), (
      tile(a,a, [$U$], fill: inside), tile(c,a, [$Z$], fill: outside),
      tile(a,c, [$Z^T$], fill: outside), tile(c,c, [$star$], fill: forced),
    ), [$star=Z^T U^(-1)Z$]),
  )
] <edge-choices>

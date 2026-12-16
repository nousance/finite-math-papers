#let teal = rgb("#075f58")
#let ink = rgb("#192b32")
#let aside = rgb("#41545d")
#let neutral = rgb("#d6e2df")
#let sans(body) = text(font: "Liberation Sans", body)
#let label(body) = text(size: 8.1pt, weight: "bold", tracking: 0.85pt, fill: teal, sans(upper(body)))
#let manuscript(short: "", byline: none, body) = {
  set document(title: short, author: byline, keywords: ("finite probability", "formal mathematics"))
  set text(font: "Libertinus Serif", size: 11.3pt, fill: ink, lang: "en", hyphenate: true)
  set par(justify: true, leading: 0.61em, spacing: 0.88em)
  set page(
    paper: "a4",
    margin: (x: 23mm, top: 25mm, bottom: 22mm),
    header: context [
      #set text(size: 8.5pt, fill: aside)
      #sans(short) #h(1fr) #sans("16 December 2026")
      #v(-4pt)
      #line(length: 100%, stroke: 0.55pt + neutral)
    ],
    footer: context [
      #line(length: 100%, stroke: 0.55pt + neutral)
      #v(-2pt)
      #set text(size: 8.2pt, fill: aside)
      #sans(if byline == none { "AI-assisted research draft  /  For independent review" } else { "Preprint  /  Version 1  /  AI-assisted research" }) #h(1fr)
      #sans([#counter(page).display() of #counter(page).final().first()])
    ],
  )
  set heading(numbering: "1.1")
  set math.equation(numbering: "(1)")
  show heading.where(level: 1): it => block(above: 1.25em, below: 0.75em, sticky: true)[
    #set text(size: 16.3pt, weight: "bold")
    #text(fill: teal, counter(heading).display())#h(0.58em)#it.body
  ]
  show heading.where(level: 2): it => block(above: 1.05em, below: .6em, sticky: true)[
    #set text(size: 12.6pt, weight: "bold", fill: teal)
    #it.body
  ]
  show raw: set text(size: 9.35pt, fill: aside)
  show link: set text(fill: teal)
  show math.equation.where(block: true): set block(above: 0.72em, below: 0.72em, breakable: false)
  body
}
#let titleblock(title, abstract, byline: none) = {
  block(width: 100%, above: 0pt, below: 12pt)[
    #label[Probability and combinatorics]
    #v(6pt)
    #set par(justify: false, leading: .43em)
    #text(size: 25pt, weight: "bold", title)
    #if byline != none [
      #v(4pt)
      #text(size: 12pt, weight: "regular", fill: ink, byline + ", Thinking Spheres")
    ]
  ]
  block(width: 100%, above: 3pt, below: 14pt, inset: (left: 12pt, y: 1pt), stroke: (left: 1.5pt + teal))[
    #set par(leading: .64em)
    #text(size: 11.25pt, fill: aside, abstract)
  ]
}
#let refnote(body) = block(inset: (left: 9pt, y: 3pt), stroke: (left: 1pt + neutral))[
  #set text(size: 9.6pt, fill: aside)
  #set par(justify: false)
  #body
]

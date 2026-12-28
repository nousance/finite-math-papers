#import "expansion-common.typ": *

#let windows-figure = figure(kind: image, supplement: [Figure], caption: [
  At $d=2$ the exponent of $n$ in a contribution to $R_n/(c b_2^n)$ is $s-(s-g)omega$. The graph subtracts the six-label exponent $6-4omega$ from each line. Color marks the largest exponent. At $omega=1$ the four-, five- and six-label terms all contribute. The dashed line represents five labels. Constants and bias matter within each window.
], align(left)[
  #text(size: 10pt, weight: "bold", fill: teal, sans([Which configurations dominate the corank-two remainder?]))
  #v(.4em)
  #box(width: 100%, height: 177pt)[
    #set text(size: 8.8pt, font: "Liberation Sans", fill: aside)
    #let x(t) = 30pt + 300pt * t
    #let y(u) = 109pt - 46pt * u
    #let line-at(t, u, v, w, st) = place(top + left, line(start: (x(t), y(u)), end: (x(v), y(w)), stroke: st))
    #let mark(t, u, l) = place(top + left, dx:x(t)-2.7pt, dy:y(u)-2.7pt, circle(radius:2.7pt, fill: l))
    #let tx(t, u, lab, col: aside, w: 70pt) = place(top + left, dx:x(t)-w/2, dy:y(u)-4.4pt, block(width:w)[#align(center)[#text(fill: col, lab)]])
    #let a = rgb("#075e60")
    #let b = rgb("#ab4b21")
    #let c = rgb("#345797")
    #let d = rgb("#6b4387")
    #let gridcolor = rgb("#dce5e6")
    #let ghost = rgb("#aab9be")
    #for val in (-0.75, 0, 1, 2) {
      line-at(0,val,1.35,val,0.45pt + gridcolor)
      if val != -0.75 {tx(-.049,val,str(val),w:18pt)}
    }
    #for (t,l) in ((0,[0]),(0.4,[$2/5$]),(2/3,[$2/3$]),(1,[1]),(1.35,[1.35])) {
      line-at(t,-.75,t,2,(paint: gridcolor, thickness:.65pt, dash:"dashed"))
      tx(t,-.985,l,w:28pt)
    }
    #line-at(.4,.4,.6875,-.75, .85pt + ghost)
    #line-at(0,1,.4,.4,.85pt + ghost)
    #line-at(2/3,0,7/6,-.75,.85pt + ghost)
    #line-at(0,0,2/3,0,.85pt + ghost)
    #line-at(1,0,1.35,0,.85pt + ghost)
    #line-at(.625,-.75,1,0,.85pt + ghost)
    #line-at(.25,-.75,1.35,.35,(paint: ghost, thickness: .85pt, dash:"dashed"))
    #line-at(0,2,.4,.4, 2.4pt + a)
    #line-at(.4,.4,2/3,0, 2.4pt + b)
    #line-at(2/3,0,1,0, 2.4pt + c)
    #line-at(1,0,1.35,.7, 2.4pt + d)
    #for (t,u) in ((.4,.4),(2/3,0),(1,0)){mark(t,u,ink)}
    #tx(.301,1.74,[*8 labels* · equal sums],col:a,w:105pt)
    #tx(.591,.82,[*7 labels* · 21111 and a pair],col:b,w:125pt)
    #tx(.838,.289,[*6 labels* · three pairs],col:c,w:98pt)
    #tx(1.158,1.09,[*4 labels* · one block],col:d,w:98pt)
    #tx(.65,-1.348,[$omega=n rho_n slash log n$],w:136pt)
  ]
])

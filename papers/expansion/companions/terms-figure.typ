// Used by supplement.typ.
#import "../../template/article.typ": *
#let qc(t) = {
  let u = calc.exp(8 * t)
  4 * calc.sqrt(u) * (u*u + 3) / (3 * calc.pow(1 + u, 2))
}
#let share(q,t) = qc(t)/(q+qc(t))
#let chart() = block(width: 100%, height: 166pt, above:8pt, below:5pt)[
  #let x(t) = 35pt + (665pt * t)
  #let y(p) = 129pt - (119pt * p)
  #let anno(x, y, body) = place(top+left, dx:x, dy:y, body)
  #let seg(a,b,c,d,stroke) = anno(a,b,line(end:(c - a,d - b),stroke:stroke))
  #for j in range(5) {
    let p=j/4
    seg(x(0),y(p),x(0.5),y(p),.5pt+linecol)
    anno(1pt,y(p)-5pt,box(width:28pt, align(right,text(size:8.2pt,fill:aside,sans(str(25*j)+"%")))))
  }
  #for j in range(6) {
    let t=j/10
    seg(x(t),y(0),x(t),y(0)+3pt,.45pt+aside)
    anno(x(t)-7pt,135pt,text(size:8.6pt,fill:aside,sans(str(t))))
  }
  #anno(151pt,150pt,text(size:9pt,fill:aside,sans([Sign bias $t = lim_(n→infinity) n delta_n^2$])))
  #for (q,col,qtext) in ((0.5,teal,[$q=1/2$]),(4/3,rgb("#335394"),[$q=4/3$]),(4,rgb("#ac4a22"),[$q=4$])) {
    for k in range(90) {
      let a=k/180
      let b=(k+1)/180
      seg(x(a),y(share(q,a)),x(b),y(share(q,b)),(paint:col, thickness:1.65pt, cap:"round"))
    }
    let dy=if q==0.5 {-5pt} else if q==4 {4pt} else {0pt}
    anno(x(0.5)+7pt,y(share(q,0.5))-5pt+dy,text(size:9.6pt,fill:col,qtext))
    anno(x(0)-2pt,y(share(q,0))-2pt,circle(radius:2pt,fill:col))
  }
]

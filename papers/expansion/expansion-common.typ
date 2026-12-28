// The shared template together with the operators and numbering that only this paper needs.
#import "../template/article.typ": *
#let dist = math.op("dist")
#let expBase = math.op("base")
// A display with a fixed number. Lean files and other papers cite these numbers.
#let eqn(number, body) = math.equation(block: true, numbering: (..) => "(" + number + ")", body)
// The bare number of a section, for ranges such as §§4–6.
#let no(target) = context {
  let h = query(target).first()
  link(h.location(), numbering(h.numbering, ..counter(heading).at(h.location())))
}
// The back matter has no section numbers.
#let verification-link = link(<verification>)[Verification]
// The end of a proof that runs over several subsections.
#let qed = [#sym.space.nobreak#h(1fr)#sym.wj#box[$square$]]

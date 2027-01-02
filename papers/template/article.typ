// Shared article template. Typst 0.15.2, Libertinus Serif (embedded) and Liberation Sans/Mono.
// Use the repository root as the Typst project root.

// ---- Palette and small text helpers ----
#let teal = rgb("#0a625d")
#let ink = rgb("#182b38")
#let aside = rgb("#3d525e")
#let linecol = rgb("#cadadc")
#let soft = rgb("#ecf4f3")
#let sans(body) = text(font: "Liberation Sans", body)
#let mono(body) = text(font: "Liberation Mono", size: 8.8pt, fill: aside, hyphenate: false, body)
#let label-text(body) = text(size: 8.1pt, weight: "bold", tracking: .8pt, fill: teal, sans(upper(body)))
#let rule = line(length: 100%, stroke: .5pt + linecol)

// ---- Wording that must be the same in every paper ----
#let default-author = (name: "David Remahl", affiliation: "Nousance", email: "david@remahl.se")
#let statuses = (
  draft: "Working draft",
  review: "Revision for review",
  published: "Preprint",
)

#let default-license = [Text and figures: #link("https://creativecommons.org/publicdomain/zero/1.0/")[CC0 1.0]  ·  Source code: #link("https://opensource.org/license/mit")[MIT]]

// ---- Operators used across the papers ----
#let pr = math.op("Pr")
#let rk = math.op("rank")
#let supp = math.op("supp")
#let diag = math.op("diag")

// A numbered display: #eq[$ a = b $] <label>
#let eq = math.equation.with(block: true, numbering: "(1)")

// Marks a place that the check of the structure looks for.
#let mark-part(name) = [#metadata(name)<article-part>]

// ---- Statements ----
// Numbered within sections: Theorem 1.1, Lemma 4.2, Proposition A.1.
#let statement-number(loc) = {
  let h = query(heading.where(level: 1).before(loc)).filter(h => h.numbering != none)
  let n = counter(figure.where(kind: "statement")).at(loc).first()
  if h.len() == 0 { str(n) } else {
    numbering(h.last().numbering, counter(heading).at(h.last().location()).first()) + "." + str(n)
  }
}
// All kinds share one counter. A fixed `number` such as "A" does not advance it. Label a statement and cite it with @label.
#let statement(kind, body, name: none, number: auto, main: false) = {
  let head(n) = {
    text(weight: "bold", fill: teal)[#kind#if n != none [ #n]]
    if name != none [ (#name)]
    text(weight: "bold", fill: teal)[.]
    h(.3em)
  }
  let content = if number == auto {
    context head(statement-number(here()))
  } else { head(number) }
  figure(
    kind: if number == auto { "statement" } else { "statement-fixed" },
    supplement: kind,
    numbering: if number == auto { "1" } else { (..) => number },
    outlined: false,
    block(
      width: 100%, breakable: true,
      ..if main { (fill: soft, inset: (x: 11pt, y: 9pt)) },
      { if main { mark-part("main") }; content; body },
    ),
  )
}
#let theorem = statement.with("Theorem")
#let proposition = statement.with("Proposition")
#let lemma = statement.with("Lemma")
#let corollary = statement.with("Corollary")
#let conjecture = statement.with("Conjecture")
#let definition = statement.with("Definition")
#let remark(body) = block(width: 100%, above: .85em, below: .8em)[#text(weight: "bold", fill: teal)[Remark.]#h(.3em)#body]
#let proof(body, of: none) = block(width: 100%, above: .85em, below: .95em, breakable: true)[
  #emph[Proof#if of != none [ of #of].]#h(.3em)#body#h(1fr)#sym.wj#box[$square$]
]

// ---- Boxes, figures and tables ----
#let note(body) = block(above: 8pt, below: 9pt, width: 100%, inset: (x: 10pt, y: 7pt), fill: soft, stroke: (left: 1.5pt + teal))[
  #set text(size: 10pt)
  #set par(leading: .54em, spacing: .58em)
  #body
]
#let tcell(body) = text(size: 9.1pt, weight: "bold", fill: teal, sans(body))

// ---- Front of the paper ----
// The first words of the introduction: the question in plain language, one concrete
// case and the answer, before any notation. No statement or numbered display.
#let opening(body) = { mark-part("opening"); body }
// Directly after the main statement: what it does not say. Typical points are the
// sizes from which it holds, cases it leaves out and readings it does not support.
#let caveats(body) = { mark-part("caveats"); note[*What this does not say.* #body] }

// ---- Routes not explored ----
// A record of routes that were stopped, not started or set aside, for the last body
// section. It keeps gaps in the work apart from negative results. One dictionary each:
//   route: string      what was to be tried
//   state: string      "stopped", "not started" or "set aside"
//   date: string       when this was last true, as 2026-12-23
//   reached: content   what exists from it. Say so if nothing was returned.
//   reason: string     as reported, without a guess. Leave it out while it is not known.
//   affects: content   the claims that stay open because of it
#let unexplored-states = ("stopped": "Stopped", "not started": "Not started", "set aside": "Set aside")
#let unexplored(..routes) = {
  let rows = routes.pos()
  assert(rows.len() > 0, message: "unexplored needs at least one route")
  heading(level: 2)[Routes not explored]
  [These routes gave no result. They are evidence neither for nor against a statement in this document.]
  for r in rows {
    for key in ("route", "state", "date", "reached", "affects") {
      assert(key in r, message: "unexplored: " + key + " is missing for " + r.at("route", default: "a route"))
    }
    assert(r.state in unexplored-states, message: "unexplored: unknown state " + r.state)
    let reason = r.at("reason", default: none)
    [#metadata((route: r.route, state: r.state, date: r.date, reason: reason))<article-unexplored>]
    block(width: 100%, above: .8em, below: .8em, inset: (left: 10pt), stroke: (left: 1.5pt + linecol))[
      *#r.route.* #unexplored-states.at(r.state), #r.date.
      #r.reached \
      _Reason:_ #if reason == none [not known.] else [#reason]
      _Affects:_ #r.affects
    ]
  }
}

// ---- Order of the parts ----
// Introduction, body, appendices, Verification, Acknowledgements (optional),
// AI disclosure, References. Within the introduction: opening, main statement,
// caveats, previous work, outline. `article` refuses to build a paper that departs
// from this unless its status is draft.
#let back-parts = ("Verification", "AI disclosure", "References")
#let optional-part = "Acknowledgements"
#let back-heading(body) = heading(level: 1, numbering: none, body)
// Use as `#show: appendices` after the last body section.
#let appendices(body) = {
  counter(heading).update(0)
  set heading(numbering: "A.1", supplement: [Appendix])
  body
}
#let private-hosts = ("github.com/chmod007/",)
#let check-public-links() = context {
  let bad = query(link).map(l => l.dest).filter(d => type(d) == str and private-hosts.any(h => h in d)).dedup()
  assert(bad.len() == 0, message: str(bad.len()) + " nonpublic link(s), first: " + bad.at(0, default: ""))
}
// The words of a heading, without formulas and references.
#let heading-text(it) = if type(it) == str { it } else if it.has("text") { heading-text(it.text) } else if it.has("children") { it.children.map(heading-text).join("") } else if it.has("body") { heading-text(it.body) } else if it == [ ] { " " } else { "" }
// Everything that departs from the order above, as a list of sentences. Needs context.
#let structure-problems(companion: false) = {
  let problems = ()
  let tops = query(heading.where(level: 1))
  let page-of(it) = counter(page).at(it.location()).first()
  // Whether a comes before b in the paper.
  let before(a, b) = {
    let (p, q) = (a.location().position(), b.location().position())
    (p.page, p.y) < (q.page, q.y) or (p.page == q.page and p.y == q.y and p.x < q.x)
  }
  // Front
  if tops.len() == 0 or heading-text(tops.first().body) != "Introduction" {
    problems.push("the first section must be Introduction")
  } else {
    let intro = tops.first()
    let inside(it) = before(intro, it) and (tops.len() < 2 or before(it, tops.at(1)))
    let parts = query(<article-part>)
    let find(name) = parts.filter(m => m.value == name)
    let subs = query(heading.where(level: 2)).filter(inside)
    let named(..starts) = subs.filter(h => starts.pos().any(s => heading-text(h.body).starts-with(s)))
    let sequence = (
      ("the opening", find("opening")),
      ("the main statement", find("main")),
      ("the caveats", find("caveats")),
      if companion { ("Relation to … or Previous work", named("Relation to", "Previous work")) } else { ("Previous work", named("Previous work")) },
      ("Outline", named("Outline")),
    )
    for (name, found) in sequence {
      if found.len() == 0 { problems.push("missing: " + name) } else if not inside(found.first()) { problems.push("outside the introduction: " + name) }
    }
    let present = sequence.filter(((_, found)) => found.len() > 0)
    for (a, b) in present.zip(present.slice(calc.min(1, present.len()))) {
      if not before(a.at(1).first(), b.at(1).first()) { problems.push("out of order: " + b.at(0) + " must follow " + a.at(0)) }
    }
    if find("main").len() > 0 and page-of(find("main").first()) > 1 { problems.push("the main statement starts on page " + str(page-of(find("main").first()))) }
    if named("Outline").len() > 0 and named("Outline").last() != subs.last() { problems.push("Outline must be the last part of the introduction") }
  }
  // Back
  let found = tops.filter(h => h.numbering == none).map(h => heading-text(h.body))
  let expected = if optional-part in found { (back-parts.at(0), optional-part, ..back-parts.slice(1)) } else { back-parts }
  if found != expected { problems.push("the back matter must be " + expected.join(", ") + "; found " + found.join(", ", default: "none")) }
  let tail = tops.slice(calc.max(0, tops.len() - expected.len()))
  if not tail.all(h => h.numbering == none) { problems.push("no numbered section may follow the back matter") }
  problems
}
#let check-structure(status, companion) = context {
  let problems = structure-problems(companion: companion)
  [#metadata(problems)<article-structure>]
  if status != "draft" {
    assert(problems.len() == 0, message: problems.join("; ", default: ""))
    let gaps = query(<article-todo>).len()
    assert(gaps == 0, message: str(gaps) + " item(s) marked todo remain")
  }
}
// Link to a file in the public release that this paper belongs to. The tag must
// never move. The linked files accompany the papers.
#let release = "finite-math-v4"
// Every comparison cited by this edition is distributed under the same tag.
#let original-release = release
#let release-file(path, body, tag: original-release) = link("https://github.com/nousance/finite-math-papers/blob/" + tag + "/" + path, body)
// Permanent link to a file in the public repository. `rev` must be a full commit hash.
#let repo-file(rev, path, body) = {
  assert(rev.len() == 40, message: "repo-file needs a full 40-character commit hash")
  link("https://github.com/nousance/finite-math-papers/blob/" + rev + "/" + path, body)
}
#let verification(body) = [#back-heading[Verification] #body]

// ---- Lean ----
// A comparison is a folder Review/NAME with the statements in Challenge.lean, the proofs
// in Solution.lean and comparator.json. #comparison("LawPairs") prints its name. With
// public: true, the name links to the
// statements. Say once in the paper what a comparison is: #lean-intro does.
#let comparison(name, public: true, shown: auto, tag: original-release) = {
  let label = if shown == auto { raw(name) } else { shown }
  [#metadata(public)<article-comparison>]
  if public { release-file((if name != "Signs" { "Review/" + name + "/" }) + "Challenge.lean", label, tag: tag) } else { label }
}
#let lean-intro = [Each Lean comparison named here is a folder in `Review`. Its file `Challenge.lean` states the results and imports only Mathlib, `Solution.lean` proves them, and `comparator.json` lists the statements to compare.#context {
  let public = query(<article-comparison>).map(m => m.value)
  if true in public and false in public [ A name that is a link leads to the public repository. The other comparisons are not in it.]
}]
// How the proofs were checked, in the same words in every paper. Name every comparison that
// this document reports, and give the total number of statements in them. "Signs" is the comparison at the root of the Lean project.
#let lean-checks(statements: none, ..names) = {
  let n = names.pos().len()
  [#metadata((names: names.pos(), statements: statements))<article-lean>
  *Checks.* The #if n == 1 [comparison has] else [#n comparisons have] #statements statements in all. With Lean and Mathlib 4.37.0, Comparator matched every statement with its proof, and three kernels accepted the proofs: Lean’s own, NanoDa and con-ron. The proofs use no axioms other than `propext`, `Quot.sound` and `Classical.choice`. The runs were made on an existing build and without Comparator’s inner sandbox, which the container does not allow. They do not show that a statement says what the paper claims.]
}
// Thanks to people and funders only. AI systems belong in the disclosure.
#let acknowledgements(body) = [#back-heading[Acknowledgements] #body]
// A visible gap. Any gap stops a build whose status is not draft.
#let todo(body) = [#metadata("todo")<article-todo>#highlight(fill: rgb("#fbe3c0"))[\[Open item. #body\]]]
// The same short paragraph in every paper.
#let production-notice = "EXPERIMENTAL AI PRODUCTION"
#let production-caution = "Not peer reviewed. Check the arguments before relying on them."

// The first paragraph is the same in every paper. A main paper adds what was checked and what was not.
// read, of: Lean statements with both independent readings in the reading aids, out of those in lean-checks
// written: the principal results without a Lean statement. Verification has the full list
// assumed: outside theorems that the Lean statements or the written proofs take as given
// open: what only the author can confirm, beyond the author's own checks.
#let ai-disclosure(read: none, of: none, written: none, assumed: none, open: none) = [
  #back-heading[AI disclosure]
  Large language models contributed ideas, drafted and checked proofs, and wrote code and text. Errors may remain in the arguments or in the translation of mathematical claims into formal statements. This paper has not been peer reviewed.
  #if of != none [

    *What was checked.* Verification describes the Lean checks of #of statements. For #read of them AI sessions made two readings, one describing the statement without the paper and one looking for differences from the paper. The text has been revised since some of these readings. No such pair of readings is recorded for the other #(of - read).

    *What was not checked.* #written #if assumed != none [#assumed ]No person has recorded a comparison of the Lean statements with the paper. No review of the proofs by an independent expert is recorded.

    *The author’s checks.* There is no record yet of what the author has read or checked in this paper. #open
  ]
]
// Every work cited in any paper is entered once, in library.typ.
#import "library.typ": library
// Cite with #cited("HKSS") or #cited("HKSS")[Theorem 1]. A key that is not in
// the library stops the build.
#let cited(key, ..where) = {
  assert(key in library, message: "no entry " + key + " in library.typ")
  [#metadata(key)<article-cite>]
  link(label("ref-" + key))[\[#key#if where.pos().len() > 0 [, #where.pos().first()]\]]
}
// Lists the works cited in this paper, sorted by key.
// The bibliography supplies a permanent link to each cited manuscript.
#let references() = {
  back-heading[References]
  context for key in query(<article-cite>).map(m => m.value).dedup().sorted() {
    let e = library.at(key)
    let work = if e.url == none { emph(e.title) } else { link(e.url, emph(e.title)) }
    let stop = if type(e.title) == str and e.title.ends-with("?") [] else [.]
    block(above: .6em, below: .55em, breakable: false)[
      #set text(size: 10.3pt)
      #set par(justify: false, leading: .45em)
      #grid(columns: (4.2em, 1fr), [#metadata(key)#label("ref-" + key)#text(weight: "bold", fill: teal)[\[#key\]]], [#e.authors. #work#stop #e.source])
    ]
  }
}

// ---- The article ----
#let article(
  title: none, // plain string, used for PDF metadata
  display-title: auto, // content with manual line breaks, if needed
  short: auto, // running head
  category: "Probability and combinatorics",
  authors: (default-author,),
  issued: none, // datetime; printed in the header and stored in the PDF
  status: "draft", // draft, review or published
  series: none, // for a companion, e.g. "Supplement to Paper 4"; printed in the footer
  version: none, // integer, printed in the footer
  keywords: (),
  msc: (), // MSC 2020 codes
  archives: (), // (name, id, url) for a DOI, Palomar or arXiv record
  number-equations: false, // true numbers every display; otherwise use #eq
  license: default-license, // content or none, printed under the keywords
  abstract: none,
  body,
) = {
  assert(type(title) == str, message: "title must be a plain string")
  assert(type(issued) == datetime, message: "issued must be a datetime")
  assert(status in statuses, message: "status must be draft, review or published")
  assert(abstract != none, message: "abstract is required")
  assert(keywords.len() > 0, message: "give at least one keyword")
  let running = if short == auto { title } else { short }
  let footer-text = (statuses.at(status), if version != none { "Version " + str(version) }, series).filter(x => x != none).join("   /   ")

  set document(title: title, author: authors.map(a => a.name), keywords: keywords, date: issued)
  set text(font: "Libertinus Serif", size: 11.35pt, fill: ink, lang: "en", hyphenate: true)
  set par(justify: true, leading: .6em, spacing: .8em)
  set page(
    paper: "a4",
    margin: (x: 22mm, top: 24mm, bottom: 22mm),
    header: {
      set text(size: 8.25pt, fill: aside)
      sans[#running #h(1fr) #issued.display("[day padding:none] [month repr:long] [year]")]
      v(-3pt)
      rule
    },
    footer: context {
      rule
      v(-3pt)
      set text(size: 8.15pt, fill: aside)
      sans[#footer-text #h(1fr) #counter(page).display() of #counter(page).final().first()]
    },
  )

  set heading(numbering: "1.1")
  show heading.where(level: 1): it => counter(figure.where(kind: "statement")).update(0) + block(above: 1.3em, below: .7em, sticky: true)[
    #set text(size: 16pt, weight: "bold")
    #if it.numbering != none [#text(fill: teal, counter(heading).display(it.numbering))#h(.6em)]#it.body
  ]
  show heading.where(level: 2): it => block(above: 1em, below: .55em, sticky: true)[
    #set text(size: 12.6pt, weight: "bold", fill: teal)
    #if it.numbering != none [#counter(heading).display(it.numbering)#h(.6em)]#it.body
  ]
  show link: set text(fill: teal)
  // @label prints (1) for an equation, §4 for a section and Theorem 1 for a
  // statement. Write @label[Section] to print "Section 4".
  show ref: it => {
    set text(fill: teal)
    let el = it.element
    if el == none or it.supplement != auto { it } else if el.func() == math.equation {
      link(el.location(), numbering(el.numbering, ..counter(math.equation).at(el.location())))
    } else if el.func() == heading and el.numbering != none and el.supplement != [Appendix] {
      link(el.location())[§#numbering(el.numbering, ..counter(heading).at(el.location()))]
    } else if el.func() == figure and el.kind == "statement" {
      link(el.location())[#el.supplement #statement-number(el.location())]
    } else { it }
  }
  show raw: set text(font: "Liberation Mono", size: 8.8pt, fill: aside)

  set math.equation(numbering: if number-equations { "(1)" } else { none })
  show math.equation.where(block: true): set block(above: .7em, below: .7em, breakable: false)

  show figure.where(kind: "statement").or(figure.where(kind: "statement-fixed")): it => block(above: .95em, below: .9em, width: 100%, breakable: true, align(left, it.body))
  show figure.caption: it => block(width: 100%, above: 3pt, below: 6pt, align(left)[
    #set text(size: 9.8pt, fill: aside)
    #set par(justify: false, leading: .48em)
    #text(weight: "bold")[#it.supplement #context it.counter.display(it.numbering).]#h(.3em)#it.body
  ])
  set table(
    stroke: (x: none, y: .42pt + linecol),
    inset: (x: 6pt, y: 5pt),
    fill: (_, y) => if y == 0 { soft },
  )

  // Title, authors, abstract, keywords
  block(width: 100%, above: 0pt, below: 10pt)[
    #block(width: 100%, fill: rgb("#fff0d9"), stroke: (left: 2.5pt + rgb("#9b3a14")),
      inset: (x: 9pt, y: 6pt), below: 10pt)[
      #set par(justify: false, leading: .42em)
      #text(weight: "bold", fill: rgb("#782909"), size: 11.4pt, sans(production-notice)) \
      #text(size: 9.8pt, fill: ink, sans(production-caution))
    ]
    #label-text(category)
    #v(5pt)
    #set par(justify: false, leading: .42em)
    #text(size: 22pt, weight: "bold", hyphenate: false, if display-title == auto { title } else { display-title })
    #v(3pt)
    #for a in authors [#text(size: 12pt, a.name)#h(.5em)#text(size: 10.5pt, fill: aside)[#a.affiliation#if "email" in a [ · #link("mailto:" + a.email, a.email)]]#h(1.5em)]
  ]
  block(width: 100%, above: 6pt, below: 9pt, inset: (left: 11pt, y: 1pt), stroke: (left: 1.5pt + teal))[
    #set par(leading: .55em, spacing: .6em)
    #text(size: 10.9pt, fill: aside, abstract)
  ]
  block(above: 6pt, below: 4pt)[
    #label-text[Keywords]#h(7pt)#text(size: 9.2pt, fill: aside, sans(keywords.join(" · ")))
  ]
  if msc.len() > 0 {
    block(above: 6pt, below: 4pt)[#label-text[MSC 2020]#h(7pt)#text(size: 9.2pt, fill: aside, sans(msc.join(" · ")))]
  }
  if archives.len() > 0 {
    block(above: 6pt, below: 4pt)[#label-text[Archive]#h(7pt)#text(size: 9.2pt, fill: aside, sans(archives.map(((name, id, url)) => [#name #link(url, id)]).join(" · ")))]
  }
  if license != none { block(above: 6pt, below: 4pt, text(size: 9pt, fill: aside, sans(license))) }
  body
  check-structure(status, series != none)
  if status == "published" { check-public-links() }
}

# Finite mathematics

**EXPERIMENTAL AI PRODUCTION** · Not peer reviewed. Check the arguments before relying on them.

David Remahl, Nousance · [david@remahl.se](mailto:david@remahl.se) · [BibTeX](papers.bib)

## Beyond singularity: the uniform exponential rate for corank tails of random sign matrices

Version 2 · [pdfLaTeX PDF](papers/corank/paper.pdf) · [Typst PDF](papers/corank/paper-typst.pdf) · [TeX source](papers/corank/paper.tex) · [Typst source](papers/corank/paper.typ) · [Formalization record](formalization.yaml)

How likely is a random sign matrix to lose at least k dimensions? The Lean files give the uniform exponential rate with relative error O(1/log n) in the exponent for both signs and bits, on rectangles as well as squares. The leading counts and corrections for wide matrices and for proportional rank and deficiency at every width have written proofs only.

## Fixed corank of random matrices with finitely supported entries: the exponential rate conjectured by Jain, Sah and Sawhney

Version 2 · [pdfLaTeX PDF](papers/finite-laws/paper.pdf) · [Typst PDF](papers/finite-laws/paper-typst.pdf) · [TeX source](papers/finite-laws/paper.tex) · [Typst source](papers/finite-laws/paper.typ) · [Formalization record](Review/FiniteLaw/formalization.yaml)

What changes when the entries can take more than two values or have unequal weights? The Lean files here cover the fixed-deficiency rate, nonuniform leading terms and selected varying-weight and counting results. For the full pattern sum on unrestricted squares, the Lean proofs here cover fixed deficiencies at least two. Section 22 also treats deficiency one.

## Which statements have proofs here?

Each row links the precise Lean statements, their proofs and the configuration that compares them. The verification section of each paper explains differences and results outside this release.

| Paper | Statement file | Solution | Comparator |
| --- | --- | --- | --- |
| corank | [`Challenge`](Challenge.lean) | [Proof](Solution.lean) | [2 targets](comparator.json) |
| corank | [`Review.CorankBits.Challenge`](Review/CorankBits/Challenge.lean) | [Proof](Review/CorankBits/Solution.lean) | [7 targets](Review/CorankBits/comparator.json) |
| corank | [`Review.CorankExplicit.Challenge`](Review/CorankExplicit/Challenge.lean) | [Proof](Review/CorankExplicit/Solution.lean) | [3 targets](Review/CorankExplicit/comparator.json) |
| corank | [`Review.CorankLog.Challenge`](Review/CorankLog/Challenge.lean) | [Proof](Review/CorankLog/Solution.lean) | [3 targets](Review/CorankLog/comparator.json) |
| finite-laws | [`Review.FiniteLaw.Challenge`](Review/FiniteLaw/Challenge.lean) | [Proof](Review/FiniteLaw/Solution.lean) | [6 targets](Review/FiniteLaw/comparator.json) |
| finite-laws | [`Review.Multiplicative.Challenge`](Review/Multiplicative/Challenge.lean) | [Proof](Review/Multiplicative/Solution.lean) | [4 targets](Review/Multiplicative/comparator.json) |
| finite-laws | [`Review.MovingRate.Challenge`](Review/MovingRate/Challenge.lean) | [Proof](Review/MovingRate/Solution.lean) | [1 target](Review/MovingRate/comparator.json) |
| finite-laws | [`Review.MovingPatterns.Challenge`](Review/MovingPatterns/Challenge.lean) | [Proof](Review/MovingPatterns/Solution.lean) | [1 target](Review/MovingPatterns/comparator.json) |
| finite-laws | [`Review.LawHistogram.Challenge`](Review/LawHistogram/Challenge.lean) | [Proof](Review/LawHistogram/Solution.lean) | [3 targets](Review/LawHistogram/comparator.json) |
| finite-laws | [`Review.LawPairs.Challenge`](Review/LawPairs/Challenge.lean) | [Proof](Review/LawPairs/Solution.lean) | [4 targets](Review/LawPairs/comparator.json) |
| finite-laws | [`Review.LawSupport.Challenge`](Review/LawSupport/Challenge.lean) | [Proof](Review/LawSupport/Solution.lean) | [1 target](Review/LawSupport/comparator.json) |
| finite-laws | [`Review.LawLemmas.Challenge`](Review/LawLemmas/Challenge.lean) | [Proof](Review/LawLemmas/Solution.lean) | [3 targets](Review/LawLemmas/comparator.json) |
| finite-laws | [`Review.LawExamples.Challenge`](Review/LawExamples/Challenge.lean) | [Proof](Review/LawExamples/Solution.lean) | [18 targets](Review/LawExamples/comparator.json) |
| finite-laws | [`Review.LawSquare.Challenge`](Review/LawSquare/Challenge.lean) | [Proof](Review/LawSquare/Solution.lean) | [2 targets](Review/LawSquare/comparator.json) |

## Reproduce the papers and proofs

Each main paper comes in two editions made from one Typst manuscript. The primary PDF is set in pdfLaTeX. The Typst source of record imports the shared template and bibliography in [papers/template](papers/template). Companion documents keep their original filenames.

For the primary edition use TeX Live 2026, including Latin Modern, AMS, mathtools, booktabs, enumitem, microtype, xcolor and hyperref. In the paper's directory run both passes with any `diagram-*.pdf` files beside `paper.tex`.

```sh
export SOURCE_DATE_EPOCH=1798416000
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

For the alternative PDF use the Python package `typst==0.15.2`, which reports Typst 0.15.1 in the PDFs. Compile `papers/<topic>/paper.typ` with this repository as the project root. Write the result to `paper-typst.pdf`.

Use the [pinned Lean version](lean-toolchain). The first command fetches the compiled Mathlib. The default build includes the statement and proof modules. Run all commands from this directory.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
lake comparator --config Review/CorankBits/comparator.json
lake comparator --config Review/CorankExplicit/comparator.json
lake comparator --config Review/CorankLog/comparator.json
lake comparator --config Review/FiniteLaw/comparator.json
lake comparator --config Review/Multiplicative/comparator.json
lake comparator --config Review/MovingRate/comparator.json
lake comparator --config Review/MovingPatterns/comparator.json
lake comparator --config Review/LawHistogram/comparator.json
lake comparator --config Review/LawPairs/comparator.json
lake comparator --config Review/LawSupport/comparator.json
lake comparator --config Review/LawLemmas/comparator.json
lake comparator --config Review/LawExamples/comparator.json
lake comparator --config Review/LawSquare/comparator.json
```

The statement files contain `sorry` where a proof belongs. The solution files supply the proofs. Comparator checks that the two agree and lists the axioms used. Comparing each formal statement with the claim in the paper requires a separate reading.

## Authorship and licence

AI systems contributed to the research, proofs, programs and writing. Each article describes the scope of the formal checks. Errors may remain in the mathematics or its formalization. The papers are [CC0 1.0](papers/LICENSE.md). The code is [MIT](LICENSE).

# Finite mathematics

**EXPERIMENTAL AI PRODUCTION** · Not peer reviewed. Check the arguments before relying on them.

David Remahl, Nousance · [david@remahl.se](mailto:david@remahl.se) · [BibTeX](papers.bib)

[**Four further papers on symmetric rank loss**](papers/symmetric-rank/corank/README.md) · 1 January 2027. Start with [fixed loss](papers/symmetric-rank/corank/fixed-corank.pdf) or [growing loss](papers/symmetric-rank/corank/growing-corank.pdf). For graphs, see [the first change in group size](papers/symmetric-rank/corank/rank-loss.pdf) and [the six-column example](papers/symmetric-rank/corank/weighted-kernels.pdf). These preprints have written proofs, with separate Lean checks for selected steps.

[Browse the illustrated index](https://finite-mathematics.chmod007.chatgpt.site/#papers) or open a PDF below. The illustrations are informal. The articles state the claims, and the Lean files establish the precise statements they contain. Some statements have additional hypotheses. Each paper describes what remains outside Lean.

| No. | Paper · pdfLaTeX | Interactive guide | Lean at this release |
| --- | --- | --- | --- |
| 1 | [Beyond singularity: the uniform exponential rate for corank tails of random sign matrices](papers/corank/paper.pdf) | [Explore](https://finite-mathematics.chmod007.chatgpt.site/#explore/v1) | [15 statements](https://finite-mathematics.chmod007.chatgpt.site/#lean/v1) |
| 2 | [Fixed corank of random matrices with finitely supported entries: the exponential rate conjectured by Jain, Sah and Sawhney](papers/finite-laws/paper.pdf) | [Explore](https://finite-mathematics.chmod007.chatgpt.site/#explore/v2) | [43 statements](https://finite-mathematics.chmod007.chatgpt.site/#lean/v2) |
| 3 | [A sharp comparison for fair signs and lazy walks](papers/lazy-walks/paper.pdf) | [Explore](https://finite-mathematics.chmod007.chatgpt.site/#explore/v3) | [88 statements](https://finite-mathematics.chmod007.chatgpt.site/#lean/v3) |
| 4 | [A strict exponential gap for sign matrix singularity and a finite expansion for corank](papers/expansion/paper.pdf) | [Explore](https://finite-mathematics.chmod007.chatgpt.site/#explore/v4) | [138 statements](https://finite-mathematics.chmod007.chatgpt.site/#lean/v4) |
| 5 | [Equality cases for binary scalar products and two-level polytopes](papers/binary-products/paper.pdf) | [Explore](https://finite-mathematics.chmod007.chatgpt.site/#explore/v5) | [173 statements](https://finite-mathematics.chmod007.chatgpt.site/#lean/v5) |
| 6 | [How many clique counts are possible?](papers/clique-counts/paper.pdf) | [Explore](https://finite-mathematics.chmod007.chatgpt.site/#explore/v6) | [88 statements](https://finite-mathematics.chmod007.chatgpt.site/#lean/v6) |
| 7 | [How many different sizes can a cube section have?](papers/cube-sections/paper.pdf) | [Explore](https://finite-mathematics.chmod007.chatgpt.site/#explore/v7) | [97 statements](https://finite-mathematics.chmod007.chatgpt.site/#lean/v7) |
| 8 | [The singularity probability of dense random regular digraphs: the exact exponential rate](papers/fixed-margins/paper.pdf) | [Explore](https://finite-mathematics.chmod007.chatgpt.site/#explore/v8) | [63 statements](https://finite-mathematics.chmod007.chatgpt.site/#lean/v8) |
| 9 | [Sharp group sizes for identifying mixtures with lost labels](papers/lost-labels/paper.pdf) | [Explore](https://finite-mathematics.chmod007.chatgpt.site/#explore/v9) | [66 statements](https://finite-mathematics.chmod007.chatgpt.site/#lean/v9) |
| 10 | [Identifying mixtures when the lost labels change from group to group](papers/changing-blocks/paper.pdf) | [Explore](https://finite-mathematics.chmod007.chatgpt.site/#explore/v10) | [59 statements](https://finite-mathematics.chmod007.chatgpt.site/#lean/v10) |
| 11 | [Low-rank symmetric 0/1 matrices: the exponential count](papers/symmetric-rank/paper.pdf) | [Explore](https://finite-mathematics.chmod007.chatgpt.site/#explore/v11) | [148 statements](https://finite-mathematics.chmod007.chatgpt.site/#lean/v11) |

## 1. Beyond singularity: the uniform exponential rate for corank tails of random sign matrices

Version 2 · [pdfLaTeX PDF](papers/corank/paper.pdf) · [Typst PDF](papers/corank/paper-typst.pdf) · [TeX source](papers/corank/paper.tex) · [Typst source](papers/corank/paper.typ) · [Formalization record](formalization.yaml)

How likely is a random sign matrix to lose at least k dimensions? The Lean files give the uniform exponential rate with relative error O(1/log n) in the exponent for both signs and bits, on rectangles as well as squares. The leading counts and corrections for wide matrices and for proportional rank and deficiency at every width have written proofs only.

## 2. Fixed corank of random matrices with finitely supported entries: the exponential rate conjectured by Jain, Sah and Sawhney

Version 2 · [pdfLaTeX PDF](papers/finite-laws/paper.pdf) · [Typst PDF](papers/finite-laws/paper-typst.pdf) · [TeX source](papers/finite-laws/paper.tex) · [Typst source](papers/finite-laws/paper.typ) · [Formalization record](Review/FiniteLaw/formalization.yaml)

What changes when the entries can take more than two values or have unequal weights? The Lean files here cover the fixed-deficiency rate, nonuniform leading terms and selected varying-weight and counting results. For the full pattern sum on unrestricted squares, the Lean proofs here cover fixed deficiencies at least two. Section 22 also treats deficiency one.

## 3. A sharp comparison for fair signs and lazy walks

Version 1 · [pdfLaTeX PDF](papers/lazy-walks/paper.pdf) · [Typst PDF](papers/lazy-walks/paper-typst.pdf) · [TeX source](papers/lazy-walks/paper.tex) · [Typst source](papers/lazy-walks/paper.typ) · [Programs](papers/lazy-walks/README.md)

How much more often can a sum of fair signs hit a point than a walk that usually stays put can return to zero? The paper gives the sharp comparison, the transition to unbounded ratios and the equality cases.

## 4. A strict exponential gap for sign matrix singularity and a finite expansion for corank

Version 1 · [pdfLaTeX PDF](papers/expansion/paper.pdf) · [Typst PDF](papers/expansion/paper-typst.pdf) · [TeX source](papers/expansion/paper.tex) · [Typst source](papers/expansion/paper.typ) · [Programs](papers/expansion/code/scripts)

A square sign matrix is usually singular because two rows or columns agree up to sign. The paper proves that all other causes combined are exponentially less probable. It also gives a finite expansion for higher deficiencies. The four-term calculation for squares is proved on paper.

## 5. Equality cases for binary scalar products and two-level polytopes

Version 1 · [pdfLaTeX PDF](papers/binary-products/paper.pdf) · [Typst PDF](papers/binary-products/paper-typst.pdf) · [TeX source](papers/binary-products/paper.tex) · [Typst source](papers/binary-products/paper.typ) · [Programs](scripts/binary_products/README.md)

Two sets of vectors have all scalar products 0 or 1. The paper classifies equality in the size bounds conjectured by Kupavskii and Tsarev at every integer level and derives results on two-level polytopes. Edison Yi proved the bounds independently and made his proof public first. The [rank-six computation](papers/binary-products/enumeration/arguments/BasicCensus.md) includes its programs and checks.

## 6. How many clique counts are possible?

Version 1 · [pdfLaTeX PDF](papers/clique-counts/paper.pdf) · [Typst PDF](papers/clique-counts/paper-typst.pdf) · [TeX source](papers/clique-counts/paper.tex) · [Typst source](papers/clique-counts/paper.typ) · [Programs](scripts/clique_counts/README.md)

How many distinct numbers of cliques can graphs on the same number of vertices have? The paper determines the first two terms on a logarithmic scale and relates the possible counts to finite topologies.

## 7. How many different sizes can a cube section have?

Version 1 · [pdfLaTeX PDF](papers/cube-sections/paper.pdf) · [Typst PDF](papers/cube-sections/paper-typst.pdf) · [TeX source](papers/cube-sections/paper.tex) · [Typst source](papers/cube-sections/paper.typ) · [Programs](scripts/cube_sections/README.md)

Which sizes occur when a plane intersects a binary cube? The paper counts distinct sizes at fixed density, identifies sizes that clique counts miss and treats affine tests.

## 8. The singularity probability of dense random regular digraphs: the exact exponential rate

Version 1 · [pdfLaTeX PDF](papers/fixed-margins/paper.pdf) · [Typst PDF](papers/fixed-margins/paper-typst.pdf) · [TeX source](papers/fixed-margins/paper.tex) · [Typst source](papers/fixed-margins/paper.typ) · [Programs](papers/fixed-margins/code/scripts)

What happens to rank loss when a random binary table has fixed row and column sums? The paper obtains the exponential rate for dense margins and treats regular directed graphs. Its estimates for leading terms have additional hypotheses.

## 9. Sharp group sizes for identifying mixtures with lost labels

Version 1 · [pdfLaTeX PDF](papers/lost-labels/paper.pdf) · [Typst PDF](papers/lost-labels/paper-typst.pdf) · [TeX source](papers/lost-labels/paper.tex) · [Typst source](papers/lost-labels/paper.typ) · [Programs](scripts/lost_labels/README.md)

How many trials must share a hidden type for the reports to identify a mixture when labels disappear inside fixed blocks? The paper determines sharp group sizes for two kinds of competitors.

## 10. Identifying mixtures when the lost labels change from group to group

Version 1 · [pdfLaTeX PDF](papers/changing-blocks/paper.pdf) · [Typst PDF](papers/changing-blocks/paper-typst.pdf) · [TeX source](papers/changing-blocks/paper.tex) · [Typst source](papers/changing-blocks/paper.typ) · [Programs](scripts/changing_blocks/README.md)

What changes when each group loses a different block of labels? The paper identifies a threshold in the number of types beyond which no group size can guarantee recovery.

## 11. Low-rank symmetric 0/1 matrices: the exponential count

Version 3 · [pdfLaTeX PDF](papers/symmetric-rank/paper.pdf) · [Typst PDF](papers/symmetric-rank/paper-typst.pdf) · [TeX source](papers/symmetric-rank/paper.tex) · [Typst source](papers/symmetric-rank/paper.typ) · [Programs](papers/symmetric-rank/code/scripts)

The paper counts low-rank symmetric binary matrices with a free or zero diagonal. The root Lean estimates use a covering hypothesis. An [optional Lean project](papers/symmetric-rank/code/pfr/README.md) supplies the covering theorem for two rate estimates. Several structural results have written proofs only.

## Which statements have proofs here?

Each row links the precise Lean statements, their proofs and the configuration that compares them. The verification section of each paper explains differences and results outside this release.

Build the whole project with Lake, then inspect **one comparison at a time**. Import a single solution module to use its theorems. Some independent proofs in Papers 6, 10 and 11 use the same names for different local definitions. Importing all the solutions into one Lean file can cause a name conflict. Keep the matching statement file separate from its solution as well.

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
| lazy-walks | [`Review.LazyWalk.Challenge`](Review/LazyWalk/Challenge.lean) | [Proof](Review/LazyWalk/Solution.lean) | [17 targets](Review/LazyWalk/comparator.json) |
| lazy-walks | [`Review.WalkBase.Challenge`](Review/WalkBase/Challenge.lean) | [Proof](Review/WalkBase/Solution.lean) | [11 targets](Review/WalkBase/comparator.json) |
| lazy-walks | [`Review.Shift.Challenge`](Review/Shift/Challenge.lean) | [Proof](Review/Shift/Solution.lean) | [4 targets](Review/Shift/comparator.json) |
| lazy-walks | [`Review.PairEnergy.Challenge`](Review/PairEnergy/Challenge.lean) | [Proof](Review/PairEnergy/Solution.lean) | [4 targets](Review/PairEnergy/comparator.json) |
| lazy-walks | [`Review.WalkBalance.Challenge`](Review/WalkBalance/Challenge.lean) | [Proof](Review/WalkBalance/Solution.lean) | [1 target](Review/WalkBalance/comparator.json) |
| lazy-walks | [`Review.WalkCrossing.Challenge`](Review/WalkCrossing/Challenge.lean) | [Proof](Review/WalkCrossing/Solution.lean) | [11 targets](Review/WalkCrossing/comparator.json) |
| lazy-walks | [`Review.WalkDensity.Challenge`](Review/WalkDensity/Challenge.lean) | [Proof](Review/WalkDensity/Solution.lean) | [7 targets](Review/WalkDensity/comparator.json) |
| lazy-walks | [`Review.WalkDisplacement.Challenge`](Review/WalkDisplacement/Challenge.lean) | [Proof](Review/WalkDisplacement/Solution.lean) | [3 targets](Review/WalkDisplacement/comparator.json) |
| lazy-walks | [`Review.WalkMatrix.Challenge`](Review/WalkMatrix/Challenge.lean) | [Proof](Review/WalkMatrix/Solution.lean) | [8 targets](Review/WalkMatrix/comparator.json) |
| lazy-walks | [`Review.WalkGap.Challenge`](Review/WalkGap/Challenge.lean) | [Proof](Review/WalkGap/Solution.lean) | [6 targets](Review/WalkGap/comparator.json) |
| lazy-walks | [`Review.WalkVariable.Challenge`](Review/WalkVariable/Challenge.lean) | [Proof](Review/WalkVariable/Solution.lean) | [13 targets](Review/WalkVariable/comparator.json) |
| lazy-walks | [`Review.ExpansionConditionalMean.Challenge`](Review/ExpansionConditionalMean/Challenge.lean) | [Proof](Review/ExpansionConditionalMean/Solution.lean) | [3 targets](Review/ExpansionConditionalMean/comparator.json) |
| expansion | [`Review.ExpansionModular.Challenge`](Review/ExpansionModular/Challenge.lean) | [Proof](Review/ExpansionModular/Solution.lean) | [1 target](Review/ExpansionModular/comparator.json) |
| expansion | [`Review.ExpansionSmith.Challenge`](Review/ExpansionSmith/Challenge.lean) | [Proof](Review/ExpansionSmith/Solution.lean) | [1 target](Review/ExpansionSmith/comparator.json) |
| expansion | [`Review.ExpansionSquare.Challenge`](Review/ExpansionSquare/Challenge.lean) | [Proof](Review/ExpansionSquare/Solution.lean) | [2 targets](Review/ExpansionSquare/comparator.json) |
| expansion | [`Review.ExpansionSingularity.Challenge`](Review/ExpansionSingularity/Challenge.lean) | [Proof](Review/ExpansionSingularity/Solution.lean) | [2 targets](Review/ExpansionSingularity/comparator.json) |
| expansion | [`Review.ExpansionProjection.Challenge`](Review/ExpansionProjection/Challenge.lean) | [Proof](Review/ExpansionProjection/Solution.lean) | [2 targets](Review/ExpansionProjection/comparator.json) |
| expansion | [`Review.ExpansionCompress.Challenge`](Review/ExpansionCompress/Challenge.lean) | [Proof](Review/ExpansionCompress/Solution.lean) | [1 target](Review/ExpansionCompress/comparator.json) |
| expansion | [`Review.ExpansionExclusions.Challenge`](Review/ExpansionExclusions/Challenge.lean) | [Proof](Review/ExpansionExclusions/Solution.lean) | [2 targets](Review/ExpansionExclusions/comparator.json) |
| expansion | [`Review.ExpansionPrescribed.Challenge`](Review/ExpansionPrescribed/Challenge.lean) | [Proof](Review/ExpansionPrescribed/Solution.lean) | [1 target](Review/ExpansionPrescribed/comparator.json) |
| expansion | [`Review.ExpansionLocalization.Challenge`](Review/ExpansionLocalization/Challenge.lean) | [Proof](Review/ExpansionLocalization/Solution.lean) | [3 targets](Review/ExpansionLocalization/comparator.json) |
| expansion | [`Review.ExpansionFinite.Challenge`](Review/ExpansionFinite/Challenge.lean) | [Proof](Review/ExpansionFinite/Solution.lean) | [2 targets](Review/ExpansionFinite/comparator.json) |
| expansion | [`Review.ExpansionEndpoint.Challenge`](Review/ExpansionEndpoint/Challenge.lean) | [Proof](Review/ExpansionEndpoint/Solution.lean) | [2 targets](Review/ExpansionEndpoint/comparator.json) |
| expansion | [`Review.ExpansionSpan.Challenge`](Review/ExpansionSpan/Challenge.lean) | [Proof](Review/ExpansionSpan/Solution.lean) | [3 targets](Review/ExpansionSpan/comparator.json) |
| expansion | [`Review.ExpansionExplicit.Challenge`](Review/ExpansionExplicit/Challenge.lean) | [Proof](Review/ExpansionExplicit/Solution.lean) | [15 targets](Review/ExpansionExplicit/comparator.json) |
| expansion | [`Review.ExpansionExplicitWindow.Challenge`](Review/ExpansionExplicitWindow/Challenge.lean) | [Proof](Review/ExpansionExplicitWindow/Solution.lean) | [7 targets](Review/ExpansionExplicitWindow/comparator.json) |
| expansion | [`Review.ExpansionConverse.Challenge`](Review/ExpansionConverse/Challenge.lean) | [Proof](Review/ExpansionConverse/Solution.lean) | [4 targets](Review/ExpansionConverse/comparator.json) |
| expansion | [`Review.ExpansionTransferCorrection.Challenge`](Review/ExpansionTransferCorrection/Challenge.lean) | [Proof](Review/ExpansionTransferCorrection/Solution.lean) | [4 targets](Review/ExpansionTransferCorrection/comparator.json) |
| expansion | [`Review.ExpansionCores.Challenge`](Review/ExpansionCores/Challenge.lean) | [Proof](Review/ExpansionCores/Solution.lean) | [4 targets](Review/ExpansionCores/comparator.json) |
| expansion | [`Review.ExpansionFourCube.Challenge`](Review/ExpansionFourCube/Challenge.lean) | [Proof](Review/ExpansionFourCube/Solution.lean) | [2 targets](Review/ExpansionFourCube/comparator.json) |
| expansion | [`Review.ExpansionCharts.Challenge`](Review/ExpansionCharts/Challenge.lean) | [Proof](Review/ExpansionCharts/Solution.lean) | [6 targets](Review/ExpansionCharts/comparator.json) |
| expansion | [`Review.ExpansionLifts.Challenge`](Review/ExpansionLifts/Challenge.lean) | [Proof](Review/ExpansionLifts/Solution.lean) | [1 target](Review/ExpansionLifts/comparator.json) |
| expansion | [`Review.ExpansionDirections.Challenge`](Review/ExpansionDirections/Challenge.lean) | [Proof](Review/ExpansionDirections/Solution.lean) | [7 targets](Review/ExpansionDirections/comparator.json) |
| expansion | [`Review.ExpansionCorrection.Challenge`](Review/ExpansionCorrection/Challenge.lean) | [Proof](Review/ExpansionCorrection/Solution.lean) | [4 targets](Review/ExpansionCorrection/comparator.json) |
| expansion | [`Review.ExpansionLeaders.Challenge`](Review/ExpansionLeaders/Challenge.lean) | [Proof](Review/ExpansionLeaders/Solution.lean) | [9 targets](Review/ExpansionLeaders/comparator.json) |
| expansion | [`Review.ExpansionMarked.Challenge`](Review/ExpansionMarked/Challenge.lean) | [Proof](Review/ExpansionMarked/Solution.lean) | [4 targets](Review/ExpansionMarked/comparator.json) |
| expansion | [`Review.ExpansionWindows.Challenge`](Review/ExpansionWindows/Challenge.lean) | [Proof](Review/ExpansionWindows/Solution.lean) | [8 targets](Review/ExpansionWindows/comparator.json) |
| expansion | [`Review.ExpansionBias.Challenge`](Review/ExpansionBias/Challenge.lean) | [Proof](Review/ExpansionBias/Solution.lean) | [9 targets](Review/ExpansionBias/comparator.json) |
| expansion | [`Review.ExpansionProfile.Challenge`](Review/ExpansionProfile/Challenge.lean) | [Proof](Review/ExpansionProfile/Solution.lean) | [13 targets](Review/ExpansionProfile/comparator.json) |
| expansion | [`Review.ExpansionObjections.Challenge`](Review/ExpansionObjections/Challenge.lean) | [Proof](Review/ExpansionObjections/Solution.lean) | [8 targets](Review/ExpansionObjections/comparator.json) |
| expansion | [`Review.ExpansionKnown.Challenge`](Review/ExpansionKnown/Challenge.lean) | [Proof](Review/ExpansionKnown/Solution.lean) | [3 targets](Review/ExpansionKnown/comparator.json) |
| expansion | [`Review.ExpansionSteps.Challenge`](Review/ExpansionSteps/Challenge.lean) | [Proof](Review/ExpansionSteps/Solution.lean) | [3 targets](Review/ExpansionSteps/comparator.json) |
| expansion | [`Review.ExpansionTransferKnown.Challenge`](Review/ExpansionTransferKnown/Challenge.lean) | [Proof](Review/ExpansionTransferKnown/Solution.lean) | [5 targets](Review/ExpansionTransferKnown/comparator.json) |
| binary-products | [`Review.ProductSizeEquality.Challenge`](Review/ProductSizeEquality/Challenge.lean) | [Proof](Review/ProductSizeEquality/Solution.lean) | [6 targets](Review/ProductSizeEquality/comparator.json) |
| binary-products | [`Review.ProductOrders.Challenge`](Review/ProductOrders/Challenge.lean) | [Proof](Review/ProductOrders/Solution.lean) | [6 targets](Review/ProductOrders/comparator.json) |
| binary-products | [`Review.ProductSizes.Challenge`](Review/ProductSizes/Challenge.lean) | [Proof](Review/ProductSizes/Solution.lean) | [6 targets](Review/ProductSizes/comparator.json) |
| binary-products | [`Review.ProductEnvelope.Challenge`](Review/ProductEnvelope/Challenge.lean) | [Proof](Review/ProductEnvelope/Solution.lean) | [3 targets](Review/ProductEnvelope/comparator.json) |
| binary-products | [`Review.BinaryProducts.Challenge`](Review/BinaryProducts/Challenge.lean) | [Proof](Review/BinaryProducts/Solution.lean) | [5 targets](Review/BinaryProducts/comparator.json) |
| binary-products | [`Review.ProductEquality.Challenge`](Review/ProductEquality/Challenge.lean) | [Proof](Review/ProductEquality/Solution.lean) | [2 targets](Review/ProductEquality/comparator.json) |
| binary-products | [`Review.ProductZero.Challenge`](Review/ProductZero/Challenge.lean) | [Proof](Review/ProductZero/Solution.lean) | [5 targets](Review/ProductZero/comparator.json) |
| binary-products | [`Review.ProductOrigin.Challenge`](Review/ProductOrigin/Challenge.lean) | [Proof](Review/ProductOrigin/Solution.lean) | [6 targets](Review/ProductOrigin/comparator.json) |
| binary-products | [`Review.ProductPolytopes.Challenge`](Review/ProductPolytopes/Challenge.lean) | [Proof](Review/ProductPolytopes/Solution.lean) | [5 targets](Review/ProductPolytopes/comparator.json) |
| binary-products | [`Review.ProductFaces.Challenge`](Review/ProductFaces/Challenge.lean) | [Proof](Review/ProductFaces/Solution.lean) | [3 targets](Review/ProductFaces/comparator.json) |
| binary-products | [`Review.ProductDirections.Challenge`](Review/ProductDirections/Challenge.lean) | [Proof](Review/ProductDirections/Solution.lean) | [5 targets](Review/ProductDirections/comparator.json) |
| binary-products | [`Review.ProductStrict.Challenge`](Review/ProductStrict/Challenge.lean) | [Proof](Review/ProductStrict/Solution.lean) | [3 targets](Review/ProductStrict/comparator.json) |
| binary-products | [`Review.ProductBasic.Challenge`](Review/ProductBasic/Challenge.lean) | [Proof](Review/ProductBasic/Solution.lean) | [3 targets](Review/ProductBasic/comparator.json) |
| binary-products | [`Review.ProductBasicSharp.Challenge`](Review/ProductBasicSharp/Challenge.lean) | [Proof](Review/ProductBasicSharp/Solution.lean) | [3 targets](Review/ProductBasicSharp/comparator.json) |
| binary-products | [`Review.ProductSplit.Challenge`](Review/ProductSplit/Challenge.lean) | [Proof](Review/ProductSplit/Solution.lean) | [3 targets](Review/ProductSplit/comparator.json) |
| binary-products | [`Review.ProductDeletion.Challenge`](Review/ProductDeletion/Challenge.lean) | [Proof](Review/ProductDeletion/Solution.lean) | [4 targets](Review/ProductDeletion/comparator.json) |
| binary-products | [`Review.ProductFurther.Challenge`](Review/ProductFurther/Challenge.lean) | [Proof](Review/ProductFurther/Solution.lean) | [5 targets](Review/ProductFurther/comparator.json) |
| binary-products | [`Review.ProductSpectrum.Challenge`](Review/ProductSpectrum/Challenge.lean) | [Proof](Review/ProductSpectrum/Solution.lean) | [3 targets](Review/ProductSpectrum/comparator.json) |
| binary-products | [`Review.ProductCounts.Challenge`](Review/ProductCounts/Challenge.lean) | [Proof](Review/ProductCounts/Solution.lean) | [3 targets](Review/ProductCounts/comparator.json) |
| binary-products | [`Review.ProductPopulation.Challenge`](Review/ProductPopulation/Challenge.lean) | [Proof](Review/ProductPopulation/Solution.lean) | [4 targets](Review/ProductPopulation/comparator.json) |
| binary-products | [`Review.ProductGraphs.Challenge`](Review/ProductGraphs/Challenge.lean) | [Proof](Review/ProductGraphs/Solution.lean) | [10 targets](Review/ProductGraphs/comparator.json) |
| binary-products | [`Review.ProductClasses.Challenge`](Review/ProductClasses/Challenge.lean) | [Proof](Review/ProductClasses/Solution.lean) | [6 targets](Review/ProductClasses/comparator.json) |
| binary-products | [`Review.ProductLevelOne.Challenge`](Review/ProductLevelOne/Challenge.lean) | [Proof](Review/ProductLevelOne/Solution.lean) | [5 targets](Review/ProductLevelOne/comparator.json) |
| binary-products | [`Review.ProductMaximalPairs.Challenge`](Review/ProductMaximalPairs/Challenge.lean) | [Proof](Review/ProductMaximalPairs/Solution.lean) | [6 targets](Review/ProductMaximalPairs/comparator.json) |
| binary-products | [`Review.ProductExtremalPolytopes.Challenge`](Review/ProductExtremalPolytopes/Challenge.lean) | [Proof](Review/ProductExtremalPolytopes/Solution.lean) | [5 targets](Review/ProductExtremalPolytopes/comparator.json) |
| binary-products | [`Review.ProductTrianglePairs.Challenge`](Review/ProductTrianglePairs/Challenge.lean) | [Proof](Review/ProductTrianglePairs/Solution.lean) | [7 targets](Review/ProductTrianglePairs/comparator.json) |
| binary-products | [`Review.ProductStandardSets.Challenge`](Review/ProductStandardSets/Challenge.lean) | [Proof](Review/ProductStandardSets/Solution.lean) | [5 targets](Review/ProductStandardSets/comparator.json) |
| binary-products | [`Review.ProductTightPairs.Challenge`](Review/ProductTightPairs/Challenge.lean) | [Proof](Review/ProductTightPairs/Solution.lean) | [11 targets](Review/ProductTightPairs/comparator.json) |
| binary-products | [`Review.ProductThresholdTable.Challenge`](Review/ProductThresholdTable/Challenge.lean) | [Proof](Review/ProductThresholdTable/Solution.lean) | [1 target](Review/ProductThresholdTable/comparator.json) |
| binary-products | [`Review.ProductParityGraphs.Challenge`](Review/ProductParityGraphs/Challenge.lean) | [Proof](Review/ProductParityGraphs/Solution.lean) | [6 targets](Review/ProductParityGraphs/comparator.json) |
| binary-products | [`Review.ProductReconstruction.Challenge`](Review/ProductReconstruction/Challenge.lean) | [Proof](Review/ProductReconstruction/Solution.lean) | [9 targets](Review/ProductReconstruction/comparator.json) |
| binary-products | [`Review.ProductQuotas.Challenge`](Review/ProductQuotas/Challenge.lean) | [Proof](Review/ProductQuotas/Solution.lean) | [5 targets](Review/ProductQuotas/comparator.json) |
| binary-products | [`Review.ProductOscillation.Challenge`](Review/ProductOscillation/Challenge.lean) | [Proof](Review/ProductOscillation/Solution.lean) | [6 targets](Review/ProductOscillation/comparator.json) |
| binary-products | [`Review.ProductShortList.Challenge`](Review/ProductShortList/Challenge.lean) | [Proof](Review/ProductShortList/Solution.lean) | [4 targets](Review/ProductShortList/comparator.json) |
| binary-products | [`Review.ProductComplete.Challenge`](Review/ProductComplete/Challenge.lean) | [Proof](Review/ProductComplete/Solution.lean) | [4 targets](Review/ProductComplete/comparator.json) |
| clique-counts | [`Review.CliqueCounts.Challenge`](Review/CliqueCounts/Challenge.lean) | [Proof](Review/CliqueCounts/Solution.lean) | [6 targets](Review/CliqueCounts/comparator.json) |
| clique-counts | [`Review.CliqueExamples.Challenge`](Review/CliqueExamples/Challenge.lean) | [Proof](Review/CliqueExamples/Solution.lean) | [11 targets](Review/CliqueExamples/comparator.json) |
| clique-counts | [`Review.CliqueConstruction.Challenge`](Review/CliqueConstruction/Challenge.lean) | [Proof](Review/CliqueConstruction/Solution.lean) | [2 targets](Review/CliqueConstruction/comparator.json) |
| clique-counts | [`Review.CliqueSteps.Challenge`](Review/CliqueSteps/Challenge.lean) | [Proof](Review/CliqueSteps/Solution.lean) | [15 targets](Review/CliqueSteps/comparator.json) |
| clique-counts | [`Review.CliqueSimulation.Challenge`](Review/CliqueSimulation/Challenge.lean) | [Proof](Review/CliqueSimulation/Solution.lean) | [1 target](Review/CliqueSimulation/comparator.json) |
| clique-counts | [`Review.CliqueMachine.Challenge`](Review/CliqueMachine/Challenge.lean) | [Proof](Review/CliqueMachine/Solution.lean) | [5 targets](Review/CliqueMachine/comparator.json) |
| clique-counts | [`Review.CliqueTopologies.Challenge`](Review/CliqueTopologies/Challenge.lean) | [Proof](Review/CliqueTopologies/Solution.lean) | [5 targets](Review/CliqueTopologies/comparator.json) |
| clique-counts | [`Review.CliqueOrderRanges.Challenge`](Review/CliqueOrderRanges/Challenge.lean) | [Proof](Review/CliqueOrderRanges/Solution.lean) | [2 targets](Review/CliqueOrderRanges/comparator.json) |
| clique-counts | [`Review.CliqueLeastPoints.Challenge`](Review/CliqueLeastPoints/Challenge.lean) | [Proof](Review/CliqueLeastPoints/Solution.lean) | [2 targets](Review/CliqueLeastPoints/comparator.json) |
| clique-counts | [`Review.CliqueOrderSteps.Challenge`](Review/CliqueOrderSteps/Challenge.lean) | [Proof](Review/CliqueOrderSteps/Solution.lean) | [11 targets](Review/CliqueOrderSteps/comparator.json) |
| clique-counts | [`Review.CliqueTopologyGap.Challenge`](Review/CliqueTopologyGap/Challenge.lean) | [Proof](Review/CliqueTopologyGap/Solution.lean) | [3 targets](Review/CliqueTopologyGap/comparator.json) |
| clique-counts | [`Review.CliqueTopologySmall.Challenge`](Review/CliqueTopologySmall/Challenge.lean) | [Proof](Review/CliqueTopologySmall/Solution.lean) | [2 targets](Review/CliqueTopologySmall/comparator.json) |
| clique-counts | [`Review.CliqueTopologySearch.Challenge`](Review/CliqueTopologySearch/Challenge.lean) | [Proof](Review/CliqueTopologySearch/Solution.lean) | [1 target](Review/CliqueTopologySearch/comparator.json) |
| clique-counts | [`Review.CliqueTopologyEleven.Challenge`](Review/CliqueTopologyEleven/Challenge.lean) | [Proof](Review/CliqueTopologyEleven/Solution.lean) | [1 target](Review/CliqueTopologyEleven/comparator.json) |
| clique-counts | [`Review.CliqueSystemSteps.Challenge`](Review/CliqueSystemSteps/Challenge.lean) | [Proof](Review/CliqueSystemSteps/Solution.lean) | [7 targets](Review/CliqueSystemSteps/comparator.json) |
| clique-counts | [`Review.CliqueWindowRanges.Challenge`](Review/CliqueWindowRanges/Challenge.lean) | [Proof](Review/CliqueWindowRanges/Solution.lean) | [2 targets](Review/CliqueWindowRanges/comparator.json) |
| clique-counts | [`Review.CliqueWindows.Challenge`](Review/CliqueWindows/Challenge.lean) | [Proof](Review/CliqueWindows/Solution.lean) | [4 targets](Review/CliqueWindows/comparator.json) |
| clique-counts | [`Review.CliqueWriting.Challenge`](Review/CliqueWriting/Challenge.lean) | [Proof](Review/CliqueWriting/Solution.lean) | [8 targets](Review/CliqueWriting/comparator.json) |
| cube-sections | [`Review.CubeSections.Challenge`](Review/CubeSections/Challenge.lean) | [Proof](Review/CubeSections/Solution.lean) | [9 targets](Review/CubeSections/comparator.json) |
| cube-sections | [`Review.CubeSectionGap.Challenge`](Review/CubeSectionGap/Challenge.lean) | [Proof](Review/CubeSectionGap/Solution.lean) | [10 targets](Review/CubeSectionGap/comparator.json) |
| cube-sections | [`Review.CubeSectionLeading.Challenge`](Review/CubeSectionLeading/Challenge.lean) | [Proof](Review/CubeSectionLeading/Solution.lean) | [10 targets](Review/CubeSectionLeading/comparator.json) |
| cube-sections | [`Review.CubeSectionQuasi.Challenge`](Review/CubeSectionQuasi/Challenge.lean) | [Proof](Review/CubeSectionQuasi/Solution.lean) | [2 targets](Review/CubeSectionQuasi/comparator.json) |
| cube-sections | [`Review.CubeSectionSteps.Challenge`](Review/CubeSectionSteps/Challenge.lean) | [Proof](Review/CubeSectionSteps/Solution.lean) | [15 targets](Review/CubeSectionSteps/comparator.json) |
| cube-sections | [`Review.CubeSectionLanguages.Challenge`](Review/CubeSectionLanguages/Challenge.lean) | [Proof](Review/CubeSectionLanguages/Solution.lean) | [11 targets](Review/CubeSectionLanguages/comparator.json) |
| cube-sections | [`Review.CubeSectionCoclones.Challenge`](Review/CubeSectionCoclones/Challenge.lean) | [Proof](Review/CubeSectionCoclones/Solution.lean) | [7 targets](Review/CubeSectionCoclones/comparator.json) |
| cube-sections | [`Review.CubeSectionExamples.Challenge`](Review/CubeSectionExamples/Challenge.lean) | [Proof](Review/CubeSectionExamples/Solution.lean) | [3 targets](Review/CubeSectionExamples/comparator.json) |
| cube-sections | [`Review.CubeSectionOrderType.Challenge`](Review/CubeSectionOrderType/Challenge.lean) | [Proof](Review/CubeSectionOrderType/Solution.lean) | [2 targets](Review/CubeSectionOrderType/comparator.json) |
| cube-sections | [`Review.CubeSectionThresholds.Challenge`](Review/CubeSectionThresholds/Challenge.lean) | [Proof](Review/CubeSectionThresholds/Solution.lean) | [5 targets](Review/CubeSectionThresholds/comparator.json) |
| cube-sections | [`Review.CubeSectionArity.Challenge`](Review/CubeSectionArity/Challenge.lean) | [Proof](Review/CubeSectionArity/Solution.lean) | [2 targets](Review/CubeSectionArity/comparator.json) |
| cube-sections | [`Review.CubeSectionRate.Challenge`](Review/CubeSectionRate/Challenge.lean) | [Proof](Review/CubeSectionRate/Solution.lean) | [5 targets](Review/CubeSectionRate/comparator.json) |
| cube-sections | [`Review.CubeSectionNormal.Challenge`](Review/CubeSectionNormal/Challenge.lean) | [Proof](Review/CubeSectionNormal/Solution.lean) | [1 target](Review/CubeSectionNormal/comparator.json) |
| cube-sections | [`Review.CubeSectionStrict.Challenge`](Review/CubeSectionStrict/Challenge.lean) | [Proof](Review/CubeSectionStrict/Solution.lean) | [11 targets](Review/CubeSectionStrict/comparator.json) |
| cube-sections | [`Review.CubeSectionSearch.Challenge`](Review/CubeSectionSearch/Challenge.lean) | [Proof](Review/CubeSectionSearch/Solution.lean) | [4 targets](Review/CubeSectionSearch/comparator.json) |
| fixed-margins | [`Review.RegularSwitch.Challenge`](Review/RegularSwitch/Challenge.lean) | [Proof](Review/RegularSwitch/Solution.lean) | [4 targets](Review/RegularSwitch/comparator.json) |
| fixed-margins | [`Review.MarginCost.Challenge`](Review/MarginCost/Challenge.lean) | [Proof](Review/MarginCost/Solution.lean) | [5 targets](Review/MarginCost/comparator.json) |
| fixed-margins | [`Review.MarginMasks.Challenge`](Review/MarginMasks/Challenge.lean) | [Proof](Review/MarginMasks/Solution.lean) | [1 target](Review/MarginMasks/comparator.json) |
| fixed-margins | [`Review.MarginLowRank.Challenge`](Review/MarginLowRank/Challenge.lean) | [Proof](Review/MarginLowRank/Solution.lean) | [6 targets](Review/MarginLowRank/comparator.json) |
| fixed-margins | [`Review.MarginLower.Challenge`](Review/MarginLower/Challenge.lean) | [Proof](Review/MarginLower/Solution.lean) | [2 targets](Review/MarginLower/comparator.json) |
| fixed-margins | [`Review.MarginRelations.Challenge`](Review/MarginRelations/Challenge.lean) | [Proof](Review/MarginRelations/Solution.lean) | [1 target](Review/MarginRelations/comparator.json) |
| fixed-margins | [`Review.MarginMost.Challenge`](Review/MarginMost/Challenge.lean) | [Proof](Review/MarginMost/Solution.lean) | [1 target](Review/MarginMost/comparator.json) |
| fixed-margins | [`Review.MarginEntropyBlocks.Challenge`](Review/MarginEntropyBlocks/Challenge.lean) | [Proof](Review/MarginEntropyBlocks/Solution.lean) | [2 targets](Review/MarginEntropyBlocks/comparator.json) |
| fixed-margins | [`Review.MarginEntropy.Challenge`](Review/MarginEntropy/Challenge.lean) | [Proof](Review/MarginEntropy/Solution.lean) | [1 target](Review/MarginEntropy/comparator.json) |
| fixed-margins | [`Review.MarginEntropyRate.Challenge`](Review/MarginEntropyRate/Challenge.lean) | [Proof](Review/MarginEntropyRate/Solution.lean) | [1 target](Review/MarginEntropyRate/comparator.json) |
| fixed-margins | [`Review.MarginRate.Challenge`](Review/MarginRate/Challenge.lean) | [Proof](Review/MarginRate/Solution.lean) | [3 targets](Review/MarginRate/comparator.json) |
| fixed-margins | [`Review.MarginDigraph.Challenge`](Review/MarginDigraph/Challenge.lean) | [Proof](Review/MarginDigraph/Solution.lean) | [2 targets](Review/MarginDigraph/comparator.json) |
| fixed-margins | [`Review.MarginLoops.Challenge`](Review/MarginLoops/Challenge.lean) | [Proof](Review/MarginLoops/Solution.lean) | [1 target](Review/MarginLoops/comparator.json) |
| fixed-margins | [`Review.MarginSystem.Challenge`](Review/MarginSystem/Challenge.lean) | [Proof](Review/MarginSystem/Solution.lean) | [2 targets](Review/MarginSystem/comparator.json) |
| fixed-margins | [`Review.MarginHalf.Challenge`](Review/MarginHalf/Challenge.lean) | [Proof](Review/MarginHalf/Solution.lean) | [6 targets](Review/MarginHalf/comparator.json) |
| fixed-margins | [`Review.MarginMinRank.Challenge`](Review/MarginMinRank/Challenge.lean) | [Proof](Review/MarginMinRank/Solution.lean) | [1 target](Review/MarginMinRank/comparator.json) |
| fixed-margins | [`Review.MarginDigraphFull.Challenge`](Review/MarginDigraphFull/Challenge.lean) | [Proof](Review/MarginDigraphFull/Solution.lean) | [2 targets](Review/MarginDigraphFull/comparator.json) |
| fixed-margins | [`Review.MarginLoopsFull.Challenge`](Review/MarginLoopsFull/Challenge.lean) | [Proof](Review/MarginLoopsFull/Solution.lean) | [2 targets](Review/MarginLoopsFull/comparator.json) |
| fixed-margins | [`Review.MarginPairs.Challenge`](Review/MarginPairs/Challenge.lean) | [Proof](Review/MarginPairs/Solution.lean) | [4 targets](Review/MarginPairs/comparator.json) |
| fixed-margins | [`Review.MarginSingle.Challenge`](Review/MarginSingle/Challenge.lean) | [Proof](Review/MarginSingle/Solution.lean) | [1 target](Review/MarginSingle/comparator.json) |
| fixed-margins | [`Review.MarginSquareFamily.Challenge`](Review/MarginSquareFamily/Challenge.lean) | [Proof](Review/MarginSquareFamily/Solution.lean) | [1 target](Review/MarginSquareFamily/comparator.json) |
| fixed-margins | [`Review.MarginLocalGain.Challenge`](Review/MarginLocalGain/Challenge.lean) | [Proof](Review/MarginLocalGain/Solution.lean) | [2 targets](Review/MarginLocalGain/comparator.json) |
| fixed-margins | [`Review.MarginMatchRate.Challenge`](Review/MarginMatchRate/Challenge.lean) | [Proof](Review/MarginMatchRate/Solution.lean) | [4 targets](Review/MarginMatchRate/comparator.json) |
| fixed-margins | [`Review.MarginPolyFull.Challenge`](Review/MarginPolyFull/Challenge.lean) | [Proof](Review/MarginPolyFull/Solution.lean) | [8 targets](Review/MarginPolyFull/comparator.json) |
| lost-labels | [`Review.LostLabels.Challenge`](Review/LostLabels/Challenge.lean) | [Proof](Review/LostLabels/Solution.lean) | [3 targets](Review/LostLabels/comparator.json) |
| lost-labels | [`Review.LostPrinciple.Challenge`](Review/LostPrinciple/Challenge.lean) | [Proof](Review/LostPrinciple/Solution.lean) | [5 targets](Review/LostPrinciple/comparator.json) |
| lost-labels | [`Review.LostCycle.Challenge`](Review/LostCycle/Challenge.lean) | [Proof](Review/LostCycle/Solution.lean) | [5 targets](Review/LostCycle/comparator.json) |
| lost-labels | [`Review.LostReports.Challenge`](Review/LostReports/Challenge.lean) | [Proof](Review/LostReports/Solution.lean) | [1 target](Review/LostReports/comparator.json) |
| lost-labels | [`Review.LostReflection.Challenge`](Review/LostReflection/Challenge.lean) | [Proof](Review/LostReflection/Solution.lean) | [2 targets](Review/LostReflection/comparator.json) |
| lost-labels | [`Review.LostNameless.Challenge`](Review/LostNameless/Challenge.lean) | [Proof](Review/LostNameless/Solution.lean) | [2 targets](Review/LostNameless/comparator.json) |
| lost-labels | [`Review.LostDihedral.Challenge`](Review/LostDihedral/Challenge.lean) | [Proof](Review/LostDihedral/Solution.lean) | [1 target](Review/LostDihedral/comparator.json) |
| lost-labels | [`Review.LostStable.Challenge`](Review/LostStable/Challenge.lean) | [Proof](Review/LostStable/Solution.lean) | [3 targets](Review/LostStable/comparator.json) |
| lost-labels | [`Review.LostStableSharp.Challenge`](Review/LostStableSharp/Challenge.lean) | [Proof](Review/LostStableSharp/Solution.lean) | [1 target](Review/LostStableSharp/comparator.json) |
| lost-labels | [`Review.LostStableSteps.Challenge`](Review/LostStableSteps/Challenge.lean) | [Proof](Review/LostStableSteps/Solution.lean) | [2 targets](Review/LostStableSteps/comparator.json) |
| lost-labels | [`Review.LostEmpirical.Challenge`](Review/LostEmpirical/Challenge.lean) | [Proof](Review/LostEmpirical/Solution.lean) | [1 target](Review/LostEmpirical/comparator.json) |
| lost-labels | [`Review.LostMoves.Challenge`](Review/LostMoves/Challenge.lean) | [Proof](Review/LostMoves/Solution.lean) | [2 targets](Review/LostMoves/comparator.json) |
| lost-labels | [`Review.LostRiskLower.Challenge`](Review/LostRiskLower/Challenge.lean) | [Proof](Review/LostRiskLower/Solution.lean) | [2 targets](Review/LostRiskLower/comparator.json) |
| lost-labels | [`Review.LostRisk.Challenge`](Review/LostRisk/Challenge.lean) | [Proof](Review/LostRisk/Solution.lean) | [3 targets](Review/LostRisk/comparator.json) |
| lost-labels | [`Review.LostBudgetEqual.Challenge`](Review/LostBudgetEqual/Challenge.lean) | [Proof](Review/LostBudgetEqual/Solution.lean) | [1 target](Review/LostBudgetEqual/comparator.json) |
| lost-labels | [`Review.LostBudgetTwo.Challenge`](Review/LostBudgetTwo/Challenge.lean) | [Proof](Review/LostBudgetTwo/Solution.lean) | [1 target](Review/LostBudgetTwo/comparator.json) |
| lost-labels | [`Review.LostBudgetLower.Challenge`](Review/LostBudgetLower/Challenge.lean) | [Proof](Review/LostBudgetLower/Solution.lean) | [3 targets](Review/LostBudgetLower/comparator.json) |
| lost-labels | [`Review.LostTypicalBounds.Challenge`](Review/LostTypicalBounds/Challenge.lean) | [Proof](Review/LostTypicalBounds/Solution.lean) | [4 targets](Review/LostTypicalBounds/comparator.json) |
| lost-labels | [`Review.LostTypicalThree.Challenge`](Review/LostTypicalThree/Challenge.lean) | [Proof](Review/LostTypicalThree/Solution.lean) | [3 targets](Review/LostTypicalThree/comparator.json) |
| lost-labels | [`Review.LostTypicalFour.Challenge`](Review/LostTypicalFour/Challenge.lean) | [Proof](Review/LostTypicalFour/Solution.lean) | [3 targets](Review/LostTypicalFour/comparator.json) |
| lost-labels | [`Review.LostRandomTargets.Challenge`](Review/LostRandomTargets/Challenge.lean) | [Proof](Review/LostRandomTargets/Solution.lean) | [4 targets](Review/LostRandomTargets/comparator.json) |
| lost-labels | [`Review.LostRandomGrid.Challenge`](Review/LostRandomGrid/Challenge.lean) | [Proof](Review/LostRandomGrid/Solution.lean) | [1 target](Review/LostRandomGrid/comparator.json) |
| lost-labels | [`Review.LostBudget.Challenge`](Review/LostBudget/Challenge.lean) | [Proof](Review/LostBudget/Solution.lean) | [2 targets](Review/LostBudget/comparator.json) |
| lost-labels | [`Review.LostTypicalGeneral.Challenge`](Review/LostTypicalGeneral/Challenge.lean) | [Proof](Review/LostTypicalGeneral/Solution.lean) | [1 target](Review/LostTypicalGeneral/comparator.json) |
| lost-labels | [`Review.LostRandomZeros.Challenge`](Review/LostRandomZeros/Challenge.lean) | [Proof](Review/LostRandomZeros/Solution.lean) | [1 target](Review/LostRandomZeros/comparator.json) |
| lost-labels | [`Review.LostRandomNear.Challenge`](Review/LostRandomNear/Challenge.lean) | [Proof](Review/LostRandomNear/Solution.lean) | [1 target](Review/LostRandomNear/comparator.json) |
| lost-labels | [`Review.LostRandomFolding.Challenge`](Review/LostRandomFolding/Challenge.lean) | [Proof](Review/LostRandomFolding/Solution.lean) | [1 target](Review/LostRandomFolding/comparator.json) |
| lost-labels | [`Review.LostRandomGauss.Challenge`](Review/LostRandomGauss/Challenge.lean) | [Proof](Review/LostRandomGauss/Solution.lean) | [1 target](Review/LostRandomGauss/comparator.json) |
| lost-labels | [`Review.LostRandomLifting.Challenge`](Review/LostRandomLifting/Challenge.lean) | [Proof](Review/LostRandomLifting/Solution.lean) | [1 target](Review/LostRandomLifting/comparator.json) |
| lost-labels | [`Review.LostRandomConstants.Challenge`](Review/LostRandomConstants/Challenge.lean) | [Proof](Review/LostRandomConstants/Solution.lean) | [4 targets](Review/LostRandomConstants/comparator.json) |
| lost-labels | [`Review.LostRandomCount.Challenge`](Review/LostRandomCount/Challenge.lean) | [Proof](Review/LostRandomCount/Solution.lean) | [1 target](Review/LostRandomCount/comparator.json) |
| changing-blocks | [`Review.ChangingBlocks.Challenge`](Review/ChangingBlocks/Challenge.lean) | [Proof](Review/ChangingBlocks/Solution.lean) | [10 targets](Review/ChangingBlocks/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksSpan.Challenge`](Review/ChangingBlocksSpan/Challenge.lean) | [Proof](Review/ChangingBlocksSpan/Solution.lean) | [6 targets](Review/ChangingBlocksSpan/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksGrowth.Challenge`](Review/ChangingBlocksGrowth/Challenge.lean) | [Proof](Review/ChangingBlocksGrowth/Solution.lean) | [1 target](Review/ChangingBlocksGrowth/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksRandom.Challenge`](Review/ChangingBlocksRandom/Challenge.lean) | [Proof](Review/ChangingBlocksRandom/Solution.lean) | [1 target](Review/ChangingBlocksRandom/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksHull.Challenge`](Review/ChangingBlocksHull/Challenge.lean) | [Proof](Review/ChangingBlocksHull/Solution.lean) | [1 target](Review/ChangingBlocksHull/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksError.Challenge`](Review/ChangingBlocksError/Challenge.lean) | [Proof](Review/ChangingBlocksError/Solution.lean) | [4 targets](Review/ChangingBlocksError/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksLinear.Challenge`](Review/ChangingBlocksLinear/Challenge.lean) | [Proof](Review/ChangingBlocksLinear/Solution.lean) | [4 targets](Review/ChangingBlocksLinear/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksThree.Challenge`](Review/ChangingBlocksThree/Challenge.lean) | [Proof](Review/ChangingBlocksThree/Solution.lean) | [2 targets](Review/ChangingBlocksThree/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksReflections.Challenge`](Review/ChangingBlocksReflections/Challenge.lean) | [Proof](Review/ChangingBlocksReflections/Solution.lean) | [2 targets](Review/ChangingBlocksReflections/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksAlgebra.Challenge`](Review/ChangingBlocksAlgebra/Challenge.lean) | [Proof](Review/ChangingBlocksAlgebra/Solution.lean) | [2 targets](Review/ChangingBlocksAlgebra/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksNear.Challenge`](Review/ChangingBlocksNear/Challenge.lean) | [Proof](Review/ChangingBlocksNear/Solution.lean) | [1 target](Review/ChangingBlocksNear/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksRates.Challenge`](Review/ChangingBlocksRates/Challenge.lean) | [Proof](Review/ChangingBlocksRates/Solution.lean) | [3 targets](Review/ChangingBlocksRates/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksTransfer.Challenge`](Review/ChangingBlocksTransfer/Challenge.lean) | [Proof](Review/ChangingBlocksTransfer/Solution.lean) | [1 target](Review/ChangingBlocksTransfer/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksSampling.Challenge`](Review/ChangingBlocksSampling/Challenge.lean) | [Proof](Review/ChangingBlocksSampling/Solution.lean) | [2 targets](Review/ChangingBlocksSampling/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksRisk.Challenge`](Review/ChangingBlocksRisk/Challenge.lean) | [Proof](Review/ChangingBlocksRisk/Solution.lean) | [4 targets](Review/ChangingBlocksRisk/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksBudgetEqual.Challenge`](Review/ChangingBlocksBudgetEqual/Challenge.lean) | [Proof](Review/ChangingBlocksBudgetEqual/Solution.lean) | [2 targets](Review/ChangingBlocksBudgetEqual/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksBudget.Challenge`](Review/ChangingBlocksBudget/Challenge.lean) | [Proof](Review/ChangingBlocksBudget/Solution.lean) | [2 targets](Review/ChangingBlocksBudget/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksRemarks.Challenge`](Review/ChangingBlocksRemarks/Challenge.lean) | [Proof](Review/ChangingBlocksRemarks/Solution.lean) | [8 targets](Review/ChangingBlocksRemarks/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksFour.Challenge`](Review/ChangingBlocksFour/Challenge.lean) | [Proof](Review/ChangingBlocksFour/Solution.lean) | [1 target](Review/ChangingBlocksFour/comparator.json) |
| changing-blocks | [`Review.ChangingBlocksThrough.Challenge`](Review/ChangingBlocksThrough/Challenge.lean) | [Proof](Review/ChangingBlocksThrough/Solution.lean) | [2 targets](Review/ChangingBlocksThrough/comparator.json) |
| symmetric-rank | [`Review.SymmetricLower.Challenge`](Review/SymmetricLower/Challenge.lean) | [Proof](Review/SymmetricLower/Solution.lean) | [8 targets](Review/SymmetricLower/comparator.json) |
| symmetric-rank | [`Review.SymmetricPositions.Challenge`](Review/SymmetricPositions/Challenge.lean) | [Proof](Review/SymmetricPositions/Solution.lean) | [4 targets](Review/SymmetricPositions/comparator.json) |
| symmetric-rank | [`Review.SymmCountPivot.Challenge`](Review/SymmCountPivot/Challenge.lean) | [Proof](Review/SymmCountPivot/Solution.lean) | [4 targets](Review/SymmCountPivot/comparator.json) |
| symmetric-rank | [`Review.SymmCountStructure.Challenge`](Review/SymmCountStructure/Challenge.lean) | [Proof](Review/SymmCountStructure/Solution.lean) | [3 targets](Review/SymmCountStructure/comparator.json) |
| symmetric-rank | [`Review.SymmCountEncoding.Challenge`](Review/SymmCountEncoding/Challenge.lean) | [Proof](Review/SymmCountEncoding/Solution.lean) | [2 targets](Review/SymmCountEncoding/comparator.json) |
| symmetric-rank | [`Review.SymmCountCollision.Challenge`](Review/SymmCountCollision/Challenge.lean) | [Proof](Review/SymmCountCollision/Solution.lean) | [3 targets](Review/SymmCountCollision/comparator.json) |
| symmetric-rank | [`Review.SymmCountMixing.Challenge`](Review/SymmCountMixing/Challenge.lean) | [Proof](Review/SymmCountMixing/Solution.lean) | [1 target](Review/SymmCountMixing/comparator.json) |
| symmetric-rank | [`Review.SymmCountCharacter.Challenge`](Review/SymmCountCharacter/Challenge.lean) | [Proof](Review/SymmCountCharacter/Solution.lean) | [1 target](Review/SymmCountCharacter/comparator.json) |
| symmetric-rank | [`Review.SymmCountSampling.Challenge`](Review/SymmCountSampling/Challenge.lean) | [Proof](Review/SymmCountSampling/Solution.lean) | [2 targets](Review/SymmCountSampling/comparator.json) |
| symmetric-rank | [`Review.SymmCountRectangle.Challenge`](Review/SymmCountRectangle/Challenge.lean) | [Proof](Review/SymmCountRectangle/Solution.lean) | [1 target](Review/SymmCountRectangle/comparator.json) |
| symmetric-rank | [`Review.SymmCountControl.Challenge`](Review/SymmCountControl/Challenge.lean) | [Proof](Review/SymmCountControl/Solution.lean) | [1 target](Review/SymmCountControl/comparator.json) |
| symmetric-rank | [`Review.SymmCountMain.Challenge`](Review/SymmCountMain/Challenge.lean) | [Proof](Review/SymmCountMain/Solution.lean) | [2 targets](Review/SymmCountMain/comparator.json) |
| symmetric-rank | [`Review.SymmSharpRate.Challenge`](Review/SymmSharpRate/Challenge.lean) | [Proof](Review/SymmSharpRate/Solution.lean) | [2 targets](Review/SymmSharpRate/comparator.json) |
| symmetric-rank | [`Review.SymmCountNaming.Challenge`](Review/SymmCountNaming/Challenge.lean) | [Proof](Review/SymmCountNaming/Solution.lean) | [1 target](Review/SymmCountNaming/comparator.json) |
| symmetric-rank | [`Review.SymmCountRecovery.Challenge`](Review/SymmCountRecovery/Challenge.lean) | [Proof](Review/SymmCountRecovery/Solution.lean) | [1 target](Review/SymmCountRecovery/comparator.json) |
| symmetric-rank | [`Review.SymmNamingPeeling.Challenge`](Review/SymmNamingPeeling/Challenge.lean) | [Proof](Review/SymmNamingPeeling/Solution.lean) | [1 target](Review/SymmNamingPeeling/comparator.json) |
| symmetric-rank | [`Review.SymmNamingBox.Challenge`](Review/SymmNamingBox/Challenge.lean) | [Proof](Review/SymmNamingBox/Solution.lean) | [1 target](Review/SymmNamingBox/comparator.json) |
| symmetric-rank | [`Review.SymmNamingGrowth.Challenge`](Review/SymmNamingGrowth/Challenge.lean) | [Proof](Review/SymmNamingGrowth/Solution.lean) | [1 target](Review/SymmNamingGrowth/comparator.json) |
| symmetric-rank | [`Review.SymmFirstSpaces.Challenge`](Review/SymmFirstSpaces/Challenge.lean) | [Proof](Review/SymmFirstSpaces/Solution.lean) | [2 targets](Review/SymmFirstSpaces/comparator.json) |
| symmetric-rank | [`Review.SymmFirstBound.Challenge`](Review/SymmFirstBound/Challenge.lean) | [Proof](Review/SymmFirstBound/Solution.lean) | [2 targets](Review/SymmFirstBound/comparator.json) |
| symmetric-rank | [`Review.SymmFirstCount.Challenge`](Review/SymmFirstCount/Challenge.lean) | [Proof](Review/SymmFirstCount/Solution.lean) | [4 targets](Review/SymmFirstCount/comparator.json) |
| symmetric-rank | [`Review.SymmPrimeSpread.Challenge`](Review/SymmPrimeSpread/Challenge.lean) | [Proof](Review/SymmPrimeSpread/Solution.lean) | [4 targets](Review/SymmPrimeSpread/comparator.json) |
| symmetric-rank | [`Review.SymmPrimeShort.Challenge`](Review/SymmPrimeShort/Challenge.lean) | [Proof](Review/SymmPrimeShort/Solution.lean) | [2 targets](Review/SymmPrimeShort/comparator.json) |
| symmetric-rank | [`Review.SymmPrimeSampling.Challenge`](Review/SymmPrimeSampling/Challenge.lean) | [Proof](Review/SymmPrimeSampling/Solution.lean) | [2 targets](Review/SymmPrimeSampling/comparator.json) |
| symmetric-rank | [`Review.SymmBiasExpose.Challenge`](Review/SymmBiasExpose/Challenge.lean) | [Proof](Review/SymmBiasExpose/Solution.lean) | [3 targets](Review/SymmBiasExpose/comparator.json) |
| symmetric-rank | [`Review.SymmBiasTemplates.Challenge`](Review/SymmBiasTemplates/Challenge.lean) | [Proof](Review/SymmBiasTemplates/Solution.lean) | [4 targets](Review/SymmBiasTemplates/comparator.json) |
| symmetric-rank | [`Review.SymmBiasSigns.Challenge`](Review/SymmBiasSigns/Challenge.lean) | [Proof](Review/SymmBiasSigns/Solution.lean) | [1 target](Review/SymmBiasSigns/comparator.json) |
| symmetric-rank | [`Review.SymmBiasLog.Challenge`](Review/SymmBiasLog/Challenge.lean) | [Proof](Review/SymmBiasLog/Solution.lean) | [1 target](Review/SymmBiasLog/comparator.json) |
| symmetric-rank | [`Review.SymmBlockArrays.Challenge`](Review/SymmBlockArrays/Challenge.lean) | [Proof](Review/SymmBlockArrays/Solution.lean) | [4 targets](Review/SymmBlockArrays/comparator.json) |
| symmetric-rank | [`Review.SymmNameImplications.Challenge`](Review/SymmNameImplications/Challenge.lean) | [Proof](Review/SymmNameImplications/Solution.lean) | [5 targets](Review/SymmNameImplications/comparator.json) |
| symmetric-rank | [`Review.SymmNameFlats.Challenge`](Review/SymmNameFlats/Challenge.lean) | [Proof](Review/SymmNameFlats/Solution.lean) | [5 targets](Review/SymmNameFlats/comparator.json) |
| symmetric-rank | [`Review.SymmNameSeam.Challenge`](Review/SymmNameSeam/Challenge.lean) | [Proof](Review/SymmNameSeam/Solution.lean) | [4 targets](Review/SymmNameSeam/comparator.json) |
| symmetric-rank | [`Review.SymmNameAtlas.Challenge`](Review/SymmNameAtlas/Challenge.lean) | [Proof](Review/SymmNameAtlas/Solution.lean) | [2 targets](Review/SymmNameAtlas/comparator.json) |
| symmetric-rank | [`Review.SymmNameSharp.Challenge`](Review/SymmNameSharp/Challenge.lean) | [Proof](Review/SymmNameSharp/Solution.lean) | [4 targets](Review/SymmNameSharp/comparator.json) |
| symmetric-rank | [`Review.SymmPrimeRectangle.Challenge`](Review/SymmPrimeRectangle/Challenge.lean) | [Proof](Review/SymmPrimeRectangle/Solution.lean) | [4 targets](Review/SymmPrimeRectangle/comparator.json) |
| symmetric-rank | [`Review.SymmPrimeCatalogue.Challenge`](Review/SymmPrimeCatalogue/Challenge.lean) | [Proof](Review/SymmPrimeCatalogue/Solution.lean) | [3 targets](Review/SymmPrimeCatalogue/comparator.json) |
| symmetric-rank | [`Review.SymmDeduction.Challenge`](Review/SymmDeduction/Challenge.lean) | [Proof](Review/SymmDeduction/Solution.lean) | [4 targets](Review/SymmDeduction/comparator.json) |
| symmetric-rank | [`Review.SymmBiasRate.Challenge`](Review/SymmBiasRate/Challenge.lean) | [Proof](Review/SymmBiasRate/Solution.lean) | [2 targets](Review/SymmBiasRate/comparator.json) |
| symmetric-rank | [`Review.SymmBlockRank.Challenge`](Review/SymmBlockRank/Challenge.lean) | [Proof](Review/SymmBlockRank/Solution.lean) | [1 target](Review/SymmBlockRank/comparator.json) |
| symmetric-rank | [`Review.SymmDiagonal.Challenge`](Review/SymmDiagonal/Challenge.lean) | [Proof](Review/SymmDiagonal/Solution.lean) | [4 targets](Review/SymmDiagonal/comparator.json) |
| symmetric-rank | [`Review.SymmFixedSpace.Challenge`](Review/SymmFixedSpace/Challenge.lean) | [Proof](Review/SymmFixedSpace/Solution.lean) | [3 targets](Review/SymmFixedSpace/comparator.json) |
| symmetric-rank | [`Review.SymmFixedNaming.Challenge`](Review/SymmFixedNaming/Challenge.lean) | [Proof](Review/SymmFixedNaming/Solution.lean) | [3 targets](Review/SymmFixedNaming/comparator.json) |
| symmetric-rank | [`Review.SymmNullity.Challenge`](Review/SymmNullity/Challenge.lean) | [Proof](Review/SymmNullity/Solution.lean) | [2 targets](Review/SymmNullity/comparator.json) |
| symmetric-rank | [`Review.SymmSeparation.Challenge`](Review/SymmSeparation/Challenge.lean) | [Proof](Review/SymmSeparation/Solution.lean) | [6 targets](Review/SymmSeparation/comparator.json) |
| symmetric-rank | [`Review.SymmNameCore.Challenge`](Review/SymmNameCore/Challenge.lean) | [Proof](Review/SymmNameCore/Solution.lean) | [4 targets](Review/SymmNameCore/comparator.json) |
| symmetric-rank | [`Review.SymmNameHosts.Challenge`](Review/SymmNameHosts/Challenge.lean) | [Proof](Review/SymmNameHosts/Solution.lean) | [1 target](Review/SymmNameHosts/comparator.json) |
| symmetric-rank | [`Review.SymmNameForms.Challenge`](Review/SymmNameForms/Challenge.lean) | [Proof](Review/SymmNameForms/Solution.lean) | [2 targets](Review/SymmNameForms/comparator.json) |
| symmetric-rank | [`Review.SymmGridCount.Challenge`](Review/SymmGridCount/Challenge.lean) | [Proof](Review/SymmGridCount/Solution.lean) | [4 targets](Review/SymmGridCount/comparator.json) |
| symmetric-rank | [`Review.SymmGridLaws.Challenge`](Review/SymmGridLaws/Challenge.lean) | [Proof](Review/SymmGridLaws/Solution.lean) | [1 target](Review/SymmGridLaws/comparator.json) |
| symmetric-rank | [`Review.SymmTextAttain.Challenge`](Review/SymmTextAttain/Challenge.lean) | [Proof](Review/SymmTextAttain/Solution.lean) | [4 targets](Review/SymmTextAttain/comparator.json) |
| symmetric-rank | [`Review.SymmTextBlocks.Challenge`](Review/SymmTextBlocks/Challenge.lean) | [Proof](Review/SymmTextBlocks/Solution.lean) | [7 targets](Review/SymmTextBlocks/comparator.json) |
| symmetric-rank | [`Review.SymmTextPivots.Challenge`](Review/SymmTextPivots/Challenge.lean) | [Proof](Review/SymmTextPivots/Solution.lean) | [2 targets](Review/SymmTextPivots/comparator.json) |
| symmetric-rank | [`Review.SymmTextFail.Challenge`](Review/SymmTextFail/Challenge.lean) | [Proof](Review/SymmTextFail/Solution.lean) | [2 targets](Review/SymmTextFail/comparator.json) |
| symmetric-rank | [`Review.SymmTextFew.Challenge`](Review/SymmTextFew/Challenge.lean) | [Proof](Review/SymmTextFew/Solution.lean) | [1 target](Review/SymmTextFew/comparator.json) |

## Reproduce the papers and proofs

Each main paper comes in two editions made from one Typst manuscript. The primary PDF is set in pdfLaTeX. The Typst source of record imports the shared template and bibliography in [papers/template](papers/template).

For the primary edition use TeX Live 2026, including Latin Modern, AMS, mathtools, booktabs, enumitem, microtype, xcolor and hyperref. In the paper's directory run both passes with any `diagram-*.pdf` files beside `paper.tex`.

```sh
export SOURCE_DATE_EPOCH=1798416000
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

For the alternative PDF use the Python package `typst==0.15.2`, which reports Typst 0.15.1 in the PDFs. Compile `papers/<topic>/paper.typ` with this repository as the project root. Write the result to `paper-typst.pdf`.

Use the [pinned Lean version](lean-toolchain). The first command fetches the compiled Mathlib. The default build includes the statement and proof modules. The finite clique searches need substantial memory. On a memory-constrained machine, build `Review.CliqueTopologyProof.Search15Six` and `Review.CliqueTopologyProof.Search15Few` one at a time before the full build. Comparator needs a host that permits its sandbox. Run the commands for the root project from this directory.

```sh
lake exe cache get
lake build
for config in comparator.json Review/*/comparator.json; do
    test -f "$config" || continue
    lake comparator --config "$config" || exit 1
done
```

The root project has 254 comparison configurations. The statement files contain `sorry` where a proof belongs. The solution files supply the proofs. Comparator checks that the two agree and lists the axioms used. Comparing each formal statement with the claim in the paper requires a separate reading.

## Authorship and licence

AI systems contributed to the research, proofs, programs and writing. Each article describes the scope of the formal checks. Errors may remain in the mathematics or its formalization. The papers are [CC0 1.0](papers/LICENSE.md). The code is [MIT](LICENSE).

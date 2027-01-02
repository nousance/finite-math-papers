# Statements and proofs

**EXPERIMENTAL AI PRODUCTION** · [Papers and complete editions](README.md)

The main Lean project contains 1,815 statements in 446 comparisons. Papers 1–11 account for 1,068 statements. Twelve of the companion papers account for another 747. Each group appears once, under the article that reports the count. Other articles sometimes cite the same group. Each challenge states the tasks using proof placeholders. Inspect its solution separately.

The [two additional estimates for Paper 11](papers/symmetric-rank/code/pfr/README.md) use a separate project. The [extension modules](FiniteMath/Extensions/README.md) check individual steps outside the 446 comparison groups. Neither is included in the totals above.

## Paper 1

[Beyond singularity: the uniform exponential rate for corank tails of random sign matrices](papers/corank/paper.pdf) · Volume 1, part A · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/1>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [corank](papers/corank/paper.pdf) | [`Signs`](Challenge.lean) | [Solution](Solution.lean) | [2](comparator.json) |
| [corank](papers/corank/paper.pdf) | [`CorankBits`](Review/CorankBits/Challenge.lean) | [Solution](Review/CorankBits/Solution.lean) | [7](Review/CorankBits/comparator.json) |
| [corank](papers/corank/paper.pdf) | [`CorankExplicit`](Review/CorankExplicit/Challenge.lean) | [Solution](Review/CorankExplicit/Solution.lean) | [3](Review/CorankExplicit/comparator.json) |
| [corank](papers/corank/paper.pdf) | [`CorankLog`](Review/CorankLog/Challenge.lean) | [Solution](Review/CorankLog/Solution.lean) | [3](Review/CorankLog/comparator.json) |
| [corank](papers/corank/paper.pdf) | [`CorankFast`](Review/CorankFast/Challenge.lean) | [Solution](Review/CorankFast/Solution.lean) | [3](Review/CorankFast/comparator.json) |
| [corank](papers/corank/paper.pdf) | [`CorankFastLemmas`](Review/CorankFastLemmas/Challenge.lean) | [Solution](Review/CorankFastLemmas/Solution.lean) | [2](Review/CorankFastLemmas/comparator.json) |
| [corank](papers/corank/paper.pdf) | [`CorankLow`](Review/CorankLow/Challenge.lean) | [Solution](Review/CorankLow/Solution.lean) | [2](Review/CorankLow/comparator.json) |
| [corank](papers/corank/paper.pdf) | [`CorankTransition`](Review/CorankTransition/Challenge.lean) | [Solution](Review/CorankTransition/Solution.lean) | [7](Review/CorankTransition/comparator.json) |
| [corank](papers/corank/paper.pdf) | [`CorankFinite`](Review/CorankFinite/Challenge.lean) | [Solution](Review/CorankFinite/Solution.lean) | [6](Review/CorankFinite/comparator.json) |

[Selected calculations](FiniteMath/Extensions/README.md) · 4 Lean files. These verify individual steps.

<a id="paper-12"></a>

## Paper 1a

[Rare ranks to exponential precision](papers/corank/companions/rank-precision.pdf) · Volume 1, part B · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/1a>)

The proof is in the paper. This edition has no separate Lean comparison or calculation for it.

## Paper 2

[Fixed corank of random matrices with finitely supported entries: the exponential rate conjectured by Jain, Sah and Sawhney](papers/finite-laws/paper.pdf) · Volume 2 · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/2>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [finite-laws](papers/finite-laws/paper.pdf) | [`FiniteLaw`](Review/FiniteLaw/Challenge.lean) | [Solution](Review/FiniteLaw/Solution.lean) | [6](Review/FiniteLaw/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`Multiplicative`](Review/Multiplicative/Challenge.lean) | [Solution](Review/Multiplicative/Solution.lean) | [4](Review/Multiplicative/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`MovingRate`](Review/MovingRate/Challenge.lean) | [Solution](Review/MovingRate/Solution.lean) | [1](Review/MovingRate/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`MovingPatterns`](Review/MovingPatterns/Challenge.lean) | [Solution](Review/MovingPatterns/Solution.lean) | [1](Review/MovingPatterns/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawSupport`](Review/LawSupport/Challenge.lean) | [Solution](Review/LawSupport/Solution.lean) | [1](Review/LawSupport/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawHistogram`](Review/LawHistogram/Challenge.lean) | [Solution](Review/LawHistogram/Solution.lean) | [3](Review/LawHistogram/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawPairs`](Review/LawPairs/Challenge.lean) | [Solution](Review/LawPairs/Solution.lean) | [4](Review/LawPairs/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawExamples`](Review/LawExamples/Challenge.lean) | [Solution](Review/LawExamples/Solution.lean) | [18](Review/LawExamples/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawLemmas`](Review/LawLemmas/Challenge.lean) | [Solution](Review/LawLemmas/Solution.lean) | [3](Review/LawLemmas/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawSmoothing`](Review/LawSmoothing/Challenge.lean) | [Solution](Review/LawSmoothing/Solution.lean) | [12](Review/LawSmoothing/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawEveryCorank`](Review/LawEveryCorank/Challenge.lean) | [Solution](Review/LawEveryCorank/Solution.lean) | [4](Review/LawEveryCorank/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawEverySteps`](Review/LawEverySteps/Challenge.lean) | [Solution](Review/LawEverySteps/Solution.lean) | [5](Review/LawEverySteps/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawEveryError`](Review/LawEveryError/Challenge.lean) | [Solution](Review/LawEveryError/Solution.lean) | [2](Review/LawEveryError/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawProper`](Review/LawProper/Challenge.lean) | [Solution](Review/LawProper/Solution.lean) | [3](Review/LawProper/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawSampling`](Review/LawSampling/Challenge.lean) | [Solution](Review/LawSampling/Solution.lean) | [1](Review/LawSampling/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawSquare`](Review/LawSquare/Challenge.lean) | [Solution](Review/LawSquare/Solution.lean) | [2](Review/LawSquare/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawOne`](Review/LawOne/Challenge.lean) | [Solution](Review/LawOne/Solution.lean) | [4](Review/LawOne/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawSplitting`](Review/LawSplitting/Challenge.lean) | [Solution](Review/LawSplitting/Solution.lean) | [9](Review/LawSplitting/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawBlocks`](Review/LawBlocks/Challenge.lean) | [Solution](Review/LawBlocks/Solution.lean) | [7](Review/LawBlocks/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawIntro`](Review/LawIntro/Challenge.lean) | [Solution](Review/LawIntro/Solution.lean) | [3](Review/LawIntro/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawCounts`](Review/LawCounts/Challenge.lean) | [Solution](Review/LawCounts/Solution.lean) | [2](Review/LawCounts/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawConstants`](Review/LawConstants/Challenge.lean) | [Solution](Review/LawConstants/Solution.lean) | [5](Review/LawConstants/comparator.json) |
| [finite-laws](papers/finite-laws/paper.pdf) | [`LawScalar`](Review/LawScalar/Challenge.lean) | [Solution](Review/LawScalar/Solution.lean) | [4](Review/LawScalar/comparator.json) |

[Selected calculations](FiniteMath/Extensions/README.md) · 2 Lean files. These verify individual steps.

## Paper 3

[A sharp comparison for fair signs and lazy walks](papers/lazy-walks/paper.pdf) · Volume 3 · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/3>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`LazyWalk`](Review/LazyWalk/Challenge.lean) | [Solution](Review/LazyWalk/Solution.lean) | [17](Review/LazyWalk/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`WalkRange`](Review/WalkRange/Challenge.lean) | [Solution](Review/WalkRange/Solution.lean) | [8](Review/WalkRange/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`WalkBase`](Review/WalkBase/Challenge.lean) | [Solution](Review/WalkBase/Solution.lean) | [11](Review/WalkBase/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`Shift`](Review/Shift/Challenge.lean) | [Solution](Review/Shift/Solution.lean) | [4](Review/Shift/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`PairEnergy`](Review/PairEnergy/Challenge.lean) | [Solution](Review/PairEnergy/Solution.lean) | [4](Review/PairEnergy/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`WalkBalance`](Review/WalkBalance/Challenge.lean) | [Solution](Review/WalkBalance/Solution.lean) | [1](Review/WalkBalance/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`WalkCrossing`](Review/WalkCrossing/Challenge.lean) | [Solution](Review/WalkCrossing/Solution.lean) | [11](Review/WalkCrossing/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`WalkDensity`](Review/WalkDensity/Challenge.lean) | [Solution](Review/WalkDensity/Solution.lean) | [7](Review/WalkDensity/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`WalkDisplacement`](Review/WalkDisplacement/Challenge.lean) | [Solution](Review/WalkDisplacement/Solution.lean) | [3](Review/WalkDisplacement/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`WalkMatrix`](Review/WalkMatrix/Challenge.lean) | [Solution](Review/WalkMatrix/Solution.lean) | [8](Review/WalkMatrix/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`WalkGap`](Review/WalkGap/Challenge.lean) | [Solution](Review/WalkGap/Solution.lean) | [6](Review/WalkGap/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`WalkVariable`](Review/WalkVariable/Challenge.lean) | [Solution](Review/WalkVariable/Solution.lean) | [13](Review/WalkVariable/comparator.json) |
| [lazy-walks](papers/lazy-walks/paper.pdf) | [`ExpansionConditionalMean`](Review/ExpansionConditionalMean/Challenge.lean) | [Solution](Review/ExpansionConditionalMean/Solution.lean) | [3](Review/ExpansionConditionalMean/comparator.json) |

## Paper 4

[A strict exponential gap for sign matrix singularity and a finite expansion for corank](papers/expansion/paper.pdf) · Volume 4, part A · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/4>)

**How to check the two objections.** Read [Appendix A.1](papers/expansion/paper.pdf#page=73), then open [the statements](Review/ExpansionObjections/Challenge.lean) or [the proofs](Review/ExpansionObjections/Solution.lean). The directory contains several independent results.

* `extra_lower` counts the three-row family. `extra_exceeds` proves that it exceeds Irmatov’s (2.18) for every n ≥ 18.
* `strict_support` gives the four-row example separating the two events in (3.13). It quantifies over all real coefficients. The conclusion uses indices 1 and 3, the second and fourth rows.
* The weighted estimate in (2.20), the recovery of the large-support upper bound and the [sharp probability formulas in Section 25](papers/expansion/paper.pdf#page=69) have written arguments. The four-term estimate used there depends on Lemma 5.3 of Hu, Song and Wu.

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [expansion](papers/expansion/paper.pdf) | [`ExpansionModular`](Review/ExpansionModular/Challenge.lean) | [Solution](Review/ExpansionModular/Solution.lean) | [1](Review/ExpansionModular/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionSmith`](Review/ExpansionSmith/Challenge.lean) | [Solution](Review/ExpansionSmith/Solution.lean) | [1](Review/ExpansionSmith/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionSquare`](Review/ExpansionSquare/Challenge.lean) | [Solution](Review/ExpansionSquare/Solution.lean) | [2](Review/ExpansionSquare/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionSingularity`](Review/ExpansionSingularity/Challenge.lean) | [Solution](Review/ExpansionSingularity/Solution.lean) | [2](Review/ExpansionSingularity/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionProjection`](Review/ExpansionProjection/Challenge.lean) | [Solution](Review/ExpansionProjection/Solution.lean) | [2](Review/ExpansionProjection/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionCompress`](Review/ExpansionCompress/Challenge.lean) | [Solution](Review/ExpansionCompress/Solution.lean) | [1](Review/ExpansionCompress/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionExclusions`](Review/ExpansionExclusions/Challenge.lean) | [Solution](Review/ExpansionExclusions/Solution.lean) | [2](Review/ExpansionExclusions/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionPrescribed`](Review/ExpansionPrescribed/Challenge.lean) | [Solution](Review/ExpansionPrescribed/Solution.lean) | [1](Review/ExpansionPrescribed/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionLocalization`](Review/ExpansionLocalization/Challenge.lean) | [Solution](Review/ExpansionLocalization/Solution.lean) | [3](Review/ExpansionLocalization/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionFinite`](Review/ExpansionFinite/Challenge.lean) | [Solution](Review/ExpansionFinite/Solution.lean) | [2](Review/ExpansionFinite/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionEndpoint`](Review/ExpansionEndpoint/Challenge.lean) | [Solution](Review/ExpansionEndpoint/Solution.lean) | [2](Review/ExpansionEndpoint/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionSpan`](Review/ExpansionSpan/Challenge.lean) | [Solution](Review/ExpansionSpan/Solution.lean) | [3](Review/ExpansionSpan/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionExplicit`](Review/ExpansionExplicit/Challenge.lean) | [Solution](Review/ExpansionExplicit/Solution.lean) | [15](Review/ExpansionExplicit/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionExplicitWindow`](Review/ExpansionExplicitWindow/Challenge.lean) | [Solution](Review/ExpansionExplicitWindow/Solution.lean) | [7](Review/ExpansionExplicitWindow/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionConverse`](Review/ExpansionConverse/Challenge.lean) | [Solution](Review/ExpansionConverse/Solution.lean) | [4](Review/ExpansionConverse/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionTransferCorrection`](Review/ExpansionTransferCorrection/Challenge.lean) | [Solution](Review/ExpansionTransferCorrection/Solution.lean) | [4](Review/ExpansionTransferCorrection/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionCores`](Review/ExpansionCores/Challenge.lean) | [Solution](Review/ExpansionCores/Solution.lean) | [4](Review/ExpansionCores/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionFourCube`](Review/ExpansionFourCube/Challenge.lean) | [Solution](Review/ExpansionFourCube/Solution.lean) | [2](Review/ExpansionFourCube/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionCharts`](Review/ExpansionCharts/Challenge.lean) | [Solution](Review/ExpansionCharts/Solution.lean) | [6](Review/ExpansionCharts/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionLifts`](Review/ExpansionLifts/Challenge.lean) | [Solution](Review/ExpansionLifts/Solution.lean) | [1](Review/ExpansionLifts/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionDirections`](Review/ExpansionDirections/Challenge.lean) | [Solution](Review/ExpansionDirections/Solution.lean) | [7](Review/ExpansionDirections/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionCorrection`](Review/ExpansionCorrection/Challenge.lean) | [Solution](Review/ExpansionCorrection/Solution.lean) | [4](Review/ExpansionCorrection/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionLeaders`](Review/ExpansionLeaders/Challenge.lean) | [Solution](Review/ExpansionLeaders/Solution.lean) | [9](Review/ExpansionLeaders/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionMarked`](Review/ExpansionMarked/Challenge.lean) | [Solution](Review/ExpansionMarked/Solution.lean) | [4](Review/ExpansionMarked/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionWindows`](Review/ExpansionWindows/Challenge.lean) | [Solution](Review/ExpansionWindows/Solution.lean) | [8](Review/ExpansionWindows/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionBias`](Review/ExpansionBias/Challenge.lean) | [Solution](Review/ExpansionBias/Solution.lean) | [9](Review/ExpansionBias/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionProfile`](Review/ExpansionProfile/Challenge.lean) | [Solution](Review/ExpansionProfile/Solution.lean) | [13](Review/ExpansionProfile/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionObjections`](Review/ExpansionObjections/Challenge.lean) | [Solution](Review/ExpansionObjections/Solution.lean) | [9](Review/ExpansionObjections/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionKnown`](Review/ExpansionKnown/Challenge.lean) | [Solution](Review/ExpansionKnown/Solution.lean) | [3](Review/ExpansionKnown/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionSteps`](Review/ExpansionSteps/Challenge.lean) | [Solution](Review/ExpansionSteps/Solution.lean) | [3](Review/ExpansionSteps/comparator.json) |
| [expansion](papers/expansion/paper.pdf) | [`ExpansionTransferKnown`](Review/ExpansionTransferKnown/Challenge.lean) | [Solution](Review/ExpansionTransferKnown/Solution.lean) | [5](Review/ExpansionTransferKnown/comparator.json) |

<a id="paper-13"></a>

## Paper 4a

[Three terms for the corank of random sign matrices](papers/expansion/companions/terms.pdf) · Volume 4, part B · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/4a>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [terms](papers/expansion/companions/terms.pdf) | [`Expansion`](Review/Expansion/Challenge.lean) | [Solution](Review/Expansion/Solution.lean) | [7](Review/Expansion/comparator.json) |
| [terms](papers/expansion/companions/terms.pdf) | [`ExpansionTermsBits`](Review/ExpansionTermsBits/Challenge.lean) | [Solution](Review/ExpansionTermsBits/Solution.lean) | [5](Review/ExpansionTermsBits/comparator.json) |
| [terms](papers/expansion/companions/terms.pdf) | [`ExpansionTermsReduction`](Review/ExpansionTermsReduction/Challenge.lean) | [Solution](Review/ExpansionTermsReduction/Solution.lean) | [14](Review/ExpansionTermsReduction/comparator.json) |
| [terms](papers/expansion/companions/terms.pdf) | [`ExpansionReduceSteps`](Review/ExpansionReduceSteps/Challenge.lean) | [Solution](Review/ExpansionReduceSteps/Solution.lean) | [18](Review/ExpansionReduceSteps/comparator.json) |
| [terms](papers/expansion/companions/terms.pdf) | [`ExpansionReduceSquare`](Review/ExpansionReduceSquare/Challenge.lean) | [Solution](Review/ExpansionReduceSquare/Solution.lean) | [15](Review/ExpansionReduceSquare/comparator.json) |
| [terms](papers/expansion/companions/terms.pdf) | [`ExpansionTermsCounts`](Review/ExpansionTermsCounts/Challenge.lean) | [Solution](Review/ExpansionTermsCounts/Solution.lean) | [10](Review/ExpansionTermsCounts/comparator.json) |
| [terms](papers/expansion/companions/terms.pdf) | [`ExpansionInput`](Review/ExpansionInput/Challenge.lean) | [Solution](Review/ExpansionInput/Solution.lean) | [1](Review/ExpansionInput/comparator.json) |
| [terms](papers/expansion/companions/terms.pdf) | [`ExpansionGeometry`](Review/ExpansionGeometry/Challenge.lean) | [Solution](Review/ExpansionGeometry/Solution.lean) | [4](Review/ExpansionGeometry/comparator.json) |

<a id="paper-14"></a>

## Paper 4b

[A finite expansion for rank deficiency with rare zeros and biased signs](papers/expansion/companions/supplement.pdf) · Volume 4, part C · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/4b>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [supplement](papers/expansion/companions/supplement.pdf) | [`ExpansionSuppSampling`](Review/ExpansionSuppSampling/Challenge.lean) | [Solution](Review/ExpansionSuppSampling/Solution.lean) | [9](Review/ExpansionSuppSampling/comparator.json) |
| [supplement](papers/expansion/companions/supplement.pdf) | [`ExpansionSuppCores`](Review/ExpansionSuppCores/Challenge.lean) | [Solution](Review/ExpansionSuppCores/Solution.lean) | [11](Review/ExpansionSuppCores/comparator.json) |
| [supplement](papers/expansion/companions/supplement.pdf) | [`ExpansionSuppCopies`](Review/ExpansionSuppCopies/Challenge.lean) | [Solution](Review/ExpansionSuppCopies/Solution.lean) | [7](Review/ExpansionSuppCopies/comparator.json) |
| [supplement](papers/expansion/companions/supplement.pdf) | [`ExpansionSuppSupport`](Review/ExpansionSuppSupport/Challenge.lean) | [Solution](Review/ExpansionSuppSupport/Solution.lean) | [4](Review/ExpansionSuppSupport/comparator.json) |
| [supplement](papers/expansion/companions/supplement.pdf) | [`ExpansionSuppSpaces`](Review/ExpansionSuppSpaces/Challenge.lean) | [Solution](Review/ExpansionSuppSpaces/Solution.lean) | [14](Review/ExpansionSuppSpaces/comparator.json) |
| [supplement](papers/expansion/companions/supplement.pdf) | [`ExpansionSuppShares`](Review/ExpansionSuppShares/Challenge.lean) | [Solution](Review/ExpansionSuppShares/Solution.lean) | [8](Review/ExpansionSuppShares/comparator.json) |
| [supplement](papers/expansion/companions/supplement.pdf) | [`ExpansionSuppBounds`](Review/ExpansionSuppBounds/Challenge.lean) | [Solution](Review/ExpansionSuppBounds/Solution.lean) | [14](Review/ExpansionSuppBounds/comparator.json) |
| [supplement](papers/expansion/companions/supplement.pdf) | [`ExpansionSampling`](Review/ExpansionSampling/Challenge.lean) | [Solution](Review/ExpansionSampling/Solution.lean) | [3](Review/ExpansionSampling/comparator.json) |

<a id="paper-15"></a>

## Paper 4c

[A uniform rank expansion for rectangular sign matrices](papers/expansion/companions/rectangles.pdf) · Volume 4, part D · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/4c>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [rectangles](papers/expansion/companions/rectangles.pdf) | [`ExpansionOneSided`](Review/ExpansionOneSided/Challenge.lean) | [Solution](Review/ExpansionOneSided/Solution.lean) | [4](Review/ExpansionOneSided/comparator.json) |
| [rectangles](papers/expansion/companions/rectangles.pdf) | [`ExpansionInterior`](Review/ExpansionInterior/Challenge.lean) | [Solution](Review/ExpansionInterior/Solution.lean) | [1](Review/ExpansionInterior/comparator.json) |
| [rectangles](papers/expansion/companions/rectangles.pdf) | [`ExpansionAllShapes`](Review/ExpansionAllShapes/Challenge.lean) | [Solution](Review/ExpansionAllShapes/Solution.lean) | [1](Review/ExpansionAllShapes/comparator.json) |
| [rectangles](papers/expansion/companions/rectangles.pdf) | [`ExpansionRectLocal`](Review/ExpansionRectLocal/Challenge.lean) | [Solution](Review/ExpansionRectLocal/Solution.lean) | [9](Review/ExpansionRectLocal/comparator.json) |
| [rectangles](papers/expansion/companions/rectangles.pdf) | [`ExpansionRectExample`](Review/ExpansionRectExample/Challenge.lean) | [Solution](Review/ExpansionRectExample/Solution.lean) | [9](Review/ExpansionRectExample/comparator.json) |
| [rectangles](papers/expansion/companions/rectangles.pdf) | [`ExpansionRectSteps`](Review/ExpansionRectSteps/Challenge.lean) | [Solution](Review/ExpansionRectSteps/Solution.lean) | [12](Review/ExpansionRectSteps/comparator.json) |

<a id="paper-16"></a>

## Paper 4d

[The second term in the singularity probability of a random sign matrix](papers/expansion/companions/second-term.pdf) · Volume 4, part E · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/4d>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [second-term](papers/expansion/companions/second-term.pdf) | [`ExpansionSwitch`](Review/ExpansionSwitch/Challenge.lean) | [Solution](Review/ExpansionSwitch/Solution.lean) | [3](Review/ExpansionSwitch/comparator.json) |
| [second-term](papers/expansion/companions/second-term.pdf) | [`ExpansionTwoTerms`](Review/ExpansionTwoTerms/Challenge.lean) | [Solution](Review/ExpansionTwoTerms/Solution.lean) | [3](Review/ExpansionTwoTerms/comparator.json) |
| [second-term](papers/expansion/companions/second-term.pdf) | [`ExpansionDenominator`](Review/ExpansionDenominator/Challenge.lean) | [Solution](Review/ExpansionDenominator/Solution.lean) | [3](Review/ExpansionDenominator/comparator.json) |
| [second-term](papers/expansion/companions/second-term.pdf) | [`ExpansionExtraVertices`](Review/ExpansionExtraVertices/Challenge.lean) | [Solution](Review/ExpansionExtraVertices/Solution.lean) | [3](Review/ExpansionExtraVertices/comparator.json) |
| [second-term](papers/expansion/companions/second-term.pdf) | [`ExpansionVertexMean`](Review/ExpansionVertexMean/Challenge.lean) | [Solution](Review/ExpansionVertexMean/Solution.lean) | [3](Review/ExpansionVertexMean/comparator.json) |
| [second-term](papers/expansion/companions/second-term.pdf) | [`ExpansionReplacement`](Review/ExpansionReplacement/Challenge.lean) | [Solution](Review/ExpansionReplacement/Solution.lean) | [6](Review/ExpansionReplacement/comparator.json) |
| [second-term](papers/expansion/companions/second-term.pdf) | [`ExpansionReplacementTools`](Review/ExpansionReplacementTools/Challenge.lean) | [Solution](Review/ExpansionReplacementTools/Solution.lean) | [6](Review/ExpansionReplacementTools/comparator.json) |
| [second-term](papers/expansion/companions/second-term.pdf) | [`ExpansionLawTable`](Review/ExpansionLawTable/Challenge.lean) | [Solution](Review/ExpansionLawTable/Solution.lean) | [4](Review/ExpansionLawTable/comparator.json) |
| [second-term](papers/expansion/companions/second-term.pdf) | [`ExpansionSecondSteps`](Review/ExpansionSecondSteps/Challenge.lean) | [Solution](Review/ExpansionSecondSteps/Solution.lean) | [3](Review/ExpansionSecondSteps/comparator.json) |
| [second-term](papers/expansion/companions/second-term.pdf) | [`ExpansionFiniteSizes`](Review/ExpansionFiniteSizes/Challenge.lean) | [Solution](Review/ExpansionFiniteSizes/Solution.lean) | [6](Review/ExpansionFiniteSizes/comparator.json) |

<a id="paper-17"></a>

## Paper 4e

[Which relations explain a rank deficiency?](papers/expansion/companions/connections.pdf) · Volume 4, part F · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/4e>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionFixed`](Review/ExpansionFixed/Challenge.lean) | [Solution](Review/ExpansionFixed/Solution.lean) | [3](Review/ExpansionFixed/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionEquality`](Review/ExpansionEquality/Challenge.lean) | [Solution](Review/ExpansionEquality/Solution.lean) | [8](Review/ExpansionEquality/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionConditioning`](Review/ExpansionConditioning/Challenge.lean) | [Solution](Review/ExpansionConditioning/Solution.lean) | [6](Review/ExpansionConditioning/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionFibers`](Review/ExpansionFibers/Challenge.lean) | [Solution](Review/ExpansionFibers/Solution.lean) | [9](Review/ExpansionFibers/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionRankFour`](Review/ExpansionRankFour/Challenge.lean) | [Solution](Review/ExpansionRankFour/Solution.lean) | [7](Review/ExpansionRankFour/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionCrossover`](Review/ExpansionCrossover/Challenge.lean) | [Solution](Review/ExpansionCrossover/Solution.lean) | [5](Review/ExpansionCrossover/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionLinkSupport`](Review/ExpansionLinkSupport/Challenge.lean) | [Solution](Review/ExpansionLinkSupport/Solution.lean) | [6](Review/ExpansionLinkSupport/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionLinkRank`](Review/ExpansionLinkRank/Challenge.lean) | [Solution](Review/ExpansionLinkRank/Solution.lean) | [11](Review/ExpansionLinkRank/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionLinkMatching`](Review/ExpansionLinkMatching/Challenge.lean) | [Solution](Review/ExpansionLinkMatching/Solution.lean) | [7](Review/ExpansionLinkMatching/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionLinkZeros`](Review/ExpansionLinkZeros/Challenge.lean) | [Solution](Review/ExpansionLinkZeros/Solution.lean) | [7](Review/ExpansionLinkZeros/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionLinkSteps`](Review/ExpansionLinkSteps/Challenge.lean) | [Solution](Review/ExpansionLinkSteps/Solution.lean) | [20](Review/ExpansionLinkSteps/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionLinkSquares`](Review/ExpansionLinkSquares/Challenge.lean) | [Solution](Review/ExpansionLinkSquares/Solution.lean) | [7](Review/ExpansionLinkSquares/comparator.json) |
| [connections](papers/expansion/companions/connections.pdf) | [`ExpansionSingleBlock`](Review/ExpansionSingleBlock/Challenge.lean) | [Solution](Review/ExpansionSingleBlock/Solution.lean) | [6](Review/ExpansionSingleBlock/comparator.json) |

## Paper 5

[Equality cases for binary scalar products and two-level polytopes](papers/binary-products/paper.pdf) · Volume 5, part A · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/5>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [binary-products](papers/binary-products/paper.pdf) | [`ProductSizeEquality`](Review/ProductSizeEquality/Challenge.lean) | [Solution](Review/ProductSizeEquality/Solution.lean) | [6](Review/ProductSizeEquality/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductOrders`](Review/ProductOrders/Challenge.lean) | [Solution](Review/ProductOrders/Solution.lean) | [6](Review/ProductOrders/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductSizes`](Review/ProductSizes/Challenge.lean) | [Solution](Review/ProductSizes/Solution.lean) | [6](Review/ProductSizes/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductEnvelope`](Review/ProductEnvelope/Challenge.lean) | [Solution](Review/ProductEnvelope/Solution.lean) | [3](Review/ProductEnvelope/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`BinaryProducts`](Review/BinaryProducts/Challenge.lean) | [Solution](Review/BinaryProducts/Solution.lean) | [5](Review/BinaryProducts/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductEquality`](Review/ProductEquality/Challenge.lean) | [Solution](Review/ProductEquality/Solution.lean) | [2](Review/ProductEquality/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductZero`](Review/ProductZero/Challenge.lean) | [Solution](Review/ProductZero/Solution.lean) | [5](Review/ProductZero/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductOrigin`](Review/ProductOrigin/Challenge.lean) | [Solution](Review/ProductOrigin/Solution.lean) | [6](Review/ProductOrigin/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductPolytopes`](Review/ProductPolytopes/Challenge.lean) | [Solution](Review/ProductPolytopes/Solution.lean) | [5](Review/ProductPolytopes/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductFaces`](Review/ProductFaces/Challenge.lean) | [Solution](Review/ProductFaces/Solution.lean) | [3](Review/ProductFaces/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductDirections`](Review/ProductDirections/Challenge.lean) | [Solution](Review/ProductDirections/Solution.lean) | [5](Review/ProductDirections/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductStrict`](Review/ProductStrict/Challenge.lean) | [Solution](Review/ProductStrict/Solution.lean) | [3](Review/ProductStrict/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductBasic`](Review/ProductBasic/Challenge.lean) | [Solution](Review/ProductBasic/Solution.lean) | [3](Review/ProductBasic/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductBasicSharp`](Review/ProductBasicSharp/Challenge.lean) | [Solution](Review/ProductBasicSharp/Solution.lean) | [3](Review/ProductBasicSharp/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductSplit`](Review/ProductSplit/Challenge.lean) | [Solution](Review/ProductSplit/Solution.lean) | [3](Review/ProductSplit/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductDeletion`](Review/ProductDeletion/Challenge.lean) | [Solution](Review/ProductDeletion/Solution.lean) | [4](Review/ProductDeletion/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductFurther`](Review/ProductFurther/Challenge.lean) | [Solution](Review/ProductFurther/Solution.lean) | [5](Review/ProductFurther/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductSpectrum`](Review/ProductSpectrum/Challenge.lean) | [Solution](Review/ProductSpectrum/Solution.lean) | [3](Review/ProductSpectrum/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductCounts`](Review/ProductCounts/Challenge.lean) | [Solution](Review/ProductCounts/Solution.lean) | [3](Review/ProductCounts/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductPopulation`](Review/ProductPopulation/Challenge.lean) | [Solution](Review/ProductPopulation/Solution.lean) | [4](Review/ProductPopulation/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductGraphs`](Review/ProductGraphs/Challenge.lean) | [Solution](Review/ProductGraphs/Solution.lean) | [10](Review/ProductGraphs/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductClasses`](Review/ProductClasses/Challenge.lean) | [Solution](Review/ProductClasses/Solution.lean) | [6](Review/ProductClasses/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductLevelOne`](Review/ProductLevelOne/Challenge.lean) | [Solution](Review/ProductLevelOne/Solution.lean) | [5](Review/ProductLevelOne/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductMaximalPairs`](Review/ProductMaximalPairs/Challenge.lean) | [Solution](Review/ProductMaximalPairs/Solution.lean) | [6](Review/ProductMaximalPairs/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductExtremalPolytopes`](Review/ProductExtremalPolytopes/Challenge.lean) | [Solution](Review/ProductExtremalPolytopes/Solution.lean) | [5](Review/ProductExtremalPolytopes/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductTrianglePairs`](Review/ProductTrianglePairs/Challenge.lean) | [Solution](Review/ProductTrianglePairs/Solution.lean) | [7](Review/ProductTrianglePairs/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductStandardSets`](Review/ProductStandardSets/Challenge.lean) | [Solution](Review/ProductStandardSets/Solution.lean) | [5](Review/ProductStandardSets/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductTightPairs`](Review/ProductTightPairs/Challenge.lean) | [Solution](Review/ProductTightPairs/Solution.lean) | [11](Review/ProductTightPairs/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductThresholdTable`](Review/ProductThresholdTable/Challenge.lean) | [Solution](Review/ProductThresholdTable/Solution.lean) | [1](Review/ProductThresholdTable/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductParityGraphs`](Review/ProductParityGraphs/Challenge.lean) | [Solution](Review/ProductParityGraphs/Solution.lean) | [6](Review/ProductParityGraphs/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductReconstruction`](Review/ProductReconstruction/Challenge.lean) | [Solution](Review/ProductReconstruction/Solution.lean) | [9](Review/ProductReconstruction/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductQuotas`](Review/ProductQuotas/Challenge.lean) | [Solution](Review/ProductQuotas/Solution.lean) | [5](Review/ProductQuotas/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductOscillation`](Review/ProductOscillation/Challenge.lean) | [Solution](Review/ProductOscillation/Solution.lean) | [6](Review/ProductOscillation/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductShortList`](Review/ProductShortList/Challenge.lean) | [Solution](Review/ProductShortList/Solution.lean) | [4](Review/ProductShortList/comparator.json) |
| [binary-products](papers/binary-products/paper.pdf) | [`ProductComplete`](Review/ProductComplete/Challenge.lean) | [Solution](Review/ProductComplete/Solution.lean) | [4](Review/ProductComplete/comparator.json) |

<a id="paper-18"></a>

## Paper 5a

[Counting low-rank sign matrices by their row and column types](papers/binary-products/companions/counts.pdf) · Volume 5, part B · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/5a>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [counts](papers/binary-products/companions/counts.pdf) | [`ProductSpanning`](Review/ProductSpanning/Challenge.lean) | [Solution](Review/ProductSpanning/Solution.lean) | [12](Review/ProductSpanning/comparator.json) |
| [counts](papers/binary-products/companions/counts.pdf) | [`ProductTables`](Review/ProductTables/Challenge.lean) | [Solution](Review/ProductTables/Solution.lean) | [18](Review/ProductTables/comparator.json) |
| [counts](papers/binary-products/companions/counts.pdf) | [`ProductCapacity`](Review/ProductCapacity/Challenge.lean) | [Solution](Review/ProductCapacity/Solution.lean) | [17](Review/ProductCapacity/comparator.json) |
| [counts](papers/binary-products/companions/counts.pdf) | [`ProductSequences`](Review/ProductSequences/Challenge.lean) | [Solution](Review/ProductSequences/Solution.lean) | [17](Review/ProductSequences/comparator.json) |
| [counts](papers/binary-products/companions/counts.pdf) | [`ProductGrowing`](Review/ProductGrowing/Challenge.lean) | [Solution](Review/ProductGrowing/Solution.lean) | [7](Review/ProductGrowing/comparator.json) |
| [counts](papers/binary-products/companions/counts.pdf) | [`ProductTableFive`](Review/ProductTableFive/Challenge.lean) | [Solution](Review/ProductTableFive/Solution.lean) | [6](Review/ProductTableFive/comparator.json) |
| [counts](papers/binary-products/companions/counts.pdf) | [`ProductRounding`](Review/ProductRounding/Challenge.lean) | [Solution](Review/ProductRounding/Solution.lean) | [8](Review/ProductRounding/comparator.json) |
| [counts](papers/binary-products/companions/counts.pdf) | [`ProductSupport`](Review/ProductSupport/Challenge.lean) | [Solution](Review/ProductSupport/Solution.lean) | [5](Review/ProductSupport/comparator.json) |
| [counts](papers/binary-products/companions/counts.pdf) | [`ProductProfile`](Review/ProductProfile/Challenge.lean) | [Solution](Review/ProductProfile/Solution.lean) | [5](Review/ProductProfile/comparator.json) |
| [counts](papers/binary-products/companions/counts.pdf) | [`ProductBoundary`](Review/ProductBoundary/Challenge.lean) | [Solution](Review/ProductBoundary/Solution.lean) | [6](Review/ProductBoundary/comparator.json) |

<a id="paper-19"></a>

## Paper 5b

[Finite alphabets and matrix rank](papers/binary-products/companions/grid-products.pdf) · Volume 5, part C · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/5b>)

[Selected calculations](FiniteMath/Extensions/README.md) · 5 Lean files. These verify individual steps.

<a id="paper-20"></a>

## Paper 5c

[Lattice points on both sides of polarity](papers/binary-products/companions/polar-pairs.pdf) · Volume 5, part D · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/5c>)

[Selected calculations](FiniteMath/Extensions/README.md) · 3 Lean files. These verify individual steps.

## Paper 6

[How many clique counts are possible?](papers/clique-counts/paper.pdf) · Volume 6, part A · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/6>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueCounts`](Review/CliqueCounts/Challenge.lean) | [Solution](Review/CliqueCounts/Solution.lean) | [6](Review/CliqueCounts/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueExamples`](Review/CliqueExamples/Challenge.lean) | [Solution](Review/CliqueExamples/Solution.lean) | [11](Review/CliqueExamples/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueConstruction`](Review/CliqueConstruction/Challenge.lean) | [Solution](Review/CliqueConstruction/Solution.lean) | [2](Review/CliqueConstruction/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueSteps`](Review/CliqueSteps/Challenge.lean) | [Solution](Review/CliqueSteps/Solution.lean) | [15](Review/CliqueSteps/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueSimulation`](Review/CliqueSimulation/Challenge.lean) | [Solution](Review/CliqueSimulation/Solution.lean) | [1](Review/CliqueSimulation/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueMachine`](Review/CliqueMachine/Challenge.lean) | [Solution](Review/CliqueMachine/Solution.lean) | [5](Review/CliqueMachine/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueTopologies`](Review/CliqueTopologies/Challenge.lean) | [Solution](Review/CliqueTopologies/Solution.lean) | [5](Review/CliqueTopologies/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueOrderRanges`](Review/CliqueOrderRanges/Challenge.lean) | [Solution](Review/CliqueOrderRanges/Solution.lean) | [2](Review/CliqueOrderRanges/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueLeastPoints`](Review/CliqueLeastPoints/Challenge.lean) | [Solution](Review/CliqueLeastPoints/Solution.lean) | [2](Review/CliqueLeastPoints/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueOrderSteps`](Review/CliqueOrderSteps/Challenge.lean) | [Solution](Review/CliqueOrderSteps/Solution.lean) | [11](Review/CliqueOrderSteps/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueTopologyGap`](Review/CliqueTopologyGap/Challenge.lean) | [Solution](Review/CliqueTopologyGap/Solution.lean) | [3](Review/CliqueTopologyGap/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueTopologySmall`](Review/CliqueTopologySmall/Challenge.lean) | [Solution](Review/CliqueTopologySmall/Solution.lean) | [2](Review/CliqueTopologySmall/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueTopologySearch`](Review/CliqueTopologySearch/Challenge.lean) | [Solution](Review/CliqueTopologySearch/Solution.lean) | [1](Review/CliqueTopologySearch/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueTopologyEleven`](Review/CliqueTopologyEleven/Challenge.lean) | [Solution](Review/CliqueTopologyEleven/Solution.lean) | [1](Review/CliqueTopologyEleven/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueSystemSteps`](Review/CliqueSystemSteps/Challenge.lean) | [Solution](Review/CliqueSystemSteps/Solution.lean) | [7](Review/CliqueSystemSteps/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueWindowRanges`](Review/CliqueWindowRanges/Challenge.lean) | [Solution](Review/CliqueWindowRanges/Solution.lean) | [2](Review/CliqueWindowRanges/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueWindows`](Review/CliqueWindows/Challenge.lean) | [Solution](Review/CliqueWindows/Solution.lean) | [4](Review/CliqueWindows/comparator.json) |
| [clique-counts](papers/clique-counts/paper.pdf) | [`CliqueWriting`](Review/CliqueWriting/Challenge.lean) | [Solution](Review/CliqueWriting/Solution.lean) | [8](Review/CliqueWriting/comparator.json) |

<a id="paper-21"></a>

## Paper 6a

[The first two gaps below a power of two](papers/clique-counts/companions/star-gaps.pdf) · Volume 6, part B · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/6a>)

The proof is in the paper. This edition has no separate Lean comparison or calculation for it.

## Paper 7

[How many different sizes can a cube section have?](papers/cube-sections/paper.pdf) · Volume 7 · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/7>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSections`](Review/CubeSections/Challenge.lean) | [Solution](Review/CubeSections/Solution.lean) | [9](Review/CubeSections/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionGap`](Review/CubeSectionGap/Challenge.lean) | [Solution](Review/CubeSectionGap/Solution.lean) | [10](Review/CubeSectionGap/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionLeading`](Review/CubeSectionLeading/Challenge.lean) | [Solution](Review/CubeSectionLeading/Solution.lean) | [10](Review/CubeSectionLeading/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionQuasi`](Review/CubeSectionQuasi/Challenge.lean) | [Solution](Review/CubeSectionQuasi/Solution.lean) | [2](Review/CubeSectionQuasi/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionSteps`](Review/CubeSectionSteps/Challenge.lean) | [Solution](Review/CubeSectionSteps/Solution.lean) | [15](Review/CubeSectionSteps/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionLanguages`](Review/CubeSectionLanguages/Challenge.lean) | [Solution](Review/CubeSectionLanguages/Solution.lean) | [11](Review/CubeSectionLanguages/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionCoclones`](Review/CubeSectionCoclones/Challenge.lean) | [Solution](Review/CubeSectionCoclones/Solution.lean) | [7](Review/CubeSectionCoclones/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionExamples`](Review/CubeSectionExamples/Challenge.lean) | [Solution](Review/CubeSectionExamples/Solution.lean) | [3](Review/CubeSectionExamples/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionOrderType`](Review/CubeSectionOrderType/Challenge.lean) | [Solution](Review/CubeSectionOrderType/Solution.lean) | [2](Review/CubeSectionOrderType/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionThresholds`](Review/CubeSectionThresholds/Challenge.lean) | [Solution](Review/CubeSectionThresholds/Solution.lean) | [5](Review/CubeSectionThresholds/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionArity`](Review/CubeSectionArity/Challenge.lean) | [Solution](Review/CubeSectionArity/Solution.lean) | [2](Review/CubeSectionArity/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionRate`](Review/CubeSectionRate/Challenge.lean) | [Solution](Review/CubeSectionRate/Solution.lean) | [5](Review/CubeSectionRate/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionNormal`](Review/CubeSectionNormal/Challenge.lean) | [Solution](Review/CubeSectionNormal/Solution.lean) | [1](Review/CubeSectionNormal/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionStrict`](Review/CubeSectionStrict/Challenge.lean) | [Solution](Review/CubeSectionStrict/Solution.lean) | [11](Review/CubeSectionStrict/comparator.json) |
| [cube-sections](papers/cube-sections/paper.pdf) | [`CubeSectionSearch`](Review/CubeSectionSearch/Challenge.lean) | [Solution](Review/CubeSectionSearch/Solution.lean) | [4](Review/CubeSectionSearch/comparator.json) |

[Selected calculations](FiniteMath/Extensions/README.md) · 2 Lean files. These verify individual steps.

## Paper 8

[The singularity probability of dense random regular digraphs: the exact exponential rate](papers/fixed-margins/paper.pdf) · Volume 8, part A · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/8>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`RegularSwitch`](Review/RegularSwitch/Challenge.lean) | [Solution](Review/RegularSwitch/Solution.lean) | [4](Review/RegularSwitch/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginCost`](Review/MarginCost/Challenge.lean) | [Solution](Review/MarginCost/Solution.lean) | [5](Review/MarginCost/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginMasks`](Review/MarginMasks/Challenge.lean) | [Solution](Review/MarginMasks/Solution.lean) | [1](Review/MarginMasks/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginLowRank`](Review/MarginLowRank/Challenge.lean) | [Solution](Review/MarginLowRank/Solution.lean) | [6](Review/MarginLowRank/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginLower`](Review/MarginLower/Challenge.lean) | [Solution](Review/MarginLower/Solution.lean) | [2](Review/MarginLower/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginRelations`](Review/MarginRelations/Challenge.lean) | [Solution](Review/MarginRelations/Solution.lean) | [1](Review/MarginRelations/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginMost`](Review/MarginMost/Challenge.lean) | [Solution](Review/MarginMost/Solution.lean) | [1](Review/MarginMost/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginEntropyBlocks`](Review/MarginEntropyBlocks/Challenge.lean) | [Solution](Review/MarginEntropyBlocks/Solution.lean) | [2](Review/MarginEntropyBlocks/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginEntropy`](Review/MarginEntropy/Challenge.lean) | [Solution](Review/MarginEntropy/Solution.lean) | [1](Review/MarginEntropy/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginEntropyRate`](Review/MarginEntropyRate/Challenge.lean) | [Solution](Review/MarginEntropyRate/Solution.lean) | [1](Review/MarginEntropyRate/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginRate`](Review/MarginRate/Challenge.lean) | [Solution](Review/MarginRate/Solution.lean) | [3](Review/MarginRate/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginDigraph`](Review/MarginDigraph/Challenge.lean) | [Solution](Review/MarginDigraph/Solution.lean) | [2](Review/MarginDigraph/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginLoops`](Review/MarginLoops/Challenge.lean) | [Solution](Review/MarginLoops/Solution.lean) | [1](Review/MarginLoops/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginSystem`](Review/MarginSystem/Challenge.lean) | [Solution](Review/MarginSystem/Solution.lean) | [2](Review/MarginSystem/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginHalf`](Review/MarginHalf/Challenge.lean) | [Solution](Review/MarginHalf/Solution.lean) | [6](Review/MarginHalf/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginMinRank`](Review/MarginMinRank/Challenge.lean) | [Solution](Review/MarginMinRank/Solution.lean) | [1](Review/MarginMinRank/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginDigraphFull`](Review/MarginDigraphFull/Challenge.lean) | [Solution](Review/MarginDigraphFull/Solution.lean) | [2](Review/MarginDigraphFull/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginLoopsFull`](Review/MarginLoopsFull/Challenge.lean) | [Solution](Review/MarginLoopsFull/Solution.lean) | [2](Review/MarginLoopsFull/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginPairs`](Review/MarginPairs/Challenge.lean) | [Solution](Review/MarginPairs/Solution.lean) | [4](Review/MarginPairs/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginSingle`](Review/MarginSingle/Challenge.lean) | [Solution](Review/MarginSingle/Solution.lean) | [1](Review/MarginSingle/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginSquareFamily`](Review/MarginSquareFamily/Challenge.lean) | [Solution](Review/MarginSquareFamily/Solution.lean) | [1](Review/MarginSquareFamily/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginLocalGain`](Review/MarginLocalGain/Challenge.lean) | [Solution](Review/MarginLocalGain/Solution.lean) | [2](Review/MarginLocalGain/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginMatchRate`](Review/MarginMatchRate/Challenge.lean) | [Solution](Review/MarginMatchRate/Solution.lean) | [4](Review/MarginMatchRate/comparator.json) |
| [fixed-margins](papers/fixed-margins/paper.pdf) | [`MarginPolyFull`](Review/MarginPolyFull/Challenge.lean) | [Solution](Review/MarginPolyFull/Solution.lean) | [8](Review/MarginPolyFull/comparator.json) |

<a id="paper-22"></a>

## Paper 8a

[Forbidding loops in a dense regular digraph](papers/fixed-margins/companions/diagonal.pdf) · Volume 8, part B · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/8a>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalUpper`](Review/DiagonalUpper/Challenge.lean) | [Solution](Review/DiagonalUpper/Solution.lean) | [3](Review/DiagonalUpper/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalIdentities`](Review/DiagonalIdentities/Challenge.lean) | [Solution](Review/DiagonalIdentities/Solution.lean) | [6](Review/DiagonalIdentities/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalRank`](Review/DiagonalRank/Challenge.lean) | [Solution](Review/DiagonalRank/Solution.lean) | [2](Review/DiagonalRank/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalMoment`](Review/DiagonalMoment/Challenge.lean) | [Solution](Review/DiagonalMoment/Solution.lean) | [1](Review/DiagonalMoment/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalFourth`](Review/DiagonalFourth/Challenge.lean) | [Solution](Review/DiagonalFourth/Solution.lean) | [2](Review/DiagonalFourth/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalBoundary`](Review/DiagonalBoundary/Challenge.lean) | [Solution](Review/DiagonalBoundary/Solution.lean) | [1](Review/DiagonalBoundary/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalPadding`](Review/DiagonalPadding/Challenge.lean) | [Solution](Review/DiagonalPadding/Solution.lean) | [1](Review/DiagonalPadding/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalExpansion`](Review/DiagonalExpansion/Challenge.lean) | [Solution](Review/DiagonalExpansion/Solution.lean) | [1](Review/DiagonalExpansion/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalLog`](Review/DiagonalLog/Challenge.lean) | [Solution](Review/DiagonalLog/Solution.lean) | [2](Review/DiagonalLog/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalResponse`](Review/DiagonalResponse/Challenge.lean) | [Solution](Review/DiagonalResponse/Solution.lean) | [2](Review/DiagonalResponse/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalMain`](Review/DiagonalMain/Challenge.lean) | [Solution](Review/DiagonalMain/Solution.lean) | [2](Review/DiagonalMain/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalMinimum`](Review/DiagonalMinimum/Challenge.lean) | [Solution](Review/DiagonalMinimum/Solution.lean) | [2](Review/DiagonalMinimum/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalDeficiency`](Review/DiagonalDeficiency/Challenge.lean) | [Solution](Review/DiagonalDeficiency/Solution.lean) | [2](Review/DiagonalDeficiency/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalTwo`](Review/DiagonalTwo/Challenge.lean) | [Solution](Review/DiagonalTwo/Solution.lean) | [1](Review/DiagonalTwo/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalFixed`](Review/DiagonalFixed/Challenge.lean) | [Solution](Review/DiagonalFixed/Solution.lean) | [4](Review/DiagonalFixed/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalGivenRows`](Review/DiagonalGivenRows/Challenge.lean) | [Solution](Review/DiagonalGivenRows/Solution.lean) | [1](Review/DiagonalGivenRows/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalDensity`](Review/DiagonalDensity/Challenge.lean) | [Solution](Review/DiagonalDensity/Solution.lean) | [6](Review/DiagonalDensity/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalConditional`](Review/DiagonalConditional/Challenge.lean) | [Solution](Review/DiagonalConditional/Solution.lean) | [7](Review/DiagonalConditional/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalSharp`](Review/DiagonalSharp/Challenge.lean) | [Solution](Review/DiagonalSharp/Solution.lean) | [3](Review/DiagonalSharp/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalRepeated`](Review/DiagonalRepeated/Challenge.lean) | [Solution](Review/DiagonalRepeated/Solution.lean) | [3](Review/DiagonalRepeated/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalCommonRow`](Review/DiagonalCommonRow/Challenge.lean) | [Solution](Review/DiagonalCommonRow/Solution.lean) | [1](Review/DiagonalCommonRow/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalChiSquare`](Review/DiagonalChiSquare/Challenge.lean) | [Solution](Review/DiagonalChiSquare/Solution.lean) | [2](Review/DiagonalChiSquare/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalOrders`](Review/DiagonalOrders/Challenge.lean) | [Solution](Review/DiagonalOrders/Solution.lean) | [2](Review/DiagonalOrders/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalFormal`](Review/DiagonalFormal/Challenge.lean) | [Solution](Review/DiagonalFormal/Solution.lean) | [2](Review/DiagonalFormal/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalRule`](Review/DiagonalRule/Challenge.lean) | [Solution](Review/DiagonalRule/Solution.lean) | [2](Review/DiagonalRule/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalWideRare`](Review/DiagonalWideRare/Challenge.lean) | [Solution](Review/DiagonalWideRare/Solution.lean) | [8](Review/DiagonalWideRare/comparator.json) |
| [diagonal](papers/fixed-margins/companions/diagonal.pdf) | [`DiagonalWideDensity`](Review/DiagonalWideDensity/Challenge.lean) | [Solution](Review/DiagonalWideDensity/Solution.lean) | [3](Review/DiagonalWideDensity/comparator.json) |

<a id="paper-23"></a>

## Paper 8b

[What makes a dense random regular digraph singular?](papers/fixed-margins/companions/regular-squares.pdf) · Volume 8, part C · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/8b>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`RegularTriples`](Review/RegularTriples/Challenge.lean) | [Solution](Review/RegularTriples/Solution.lean) | [4](Review/RegularTriples/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresLines`](Review/SquaresLines/Challenge.lean) | [Solution](Review/SquaresLines/Solution.lean) | [1](Review/SquaresLines/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresRange`](Review/SquaresRange/Challenge.lean) | [Solution](Review/SquaresRange/Solution.lean) | [2](Review/SquaresRange/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresVectors`](Review/SquaresVectors/Challenge.lean) | [Solution](Review/SquaresVectors/Solution.lean) | [3](Review/SquaresVectors/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresList`](Review/SquaresList/Challenge.lean) | [Solution](Review/SquaresList/Solution.lean) | [1](Review/SquaresList/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresPatterns`](Review/SquaresPatterns/Challenge.lean) | [Solution](Review/SquaresPatterns/Solution.lean) | [2](Review/SquaresPatterns/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresPrior`](Review/SquaresPrior/Challenge.lean) | [Solution](Review/SquaresPrior/Solution.lean) | [5](Review/SquaresPrior/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresAtoms`](Review/SquaresAtoms/Challenge.lean) | [Solution](Review/SquaresAtoms/Solution.lean) | [2](Review/SquaresAtoms/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresSums`](Review/SquaresSums/Challenge.lean) | [Solution](Review/SquaresSums/Solution.lean) | [1](Review/SquaresSums/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresKernel`](Review/SquaresKernel/Challenge.lean) | [Solution](Review/SquaresKernel/Solution.lean) | [2](Review/SquaresKernel/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresClasses`](Review/SquaresClasses/Challenge.lean) | [Solution](Review/SquaresClasses/Solution.lean) | [1](Review/SquaresClasses/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresMain`](Review/SquaresMain/Challenge.lean) | [Solution](Review/SquaresMain/Solution.lean) | [5](Review/SquaresMain/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresJump`](Review/SquaresJump/Challenge.lean) | [Solution](Review/SquaresJump/Solution.lean) | [4](Review/SquaresJump/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresAtomLemma`](Review/SquaresAtomLemma/Challenge.lean) | [Solution](Review/SquaresAtomLemma/Solution.lean) | [1](Review/SquaresAtomLemma/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresCrowding`](Review/SquaresCrowding/Challenge.lean) | [Solution](Review/SquaresCrowding/Solution.lean) | [1](Review/SquaresCrowding/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresSelection`](Review/SquaresSelection/Challenge.lean) | [Solution](Review/SquaresSelection/Solution.lean) | [2](Review/SquaresSelection/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresMiddle`](Review/SquaresMiddle/Challenge.lean) | [Solution](Review/SquaresMiddle/Solution.lean) | [1](Review/SquaresMiddle/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresEndpoints`](Review/SquaresEndpoints/Challenge.lean) | [Solution](Review/SquaresEndpoints/Solution.lean) | [2](Review/SquaresEndpoints/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresExtension`](Review/SquaresExtension/Challenge.lean) | [Solution](Review/SquaresExtension/Solution.lean) | [3](Review/SquaresExtension/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresLoops`](Review/SquaresLoops/Challenge.lean) | [Solution](Review/SquaresLoops/Solution.lean) | [2](Review/SquaresLoops/comparator.json) |
| [regular-squares](papers/fixed-margins/companions/regular-squares.pdf) | [`SquaresEndpointLoops`](Review/SquaresEndpointLoops/Challenge.lean) | [Solution](Review/SquaresEndpointLoops/Solution.lean) | [1](Review/SquaresEndpointLoops/comparator.json) |

<a id="paper-24"></a>

## Paper 8c

[Rank distance in regular binary matrices](papers/fixed-margins/companions/rank-balls.pdf) · Volume 8, part D · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/8c>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsFilling`](Review/BallsFilling/Challenge.lean) | [Solution](Review/BallsFilling/Solution.lean) | [5](Review/BallsFilling/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsEntropy`](Review/BallsEntropy/Challenge.lean) | [Solution](Review/BallsEntropy/Solution.lean) | [3](Review/BallsEntropy/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsShape`](Review/BallsShape/Challenge.lean) | [Solution](Review/BallsShape/Solution.lean) | [1](Review/BallsShape/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsBlock`](Review/BallsBlock/Challenge.lean) | [Solution](Review/BallsBlock/Solution.lean) | [2](Review/BallsBlock/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsFour`](Review/BallsFour/Challenge.lean) | [Solution](Review/BallsFour/Solution.lean) | [2](Review/BallsFour/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsStrip`](Review/BallsStrip/Challenge.lean) | [Solution](Review/BallsStrip/Solution.lean) | [3](Review/BallsStrip/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsNormal`](Review/BallsNormal/Challenge.lean) | [Solution](Review/BallsNormal/Solution.lean) | [5](Review/BallsNormal/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsOverlap`](Review/BallsOverlap/Challenge.lean) | [Solution](Review/BallsOverlap/Solution.lean) | [2](Review/BallsOverlap/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsGumbel`](Review/BallsGumbel/Challenge.lean) | [Solution](Review/BallsGumbel/Solution.lean) | [1](Review/BallsGumbel/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsTypical`](Review/BallsTypical/Challenge.lean) | [Solution](Review/BallsTypical/Solution.lean) | [4](Review/BallsTypical/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsFirst`](Review/BallsFirst/Challenge.lean) | [Solution](Review/BallsFirst/Solution.lean) | [2](Review/BallsFirst/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsCellCounts`](Review/BallsCellCounts/Challenge.lean) | [Solution](Review/BallsCellCounts/Solution.lean) | [3](Review/BallsCellCounts/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsLocalAbsence`](Review/BallsLocalAbsence/Challenge.lean) | [Solution](Review/BallsLocalAbsence/Solution.lean) | [1](Review/BallsLocalAbsence/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsAlgorithm`](Review/BallsAlgorithm/Challenge.lean) | [Solution](Review/BallsAlgorithm/Solution.lean) | [10](Review/BallsAlgorithm/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsConstantSquare`](Review/BallsConstantSquare/Challenge.lean) | [Solution](Review/BallsConstantSquare/Solution.lean) | [4](Review/BallsConstantSquare/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsEnvironment`](Review/BallsEnvironment/Challenge.lean) | [Solution](Review/BallsEnvironment/Solution.lean) | [4](Review/BallsEnvironment/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsConditional`](Review/BallsConditional/Challenge.lean) | [Solution](Review/BallsConditional/Solution.lean) | [1](Review/BallsConditional/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsTilt`](Review/BallsTilt/Challenge.lean) | [Solution](Review/BallsTilt/Solution.lean) | [1](Review/BallsTilt/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsDisjointTilt`](Review/BallsDisjointTilt/Challenge.lean) | [Solution](Review/BallsDisjointTilt/Solution.lean) | [1](Review/BallsDisjointTilt/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsMain`](Review/BallsMain/Challenge.lean) | [Solution](Review/BallsMain/Solution.lean) | [4](Review/BallsMain/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsPacking`](Review/BallsPacking/Challenge.lean) | [Solution](Review/BallsPacking/Solution.lean) | [5](Review/BallsPacking/comparator.json) |
| [rank-balls](papers/fixed-margins/companions/rank-balls.pdf) | [`BallsAvoid`](Review/BallsAvoid/Challenge.lean) | [Solution](Review/BallsAvoid/Solution.lean) | [5](Review/BallsAvoid/comparator.json) |

<a id="paper-25"></a>

## Paper 8d

[The largest rank balls in regular binary matrices](papers/fixed-margins/companions/largest-balls.pdf) · Volume 8, part E · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/8d>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`RegularBalls`](Review/RegularBalls/Challenge.lean) | [Solution](Review/RegularBalls/Solution.lean) | [4](Review/RegularBalls/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsOuter`](Review/BallsOuter/Challenge.lean) | [Solution](Review/BallsOuter/Solution.lean) | [3](Review/BallsOuter/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsStability`](Review/BallsStability/Challenge.lean) | [Solution](Review/BallsStability/Solution.lean) | [1](Review/BallsStability/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsSwitch`](Review/BallsSwitch/Challenge.lean) | [Solution](Review/BallsSwitch/Solution.lean) | [3](Review/BallsSwitch/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsFiniteSearch`](Review/BallsFiniteSearch/Challenge.lean) | [Solution](Review/BallsFiniteSearch/Solution.lean) | [3](Review/BallsFiniteSearch/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsRectangle`](Review/BallsRectangle/Challenge.lean) | [Solution](Review/BallsRectangle/Solution.lean) | [3](Review/BallsRectangle/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsCorner`](Review/BallsCorner/Challenge.lean) | [Solution](Review/BallsCorner/Solution.lean) | [2](Review/BallsCorner/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsTwoEnds`](Review/BallsTwoEnds/Challenge.lean) | [Solution](Review/BallsTwoEnds/Solution.lean) | [1](Review/BallsTwoEnds/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsCrossing`](Review/BallsCrossing/Challenge.lean) | [Solution](Review/BallsCrossing/Solution.lean) | [1](Review/BallsCrossing/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsPrice`](Review/BallsPrice/Challenge.lean) | [Solution](Review/BallsPrice/Solution.lean) | [1](Review/BallsPrice/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsSharedLine`](Review/BallsSharedLine/Challenge.lean) | [Solution](Review/BallsSharedLine/Solution.lean) | [3](Review/BallsSharedLine/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsDegrees`](Review/BallsDegrees/Challenge.lean) | [Solution](Review/BallsDegrees/Solution.lean) | [1](Review/BallsDegrees/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsSigns`](Review/BallsSigns/Challenge.lean) | [Solution](Review/BallsSigns/Solution.lean) | [4](Review/BallsSigns/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsBalance`](Review/BallsBalance/Challenge.lean) | [Solution](Review/BallsBalance/Solution.lean) | [4](Review/BallsBalance/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsWeights`](Review/BallsWeights/Challenge.lean) | [Solution](Review/BallsWeights/Solution.lean) | [3](Review/BallsWeights/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsConcentration`](Review/BallsConcentration/Challenge.lean) | [Solution](Review/BallsConcentration/Solution.lean) | [5](Review/BallsConcentration/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsFourthPattern`](Review/BallsFourthPattern/Challenge.lean) | [Solution](Review/BallsFourthPattern/Solution.lean) | [2](Review/BallsFourthPattern/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsPlaces`](Review/BallsPlaces/Challenge.lean) | [Solution](Review/BallsPlaces/Solution.lean) | [3](Review/BallsPlaces/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsUniformGap`](Review/BallsUniformGap/Challenge.lean) | [Solution](Review/BallsUniformGap/Solution.lean) | [1](Review/BallsUniformGap/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsCenters`](Review/BallsCenters/Challenge.lean) | [Solution](Review/BallsCenters/Solution.lean) | [4](Review/BallsCenters/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsLeaders`](Review/BallsLeaders/Challenge.lean) | [Solution](Review/BallsLeaders/Solution.lean) | [4](Review/BallsLeaders/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsFourthPlace`](Review/BallsFourthPlace/Challenge.lean) | [Solution](Review/BallsFourthPlace/Solution.lean) | [3](Review/BallsFourthPlace/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsSpectrum`](Review/BallsSpectrum/Challenge.lean) | [Solution](Review/BallsSpectrum/Solution.lean) | [4](Review/BallsSpectrum/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsFinitePattern`](Review/BallsFinitePattern/Challenge.lean) | [Solution](Review/BallsFinitePattern/Solution.lean) | [6](Review/BallsFinitePattern/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsLabels`](Review/BallsLabels/Challenge.lean) | [Solution](Review/BallsLabels/Solution.lean) | [1](Review/BallsLabels/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsRelative`](Review/BallsRelative/Challenge.lean) | [Solution](Review/BallsRelative/Solution.lean) | [2](Review/BallsRelative/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsFamilies`](Review/BallsFamilies/Challenge.lean) | [Solution](Review/BallsFamilies/Solution.lean) | [1](Review/BallsFamilies/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsPictures`](Review/BallsPictures/Challenge.lean) | [Solution](Review/BallsPictures/Solution.lean) | [7](Review/BallsPictures/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsLogarithm`](Review/BallsLogarithm/Challenge.lean) | [Solution](Review/BallsLogarithm/Solution.lean) | [1](Review/BallsLogarithm/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsRandomCenter`](Review/BallsRandomCenter/Challenge.lean) | [Solution](Review/BallsRandomCenter/Solution.lean) | [1](Review/BallsRandomCenter/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsTwoTables`](Review/BallsTwoTables/Challenge.lean) | [Solution](Review/BallsTwoTables/Solution.lean) | [2](Review/BallsTwoTables/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsNearHalf`](Review/BallsNearHalf/Challenge.lean) | [Solution](Review/BallsNearHalf/Solution.lean) | [2](Review/BallsNearHalf/comparator.json) |
| [largest-balls](papers/fixed-margins/companions/largest-balls.pdf) | [`BallsBitCount`](Review/BallsBitCount/Challenge.lean) | [Solution](Review/BallsBitCount/Solution.lean) | [2](Review/BallsBitCount/comparator.json) |

## Paper 9

[Sharp group sizes for identifying mixtures with lost labels](papers/lost-labels/paper.pdf) · Volume 9 · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/9>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostLabels`](Review/LostLabels/Challenge.lean) | [Solution](Review/LostLabels/Solution.lean) | [3](Review/LostLabels/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostPrinciple`](Review/LostPrinciple/Challenge.lean) | [Solution](Review/LostPrinciple/Solution.lean) | [5](Review/LostPrinciple/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostCycle`](Review/LostCycle/Challenge.lean) | [Solution](Review/LostCycle/Solution.lean) | [5](Review/LostCycle/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostReports`](Review/LostReports/Challenge.lean) | [Solution](Review/LostReports/Solution.lean) | [1](Review/LostReports/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostReflection`](Review/LostReflection/Challenge.lean) | [Solution](Review/LostReflection/Solution.lean) | [2](Review/LostReflection/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostNameless`](Review/LostNameless/Challenge.lean) | [Solution](Review/LostNameless/Solution.lean) | [2](Review/LostNameless/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostDihedral`](Review/LostDihedral/Challenge.lean) | [Solution](Review/LostDihedral/Solution.lean) | [1](Review/LostDihedral/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostStable`](Review/LostStable/Challenge.lean) | [Solution](Review/LostStable/Solution.lean) | [3](Review/LostStable/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostStableSharp`](Review/LostStableSharp/Challenge.lean) | [Solution](Review/LostStableSharp/Solution.lean) | [1](Review/LostStableSharp/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostStableSteps`](Review/LostStableSteps/Challenge.lean) | [Solution](Review/LostStableSteps/Solution.lean) | [2](Review/LostStableSteps/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostEmpirical`](Review/LostEmpirical/Challenge.lean) | [Solution](Review/LostEmpirical/Solution.lean) | [1](Review/LostEmpirical/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostMoves`](Review/LostMoves/Challenge.lean) | [Solution](Review/LostMoves/Solution.lean) | [2](Review/LostMoves/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostRiskLower`](Review/LostRiskLower/Challenge.lean) | [Solution](Review/LostRiskLower/Solution.lean) | [2](Review/LostRiskLower/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostRisk`](Review/LostRisk/Challenge.lean) | [Solution](Review/LostRisk/Solution.lean) | [3](Review/LostRisk/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostBudgetEqual`](Review/LostBudgetEqual/Challenge.lean) | [Solution](Review/LostBudgetEqual/Solution.lean) | [1](Review/LostBudgetEqual/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostBudgetTwo`](Review/LostBudgetTwo/Challenge.lean) | [Solution](Review/LostBudgetTwo/Solution.lean) | [1](Review/LostBudgetTwo/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostBudgetLower`](Review/LostBudgetLower/Challenge.lean) | [Solution](Review/LostBudgetLower/Solution.lean) | [3](Review/LostBudgetLower/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostTypicalBounds`](Review/LostTypicalBounds/Challenge.lean) | [Solution](Review/LostTypicalBounds/Solution.lean) | [4](Review/LostTypicalBounds/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostTypicalThree`](Review/LostTypicalThree/Challenge.lean) | [Solution](Review/LostTypicalThree/Solution.lean) | [3](Review/LostTypicalThree/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostTypicalFour`](Review/LostTypicalFour/Challenge.lean) | [Solution](Review/LostTypicalFour/Solution.lean) | [3](Review/LostTypicalFour/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostRandomTargets`](Review/LostRandomTargets/Challenge.lean) | [Solution](Review/LostRandomTargets/Solution.lean) | [4](Review/LostRandomTargets/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostRandomGrid`](Review/LostRandomGrid/Challenge.lean) | [Solution](Review/LostRandomGrid/Solution.lean) | [1](Review/LostRandomGrid/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostBudget`](Review/LostBudget/Challenge.lean) | [Solution](Review/LostBudget/Solution.lean) | [2](Review/LostBudget/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostTypicalGeneral`](Review/LostTypicalGeneral/Challenge.lean) | [Solution](Review/LostTypicalGeneral/Solution.lean) | [1](Review/LostTypicalGeneral/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostRandomZeros`](Review/LostRandomZeros/Challenge.lean) | [Solution](Review/LostRandomZeros/Solution.lean) | [1](Review/LostRandomZeros/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostRandomNear`](Review/LostRandomNear/Challenge.lean) | [Solution](Review/LostRandomNear/Solution.lean) | [1](Review/LostRandomNear/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostRandomFolding`](Review/LostRandomFolding/Challenge.lean) | [Solution](Review/LostRandomFolding/Solution.lean) | [1](Review/LostRandomFolding/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostRandomGauss`](Review/LostRandomGauss/Challenge.lean) | [Solution](Review/LostRandomGauss/Solution.lean) | [1](Review/LostRandomGauss/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostRandomLifting`](Review/LostRandomLifting/Challenge.lean) | [Solution](Review/LostRandomLifting/Solution.lean) | [1](Review/LostRandomLifting/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostRandomConstants`](Review/LostRandomConstants/Challenge.lean) | [Solution](Review/LostRandomConstants/Solution.lean) | [4](Review/LostRandomConstants/comparator.json) |
| [lost-labels](papers/lost-labels/paper.pdf) | [`LostRandomCount`](Review/LostRandomCount/Challenge.lean) | [Solution](Review/LostRandomCount/Solution.lean) | [1](Review/LostRandomCount/comparator.json) |

## Paper 10

[Identifying mixtures when the lost labels change from group to group](papers/changing-blocks/paper.pdf) · Volume 10 · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/10>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocks`](Review/ChangingBlocks/Challenge.lean) | [Solution](Review/ChangingBlocks/Solution.lean) | [10](Review/ChangingBlocks/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksSpan`](Review/ChangingBlocksSpan/Challenge.lean) | [Solution](Review/ChangingBlocksSpan/Solution.lean) | [6](Review/ChangingBlocksSpan/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksGrowth`](Review/ChangingBlocksGrowth/Challenge.lean) | [Solution](Review/ChangingBlocksGrowth/Solution.lean) | [1](Review/ChangingBlocksGrowth/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksRandom`](Review/ChangingBlocksRandom/Challenge.lean) | [Solution](Review/ChangingBlocksRandom/Solution.lean) | [1](Review/ChangingBlocksRandom/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksHull`](Review/ChangingBlocksHull/Challenge.lean) | [Solution](Review/ChangingBlocksHull/Solution.lean) | [1](Review/ChangingBlocksHull/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksError`](Review/ChangingBlocksError/Challenge.lean) | [Solution](Review/ChangingBlocksError/Solution.lean) | [4](Review/ChangingBlocksError/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksLinear`](Review/ChangingBlocksLinear/Challenge.lean) | [Solution](Review/ChangingBlocksLinear/Solution.lean) | [4](Review/ChangingBlocksLinear/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksThree`](Review/ChangingBlocksThree/Challenge.lean) | [Solution](Review/ChangingBlocksThree/Solution.lean) | [2](Review/ChangingBlocksThree/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksReflections`](Review/ChangingBlocksReflections/Challenge.lean) | [Solution](Review/ChangingBlocksReflections/Solution.lean) | [2](Review/ChangingBlocksReflections/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksAlgebra`](Review/ChangingBlocksAlgebra/Challenge.lean) | [Solution](Review/ChangingBlocksAlgebra/Solution.lean) | [2](Review/ChangingBlocksAlgebra/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksNear`](Review/ChangingBlocksNear/Challenge.lean) | [Solution](Review/ChangingBlocksNear/Solution.lean) | [1](Review/ChangingBlocksNear/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksRates`](Review/ChangingBlocksRates/Challenge.lean) | [Solution](Review/ChangingBlocksRates/Solution.lean) | [3](Review/ChangingBlocksRates/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksTransfer`](Review/ChangingBlocksTransfer/Challenge.lean) | [Solution](Review/ChangingBlocksTransfer/Solution.lean) | [1](Review/ChangingBlocksTransfer/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksSampling`](Review/ChangingBlocksSampling/Challenge.lean) | [Solution](Review/ChangingBlocksSampling/Solution.lean) | [2](Review/ChangingBlocksSampling/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksRisk`](Review/ChangingBlocksRisk/Challenge.lean) | [Solution](Review/ChangingBlocksRisk/Solution.lean) | [4](Review/ChangingBlocksRisk/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksBudgetEqual`](Review/ChangingBlocksBudgetEqual/Challenge.lean) | [Solution](Review/ChangingBlocksBudgetEqual/Solution.lean) | [2](Review/ChangingBlocksBudgetEqual/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksBudget`](Review/ChangingBlocksBudget/Challenge.lean) | [Solution](Review/ChangingBlocksBudget/Solution.lean) | [2](Review/ChangingBlocksBudget/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksRemarks`](Review/ChangingBlocksRemarks/Challenge.lean) | [Solution](Review/ChangingBlocksRemarks/Solution.lean) | [8](Review/ChangingBlocksRemarks/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksFour`](Review/ChangingBlocksFour/Challenge.lean) | [Solution](Review/ChangingBlocksFour/Solution.lean) | [1](Review/ChangingBlocksFour/comparator.json) |
| [changing-blocks](papers/changing-blocks/paper.pdf) | [`ChangingBlocksThrough`](Review/ChangingBlocksThrough/Challenge.lean) | [Solution](Review/ChangingBlocksThrough/Solution.lean) | [2](Review/ChangingBlocksThrough/comparator.json) |

## Paper 11

[Low-rank symmetric 0/1 matrices: the exponential count](papers/symmetric-rank/paper.pdf) · Volume 11, part A · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/11>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmetricLower`](Review/SymmetricLower/Challenge.lean) | [Solution](Review/SymmetricLower/Solution.lean) | [8](Review/SymmetricLower/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmetricPositions`](Review/SymmetricPositions/Challenge.lean) | [Solution](Review/SymmetricPositions/Solution.lean) | [4](Review/SymmetricPositions/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountPivot`](Review/SymmCountPivot/Challenge.lean) | [Solution](Review/SymmCountPivot/Solution.lean) | [4](Review/SymmCountPivot/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountStructure`](Review/SymmCountStructure/Challenge.lean) | [Solution](Review/SymmCountStructure/Solution.lean) | [3](Review/SymmCountStructure/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountEncoding`](Review/SymmCountEncoding/Challenge.lean) | [Solution](Review/SymmCountEncoding/Solution.lean) | [2](Review/SymmCountEncoding/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountCollision`](Review/SymmCountCollision/Challenge.lean) | [Solution](Review/SymmCountCollision/Solution.lean) | [3](Review/SymmCountCollision/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountMixing`](Review/SymmCountMixing/Challenge.lean) | [Solution](Review/SymmCountMixing/Solution.lean) | [1](Review/SymmCountMixing/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountCharacter`](Review/SymmCountCharacter/Challenge.lean) | [Solution](Review/SymmCountCharacter/Solution.lean) | [1](Review/SymmCountCharacter/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountSampling`](Review/SymmCountSampling/Challenge.lean) | [Solution](Review/SymmCountSampling/Solution.lean) | [2](Review/SymmCountSampling/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountRectangle`](Review/SymmCountRectangle/Challenge.lean) | [Solution](Review/SymmCountRectangle/Solution.lean) | [1](Review/SymmCountRectangle/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountControl`](Review/SymmCountControl/Challenge.lean) | [Solution](Review/SymmCountControl/Solution.lean) | [1](Review/SymmCountControl/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountMain`](Review/SymmCountMain/Challenge.lean) | [Solution](Review/SymmCountMain/Solution.lean) | [2](Review/SymmCountMain/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmSharpRate`](Review/SymmSharpRate/Challenge.lean) | [Solution](Review/SymmSharpRate/Solution.lean) | [2](Review/SymmSharpRate/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountNaming`](Review/SymmCountNaming/Challenge.lean) | [Solution](Review/SymmCountNaming/Solution.lean) | [1](Review/SymmCountNaming/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmCountRecovery`](Review/SymmCountRecovery/Challenge.lean) | [Solution](Review/SymmCountRecovery/Solution.lean) | [1](Review/SymmCountRecovery/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNamingPeeling`](Review/SymmNamingPeeling/Challenge.lean) | [Solution](Review/SymmNamingPeeling/Solution.lean) | [1](Review/SymmNamingPeeling/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNamingBox`](Review/SymmNamingBox/Challenge.lean) | [Solution](Review/SymmNamingBox/Solution.lean) | [1](Review/SymmNamingBox/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNamingGrowth`](Review/SymmNamingGrowth/Challenge.lean) | [Solution](Review/SymmNamingGrowth/Solution.lean) | [1](Review/SymmNamingGrowth/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmFirstSpaces`](Review/SymmFirstSpaces/Challenge.lean) | [Solution](Review/SymmFirstSpaces/Solution.lean) | [2](Review/SymmFirstSpaces/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmFirstBound`](Review/SymmFirstBound/Challenge.lean) | [Solution](Review/SymmFirstBound/Solution.lean) | [2](Review/SymmFirstBound/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmFirstCount`](Review/SymmFirstCount/Challenge.lean) | [Solution](Review/SymmFirstCount/Solution.lean) | [4](Review/SymmFirstCount/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmPrimeSpread`](Review/SymmPrimeSpread/Challenge.lean) | [Solution](Review/SymmPrimeSpread/Solution.lean) | [4](Review/SymmPrimeSpread/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmPrimeShort`](Review/SymmPrimeShort/Challenge.lean) | [Solution](Review/SymmPrimeShort/Solution.lean) | [2](Review/SymmPrimeShort/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmPrimeSampling`](Review/SymmPrimeSampling/Challenge.lean) | [Solution](Review/SymmPrimeSampling/Solution.lean) | [2](Review/SymmPrimeSampling/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmBiasExpose`](Review/SymmBiasExpose/Challenge.lean) | [Solution](Review/SymmBiasExpose/Solution.lean) | [3](Review/SymmBiasExpose/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmBiasTemplates`](Review/SymmBiasTemplates/Challenge.lean) | [Solution](Review/SymmBiasTemplates/Solution.lean) | [4](Review/SymmBiasTemplates/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmBiasSigns`](Review/SymmBiasSigns/Challenge.lean) | [Solution](Review/SymmBiasSigns/Solution.lean) | [1](Review/SymmBiasSigns/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmBiasLog`](Review/SymmBiasLog/Challenge.lean) | [Solution](Review/SymmBiasLog/Solution.lean) | [1](Review/SymmBiasLog/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmBlockArrays`](Review/SymmBlockArrays/Challenge.lean) | [Solution](Review/SymmBlockArrays/Solution.lean) | [4](Review/SymmBlockArrays/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNameImplications`](Review/SymmNameImplications/Challenge.lean) | [Solution](Review/SymmNameImplications/Solution.lean) | [5](Review/SymmNameImplications/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNameFlats`](Review/SymmNameFlats/Challenge.lean) | [Solution](Review/SymmNameFlats/Solution.lean) | [5](Review/SymmNameFlats/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNameSeam`](Review/SymmNameSeam/Challenge.lean) | [Solution](Review/SymmNameSeam/Solution.lean) | [4](Review/SymmNameSeam/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNameAtlas`](Review/SymmNameAtlas/Challenge.lean) | [Solution](Review/SymmNameAtlas/Solution.lean) | [2](Review/SymmNameAtlas/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNameSharp`](Review/SymmNameSharp/Challenge.lean) | [Solution](Review/SymmNameSharp/Solution.lean) | [4](Review/SymmNameSharp/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmPrimeRectangle`](Review/SymmPrimeRectangle/Challenge.lean) | [Solution](Review/SymmPrimeRectangle/Solution.lean) | [4](Review/SymmPrimeRectangle/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmPrimeCatalogue`](Review/SymmPrimeCatalogue/Challenge.lean) | [Solution](Review/SymmPrimeCatalogue/Solution.lean) | [3](Review/SymmPrimeCatalogue/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmDeduction`](Review/SymmDeduction/Challenge.lean) | [Solution](Review/SymmDeduction/Solution.lean) | [4](Review/SymmDeduction/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmBiasRate`](Review/SymmBiasRate/Challenge.lean) | [Solution](Review/SymmBiasRate/Solution.lean) | [2](Review/SymmBiasRate/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmBlockRank`](Review/SymmBlockRank/Challenge.lean) | [Solution](Review/SymmBlockRank/Solution.lean) | [1](Review/SymmBlockRank/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmDiagonal`](Review/SymmDiagonal/Challenge.lean) | [Solution](Review/SymmDiagonal/Solution.lean) | [4](Review/SymmDiagonal/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmFixedSpace`](Review/SymmFixedSpace/Challenge.lean) | [Solution](Review/SymmFixedSpace/Solution.lean) | [3](Review/SymmFixedSpace/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmFixedNaming`](Review/SymmFixedNaming/Challenge.lean) | [Solution](Review/SymmFixedNaming/Solution.lean) | [3](Review/SymmFixedNaming/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNullity`](Review/SymmNullity/Challenge.lean) | [Solution](Review/SymmNullity/Solution.lean) | [2](Review/SymmNullity/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmSeparation`](Review/SymmSeparation/Challenge.lean) | [Solution](Review/SymmSeparation/Solution.lean) | [6](Review/SymmSeparation/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNameCore`](Review/SymmNameCore/Challenge.lean) | [Solution](Review/SymmNameCore/Solution.lean) | [4](Review/SymmNameCore/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNameHosts`](Review/SymmNameHosts/Challenge.lean) | [Solution](Review/SymmNameHosts/Solution.lean) | [1](Review/SymmNameHosts/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmNameForms`](Review/SymmNameForms/Challenge.lean) | [Solution](Review/SymmNameForms/Solution.lean) | [2](Review/SymmNameForms/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmGridCount`](Review/SymmGridCount/Challenge.lean) | [Solution](Review/SymmGridCount/Solution.lean) | [4](Review/SymmGridCount/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmGridLaws`](Review/SymmGridLaws/Challenge.lean) | [Solution](Review/SymmGridLaws/Solution.lean) | [1](Review/SymmGridLaws/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmTextAttain`](Review/SymmTextAttain/Challenge.lean) | [Solution](Review/SymmTextAttain/Solution.lean) | [4](Review/SymmTextAttain/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmTextBlocks`](Review/SymmTextBlocks/Challenge.lean) | [Solution](Review/SymmTextBlocks/Solution.lean) | [7](Review/SymmTextBlocks/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmTextPivots`](Review/SymmTextPivots/Challenge.lean) | [Solution](Review/SymmTextPivots/Solution.lean) | [2](Review/SymmTextPivots/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmTextFail`](Review/SymmTextFail/Challenge.lean) | [Solution](Review/SymmTextFail/Solution.lean) | [2](Review/SymmTextFail/comparator.json) |
| [symmetric-rank](papers/symmetric-rank/paper.pdf) | [`SymmTextFew`](Review/SymmTextFew/Challenge.lean) | [Solution](Review/SymmTextFew/Solution.lean) | [1](Review/SymmTextFew/comparator.json) |

[Selected calculations](FiniteMath/Extensions/README.md) · 2 Lean files. These verify individual steps.

<a id="paper-26"></a>

## Paper 11a

[Low rank at fixed edge density and prescribed entry counts](papers/symmetric-rank/companions/symmetric-laws.pdf) · Volume 11, part B · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/11a>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [symmetric-laws](papers/symmetric-rank/companions/symmetric-laws.pdf) | [`SymmetricRepair`](Review/SymmetricRepair/Challenge.lean) | [Solution](Review/SymmetricRepair/Solution.lean) | [4](Review/SymmetricRepair/comparator.json) |
| [symmetric-laws](papers/symmetric-rank/companions/symmetric-laws.pdf) | [`SymmLawsCompletion`](Review/SymmLawsCompletion/Challenge.lean) | [Solution](Review/SymmLawsCompletion/Solution.lean) | [2](Review/SymmLawsCompletion/comparator.json) |
| [symmetric-laws](papers/symmetric-rank/companions/symmetric-laws.pdf) | [`SymmLawsEdges`](Review/SymmLawsEdges/Challenge.lean) | [Solution](Review/SymmLawsEdges/Solution.lean) | [2](Review/SymmLawsEdges/comparator.json) |
| [symmetric-laws](papers/symmetric-rank/companions/symmetric-laws.pdf) | [`SymmLawsLoss`](Review/SymmLawsLoss/Challenge.lean) | [Solution](Review/SymmLawsLoss/Solution.lean) | [1](Review/SymmLawsLoss/comparator.json) |
| [symmetric-laws](papers/symmetric-rank/companions/symmetric-laws.pdf) | [`SymmLawsMain`](Review/SymmLawsMain/Challenge.lean) | [Solution](Review/SymmLawsMain/Solution.lean) | [1](Review/SymmLawsMain/comparator.json) |
| [symmetric-laws](papers/symmetric-rank/companions/symmetric-laws.pdf) | [`SymmLawsWeights`](Review/SymmLawsWeights/Challenge.lean) | [Solution](Review/SymmLawsWeights/Solution.lean) | [2](Review/SymmLawsWeights/comparator.json) |
| [symmetric-laws](papers/symmetric-rank/companions/symmetric-laws.pdf) | [`SymmTypesCount`](Review/SymmTypesCount/Challenge.lean) | [Solution](Review/SymmTypesCount/Solution.lean) | [1](Review/SymmTypesCount/comparator.json) |
| [symmetric-laws](papers/symmetric-rank/companions/symmetric-laws.pdf) | [`SymmLawsIid`](Review/SymmLawsIid/Challenge.lean) | [Solution](Review/SymmLawsIid/Solution.lean) | [5](Review/SymmLawsIid/comparator.json) |
| [symmetric-laws](papers/symmetric-rank/companions/symmetric-laws.pdf) | [`SymmLawsGroup`](Review/SymmLawsGroup/Challenge.lean) | [Solution](Review/SymmLawsGroup/Solution.lean) | [3](Review/SymmLawsGroup/comparator.json) |

<a id="paper-27"></a>

## Paper 11b

[A square-root rank bound for prescribed off-diagonal entries](papers/symmetric-rank/companions/quadratic.pdf) · Volume 11, part C · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/11b>)

| Article | Statement group | Proof | Target list |
|---|---|---|---|
| [quadratic](papers/symmetric-rank/companions/quadratic.pdf) | [`SymmetricQuadratic`](Review/SymmetricQuadratic/Challenge.lean) | [Solution](Review/SymmetricQuadratic/Solution.lean) | [2](Review/SymmetricQuadratic/comparator.json) |
| [quadratic](papers/symmetric-rank/companions/quadratic.pdf) | [`SymmetricCriterion`](Review/SymmetricCriterion/Challenge.lean) | [Solution](Review/SymmetricCriterion/Solution.lean) | [3](Review/SymmetricCriterion/comparator.json) |
| [quadratic](papers/symmetric-rank/companions/quadratic.pdf) | [`SymmQuadraticLength`](Review/SymmQuadraticLength/Challenge.lean) | [Solution](Review/SymmQuadraticLength/Solution.lean) | [1](Review/SymmQuadraticLength/comparator.json) |
| [quadratic](papers/symmetric-rank/companions/quadratic.pdf) | [`SymmQuadraticLimits`](Review/SymmQuadraticLimits/Challenge.lean) | [Solution](Review/SymmQuadraticLimits/Solution.lean) | [11](Review/SymmQuadraticLimits/comparator.json) |
| [quadratic](papers/symmetric-rank/companions/quadratic.pdf) | [`SymmTextTable`](Review/SymmTextTable/Challenge.lean) | [Solution](Review/SymmTextTable/Solution.lean) | [6](Review/SymmTextTable/comparator.json) |
| [quadratic](papers/symmetric-rank/companions/quadratic.pdf) | [`SymmQuadraticSteps`](Review/SymmQuadraticSteps/Challenge.lean) | [Solution](Review/SymmQuadraticSteps/Solution.lean) | [5](Review/SymmQuadraticSteps/comparator.json) |

<a id="paper-28"></a>

## Paper 11c

[Fixed corank of random symmetric matrices with a finite entry law](papers/symmetric-rank/corank/fixed-corank.pdf) · Volume 11, part D · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/11c>)

[Selected calculations](FiniteMath/Extensions/README.md) · 2 Lean files. These verify individual steps.

<a id="paper-29"></a>

## Paper 11d

[Growing corank of random symmetric matrices on a finite alphabet](papers/symmetric-rank/corank/growing-corank.pdf) · Volume 11, part E · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/11d>)

[Selected calculations](FiniteMath/Extensions/README.md) · 5 Lean files. These verify individual steps.

<a id="paper-30"></a>

## Paper 11e

[How a dense random graph loses rank](papers/symmetric-rank/corank/rank-loss.pdf) · Volume 11, part F · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/11e>)

[Selected calculations](FiniteMath/Extensions/README.md) · 4 Lean files. These verify individual steps.

<a id="paper-31"></a>

## Paper 11f

[Kernels of random weighted graphs](papers/symmetric-rank/corank/weighted-kernels.pdf) · Volume 11, part G · [Experiment](<https://finite-mathematics.chmod007.chatgpt.site/#paper/11f>)

[Selected calculations](FiniteMath/Extensions/README.md) · 5 Lean files. These verify individual steps.

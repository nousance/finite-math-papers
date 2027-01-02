# Selected formal calculations

**EXPERIMENTAL AI PRODUCTION** · [Index of statements](../../Proofs.md)

These checks concern individual steps of the arguments. They do not formalize an entire article. Build a file from the repository root with `lake build FiniteMath.Extensions.HyperplaneDigits`, replacing the last component with the file stem. All modules use the pinned toolchain and Mathlib.

| Paper | Lean modules |
| --- | --- |
| [Paper 1](../../papers/corank/paper.pdf) | [IntegralPivot](IntegralPivot.lean) · [RelativeStrips](RelativeStrips.lean) · [SpanSubtraction](SpanSubtraction.lean) · [TwoColumns](TwoColumns.lean) |
| [Paper 2](../../papers/finite-laws/paper.pdf) | [BlockMoments](BlockMoments.lean) · [PatternMoments](PatternMoments.lean) |
| [Paper 5b](../../papers/binary-products/companions/grid-products.pdf) | [Ternary](Ternary.lean) · [TernaryEnergy](TernaryEnergy.lean) · [TernaryRank](TernaryRank.lean) · [TernaryWaves](TernaryWaves.lean) · [RareLetter](RareLetter.lean) |
| [Paper 5c](../../papers/binary-products/companions/polar-pairs.pdf) | [Polar](Polar.lean) · [PolarCube](PolarCube.lean) · [MixedDifferences](MixedDifferences.lean) |
| [Paper 7](../../papers/cube-sections/paper.pdf) | [DigitPeeling](DigitPeeling.lean) · [HyperplaneDigits](HyperplaneDigits.lean) |
| [Paper 11](../../papers/symmetric-rank/paper.pdf) | [Raise](Raise.lean) · [Collision](Collision.lean) |
| [Paper 11c](../../papers/symmetric-rank/corank/fixed-corank.pdf) | [FixedWindow](FixedWindow.lean) · [SparseRows](SparseRows.lean) |
| [Paper 11d](../../papers/symmetric-rank/corank/growing-corank.pdf) | [BorderKernel](BorderKernel.lean) · [LayerCost](LayerCost.lean) · [LayerPath](LayerPath.lean) · [WeightedLayers](WeightedLayers.lean) · [HigherMoment](HigherMoment.lean) |
| [Paper 11e](../../papers/symmetric-rank/corank/rank-loss.pdf) | [CliqueWeights](CliqueWeights.lean) · [FrameIdentity](FrameIdentity.lean) · [PairedThresholds](PairedThresholds.lean) · [PairingPrefix](PairingPrefix.lean) |
| [Paper 11f](../../papers/symmetric-rank/corank/weighted-kernels.pdf) | [KernelCopies](KernelCopies.lean) · [KernelVariation](KernelVariation.lean) · [KernelEvent](KernelEvent.lean) · [KernelBorder](KernelBorder.lean) · [PrefixMass](PrefixMass.lean) |

For details see [the polar argument](../../papers/binary-products/companions/polar.md), [removing a rare letter](../../papers/binary-products/companions/rare.md) and [the four studies of rank loss](../../papers/symmetric-rank/corank/README.md).

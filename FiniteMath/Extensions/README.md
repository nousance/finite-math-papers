# Selected formal calculations

**EXPERIMENTAL AI PRODUCTION** · [Index of statements](../../Proofs.md)

These checks concern individual steps of the arguments. They do not formalize an entire article. Build a file from the repository root with `lake build FiniteMath.Extensions.HyperplaneDigits`, replacing the last component with the file stem. All modules use the pinned toolchain and Mathlib.

| Study | Lean modules |
| --- | --- |
| Paper 1, sign sections and precision | [IntegralPivot](IntegralPivot.lean) · [RelativeStrips](RelativeStrips.lean) · [SpanSubtraction](SpanSubtraction.lean) · [TwoColumns](TwoColumns.lean) |
| Paper 2, pattern counts | [BlockMoments](BlockMoments.lean) · [PatternMoments](PatternMoments.lean) |
| Paper 5, ternary products and polar pairs | [TernaryWaves](TernaryWaves.lean) · [TernaryEnergy](TernaryEnergy.lean) · [TernaryRank](TernaryRank.lean) · [Ternary](Ternary.lean) · [Polar](Polar.lean) · [PolarCube](PolarCube.lean) · [MixedDifferences](MixedDifferences.lean) · [RareLetter](RareLetter.lean) |
| Paper 7, digits of a section count | [DigitPeeling](DigitPeeling.lean) · [HyperplaneDigits](HyperplaneDigits.lean) |
| Paper 11, changing a diagonal entry | [Raise](Raise.lean) · [Collision](Collision.lean) |
| Fixed symmetric loss | [SparseRows](SparseRows.lean) · [FixedWindow](FixedWindow.lean) |
| Growing symmetric loss | [BorderKernel](BorderKernel.lean) · [LayerCost](LayerCost.lean) · [LayerPath](LayerPath.lean) · [WeightedLayers](WeightedLayers.lean) · [HigherMoment](HigherMoment.lean) |
| Repeated rows and weighted graphs | [CliqueWeights](CliqueWeights.lean) · [FrameIdentity](FrameIdentity.lean) · [KernelCopies](KernelCopies.lean) · [KernelVariation](KernelVariation.lean) · [KernelEvent](KernelEvent.lean) · [KernelBorder](KernelBorder.lean) · [PairedThresholds](PairedThresholds.lean) · [PairingPrefix](PairingPrefix.lean) · [PrefixMass](PrefixMass.lean) |

For details see [the polar argument](../../papers/binary-products/companions/polar.md), [removing a rare letter](../../papers/binary-products/companions/rare.md) and [the four studies of rank loss](../../papers/symmetric-rank/corank/README.md).

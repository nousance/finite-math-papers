# Rank loss in random symmetric matrices

**EXPERIMENTAL AI PRODUCTION** · Research preprints, 1 January 2027. No independent human review is claimed. The probability theorems have written proofs. The Lean files check particular steps. See each paper’s final section for the scope of those checks.

Start with a symmetric matrix filled by independent coin tosses on and above the diagonal. If it loses two dimensions, did two rows vanish, did three rows agree, or did something else happen? The answer depends on the probabilities of the entries, on how many dimensions are lost and on whether the diagonal is fixed.

| Question | Article | Sources |
|---|---|---|
| What happens at every fixed positive loss? | [Fixed corank of random symmetric matrices with a finite entry law](fixed-corank.pdf) | [TeX](fixed-corank.tex) |
| What if the loss grows arbitrarily slowly? | [Growing corank of random symmetric matrices on a finite alphabet](growing-corank.pdf) | [TeX](growing-corank.tex) |
| When do several groups of identical neighbourhoods beat a single group? | [How a dense random graph loses rank](rank-loss.pdf) | [TeX](rank-loss.tex) · [Shared proof](rank-completion.tex) |
| Can the cheapest pattern involve many distinct columns? | [Kernels of random weighted graphs](weighted-kernels.pdf) | [TeX](weighted-kernels.tex) · [Shared proof](rank-completion.tex) |

## Reading the results

For fixed loss $d$ and a common finite law on and above the diagonal, the first article gives the exponential rate of both exact loss and loss at least $d$. For a nonuniform law it gives the leading terms, including the contribution from rows equal up to a symmetry of the law. The fair-sign case gives the rate only. The conjectured polynomial factor in the singularity probability remains open here.

When $d$ tends to infinity with $d=o(n)$, the second article gives the leading exponent. If the largest atom is $\rho<1$, the probability is $\rho^{(1+o(1))nd}$. The theorem permits a prescribed diagonal in the finite support. Its more general upper bound allows different laws and a diagonal chosen after observing the other entries.

The two graph papers fix the diagonal at zero. In the third article, the graph has edge probability $1/2<p<1$. Its first figure shows three different ways to lose six dimensions. At $p=2/3$ the first change in group count is near $1.53\sqrt n$. In the fourth article, the six columns on the first page are distinct, yet the three opposite pairs have the same sum. The article gives a regime where this pair structure governs the probability conditioned on large rank loss.

[Paper 11](../paper.pdf) treats the count of low-rank symmetric binary matrices. [Paper 2](../../finite-laws/paper.pdf) treats independent entries without symmetry. These papers use different assumptions.

## Reproduce the checks

Compile each source with pdfLaTeX in this directory. The two graph sources each include the same file, `rank-completion.tex`. It contains the proof of the completion estimate. The two stand-alone PDFs retain the proof so either can be read independently.

~~~sh
for name in fixed-corank growing-corank rank-loss weighted-kernels; do
    for pass in 1 2 3; do
        pdflatex -no-shell-escape -halt-on-error "$name.tex" || exit 1
    done
done
~~~

The [finite checks](tests/) are independent experiments. With Python 3.11 or later and `mpmath` 1.3 installed, run the following in this directory.

~~~sh
for file in tests/*.py; do
    name=$(basename "$file" .py)
    test "$name" = __init__ || python3 -B -m "tests.$name" || exit 1
done
~~~

The [Lean modules](../../../FiniteMath/Extensions/) use the root project’s pinned Lean and Mathlib. From the root, after fetching dependencies, build an individual module with `lake build FiniteMath.Extensions.SparseRows`. The modules can be imported individually.

| Step | Start here |
|---|---|
| Fixed loss, counting a graph of linear forms and identifying the costly steps | [SparseRows](../../../FiniteMath/Extensions/SparseRows.lean) · [FixedWindow](../../../FiniteMath/Extensions/FixedWindow.lean) |
| Growth, a finite-group bound and the moving interval of layers | [BorderKernel](../../../FiniteMath/Extensions/BorderKernel.lean) · [LayerPath](../../../FiniteMath/Extensions/LayerPath.lean) · [WeightedLayers](../../../FiniteMath/Extensions/WeightedLayers.lean) · [HigherMoment](../../../FiniteMath/Extensions/HigherMoment.lean) |
| Graphs, clique coordinates and the frame calculation | [CliqueWeights](../../../FiniteMath/Extensions/CliqueWeights.lean) · [FrameIdentity](../../../FiniteMath/Extensions/FrameIdentity.lean) |
| Weighted graphs, extra kernel dimensions, variation, conditional probabilities and elimination | [KernelCopies](../../../FiniteMath/Extensions/KernelCopies.lean) · [KernelVariation](../../../FiniteMath/Extensions/KernelVariation.lean) · [KernelEvent](../../../FiniteMath/Extensions/KernelEvent.lean) · [KernelBorder](../../../FiniteMath/Extensions/KernelBorder.lean) |

AI systems contributed to the mathematics, writing, proofs, code and literature review. Proofs and their translation into formal statements can contain errors. The [collection](../../../README.md) gives the contact address and licences.

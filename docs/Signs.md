# How many sign matrices can lose half their dimensions?

[Statements](../Challenge.lean) · [Solutions](../Solution.lean) · [Comparator](../comparator.json) · [Library](../FiniteMath/Corank/)

**[Beyond singularity: the uniform exponential rate for corank tails of random sign matrices](papers/corank.pdf)** · [Typst source](papers/corank.typ) · [Style](papers/style.typ)

[Section 9](papers/corank.pdf#page=10) gives a single choice of constants across the two corank ranges. [Section 10](papers/corank.pdf#page=11) identifies the two statements in the Lean comparison for fair signs and proves the corresponding rectangular statement for fair bits separately.

Each entry of an $m\times n$ matrix independently takes the value $+1$ or $-1$ with probability $1/2$ each. Take $m\le n$ and compute rank over the reals. Write $D=m-\operatorname{rank}(A)$ for the dimension of the left kernel. The two results in this comparison determine the leading logarithmic cost of a positive deficiency for the entire range $1\le k<m$.

For every $\varepsilon>0$ there is a single cutoff $N$ such that, whenever $n\ge N$ and $1\le k<m\le n$,

$$
2^{-nk}\le\Pr(D=k)\le\Pr(D\ge k)\le 2^{-(1-\varepsilon)nk}.
$$

Both negative base-two logarithms divided by $nk$ are within $\varepsilon$ of one. The cutoff depends on $\varepsilon$ alone. This includes a fixed small row count with many columns, nearly square matrices and deficits proportional to the row count. The rank of a nonempty sign matrix is positive. At $k=m$, the event is empty.

For even $n$, take $m=n$ and $k=n/2$. There are $2^{n^2}$ sign matrices. The number of those with rank at most half the full rank is $2^{n^2/2+o(n^2)}$. An unspecified exponential constant would leave the leading coefficient of $n^2$ in this count undetermined.

## Where to check the proof

1. The [border normalization](../FiniteMath/Corank/Normalize.lean) turns square signs into a smaller binary matrix by fixing the first row and column. Subtracting the first row then accounts for exactly one unit of rank. The [fair coin model](../FiniteMath/Corank/FairSigns.lean) relates the counts to a product distribution.
2. In the [large-deficiency bound](../FiniteMath/Corank/Large.lean), a full-rank minor fixes the opposite corner through a Schur complement. A [bilinear estimate](../FiniteMath/Corank/Bilinear.lean) controls how many binary row and column choices are simultaneously compatible.
3. For small deficiencies the proof separates [sparse constraints](../FiniteMath/Corank/Sparse.lean) from the remaining layouts. It uses [three independent blocks](../FiniteMath/Corank/Smooth.lean), [a maximal subgroup](../FiniteMath/Corank/Witness.lean) and [two estimates](../FiniteMath/Corank/Average.lean) on the resulting probabilities. The [parameter choice](../FiniteMath/Corank/Parameters.lean) gives uniform bounds.
4. [Uniform.lean](../FiniteMath/Corank/Uniform.lean) combines these regimes. Its theorem `uniform_real_signs` is the first comparison. The [independent client](../FiniteMath/Corank/Client.lean) checks the formulation in terms of kernels and independent signs.
5. Append independent rows to make a rectangle square. The dimension of the left kernel cannot fall, since a relation extends by zero on the new rows. This gives the upper bound. For an exact lower bound, start with $m-k$ independent rows and extend by signed copies. [SignExact.lean](../FiniteMath/Corank/SignExact.lean) proves the counting estimate and [Rectangle.lean](../FiniteMath/Corank/Rectangle.lean) proves the second statement. [RectClient.lean](../FiniteMath/Corank/RectClient.lean) supplies a probability-space interpretation.

## Attribution and quantifiers

[Tran Vinh Linh and Van Vu, §5 (2010)](https://math.ac.vn/uploads/files/Bai1_LinhVan.pdf#page=7) proposed sharpness for fixed $k$. [Vu, §4](https://arxiv.org/pdf/2005.02797v1#page=5) repeated the proposal, cited by [Song and Wang, p. 2](https://arxiv.org/pdf/2607.00495v2#page=2). [Tikhomirov](https://arxiv.org/pdf/1812.09016v4#page=1) established the singularity rate $k=1$. The [Lean Eval problem](https://leanprover.github.io/lean-eval-leaderboard/problems/annals_random_bernoulli_matrices/) has nine accepted submissions for the earlier theorem and corollaries. [Google DeepMind](https://github.com/google-deepmind/formal-papers-2025/blob/6ef2753ce1aa0af97ab518e696ca3cd9f6a75421/arxiv/2510.12933/Papers/arxiv_2510_12933/MainTheorem.lean#L193-L199) formalized the earlier all-deficiency bound with an unspecified constant.

## How this differs from earlier estimates

[Hunter, Kwan, Sauermann and Sawhney](https://research-explorer.ista.ac.at/download/22147/22151/2026_IMRN_Hunter.pdf#page=2) prove Theorem 1.1, an exponential bound for all deficiencies with an unspecified constant. The sharp base $1/2$ is a separate prediction in the preceding discussion. In the [preprint](https://arxiv.org/pdf/2510.12933#page=1) that discussion is in §1.1. The square comparison addresses this prediction throughout the nonempty range.

[Ziegler, Proposition 11](https://page.mi.fu-berlin.de/gmziegler/ftp/archiv/067zeroone.pdf#page=18) gives Williamson’s border correspondence. The rank identity transfers the fair-bit cases of [Jain, Sah and Sawhney](https://arxiv.org/pdf/2103.02467v1#page=1) at fixed $k$ and [Song and Wang](https://arxiv.org/pdf/2607.00495v2#page=3) at $k=o(\sqrt{\log n})$ to signs. The latter cutoff at fixed accuracy depends on the tolerance. Both works also cover biased bits, whose law may change under the border flips. For deficiency one, [Hu, Song and Wu](https://arxiv.org/pdf/2609.39463v2#page=2) give finer singularity estimates in the square case. For $m<n$, [Xie, Theorem 7](https://arxiv.org/pdf/2609.29756v2#page=5) gives the leading multiplicative term and an exponentially small error for linear dependence, also stated in a [separate Lean project](https://github.com/XinyuanXie-hub/BooleanThreshold/blob/20954df4139daa40da1659eaf5bbc44ab65350a7/Challenge.lean#L27-L33). The rectangular extension here uses the square result and elementary counting.

The question for review is uniformity in all positive, nonempty deficiencies. Neither the comparison nor the count at half rank identifies a typical dependence pattern or a sharp multiplicative factor for arbitrary $k$. The [finite-law result](../Review/FiniteLaw/README.md) varies the entry distribution while keeping $k$ fixed.

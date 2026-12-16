# What determines the cost of losing a fixed number of dimensions?

[Statements](Challenge.lean) · [Solutions](Solution.lean) · [Comparator](comparator.json) · [Library](../../FiniteMath/FiniteLaw/)

**[Fixed corank of random matrices with finitely supported entries: the exponential rate conjectured by Jain, Sah and Sawhney](../../docs/papers/finite.pdf)** · [Typst source](../../docs/papers/finite.typ) · [Style](../../docs/papers/style.typ)

The paper proves the numbered conjecture and identifies the exponential rate. The six Lean statements below cover those claims, including the exact-rank rate for laws with at least two atoms. The paper also gives leading multiplicities for nonuniform laws and estimates under prescribed counts. Those arguments have no corresponding Lean claim here.

Fix a probability measure $\mu$ with finite support on the real line. Draw the entries of an $n\times n$ matrix independently from $\mu$. Let $P_{n,k}$ be the probability that its kernel has dimension at least $k$, where $k\ge1$ is fixed. Write $p_0=\mu(\{0\})$ and let $c_k$ be the probability that $k+1$ independent draws all agree.

For a point mass the tail is eventually one and exact deficiency $k$ eventually has probability zero. The [first proof](Solution.lean#L49-L53) establishes the inequality in [Jain, Sah and Sawhney, Conjecture 1.2](https://arxiv.org/pdf/2103.02467v1#page=2). For every $\varepsilon>0$ and all sufficiently large $n$,

$$
P_{n,k}\le (p_0+\varepsilon)^{kn}+(c_k+\varepsilon)^n.
$$

Why these two terms? Requiring $k$ zero rows has probability $p_0^{kn}$. Requiring the first $k+1$ rows to coincide has probability $c_k^n$. Either event forces the rank loss when $n\ge k+1$. For $M_k=\max(p_0^k,c_k)$, the next two comparisons prove

$$
\lim_{n\to\infty} P_{n,k}^{1/n}=M_k,\qquad
\lim_{n\to\infty}\frac{\log P_{n,k}}n=\log M_k.
$$

For example, suppose the only possible values are $1$ with probability $3/4$ and $2$ with probability $1/4$. For $k=2$, the coincidence probability is $(3/4)^3+(1/4)^3=7/16$. A bound based solely on the largest atom would give $9/16$.

## Six statements

| Declaration | What a reader should check |
| --- | --- |
| `conjecture_1_2` | All entries come from a product probability measure. The measurable variable has finite essential range. The matrix event uses the kernel of the real linear map. |
| `real_rate` | The same sampling model has the stated limiting root, including a one-point distribution. |
| `log_rate` | The logarithmic form uses natural logarithms. The proof handles positivity eventually. |
| `weighted_rate` | Over a field with a rational algebra structure, the law consists of distinct letters with positive weights summing to one. Rank is taken in that field. |
| `relative_gap` | For at least two letters, the probability of losing exactly $k$ dimensions lies between $(1-c^n)P_{n,k}$ and $P_{n,k}$ for some $0<c<1$ and large $n$. This also holds when $k=0$. |
| `exact_rate` | For at least two letters and fixed positive $k$, the exact probability has the same limiting root as the tail. |

## A sharp subspace bound

For $d$ independent homogeneous constraints on a vector of independent samples from a common law, [Lemma 3 in the paper](../../docs/papers/finite.pdf#page=4) bounds the probability of meeting all the constraints by $\max(p_0^d,\sum_x p_x^{d+1})$ in the reduced prime field. With at least $d+1$ coordinates, setting $d$ coordinates to zero or equating $d+1$ coordinates attains the larger term. The [formal bound](../../FiniteMath/FiniteLaw/JSSSparseMass.lean#L126-L134) takes $k=d$ and any nonnegative $\beta$ with $\beta\ge p_0$ and $\beta^d\ge\sum_x p_x^{d+1}$. The unrestricted rank event also requires control of the many possible subspaces.

## Proof route

The [specialization argument](../../FiniteMath/FiniteLaw/JSSSpecialize.lean) sends the alphabet to a suitable ring of $p$-adic integers. It preserves distinct letters modulo the selected prime and can only decrease matrix rank. This direction is sufficient for an upper bound.

[Sparse relations](../../FiniteMath/FiniteLaw/JSSSparseMass.lean) are controlled using a collision moment. [Pivots](../../FiniteMath/FiniteLaw/JSSPivots.lean) and [resampling](../../FiniteMath/FiniteLaw/JSSResample.lean) isolate a rectangle of independent entries with translations. The [dense estimate](../../FiniteMath/FiniteLaw/JSSDense.lean) and [sparse reduction](../../FiniteMath/FiniteLaw/JSSSparseWidth.lean) give the [weighted bound](../../FiniteMath/FiniteLaw/JSSConjecture.lean).

Combine it with the [two elementary lower events](../../FiniteMath/FiniteLaw/JSSLower.lean) to prove the [root limit](../../FiniteMath/FiniteLaw/JSSLimit.lean). With at least two atoms the base decreases strictly from $k$ to $k+1$. Subtracting the smaller tail yields the [relative and exact-rank results](../../FiniteMath/FiniteLaw/JSSExact.lean). A [separate formulation](../../FiniteMath/FiniteLaw/JSSClient.lean) connects the sums to [arbitrary probability spaces](../../FiniteMath/FiniteLaw/JSSRandomVariable.lean).

## Scope and priority

If $M$ is the largest atom, then $c_k=\sum_x\mu(x)^{k+1}\le M^k$, with equality for uniform weights on the support. If $p_0=M$, the zero-row event itself attains that base. In these cases the bound discussed immediately before the numbered conjecture already suffices for the rate. For $k=1$ there are also [finer results for nonuniform real laws](https://arxiv.org/pdf/2010.06554v2#page=2) and [uniform real laws](https://arxiv.org/pdf/2609.39463v2#page=2). The most distinctive real case is a nonuniform law with $p_0<M$ and fixed $k\ge2$.

The cutoff may depend on the fixed law, $k$ and $\varepsilon$. The six formal statements cover the exponential rates and relative comparison above. [Theorem 1](../../docs/papers/finite.pdf#page=1) also determines leading multiplicities for nonuniform laws with at least two atoms. For the same support-size condition, [Corollary 6](../../docs/papers/finite.pdf#page=12) treats global counts within $O(n)$ of their means. It gives the exponential rate in general and a relative equivalent for nonuniform laws. At a tie, that equivalent leaves the second polynomial coefficient undetermined. These refinements are paper arguments. The separate [fair-sign argument](../../docs/Signs.md) treats growing $k$.

## The relative gap has a shorter proof for real laws

The [remark before Conjecture 1.2](https://arxiv.org/pdf/2103.02467v1#page=2) already suffices for this consequence. Write $M=\max_x p_x$. For any law with at least two atoms, $c_k=\sum_xp_x^{k+1}>M^{k+1}$. Repeating $k+1$ rows gives $P_{n,k}\ge c_k^n$. Apply the earlier maximum-atom estimate at $k+1$ to get $P_{n,k+1}\le (M+\varepsilon)^{(k+1)n}$ for large $n$. Choose $\varepsilon$ small enough that $(M+\varepsilon)^{k+1}<c_k$. Thus the ratio of those tails decays exponentially. The sharper upper bound for $P_{n,k}$ itself is the substantive question.

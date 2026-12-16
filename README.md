# Corank of random matrices

**David Remahl**, Thinking Spheres · Two preprints · 16 December 2026 · [BibTeX](papers.bib)

How likely is a random matrix to lose at least $k$ dimensions? The first paper fixes the entry distribution and allows $k$ to grow. The second fixes $k$ and allows any finitely supported real distribution. Each paper has its own proof comparison in the same Lean project.

| Paper and guide | Statements and proofs | Review files |
| --- | --- | --- |
| [Beyond singularity](docs/papers/corank.pdf) · [Guide](docs/Signs.md) · [Typst](docs/papers/corank.typ) | [Challenge](Challenge.lean) · [Solution](Solution.lean) | [Comparator](comparator.json) · [Metadata](formalization.yaml) |
| [Fixed corank of random matrices with finitely supported entries](docs/papers/finite.pdf) · [Guide](Review/FiniteLaw/README.md) · [Typst](docs/papers/finite.typ) | [Challenge](Review/FiniteLaw/Challenge.lean) · [Solution](Review/FiniteLaw/Solution.lean) | [Comparator](Review/FiniteLaw/comparator.json) · [Metadata](Review/FiniteLaw/formalization.yaml) |

## Fair signs and growing deficiency

For an $m\times n$ matrix $A$ of independent fair signs, put $D=m-\operatorname{rank}_{\mathbb R} A$. For each $\varepsilon>0$ there is a single cutoff $N$ such that for every $n\ge N$ and all $1\le k<m\le n$,

$$
2^{-nk}\le \Pr(D=k)\le \Pr(D\ge k)\le 2^{-(1-\varepsilon)nk}.
$$

* `uniform_square` gives the tail estimate for $m=n$. [Linh and Vu](https://math.ac.vn/uploads/files/Bai1_LinhVan.pdf#page=7) proposed this rate for fixed $k$. [Hunter, Kwan, Sauermann and Sawhney](https://arxiv.org/pdf/2510.12933v1#page=1) proposed it for all $k$. Their theorem gives an unspecified exponential constant.
* `rectangular_exact_and_tail` gives the full display and the logarithmic estimates for both probabilities. Their negative base-two logarithms divided by $nk$ differ from one by at most $\varepsilon$. The longer side controls the exponent even if the number of rows stays fixed.

A nonempty sign matrix has positive rank. The estimates exclude $k=m$ and say nothing about a sharp multiplicative factor. Earlier work covers singularity and restricted ranges of $k$. The [guide](docs/Signs.md) and [source record](formalization.yaml) distinguish these results and prior Lean developments.

## Finite laws and fixed deficiency

Let $P_{n,k}$ be the probability that an $n\times n$ matrix of independent samples from one fixed law $\mu$ has rank at most $n-k$. Write $p_0=\mu(\{0\})$, $c_k=\sum_x\mu(\{x\})^{k+1}$ and $M_k=\max(p_0^k,c_k)$. The two terms correspond to $k$ zero rows and $k+1$ equal rows. Unless specified otherwise, $k$ is a fixed positive integer.

* `conjecture_1_2` establishes [Jain, Sah and Sawhney’s inequality](https://arxiv.org/pdf/2103.02467v1#page=2). For each $\varepsilon>0$, eventually $P_{n,k}\le(p_0+\varepsilon)^{kn}+(c_k+\varepsilon)^n$. Entries are independent copies of a measurable real variable with finite essential range. The size cutoff may depend on the law, $k$ and $\varepsilon$.
* `real_rate` proves $P_{n,k}^{1/n}\to M_k$ and `log_rate` proves $\log(P_{n,k})/n\to\log M_k$ with natural logarithms. The real statements include one-point laws.
* `weighted_rate` gives the root limit for a finite alphabet of distinct elements in a field with a rational algebra structure, including the complex numbers. Weights are positive and sum to one. Rank is over the chosen field.
* `relative_gap` and `exact_rate` use the same weighted model with at least two atoms. The probability of rank exactly $n-k$ lies between $(1-c^n)P_{n,k}$ and $P_{n,k}$ for some $0<c<1$ and all large $n$. This comparison includes $k=0$. For $k>0$ the exact probability has limiting nth root $M_k$.

The most distinctive real case has $k\ge 2$ and a nonuniform law with $p_0<\max_x\mu(\{x\})$. For example, for bits with probability $3/4$ of one and $k=2$, the answer is $7/16$. An estimate using the heaviest atom alone gives $9/16$.

The paper’s leading multiplicities for nonuniform laws and its results for prescribed counts are outside the Lean comparison. The [guide](Review/FiniteLaw/README.md) explains what follows already from earlier bounds. The [source record](Review/FiniteLaw/formalization.yaml) lists related formalizations.

## Authorship and review

David Remahl directed the research. Astra 6.3 was the primary model for mathematical development, Lean formalization and drafting. Claude Fable 5.2 reviewed earlier drafts of both papers.

The research used OpenAI Codex and parallel agents to test hypotheses, challenge arguments, and compare proofs with prior literature. Anthropic’s Claude Fable 5.2 received only the two manuscripts for a separate review. It did not inspect the Lean sources. The two metadata files describe the methods and related formalizations. These preprints have not been peer reviewed by a journal. No priority certification is claimed.

## Checking the Lean proofs

Use [Lean 4.37.0](lean-toolchain), Git and the [locked dependencies](lake-manifest.json). The project contains all 129 Lean source files used in the release. Fetching the public toolchain and dependencies needs network access. To compile the project, run the following from its root. The cache step is optional.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake build Challenge Review
```

Read the two Challenge files independently of their solutions. They import only Mathlib and contain eight deliberate proof placeholders. Each paired Solution supplies the proofs. The two sides declare the same names, so import them separately.

For a sandboxed comparison use Linux with Bubblewrap and unprivileged user namespaces. Start each comparison at the root of a fresh copy with no existing `.lake` directory. The first command checks the sign paper and the second checks the finite-law paper.

```sh
lake comparator --config comparator.json
lake comparator --config Review/FiniteLaw/comparator.json
```

Each comparison permits only `propext`, `Quot.sound` and `Classical.choice`. The configurations leave external kernel selection to the verifier. To include the same two extra kernels as the local checks, use a fresh copy with `jq` and the pinned Lean toolchain. Set `cfg` to the desired configuration.

```sh
cfg=Review/FiniteLaw/comparator.json
bin="$(lean --print-prefix)/bin"
jq --arg bin "$bin" '.external_kernels={"nanoda":[($bin+"/nanoda_bin")],"con-ron":[($bin+"/con-ron")]}' "$cfg" > replay.json
lake comparator --config replay.json --json
```

Local checks rebuilt the project with cached public dependencies. Comparator matched the eight statements and checked the permitted axioms. Lean, NanoDa and con-ron accepted both sets of proofs. The local environment could not create a nested sandbox, so the checks ran without sandboxing. Comparator checks the listed declarations and their proof dependencies. Interpreting the formal statements, checking the additional paper arguments and assessing priority require separate review.

## Rebuilding the papers

The PDFs were built with the `typst` Python package 0.15.2, which reports Typst 0.15.1 in the PDF metadata. The fonts are Libertinus Serif and Liberation Sans. From the project root, the following commands compile both manuscripts with the same creation timestamp.

```sh
typst compile --creation-timestamp 1797379200 docs/papers/corank.typ corank.pdf
typst compile --creation-timestamp 1797379200 docs/papers/finite.typ finite.pdf
```

The [MIT license](LICENSE) applies to the original work in this repository.

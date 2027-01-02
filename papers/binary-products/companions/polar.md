# Reading the Lean proof of the polar bound

**EXPERIMENTAL AI PRODUCTION.** Start with [the proof of the polar bound](polar-pairs.pdf). All six files below use Lean 4.37.0 and the Mathlib revision pinned by this repository.

## Endpoints

* [Ternary.lean](../../../FiniteMath/Extensions/Ternary.lean) proves `TernaryProduct.product_mod` for the actual rank modulo three and `TernaryProduct.product` for the real-rank exponent. The inputs of the latter are an integer matrix, injectivity of both lists of lines and the assertion that each entry is $-1,0,1$. Removing duplicate lines gives precisely this setting.
* [Polar.lean](../../../FiniteMath/Extensions/Polar.lean) proves `Three.upper` for arbitrary spanning sets of real vectors with the three scalar products, and `polar_bound` for an origin-symmetric set $K$ and any set $L$ of vectors. Here the dual of $L$ consists of vectors pairing integrally with every member. The polar of $K$ uses the ordinary inequality at most one. The two spanning hypotheses imply both point sets are finite. No freestanding geometry axiom about lattices is needed.
* [PolarCube.lean](../../../FiniteMath/Extensions/PolarCube.lean) proves `cube_spans` for the standard cube and integer lattice and `cube_lower`, the lower bound $(2r+1)3^r$ by two injections. The lower bound is sufficient for the leading term. The assertion that these injections are onto and the converse construction of a body from an arbitrary matrix are only in the written treatment.

To pass from the two explicit inequalities to the asymptotic, divide them by $2r3^r$ and let $r$ grow. This step, the small-dimension searches and the other alphabet results in the research notes are outside these Lean files.

## Why the formal argument uses no complex characters

In the finite group of the modulo-three rows, each column is an additive map to $\mathbb Z/3$. The functions `cos3` and `sin3` have values $(2,-1,-1)$ and $(0,1,-1)$ on $(0,1,2)$ respectively. These are scaled real and imaginary parts of the character. Translation by a point on which a nonzero map is nonzero gives cancellation in three terms.

* [TernaryWaves.lean](../../../FiniteMath/Extensions/TernaryWaves.lean) proves the product identities by finite cases, proves cancellation and evaluates the two Gram sums. The bound `frame` uses the sum of absolute values in each Gram row. Only equal or opposite column maps contribute. The test constants are $4N$ and $4N/3$ for a group of size $N$.
* [TernaryEnergy.lean](../../../FiniteMath/Extensions/TernaryEnergy.lean) bounds the sum of squared row lengths from the norm inequality on arbitrary vectors, by removing one direction of the row span at a time.
* [TernaryRank.lean](../../../FiniteMath/Extensions/TernaryRank.lean) chooses a full-rank minor and shows its nonvanishing survives passage from a nonzero determinant modulo three to the real determinant of the original integer matrix.

In `Ternary.lean` these give $3e\le4rN$ and $(2ab-3e)^2\le4Nab$ for the number $e$ of nonzero entries. The last step is a quadratic inequality.

## Replay

Use the root Lean project and its pinned Mathlib. From the repository root, run

~~~sh
lake build FiniteMath.Extensions.Polar FiniteMath.Extensions.PolarCube FiniteMath.Extensions.Ternary
~~~

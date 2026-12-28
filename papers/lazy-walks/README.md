# Programs for Paper 3

## Check the change of variables

Run `python3 check_lazy_transport.py` with the standard library. In Appendix B
one multiplier gives 392 positive coefficients for fair bits. For biased
bits there are 300 after cancelling the common factors. The least
coefficients are 14/13 and 64/3 respectively. The script
also checks the two one-variable estimates and the crossing brackets.
It uses integer coefficients over a common positive denominator. The paper
gives the recurrence and the proof that these signs suffice.

## Find the best system at a given length

[block_bound.py](block_bound.py) constructs a sharp example for any rank $0\le k\le n$ and any list of $n$ rational direction probabilities from zero through $1/32$. Use Python 3.10 or newer in this directory.

```python
from block_bound import optimum
from fractions import Fraction

result = optimum([Fraction(1, 32)] * 7, rank=5)
assert tuple(map(len, result.blocks)) == (4, 3)
rows, target = result.witness()
assert len(rows) == 5 and target == [0] * 5
assert result.fair_over_lazy == Fraction(268435456, 5467918501)
```

`cost` is $K_*$ in Theorem 9.1 and `fair_over_lazy` is the maximum $M/Z=2^{-k}/K_*$. If $k=n$, the witness fixes every coordinate and the target is nonzero. If $k=0$, the returned empty row list describes the unconstrained $n$-column matrix. For positive codimension below $n$ the witness has one equation per signed copy, all with the same sign, and a zero target.

For a common probability the calculation just takes nearly equal block sizes. With unequal probabilities the solver is exponential. It chooses the block of the first remaining slot, minimises over all its possible companions and caches the remaining subproblem. Intended for small instances. The tests check the optimum against an independent partition enumeration, and count all sign and ternary words on the returned witnesses. Three rates of $1/32$ and one of $1/27002$ at rank two give a triple and a singleton, with $M/Z=4096/13501$.

## Locate a near-extremal affine system

Run `python3 walk_gap.py` here. The importable function takes rational matrix rows, one target per row and a common probability $0<p\le1/32$ for each direction. Use fractions for exact decimal probabilities. This example has two coupled equations and an unused sign.

```python
from fractions import Fraction
from walk_gap import classify

out = classify([[1, 1, 0, 0], [0, 1, -1, 0]], [0, 0], Fraction(1, 32))
assert out.kind == "triple"
assert out.score == Fraction(203401, 216016)
assert out.cutoff == Fraction(451, 480)
assert out.blocks == (((2, 1), (0, -1), (1, 1)), ((3, 1),))
```

The score is $(2\alpha)^k M/Z$ and the cutoff is $\alpha/q$. The output `pairs`, `triple`, `pin` or `below` uses the three cases and strict alternative in [Theorem 8.1](paper.typ). The score may be absent for `below`. In that case the result gives a bound alone. For a maximal affine sign section it also gives the exact score from the block factors. Each block starts with a zero-based free index. Its other entries give a coordinate index and the sign of its copy. A pin gives a fixed coordinate index and value. A singleton describes an inactive coordinate.

Row reduction takes polynomially many rational operations. There is no enumeration of walks. The result applies to all ranks at this range of $p$. The Lean comparison `WalkGap` covers Theorem 8.1 and Lemma 8.3 for rational matrices and $0<p\le1/32$. The program has separate tests.

## Independent checks on short systems

From this directory, using Python 3.10 or newer and no third-party packages, run

```sh
python3 -m unittest discover -v
python3 check_walk_gap.py --through 7
```

The tests compare the classifier with the original fair and lazy probabilities counted from words, including rational entries, inactive slots and inconsistent targets. [check_walk_gap.py](check_walk_gap.py) checks the entire interval $0<p\le1/32$ by polynomial arithmetic. The [saved counts](walk_gap_counts.txt) distinguish representatives modulo coordinate permutations from all labelled directions. Neither is the number of matrices.

**Coverage.** Ignore empty sign sections. Flip coordinates so that the all-ones vector belongs to the section. In bit coordinates $x=\mathbf 1-2v$, its fair words are the binary points of a linear space $V$. Shrink $V$ to the span of these points. The fair probability stays fixed and the lazy return probability can only decrease. A strict shrink raises the codimension by at least one, so Theorem 1.1 bounds the original score by $1/(2\alpha)<\alpha/q$. It therefore suffices to test binary-generated spaces. The shrink observation uses the original sharp bound, independently of the new classification.

**Enumeration.** Start with the zero space. Extend each orbit representative by one missing binary point in all possible ways. Two points give the same extension if and only if their nonzero images in the quotient are proportional. For an equation matrix these images are the tuples of equation values, so primitive integer tuples up to sign suffice. The full list of binary hits determines each generated space. Canonicalise it by sorting each coordinate's incidence counts by Hamming layer, then minimising over permutations within ties. The number of orders giving the same least mask is the stabiliser size. Every extension of a permuted representative arises from a permuted extension, which proves coverage by induction.

**Inequality.** If $k$ is the codimension and $H$ the number of binary hits, count ternary words in $V$ by their numbers of zeros. Let $D(w)$ be the polynomial counting them with weight $w$ per zero. For $w=1/p-2$ the score is

$$
\frac{H(w^2+2)^k(w+2)^n}{2^{n-k}(w+2)^{2k} D(w)}.
$$

The program compares this fraction to the value predicted by the classifier, independently counted for each representative. Substitute $w=30+t$. For the three equality cases the cross-products agree coefficient by coefficient. In every other case the cutoff minus the score has a numerator with nonnegative coefficients and positive constant term. This last condition is sufficient for $t\ge0$ and is checked exactly. The computation supports the proof but is unnecessary for it.

## The first failure for equal steps

[first_violation.py](first_violation.py) finds the first even number $n$ of equal steps at which the pair bound (1) of [Paper 3](paper.typ) fails for a given $p=1/d$. Section 6 uses $n=734$ at $p=1/22$. The Lean comparison `WalkCrossing` proves this number, so no proof depends on the program.

```sh
python3 first_violation.py 22
```

The program uses whole numbers only and takes about a second. Output of 23 December 2026:

```
p = 1/22: no failure at even lengths below 734, failure at 734
```

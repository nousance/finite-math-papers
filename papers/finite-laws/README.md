# Calculations for finite entry laws

## Counting and sampling patterns

[patterns.py](patterns.py) computes the leading terms of Theorems 21.1 and 22.1 of [Paper 2](paper.pdf) and draws from the mixture in Section 21.3. Run in this folder with Python 3.10 or later. It needs only the standard library.

```sh
python3 patterns.py 20 21 2 '{"0":"1/4","1":"3/4"}'
python3 patterns.py 20 120 2 '{"0":"1/4","1":"3/4"}'
python3 patterns.py 4 5 2 '{"0":"1/4","1":"3/4"}' --sample 7
python3 -m unittest discover -s . -v
```

The arguments are $m,n,k$ with $1\le k<m\le n$, and an object mapping rational letters to exact rational probabilities. Zero weights are allowed. Use strings for fractions. The option `--sample` takes a seed.

| Output | Interpretation |
| --- | --- |
| Natural logarithm of expected labels | The log of $B_k$ on a proper rectangle and of $2B_k$ on a square. A table can carry multiple labels. |
| Zeros, block sizes, share | The pattern's fraction of that expectation, summed over placements and multipliers. At $20\times21$ two disjoint pairs give about 54.1% of the mass. At $20\times120$ the triple gives over 99.99%. |
| Optional draw | The mixture weighted by labels. It always has rank at most $m-k$ and can have lower rank. The same draw rule serves both square theorems. |

The finite sum is an exact first moment. Its use as a probability and the conditional-law approximation are asymptotic. No error bound at the two sizes above is claimed. The code handles rational real letters. Both theorems cover finite complex alphabets.

For fixed $k$ and a fixed alphabet with largest atom bounded away from one, the relative error of the leading term and the total variation error of the sampler are exponentially small in Theorem 21.1. On squares this theorem intersects each rank event with the event that some minor of order $n-k$ vanishes. Theorem 22.1 removes that condition on paper. The written proof gives exponentially small errors for every fixed positive loss. The unconditional denominator estimate for the one-dimensional loss is proved on paper.

```python
from fractions import Fraction
from patterns import Patterns

p = Patterns(4, 5, 2, {0: "1/2", 1: "1/2"})
assert p.expected() == Fraction(25, 2**10)
assert sum(p.shares().values()) == 1
```

Each block is grouped by its multiset of multipliers. The computation visits only multisets admitting a common nonzero anchor. All remaining labels can only force the entire block to zero and their combined weight is counted separately. Time grows quickly with the alphabet size and $k$. All weights and draws use integers or rational numbers until the final display.

The tests include all 19,683 ternary squares of order three for one rational law, Stirling number checks for fair bits and signs, and a second enumeration of multiplier labels with disappearing letters. The rank routine used to check the samples is itself checked against minors on all binary squares of order three.

## Groups that share one row

[centered_patterns.py](centered_patterns.py) implements the sum and the mixture in Theorem 24.7. It uses the same input as `patterns.py`. For example, with the rational bit law below, a group may use the difference $x-y$ between a central row and its own first row. On columns where $x=1$ this gives the complement of $y$. Several groups can refer to the same central row.

~~~sh
python3 centered_patterns.py 5 6 2 '{"0":"1/4","1":"3/4"}' --sample 42
python3 -m unittest -v test_centered_patterns
~~~

~~~python
from fractions import Fraction
from random import Random
from centered_patterns import CenteredPatterns
from patterns import Patterns

law = {0: "1/4", 1: "3/4"}
counts = CenteredPatterns(5, 6, 2, law)
ordinary, one, several = counts.by_mixed()
assert ordinary == Patterns(5, 6, 2, law).expected()
assert counts.expected() == ordinary + one + several
assert ordinary == Fraction(8511053375, 68719476736)
table, witness = counts.draw(Random(42))
~~~

`by_mixed()` reports one orientation. `expected()` includes both on a square. `sample(rng)` returns the array alone. In `draw(rng)`, transpose the returned array first if `witness.transposed` is true. Row indices start at zero. An entry of `witness.forms` is either `None` for a zero row or `(j, a, b)` for $a x+b y$ where $y$ is row $j$ and $x$ is the central row. If the center is absent, $a=0$. Each free row has its own index with coefficients zero and one.

**Scope.** The joint law of arrays and witnesses is exact. A matrix with two witnesses contributes twice and an expected count can exceed one. The closeness to rank conditioning is asymptotic for sufficiently small linear loss and a largest atom bounded away from one. The theorem gives no practical finite cutoff. Keep letters with zero mass if they are part of the prescribed alphabet, since they enter the coefficient tables.

**Cost.** For $f$ positive masses and at least two free rows, the count visits $\binom{n+f^2-1}{f^2-1}$ joint histograms. For $f=3$ and $n=30$ there are 48,903,492. The degree is fixed once the alphabet is fixed. The implementation is most useful for small examples.

[The tests](test_centered_patterns.py) compare all three totals with explicit rational subspaces in six settings. They check 768 seeded witnesses and compare the probabilities of all 930 matrix and oriented witness pairs on a three-by-three bit example with weights $4/5$ and $1/5$. The 930 pairs have 338 distinct arrays. The exact test branches over the possible weighted choices, subsets and shuffles. It also checks the integer ticket boundaries separately.

## How often does a singular matrix show a simple cause?

[causes.cpp](causes.cpp) draws random square matrices, decides exactly which are singular, and counts those with a zero row or column or with two equal rows or columns. For signs it also counts opposite rows and columns. The notes on what the theorems do not say, in the introductions of Paper 2 (`finite-laws`) and Paper 4 (`expansion`), use the results.

```sh
c++ -std=c++20 -O3 -march=native -pthread causes.cpp -o causes
./causes signs 20 40000000 7 20
./causes bits 0.75 20 8000000 7 20
```

The arguments are the law, the size, the number of samples, the seed and the number of threads. The same seed and thread number give the same output. Runs of 22 December 2026, all with seed 7 and 20 threads. A repetition on 23 December gave the same numbers.

| Law | $n$ | Samples | Singular | Share with a simple cause | $\Pr$(singular) | Leading formula / $\Pr$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Fair signs | 6 | 2,000,000 | 1,253,931 | 0.8718 ± 0.0003 | 0.6270 | 1.495 |
| Fair signs | 10 | 2,000,000 | 745,332 | 0.4175 ± 0.0006 | 0.3727 | 0.472 |
| Fair signs | 14 | 10,000,000 | 1,134,413 | 0.1921 ± 0.0004 | 0.1134 | 0.196 |
| Fair signs | 20 | 40,000,000 | 194,575 | 0.1494 ± 0.0008 | 0.004864 | 0.149 |
| Fair signs | 24 | 60,000,000 | 18,034 | 0.2165 ± 0.0031 | 0.0003006 | 0.219 |
| $P(1)=3/4$, $P(0)=1/4$ | 10 | 1,000,000 | 632,340 | 0.7628 ± 0.0005 | 0.6323 | 1.295 |
| $P(1)=3/4$, $P(0)=1/4$ | 15 | 2,000,000 | 579,371 | 0.5384 ± 0.0007 | 0.2897 | 0.629 |
| $P(1)=3/4$, $P(0)=1/4$ | 20 | 8,000,000 | 453,590 | 0.5389 ± 0.0007 | 0.05670 | 0.554 |
| $P(1)=3/4$, $P(0)=1/4$ | 25 | 20,000,000 | 125,022 | 0.7509 ± 0.0012 | 0.006251 | 0.757 |

The errors are one standard error. For fair signs at $n=6$ the exact probability is 0.6270, from the [exact counts](../corank/README.md). The leading formula is the main theorem at $k=1$ without its error term.

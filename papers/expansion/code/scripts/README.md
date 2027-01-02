# Calculations for the finite expansion

## Reconstruct Theorem 1

From this directory use Python 3.10 or later with the standard library and assertions enabled.

```sh
python3 -IBS -Werror corank_two.py --n 12
python3 -BS -Werror -m unittest discover -v
```

[corank_two.py](corank_two.py) reconstructs the [six coefficient pairs](../../expansion-count.typ) over the rationals. Omit `--n` for just the checks. To use the results in another program, import `coefficient_tables` and `evaluate`.

```python
from fractions import Fraction
from corank_two import coefficient_tables, evaluate

tail, point = coefficient_tables()
p = Fraction(1, 8)
print(tail[p][6], point[p][6])  # 4800 4560, multiplying binom(n, 6)
print(evaluate(3, tail))        # 1/8, before the remainder
```

The outer keys are one-column probabilities. The inner coefficients multiply binomial coefficients and include both rows and columns. Counts are derived before comparison with the table in the paper. Direct rank tests check the sign spans of the twelve equal-magnitude patterns and count the 1,440 six-coordinate cases without a copy. The correction terms come from enumerating directions of differences within the signed blocks. A separate Stirling recurrence checks the difference between the two sums through size 100.

[The tests](test_corank_two.py) also enumerate the 80 hyperplanes of mass one quarter on five active coordinates and check the actual probabilities for sizes two to four. At size three the true probability for either event is 1/16. At size four the tail and point probabilities are 25/256 and 49/512. The finite sums are twice those values at both sizes. The sums have **no finite-size error guarantee** here. The omitted error is controlled asymptotically by the proof.

## Evaluate the transition in Section 18

[transition_polynomial.py](transition_polynomial.py) computes the coefficients of $P_d$ for unbiased signs by the partition recurrence in [Section 18](../../expansion-windows.typ). It takes $O(d^2)$ arithmetic operations and $O(d)$ integers of working storage. The integers grow with $d$. The optional second calculation enumerates partitions of $d+1$ and takes longer.

```sh
python3 -IBS -Werror transition_polynomial.py 2 --check --x 1
```

```text
active_size  coefficient  on_fixed_labels
4  4  96
5  6  720
6  2  1440
limiting profile = 12
```

For a fixed positive defect $d$ in the last window $n\rho_n=\log n+y+o(1)$, pass the positive rational $x=\exp(-y)$, for instance `--x 2/3`. The third column is the coefficient times the factorial of the support size. The profile is $P_d(x)/x^2$, the limit of the normalized remainder $R_n/(c b_d^n n^2)$ of Section 18. This is a limit of a residual after removing the strict terms. It is neither the rank probability nor a conditional distribution. The program does not treat a nonzero bias.

## Lower bounds at a specified size

[second_term.py](second_term.py) counts signed pairs and balanced fours in a square. It also counts triples of rows whose signed sum is a sign vector. The calculations take integer weights in the order $-1,0,+1$. A common scale cancels. They work with rational arithmetic and allow any of the three weights to vanish.

```sh
python3 -IBS -Werror second_term.py 24
python3 -IBS -Werror second_term.py 60 --rows 59
python3 -IBS -Werror second_term.py 24 --weights 44 3 53 --rows 20
```

For fair signs, write $W=16\binom n4(3/8)^n$ for the expected number of signed four-term relations on rows and columns together. At $n=24$ the probability of singularity without any equal or opposite pair is **at least $0.9994 W$**. The bound is one-sided. There could be other causes of singularity. On the span side, the expected number of triples among 23 rows of length 24 exceeds seven. The program gives only the trivial lower bound zero in this case. Among 59 rows of length 60 the probability of an extra sign vector is at least $0.9949$ times the expected number of triples.

```python
from fractions import Fraction
from second_term import Law, square, span

a, b = square(24), span(60, 59)
assert a.pair_free_singular_lower > a.fours * Fraction(9994, 10000)
assert b.extra_lower > b.triples * Fraction(9949, 10000)
biased = square(24, Law(44, 3, 53))
```

**Why these are finite bounds.** If $N$ events occur, their union indicator is at least $N-\binom N2$. For the pair-free lower bound use the fours as the events. Subtract all intersections with pairs, then a union bound on zero rows and columns. For triples subtract hits that copy any of the original rows up to sign, including a row in the triple. The method extends the local lower-bound calculation of [Arratia and DeSalvo, Theorem 1](https://arxiv.org/pdf/1105.2834v2#page=5).

On one side only the overlap size is needed before summing over sign choices. Across sides, condition on the common corner. The exterior tests use disjoint entries. The corner calculation processes one column at a time, retaining the signed partial sums of its rows. [Tests](test_second_term.py) compare all five square sums with direct enumeration through order four, and the span sums with a separate enumeration by column multiplicities. The bounds do not depend on any asymptotic upper estimate.

## Compare the terms of the singularity probability

[singularity_terms.py](singularity_terms.py) lists every type of relation with mass above $3/16$ by the finite search in [Section 20](../../expansion-orders.typ). It prints the table there and the sizes at which a term exceeds $(4/3)n^54^{-n}$. The sizes of the terms do not approximate the probability at small $n$.

```sh
python3 -IBS -Werror singularity_terms.py
python3 -IBS -Werror singularity_terms.py 24 50 --bound
```

`--bound` takes about ten seconds. It checks, for each $25\le n\le1849$, a finite lower bound on the probability of singularity with no vanishing signed sum of two, four, six or eight rows or columns. The bound is the expected number of vanishing sums of ten, less all pairs of these and all pairs with a shorter sum. [The tests](test_singularity_terms.py) compare masses, spans and joint counts with sign words and the table with the source of the paper.

## Check the replacement estimates

[test_second_term_proof.py](test_second_term_proof.py) extracts the eight rows of [Table 1](../../companions/second-term-law.typ). It checks the entropy and probability margins with rational bounds on the logarithms. It separately checks the sumset step for cyclic groups through size eleven. For small matrices with two rows and three columns it compares direct modular span membership with the test at each prime power, including order six. These tests exercise the finite calculations used in the [draft](../../companions/second-term.pdf). They leave the general estimates for independent review.

## Other scripts

* [planted_sampler.py](planted_sampler.py) samples a sign matrix with prescribed signed copies. [Its tests](test_planted_sampler.py) check the sampling law and explain how it differs from conditioning on a rank event.
* [rank_four_counts.py](rank_four_counts.py) compares the rank-three and rank-four counts with the recorded integer sequences.

The [paper](../../paper.pdf) identifies the related Lean statements in its verification section. These programs do not verify those proofs.

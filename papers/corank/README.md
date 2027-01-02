# Exact ranks at small sizes

For C++ examples set `BUILD` to the path of a writable build directory before compiling from the repository root.

[small_ranks.cpp](small_ranks.cpp) finds the exact rank distribution of $n\times n$ sign matrices for $4\le n\le7$. [Paper 1](paper.typ) uses the value 0.580 at $n=7$, $k=1$, in the box _What this does not say_ after Theorem 1.1. Its Verification section names this program. No proof depends on it.

From the root of the repository:

```sh
c++ -std=c++20 -O3 -pthread papers/corank/small_ranks.cpp -o "$BUILD/small_ranks" && "$BUILD/small_ranks"
```

It uses about 16 seconds of processor time, which is one or two seconds on a dozen cores. It counts zero-one matrices of order $n-1$ by rank and applies the border identity of Section 1.2, _Reduction to bits_. The counts must sum to $2^{(n-1)^2}$, or the program stops.

The probabilities for $k\le4$, rounded, and the lower bound of Theorem 1.1 at $n=7$:

| $\Pr(\operatorname{rank}\le n-k)$ | $k=1$ | $k=2$ | $k=3$ | $k=4$ |
| --- | ---: | ---: | ---: | ---: |
| $n=4$ | 0.6602 | 0.09766 | 0.001953 | |
| $n=5$ | 0.6558 | 0.1064 | 0.003448 | 1.526e-05 |
| $n=6$ | 0.6270 | 0.09774 | 0.003569 | 2.867e-05 |
| $n=7$ | 0.5804 | 0.07985 | 0.002792 | 2.636e-05 |
| $2^{-nk}$ at $n=7$ | 0.007812 | 6.104e-05 | 4.768e-07 | 3.725e-09 |

## Probability enclosures at ordinary sizes

Run from this directory with Python 3.10 or later. All programs here use only the standard library. [bounds.py](bounds.py) takes $m,n,k$, in that order. The two events are real rank exactly $m-k$ and at most $m-k$. Use `--bits` for fair zeros and ones in place of signs.

```sh
python3 bounds.py counts 7 7 4
python3 bounds.py counts 7 7 3
python3 bounds.py counts 6 6 3 --bits
```

The first command returns $903903/34359738368$ and $28309/1073741824$. Here the endpoints coincide in each interval. The other two give the same enclosures by the border identity.

| Rank condition on the sign square | Lower | Upper |
| --- | ---: | ---: |
| Exactly four | 1120875/536870912 | 639975/134217728 |
| At most four | 2270059/1073741824 | 5148109/1073741824 |

The lower count includes matrices with a full set of distinct nonzero row types independent modulo two or the corresponding column property, after bordering for signs. It subtracts the intersection. Real rank at most $j$ implies rank at most $j$ modulo two. Counting the whole latter event gives the upper bound. Appendix C.5 explains exactness through real rank two for bits and three for signs. These exact integer computations use $O(mn)$-bit numbers, so choose small dimensions for direct display.

## Which explicit estimate applies?

For the bound proved in Section 11, try `python3 bounds.py loss 8388608 512`. This uses the longer dimension $n$ and deficiency $k$. In the two estimates the program rounds $\sqrt n$ up and $\log_2 n$ down. It returns the smaller bound, capped at one. Here the loss is below $1/2$. As in the paper, signs require $k<m$ and bits allow $k=m$.

The next two commands evaluate the earlier cutoffs in the Lean statements.

```sh
python3 bounds.py uniform 590295810358705651712
python3 bounds.py sparse 1000000000000000000000000000000 100000000
```

The first input is $e=\lfloor\log_2 n\rfloor$ and here equals $2^{69}$. Corollary B.5 is outside its stated range. Theorem B.1 gives relative exponent loss at most $7/16$ simultaneously for all allowed $k$. The bound following Theorem B.4 improves this to $7/256$ at the same size. It needs only $e\ge 2^{65}$ for $7/16$. The second input is the **actual** longer dimension $n$, followed by $k$. The program finds the largest $u$ in the second range of Theorem B.1, here 30,058, for loss at most $1/4294$. The Lean comparisons `CorankFast`, `CorankExplicit` and `CorankLog` cover Theorem B.1, Corollary B.5 and the sharper cutoff after Theorem B.4 respectively.

## The two families after excluding copies

[residual.py](residual.py) takes real sign rank $r$ and the shorter dimension $m$. Add $n$ to get an interval for each of four conditional probabilities. The conditioning is rank exactly $r$ **and** more than $r$ row and column types, counting opposite lines as the same type. The output counts distinct types, even on very long sides. It enforces $r\ge16$ and $n\ge m\ge512r^2\lceil\log_2(2r)\rceil$.

```sh
python3 residual.py 16 655360
python3 residual.py 16 655360 918171
python3 residual.py 16 655360 918172
```

The first command finds 918,172 as the first width at which the weight $H(m,n)$ strictly exceeds $J(m,n)$. The other two give the probabilities in Table 1 of the paper. In particular the share with 17 row types changes from 45.047% to 55.148%. At these widths each of the two specified column counts has share below $10^{-99}$. The computation encloses an implication of Theorem C.1. It is not an empirical frequency.

The program cancels a common factor before comparing the weights. It uses 80-digit directed rounding. With $T(x,j)=j! S(x,j)$, $h=r-1$ and $B=2^{r-2}$, the two weights multiplied by $2^r h!$ are

$$
T(m,2h)((B+1)^n-B^n),
\qquad
\frac{h(h-1)}{6}T(m,r+1)(3B/2)^n.
$$

* Repeated squaring of an upper triangular two-by-two matrix computes the difference of powers by additions and multiplications of nonnegative numbers. This avoids cancellation even when the exceptional type is extremely rare.
* The occupancy inequality bounds $T(x,j)/j^x$ between $1-10^{-100}$ and one throughout this range. For the true conditional probability the code adds another $10^{-100}$ on either side, more than $2\delta/(1-\delta)$ in Appendix C.2.
* The ratio $H/J$ is strictly increasing in the longer dimension. Bisection stops with an error message if rounded intervals fail to decide a comparison. The calculation locates a change in the ordering of the weights. Check the probability intervals at adjacent widths to decide whether the theorem forces a change in the ordering of the two probabilities.

## The formula for all ranks at small orders

[copy_law.cpp](copy_law.cpp) compares exact counts of square sign matrices with the leading term of Theorem 1.2.

```sh
c++ -std=c++20 -O3 papers/corank/copy_law.cpp -o "$BUILD/copy_law" && "$BUILD/copy_law"
```

It takes about 20 seconds and prints the exact probability of rank $r$ divided by the leading term, for $r=1,\dots,n-1$:

| Order | Ratios |
| --- | --- |
| 7 | 1.000, 0.984, 0.733, 1.036, 1.127, 0.763 |
| 8 | 1.000, 0.992, 0.800, 1.300, 1.776, 1.767, 1.053 |
| 9 | 1.000, 0.996, 0.850, 1.523, 2.428, 3.085, 2.772, 1.455 |

The rank-four ratios are 1.968 at 20, 1.567 at 30, 1.302 at 40, 1.083 at 60 and 1.006 at 100. The excess over one approaches $4(15/16)^n$.

The program builds the spans of the first rows as sets of sign vectors and counts sequences of rows. It merges spans with equal invariants under signed permutations of the columns. A merge of two inequivalent spans is not excluded by a proof. The totals must equal $2^{(n-1)^2}$, and the counts for $m\times n$ and $n\times m$ must agree, or the program stops. At order nine it gives 10,160,459,763,342,013,440 invertible bit matrices of order eight, the value in [OEIS A055165](https://oeis.org/A055165). At rank four at most eight types occur on each side, so the counts through order eight determine the count at every order.

## Rank four on any rectangle

[rank_four.py](rank_four.py) uses the reduced tables proved in Appendix C.5. It returns separate integer counts inside and outside the copy arrays. Dividing their sum by $2^{m+n-1}$ gives the number of binary matrices of real rank three with one fewer row and column. The square case agrees with [OEIS A401074](https://oeis.org/A401074). The tests enumerate bases and their sign extensions, and check small bit rectangles directly using rational rank.

```sh
python3 rank_four.py 20
python3 rank_four.py 5 6
python3 rank_four.py 74956 --switch
```

The last command compares the two weights in Proposition 12.5 with integer arithmetic. The exceptional-column peak is at $j=330$. At $g=10848$ it still exceeds the rank-four weight, and the inequality reverses at $g=10849$. This is an exact test of the formulas. The proof identifies the maximizing rank for sufficiently large short sides and supplies no numerical starting size.

## Recheck

```sh
python3 -m unittest -v test_bounds test_residual test_rank_four
python3 test_residual.py --table
```

The 15 tests include full enumeration through three by four, the small C++ counts above, both sides of the numerical cutoffs, an overlap estimate in the cyclic group of order four, the small opposite-pair symmetry count, and the signed four-row constraints. The slower command evaluates all four weights by integer inclusion and exclusion at both widths in Table 1 and checks all eight intervals. The totals after multiplication by $2^{r+1}(r-1)!$ have 16,070,257 and 16,070,271 bits respectively. These checks do not prove either appendix.

# The largest rank balls in regular binary matrices

[Manuscript](../../companions/largest-balls.pdf) · [Source](../../companions/largest-balls.typ) · [Rank-distance examples](rank-balls.md)

Fix an $n\times n$ binary table with every line sum $d$. Its radius-$r$ ball consists of all tables with these margins whose difference from the center has real rank at most $r$.

[largest_balls.py](largest_balls.py) uses Python 3.10 or later and only the standard library. Run the commands from this directory. Each prints one JSON object. With `--rows` the chosen center appears as bit strings in `rows`, ready for [line_fibers.py](line_fibers.py).

```sh
python3 largest_balls.py half 8 --rows X4 | python3 line_fibers.py 2 --rank-one
python3 largest_balls.py rank-one 12 5 --rows asymmetric | python3 line_fibers.py 2 --rank-one
```

The resulting `rank_one_ball` values are 1,871 and 17,763. They include the center. The full count can take exponential space. Omit `--rows` to obtain the formulas alone without constructing an $n\times n$ table.

## Half degree and fixed radius

```sh
python3 largest_balls.py half 8 --radius 2
python3 largest_balls.py half 8 --rows X0
python3 largest_balls.py half 8 --rows X2
```

For even order $n=2d$, $X_0$ has two all-one diagonal blocks of side $d$. For $k=2,4$, toggle the first $k/2$ rows in each half at the first column of each half. This gives $X_k$ when $n\ge k$. At each fixed positive radius $r$, the three ball sizes relative to the one at $X_0$ tend to the fractions in `limiting_ratios_to_X0` as even $n$ grows. At radius one these limits are $1,7/16,19/64$. At radius two they are $1,7/24,1027/6912$.

The ordering is asymptotic. At radius one and order six, $X_2$ and $X_4$ are related by row and column permutations and both ball sizes are 193. At order eight the three ball sizes in order are 4,762, 2,361 and 1,871. The `--radius` option changes the limiting ratios only.

## Rank one and arbitrary degree

```sh
python3 largest_balls.py rank-one 12 5 --rows balanced
python3 largest_balls.py rank-one 13 4 --rows blocks
python3 largest_balls.py rank-one 12 4
```

Use $1\le d\le n/2$. Complement all bits for degree $n-d$, which preserves ranks of differences. Degrees zero and $n$ have only one table. Each `guaranteed_moves` counts nontrivial changes furnished by a construction. The `maximum_ball_lower` and `maximum_ball_upper` fields bound the largest ball over **all** centers and include the center itself.

For $n/3\le d\le n/2$ put $q=n-d$ and $z=n-2d$. Both sides have a positive class of size $x$ followed by a negative class of size $y$. The marked square has zeros on equal signs and ones on opposite signs. The two endpoints are

| Choice | $x$ | $y$ |
| --- | --- | --- |
| `balanced` | $\lfloor q-\sqrt{qz/2}\rfloor$ | $x$ |
| `asymmetric` | $d$ | $\lfloor q-\sqrt{dz}\rfloor$ |

The outside corner must have $(q-x)^2+(q-y)^2-qz$ zeros. Rounding down keeps this nonnegative. The program cycles through the unmarked columns to finish each marked row and mirrors these new ones into the unmarked rows. The remaining row demands differ by at most one and fit the corner. Continuing the same cycle makes every column sum $d$.

Choosing equally many positions of the two signs on each side gives $(\binom{x+y}x-1)^2$ changes. This lower bound may miss other changes. At order 12 and degree 5 the two guarantees are 4,761 and 3,025, while the respective actual balls have 11,120 and 17,763 members.

For $n\ge3d$ or $n=2d$, `blocks` uses $t=\lfloor n/d\rfloor$ diagonal blocks of side $d$ if $d$ divides $n$. Otherwise use one fewer block and fill the remainder with $d$ consecutive ones per row, shifting cyclically. Each pair of full blocks contributes $P=(\binom{2d}d-1)^2$ changes. The universal upper bound on nontrivial changes is $\lfloor n(n-d)P/(2d^2)\rfloor$. When $d$ divides $n$ the bounds agree. For example, at order 12 and degree 4 the largest ball has exactly 14,284 members.

## Certifying the crossover of the two leading exponents

```sh
python3 largest_balls.py crossing
python3 -m unittest -v test_largest_balls
```

Write $u=\sqrt{z/d}$, $w=u(1-u)$, so $d/n=1/(2+u^2)$. The asymmetric exponent minus the balanced exponent, divided by $2du(1-u)^2$, is

$$
\frac{\log 2}{\sqrt{2+2u^2}+1+u}-uC(w),\qquad
C(w)=\sum_{j\ge2}\frac{1-2^{1-j}}{j(j-1)}w^{j-2}.
$$

This follows by expanding $\log(1-w)$ and $\log(1-w/2)$ in the asymmetric entropy. On $0\le w\le1/4$ the first term gives $C\ge1/4$. Since $(j-2)/(j(j-1))\le1/6$ for $j\ge3$, $C'\le1/(6(1-w))\le2/9$. Thus $uC(w)$ increases strictly and the sign test decreases strictly in $u$.

The program checks opposite signs using only fractions and integer square roots. It keeps 50 terms of $C$ and of $\log 2=2\sum_{j\ge0}3^{-2j-1}/(2j+1)$, bounding each tail by a geometric series. The unique crossing density lies strictly between 0.39736395685219816667 and 0.39736395685219816668. In $1/3<d/n<1/2$ the balanced leading exponent is larger below the crossing and the asymmetric one above it. The interval concerns exponential rates. It does not decide the finite ordering of the rounded constructions.

The [tests](test_largest_balls.py) check the two orientation averages, every small checkerboard completion through order 12, integer endpoint rounding through order 100, and the JSON pipeline for all six center choices.

## Probabilities for a given error pattern

[pattern_ratios.py](pattern_ratios.py) takes a positive integer radius and the rows of a bipartite graph as bit strings. A one represents an error where the two labels must give scalar product zero. This is a graph of constraints. To find it from a table, Section 2 of the paper first minimizes the number of disagreements with a product of signs. The sign lists can be unbalanced. The program evaluates the probability once the graph is supplied.

```sh
python3 pattern_ratios.py 1 11 11
python3 pattern_ratios.py 3 11 11 11 11 11 11
python3 pattern_ratios.py 3 1111 1100 0011
python3 pattern_ratios.py 3 0 0 --mark-row 0 --mark-row 1
python3 -m unittest -v test_pattern_ratios
```

| Error pattern | Radius | Probability averaged over the two orientations |
| --- | ---: | ---: |
| One switch | 1 | 7/16 |
| Six-by-two rectangle | 3 | 7781/131072 |
| Two switches sharing a row | 3 | 265/4096 |
| Two marked rows and no edges | 3 | 5/128 |

Ordinary error positions impose pair conditions. A mark as in Theorem 5.1 **forces the label to be zero** at the specified vertex. Use zero-based indices with `--mark-row` or `--mark-column`. The evaluation is valid on any finite graph. To interpret a marked graph as a limiting value one needs the two sign conditions in the theorem. The program does not test them.

Section 5.1 evaluates the probability by partitions of the row vertices assigned nonzero letters. The program considers the first remaining vertex. It can receive zero or belong to a block of equal letters with any subset of the other vertices. Remove that block and continue. Each block of rows forces a different bit to vanish at each of its neighboring columns. A block with $k$ neighbors gives a factor $2^{-k}$. Transpose and average only after multiplying by the probability of forced zero labels in each orientation. This takes exponential time and space in the number of nonisolated vertices. Use small graphs.

The [tests](test_pattern_ratios.py) enumerate the actual vector labels on every two-by-three graph at radii one and two, with and without marks. They also compare the partition count with the formulas for the first four places through radius 19.

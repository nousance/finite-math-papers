# Binary rank at real rank six

**Result with a finite upper-bound check.** Every zero-one matrix of real rank six has binary rank at most **12**, and an $18\times14$ example attains **12**. For basic matrices of the same real rank, the sharp maximum of the smaller dimension is **17**. These are different extremal problems. For comparison, Table 1 of Michal Parnas, [On the Binary Rank of Matrices with Constant Real Rank, arXiv:2609.30203v2](https://arxiv.org/abs/2609.30203v2), lists upper bounds 17 for binary rank and 18 for the smaller dimension. No priority claim is intended.

Binary rank means the least number of all-one rectangles partitioning the ones. A basic matrix has distinct nonzero rows and distinct nonzero columns. Removing zero rows or columns and retaining one of each repeated row or column preserves real rank and binary rank. A rectangle partition extends by duplicating the memberships of any copied label, so it suffices to consider basic matrices.

## The independent calculation in Appendix D.3

The paper gives a second example, the twenty triples of six elements tested for membership and nonmembership. Its real rank and the lower and upper bounds of twelve for that matrix are in the Lean comparison `ProductOrders`, which is outside the public selection. For the universal upper bound see [the finite-field program](../checks/basic_field.cpp). Run from this directory with assertions enabled.

```sh
c++ -std=c++20 -O3 ../checks/basic_field.cpp -o basic_field
./basic_field
```

The calculation enumerates 164,781 row orbits and retains 471 tables. It verifies 118,492 pivot partitions, of which 117,843 use generators, 603 use a split, and 46 use the final search. Appendix D.3 explains why reduction modulo 17 and the symmetry reductions suffice. Section 9.1 credits earlier computations and the lower bound of Grande, Padrol and Sanyal. The rank-six example later in this note uses different dimensions.

## Checking the rank-seven example in Appendix D.5

Run `python3 -IBS ../checks/cycle16.py` from this directory with assertions enabled. The [integer check](../checks/cycle16.py) generates the 864 maximal signed rectangles of the doubled five-cycle, checks the charges and verifies the partition into sixteen. The total required charge is 1,480. Any rectangle supplies at most 98, so fifteen do not suffice even with overlaps. The reduction to maximal rectangles applies to the lower bound only.

This example gives a lower bound on the maximum over all matrices of real rank seven. The separate upper bound of twenty in Appendix D.4 uses the calculation in Appendix D.3. Section 9.1 cites the reports of sixteen on OpenGoat.

## A sharp example and a direct lower bound

Use rows $(i,j,t)$ with $i,j\in\{1,2,3\}$ and $t\in\{0,1\}$. The seven tests on $(i,j)$ are
$$
 x(i,j) = ([i=1],[i=2],[i=3],[j=1],[j=2],[j=3],0).
$$
Column $(q,s)$, with $1\le q\le 7$ and $s\in\{0,1\}$, has a one when $t\oplus x_q(i,j)=s$. Call the two columns of the constant test the **anchor columns**.

The matrix is basic. Its rows have weight seven and its columns have weight nine. Opposite choices of $t$ sum to the all-ones vector. Their differences span the vectors of the form $(v,-v)$ for $v$ in the span of $1-2x(i,j)$. This latter span has dimension five, from two independent differences in each triple and a single vector with nonzero final coordinate. Thus the real rank is six. For a partition into twelve rectangles, take the first three tests together and group rows by $(i,t)$. For the other four tests group them by $(j,t)$.

Here is a lower bound independent of the computer census. A rectangle of height $h$ and width $w$ uses at most one column per test. Suppose it uses $p$ tests from the first triple and $q$ from the second. For a fixed $t$, the maximum number of admissible values of one index after specifying $p$ test outcomes is $u_p$, with
$$
 u=(3,2,1,1).
$$
For the two complementary outcome patterns corresponding to the two choices of $t$, the two numbers of admissible indices, sorted in decreasing order, are bounded coordinatewise by
$$
 v_0=(3,3),\quad v_1=(2,1),\quad v_2=(1,1),\quad v_3=(1,0).
$$
Indeed two tests already distinguish all three indices, and the complement of a unit vector on three tests is never another unit vector.

With an anchor column the bit $t$ is fixed, so $h\le u_pu_q$ and $w=p+q+1$. Without one, $h\le v_p\cdot v_q$ by pairing the larger counts together, and $w=p+q$. Checking $0\le p,q\le3$ gives area at most 12. Area 11 is impossible. The only shapes of area 12 are $6\times2,\ 4\times3,\ 3\times4$. The last two require an anchor column. A $3\times4$ rectangle uses all three tests of one triple and one anchor column.

There are 126 ones. A partition into fewer than twelve rectangles would have exactly eleven, with total deficit six from area 12 per rectangle. The list of areas smaller than 12 must therefore be one of
$$
 (6),\quad(8,10),\quad(10,10,10),\quad(9,9).
$$
Give each rectangle weight
$$
 4h\, [w\text{ odd}] + 3w\, [h\text{ odd}].
$$
Every row has odd degree and must meet an odd-width rectangle. Every column likewise meets an odd-height rectangle. Thus total weight is at least $4\cdot18+3\cdot14=114$. Each area-12 rectangle has weight at most four times the number of anchor entries it covers, so all of them together contribute at most 72. The smaller rectangles must supply at least 42. The first three lists above supply at most 24, 40 and 24 respectively, by checking the factors with $h\le9,\ w\le7$.

In the remaining case both area-nine rectangles have height divisible by three. So do all the large rectangles except those of height four. In each column the number of height-four rectangles would have to be divisible by three since the degree is nine. Three such rectangles do not fit, so there are none. Only the two small rectangles now have odd width. They must meet all eighteen rows, so they are two whole columns with disjoint supports. These are the two complementary columns of one test. If that test is the anchor, no $3\times4$ rectangle remains possible. If it belongs to a triple, no $3\times4$ rectangle covering any other test in that triple remains possible. Either way some remaining column would have to receive all nine ones in groups of six. This contradiction proves the lower bound.

`checks/basic_lower.py` additionally checks the example by an independent packing search. There are 54 rectangles of area twelve. Of their disjoint packings, 498 have size eight, 16 have size nine and none has size ten. None of the size-eight packings accommodates three further area-ten rectangles. No size-nine packing leaves any rectangle of area eight, nine or ten.

## Covers

If all-one rectangles may overlap, the least number that covers the ones is the covering number. It is at most the binary rank, so it is at most twelve at real rank six. The following $20\times12$ matrix of real rank six attains twelve. [Grande, Padrol and Sanyal, Proposition 3.3](https://arxiv.org/pdf/1601.02416v2#page=8) already give this covering number, for the hypersimplex $\Delta_{6,3}$, by a satisfiability computation. The proof here uses only the sizes of the rectangles that meet a column.

Index the rows by triples $S\subseteq\{1,\dots,6\}$ and the columns by $(i,e)$ with $1\le i\le6$ and $e\in\{0,1\}$. Put a one in the cell if and only if $[i\in S]=e$. The six columns with $e=1$ are independent over the reals. Indeed, if every triple of coefficients sums to zero, swapping one index makes all coefficients equal, hence zero. Their sum is three times the all-ones column. The other columns are their complements, so the rank is six.

A nonempty all-one rectangle of width $w$ specifies $w$ different indices. If $u$ of them have $e=1$, at most $\binom{6-w}{3-u}$ triples remain. Maximizing over $u$ gives the following bounds.

| Width $w$ | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum height | 10 | 6 | 3 | 2 | 1 | 1 |
| Units charged to each column, $60/w$ | 60 | 30 | 20 | 15 | 12 | 10 |

Each rectangle costs 60 units in total. A column contains ten ones, and the rectangles that cover it charge it at least 60 units, even with overlaps. If each of them has area at most ten, each charges at least six times its height, which suffices. The only larger area is twelve, at width two and height six. Such a rectangle charges 30 units and leaves at least four ones. Another rectangle of width at most two charges at least 30. If there is none, one of width three charges 20 and leaves at least one further rectangle, which charges at least ten. If all remaining widths are at least four, each remaining area is at most eight, so the remaining charge is at least $4\cdot60/8=30$.

Summing over the twelve columns gives at least twelve rectangles. The columns themselves are a partition into twelve.

## Reduction of the upper bound

For a basic $m\times n$ matrix $B$, border $1-2B$ by an initial all-positive row and column. The resulting sign matrix has rank seven by subtraction of its first row, and is reduced on both sides up to sign. If either dimension of $B$ is at most twelve, its rows or columns already give a partition of cost at most twelve. It remains to handle sign matrices with both sides at least fourteen.

Extend to a maximal reduced sign matrix of the same rank. The process terminates because a projective type is determined by the seven entries on a basis of the opposite side, up to global reversal. Transpose if necessary so its sizes are $a\ge b$. If $S$ denotes a representative and $(i,j)$ its original border position, normalization gives
$$
 B'_{uv}=\frac{1-S_{uv}S_{uj}S_{iv}S_{ij}}2.
$$
All row and column sign changes cancel. The chosen row and column are zero. Up to permutations and transposition, the original $B$ is a submatrix of $B'$, so a partition of $B'$ restricts to one of $B$. **Every pivot pair** is tested.

## Exhaustive enumeration

`checks/basic.cpp` adapts an earlier search program of this project. Its cutoff is fourteen on both sides. The following describes the completeness argument.

1. Choose seven independent columns as coordinates. Normalize each row by its last coordinate, obtaining a spanning subset $S$ of 64 sign points encoded by one 64-bit mask. An opposite column is a linear form taking values in $\{-1,1\}$ on $S$.
2. Solve for a form on seven independent points. Cramer's rule and the determinant bound give primitive integer numerators and a positive denominator at most $\lfloor7^{7/2}/64\rfloor=14$ in absolute value. Every sign determinant is divisible by 64 by row subtraction. Thus a nonzero seven-row determinant remains nonzero modulo 17, which justifies the full-rank test. Enumerate sorted absolute numerators and denominators, then all permutations and signs up to reversal. Keep each form whose domain of sign outputs spans and has at least fourteen points. Distinct forms with the same domain must still be counted separately.
3. A maximal system contains all compatible forms and all points satisfying them. Thus its support is an intersection of domains. Since the column count exceeds seven, one may start at a non-coordinate form. Every such form is a signed coordinate permutation of one of the enumerated shapes. At each node intersect with each remaining domain, discarding nonspanning or too-small intersections. If a domain can meet a descendant in fourteen points, it also meets the parent in at least fourteen, so filtering the list at each step loses no possible continuation.
4. The search keeps one support per signed coordinate orbit. Coordinate orders use the sorted distances to the other axes, identifying a distance with its complement. Permutations in each tie class and all choices of a new positive origin are tried. Equal keys arise only by projective signed coordinate permutations, which act on the full list of forms as well. The search uses original coordinates for intersections and the canonical mask only for pruning.
5. `checks/basic_group.cpp` merges further copies arising from different coordinate bases. Each merge records a column permutation and two anchors determining column signs. The verifier compares the entire resulting projective row sets. Distance signatures guide the search only. No uniqueness of representatives is required.

The enumeration yields 841,899 spanning forms from 90 shapes, and visits 164,781 coordinate orbits. The counts below use nested thresholds on the smaller sign side.

| Threshold | Candidate supports | Representatives used | Pivot pairs tested |
|---|---|---|---|
| 19 | 0 | 0 | 0 |
| 18 | 27 | 2 | 702 |
| 17 | 136 | 4 | 1,348 |
| 16 | 2,112 | 21 | 6,100 |
| 15 | 20,049 | 68 | 17,425 |
| 14 | 52,777 | 174 | 41,701 |

The absence of a smaller sign side above eighteen also follows from the level-two bound $ab\le360$ when both sides exceed twelve. The smaller dimension of a basic rank-six matrix is therefore at most seventeen. This is attained. Use the sixteen projective vertices of the five-cube together with two exceptional coordinate vectors and the twenty tests $x_i\pm z_1\pm z_2$, $1\le i\le5$. Normalizing and removing the border yields a basic $17\times19$ matrix, checked in `checks/basic_lower.py`.

## Partition certificates

`checks/basic_partition.cpp` first expresses row supports as disjoint unions of earlier supports and tries the same construction on the transpose. It then splits one side into two parts and partitions them separately. For eight remaining pivots `checks/basic_search.cpp` tries unrestricted bipartitions or pairs complementary rows and columns. In the latter construction a tile where signs factor into row and column signs unfolds into two disjoint rectangles. The search need only find witnesses.

`checks/basic_probe.py` independently checks every representative by exact elimination and lists every projective sign vector in each span to verify maximality. It replays all 52,777 relabellings and all 41,701 pivot pairs. For each rectangle the verifier requires every cell to be an uncovered one, removes those cells, and finally requires no ones to remain. The largest certificate has twelve rectangles. The certificate replay concerns the output of the support search. Completeness of the search rests on the enumeration argument and `checks/basic.cpp`. The separate program `checks/cover.cpp` confirms the list, see [Cover.md](Cover.md).

## Reproduction

From the enumeration directory run the following with a disposable directory of your choice. A C++20 compiler and Python 3.10 or later suffice.

```sh
bash checks/basic.sh "$build"
```

The reference output is `reports/basic.txt`. The build directory receives `supports.txt`, `maps.txt`, `representatives.txt` and `rectangles.txt`. Candidate supports give a point mask followed by one minus mask per test. Each map gives a target, two row anchors and the input columns in target order. Each representative gives its number, sizes and bit rows. A partition line gives the representative, pivot row and column, rectangle count and successive pairs of row and column masks, all zero-indexed.

The serial replay took about fifteen seconds with GCC 13.3 and thirteen seconds with Clang 18.1. Both produced identical certificates. A slower traversal scanning the full domain list at every node also obtained 164,781 support orbits and 52,777 candidates at this threshold.

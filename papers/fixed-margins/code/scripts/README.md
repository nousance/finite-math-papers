# Small tables

For C++ examples set `BUILD` to the path of a writable build directory before compiling from the repository root.

Programs for [Paper 8](../../paper.pdf). The Python programs use only the standard library. The new checks require Python 3.10 or later. No proof depends on these programs.

| Program | What it does | Used for |
| --- | --- | --- |
| [small_tables.cpp](small_tables.cpp) | Counts regular $m\times n$ tables by rank for $2\le m\le n\le8$ and $0<p\le1/2$ using row and column symmetries. Tests each deficient representative for a switch that raises the rank. | Lemma 2.1, the irregular table after it, and the figure of 88% in Section 1 |
| [pairs.py](pairs.py) | Computes the exact probability that two given rows are equal or complementary, times $\binom nd$. | The table in Section 10 |
| [regular.py](regular.py) | Builds a table with few distinct rows, makes rank-raising switches and finds a zero diagonal by column permutation. | Lemma 2.1 and Sections 12–13 |
| [matching.py](matching.py) | Counts a table once for each matching of disjoint row pairs that it contains. | Fixed-$k$ comparison in Section 14 |
| [diagonal.py](diagonal.py) | Counts labelled tables before and after a diagonal prescription, by real rank. | [Diagonal companion](../../companions/diagonal.pdf), Sections 1–4 |
| [test_diagonal.py](test_diagonal.py) | Checks the orbit weights, intersections, triple identity and matching bound. | Diagonal companion, Sections 2–4 |
| [test_permanent.py](test_permanent.py) | Compares coefficients of the permanent expansion with exact placements. | Diagonal companion, Appendix A |
| [square_case.py](square_case.py) | Constructs regular squares with no vanishing maximal centered minor. | Proposition 14.3 |
| [test_square_case.py](test_square_case.py) | Checks the seed cofactor, all 8,281 maximal centered minors at order 14, and ranks and null vectors at orders 14, 112 and 210. Counts three-row completions with a fixed null line. | Section 14.3 and the [square companion](../../companions/regular-squares.pdf), Section 3.1 |
| [square_window.py](square_window.py) and [tests](test_square_window.py) | Enclose the density and degree constants by fractions. Check mixed columns, one lazy sum and the count by prime powers. | Square companion, Sections 4–5 and Appendix A |
| [test_grid.py](test_grid.py) | Checks block encoding, reconstructs tables by extending a pivot square, and checks mixed rank increments. | Sections 11.1 and 11.3 |
| [test_regular.py](test_regular.py) | Checks constructions, the finite half-density bound and matching counts by exact enumeration and rational elimination. | Sections 2, 9 and 12–14 |

Run these commands from the root of the repository.

```sh
c++ -std=c++20 -O3 papers/fixed-margins/code/scripts/small_tables.cpp -o "$BUILD/small_tables" && "$BUILD/small_tables"
python3 papers/fixed-margins/code/scripts/pairs.py
```

Some exact results follow.

| Table | Ones per row | Number of tables | Not of full rank | $1/\binom nd$ | Without a rank-raising switch |
| --- | ---: | ---: | ---: | ---: | --- |
| 4 × 4 | 2 | 90 | 1.0000 | 0.17 | 72 of rank 3 |
| 6 × 6 | 3 | 297,200 | 0.9273 | 0.050 | none |
| 7 × 7 | 3 | 68,938,800 | 0.5109 | 0.029 | none |
| 6 × 8 | 4 | 60,871,300 | 0.5827 | 0.014 | none |
| 8 × 8 | 3 | 24,046,189,440 | 0.4101 | 0.018 | none |
| 8 × 8 | 4 | 116,963,796,250 | 0.8848 | 0.014 | none |

At density $1/3$ the probability that two given rows are equal, times $\binom nd$, is 0.3282, 0.3401, 0.3465 and 0.3505 for $n=9,12,15,18$. The limit is $e^{-1}=0.3679$.

## Measuring rank distance

[Counting and indexing rank balls](rank-balls.md) gives runnable examples for the [rank-distance companion](../../companions/rank-balls.pdf). Start with the 90 tables at order four. The same guide shows how to compute the union of two-line or three-line fillings for a larger table and how to reproduce the two independent counts of the 100,620,378 tables within radius two in the order-14 example.

[The largest rank balls](largest-balls.md) gives the three order-eight examples, the two checkerboard constructions, a rational check of the crossing and a calculator for the limiting fractions at specified patterns.

## Building a particular table

Run from this directory. The positional parameters give the number of rows, the number of columns and the ones per row.

```sh
python3 regular.py 6 6 3 --rank 5 --loopless
python3 regular.py 1001 1001 499
python3 -m unittest discover -s . -v
```

The first example starts at rank two, uses three switches to reach rank five and permutes columns to remove loops. The output gives the starting rows with multiplicities, the row and column indices of each switch, the column order and the final matrix. Indices start at zero. The column permutation comes last. Intermediate tables may have loops.

Without either flag the result is a compressed list of distinct rows with multiplicities. Its length bounds the rank. For order 1001 and line sum 499 this gives 23 row types. The test `test_coprime_example` checks both margins and computes rank 23 over the rationals after deleting duplicate rows and columns. Corollary 12.2 also gives a lower bound of 11 on the minimum rank for these margins.

For a starting table of your own, call `raise_to(rows, target)` with a list of equal-length `bytes` rows consisting of bytes 0 and 1. It returns the result and a shortest list of moves from that starting table. A lower target requires a different construction. With four rows and columns of sum two, rank four is impossible. Exact rational elimination can be expensive on large inputs.

Use `complete(height, degree, columns)` for nonconstant column sums. It accepts any integer totals between 0 and the height that sum to the height times the common row degree, with degree strictly between zero and the width. At each step it finds the smallest block of rows that lets it halve all remaining demands. Only the multiplicities are doubled.

The logarithmic bound on distinct rows in Lemma 12.1 needs an average distance from the endpoints. For height $M$ and demands $t_j$ one may use the smaller of $p$, $1-p$ and $(2+\frac1n\sum_j\min(t_j,M-t_j))/M$ as $\eta$. The bound is logarithmic in $M$ when this parameter stays bounded below. The tests cover all 7,836 feasible sorted profiles at heights 1 through 12 and widths 2 through 6 with nonconstant rows. Further cases include fixed columns and a height above $10^{10}$.

## A singular square with every maximal centered minor nonzero

Run `python3 square_case.py 1` here for an example of order 112. For a nonnegative integer $s$, the order is $n=14(7s+1)$. The JSON object contains the rows as bit strings and a common left and right null vector with distinct entries. Each row and column has $3n/7$ ones. The script materializes the whole square, so its memory use grows quadratically.

The test deletes one row and column and computes the resulting determinant by exact integer elimination. This proves rank $n-1$ for the tested sizes in conjunction with the null vector. The argument in the paper works for every $s$. Within one block the first and fourth coordinates sum to the same value as the second and third. Thus these examples satisfy the weaker sparse-vector condition of Theorem 14.1 once the allowed support is at least four.

## Changing two rows at deficiency two

[The finite check](test_row_splits.py) starts with a $40\times 40$ table of rank 38 and both line sums 20. Its forty rows are written in hexadecimal, most significant bit first. On both sides the two null vectors give 40 plane points. No three points are collinear, which verifies that every maximal minor of the centered table is nonzero. The 780 sums over pairs are distinct, excluding nonzero ternary vectors on at most four positions in either centered space.

The line through the first and third points on the left gives a centered relation vanishing at those two rows. Independently applying four disjoint switches there gives sixteen different tables with the same relation. The fifteen changed tables have rank 39. This tests the transmission of a relation in Lemma 14.2. The count in the proof uses fewer switches to bound the number of possible originals.

## Forbidding loops

Run `python3 diagonal.py 6 6 3 --zeros` from this directory. The inputs are the numbers of rows, columns and ones per row. Without `--zeros` the program prescribes ones instead. The chosen positions are the first diagonal. Each row uses a distinct column, including in rectangles.

| Real rank | All tables | Diagonal zero | Conditional probability divided by original |
| ---: | ---: | ---: | ---: |
| 2 | 200 | 10 | 1486/757 |
| 3 | 16,200 | 450 | 7430/6813 |
| 4 | 129,600 | 3,360 | 20804/20439 |
| 5 | 129,600 | 3,240 | 743/757 |
| 6 | 21,600 | 510 | 12631/13626 |
| Total | 297,200 | 7,570 | 1 |

A table up to column permutation is a multiset of columns. For a representative, a subset recurrence counts the injections supported on ones. Multiplying by the number of ways to permute the unused columns and dividing by the factorials of repeated column counts gives the number of labelled tables with the prescription. Complementing preserves real rank, so the same method handles zeros. Both the list of orbits and the subset recurrence grow quickly. The program is intended for small sizes.

The tests enumerate labelled tables independently in five models and injections in another five. For the coefficient checks each entry of an integer matrix is replaced by a square block of side $t$ and scaled by $1/t$. A direct count of ordered placements gives polynomials, which are compared by rational arithmetic with Appendix A. The checks include the first correction through degree nine on a padded example, through degree seven on a square, and every excess through degree nine in a rank-one case. These are finite identities. They do not verify asymptotic error bounds.

## Counting marked tables

```sh
python3 matching.py 6 8 4 2
python3 matching.py 6 9 3 2
for m in 6 8 10 12 14; do python3 matching.py "$m" "$((m+2))" "$((m/2+1))" 2; done
```

The fourth parameter is the number of disjoint row links. A complementary pair uses one unit in each column and permits any first row of the right weight. An equal pair consumes two units in each chosen column. The extension of `completions` in [pairs.py](pairs.py) counts these equal pairs first and fills the other rows singly.

For $6\times8$ with row sum four there are 60,871,300 tables. The numbers of table–matching pairs with zero, one and two equal links are 15,435,000, 441,000 and 220,500. Their sum divided by the number of tables gives an expectation of $22995/86959$. A table can contribute several matchings. The program also gives the natural logarithm of $A_k$. It is the expected count that is compared with $A_2$ at the end of Section 14.2. The recursion caches states and is intended for small tables.

## Three rows of a singular square

Run `python3 -m unittest -v test_square_case.SquareCaseTests.test_completions_with_the_same_null_line` in this folder. The test fixes all but rows 1, 3 and 14 of the order-14 example, using one-based numbering. There are 10 mixed columns, so the test tries all $3^{10}$ assignments. It finds 4,653 with the right margins. Exactly 18 retain the prescribed right null line and have all maximal centered minors nonzero. They form three different triples up to permutation.

The check uses rational elimination and the equivalent criterion after Theorem 14.1. At rank 13 both null vectors must have distinct entries. The fixed right vector has that property, and the test checks the left one. The example explains the additional pattern test in Lemma 3.2 of the square companion.

## Where the square estimate applies

Run these commands from this directory.

```sh
python3 -IBS -Werror square_window.py
python3 -BS -Werror -m unittest -v test_square_window
```

```text
0.154329776 < p_* < 0.154329777
0.702235090 < C_* < 0.702235091
```

Proposition 6.1 of the [square companion](../../companions/regular-squares.pdf) proves that the surplus $3p(1-p)\log 3-H(p)$ changes sign once below half density. The script checks opposite signs at two rationals and encloses the derivative and the numerator in the formula after Theorem A.1 of that companion. For each logarithm it sums the odd-power series for $2\operatorname{arctanh}((x-1)/(x+1))$ and bounds its tail by a geometric series. An integer square root gives the bracket for $\sqrt2$.

In particular, $C=0.70$ is strictly less than $C_*$. Any fixed $0<C<C_*$ extends the [degree interval](../../companions/regular-squares.pdf) by $C\sqrt{n\log n}$ at each end. The program above computes the companion’s coefficient. In Theorem A.1 of the [main paper](../../paper.pdf), replacing $2\sqrt2$ in that formula by $4$ gives the open upper endpoint for the wider band in (17), approximately $0.99311$. The stronger error in (18) uses $2+\sqrt3$, giving an endpoint of about $0.92658$. This evaluates a sufficient condition in an asymptotic theorem. It gives no probability guarantee for a particular finite $n$.

## What the finite checks cover

The grid test considers every binary square of order three over the fields of orders 2, 3 and 5. On all upper-left rectangles and choices of the previous rectangle it checks 55,296 steps by determinants, including zero rank and positive mixed increments. For every table and field it checks that the mixed increments on the unit grid sum to the full rank. It does not test approximate duality or the asymptotic counting estimates.

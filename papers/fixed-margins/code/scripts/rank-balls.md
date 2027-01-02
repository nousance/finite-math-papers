# Examples for rank distance

The [companion](../../companions/rank-balls.pdf) asks how many tables are close to a given table when distance is **the real rank of the difference**. In every example the tables keep the center's row and column sums. The ball includes the center. No condition is imposed on the rank of a new table by itself.

| Question | Program | Example |
| --- | --- | --- |
| How many tables can we keep if every pair must be far apart? | [rank_balls.py](rank_balls.py) | [All 90 tables of order four and degree two](#small-rank-balls-and-erasures) |
| How much can changing two or three lines accomplish? | [line_fibers.py](line_fibers.py) | [A regular rectangle or square](#unions-of-fillings) |
| What are the counts by difference rank? Which table has index $j$? | [rank_index.py](rank_index.py) | [A specified cell and a given radius](#exact-rank-ball-counts-and-lexicographic-indices) |
| Is refilling three lines close to exhausting a radius-two ball? | [rank_two.cpp](rank_two.cpp), [pivot_check.cpp](pivot_check.cpp) | [Paper 8's order-14 example](#a-ball-with-100620378-tables) |

## Small rank balls and erasures

Run from this directory with Python 3.10 or later. The script needs only the standard library.

```sh
python3 -IBS -Werror rank_balls.py 4 2
python3 -IBS -Werror rank_balls.py 4 2 2 --show
python3 -BS -Werror -m unittest -v test_rank_balls
```

The arguments are the order $n$, common line sum $d$ and optional radius $r$. Omitting the radius runs all $1\le r\le n-2$. Use order three or four with any $0<d<n$, or order five with $d=1,4$. The exhaustive search covers at most 120 labelled tables in these cases. The flag `--show` prints one largest family for each rule, one table per line with rows separated by slashes.

Set $h=r+1$. Under `rows` one must recover a table after **any** $h$ rows are erased. Under `either` allow any $h$ rows or any $h$ columns, one side at a time. Under `rank` every two tables must have difference of real rank greater than $r$. This last condition implies the other two since a difference supported on $h$ rows has zero column sums, and likewise after transposing. For comparison, one *fixed* row erasure permits exactly one table per distinct visible exterior, giving an upper bound on all three maxima.

For $n=4,d=2$ there are 90 tables. Each packing entry below is the maximum number retained, with the fraction of all tables in parentheses.

| Radius | One fixed row set | Any rows | Either side | Rank |
|---|---:|---:|---:|---:|
| 1 | 36 | 18 (1/5) | 18 (1/5) | 18 (1/5) |
| 2 | 6 | 6 (1/15) | 6 (1/15) | 3 (1/30) |

The neighborhood of a center includes the center and every table that cannot accompany it. These are union sizes, so a table counts once however many erasures make it indistinguishable from the center.

| Radius | Center type | Centers | Rows | Either side | Rank |
|---|---|---:|---:|---:|---:|
| 1 | Four distinct rows | 72 | 15 | 17 | 17 |
| 1 | Two equal pairs | 18 | 21 | 25 | 26 |
| 2 | Four distinct rows | 72 | 43 | 57 | 72 |
| 2 | Two equal pairs | 18 | 37 | 57 | 82 |

For example, at radius one, erasing a complementary row pair gives six completions. Equal rows give one, and any other pair gives two. Different erased pairs share only the original table because a single missing row is forced. A center with four distinct rows has two complementary pairs and four other pairs, giving $1+2(6-1)+4(2-1)=15$.

The program joins compatible pairs in a graph for each rule, using integer elimination for the rank test. A largest packing is a maximum clique. The search branches on vertices and uses a greedy coloring of the candidates to bound each branch, since a clique uses at most one vertex of each color. The tests compare the search with every subset on all 1,024 graphs on five vertices. They check all 4,005 order-four degree-two differences independently by minors and verify explicit optimal families. These finite examples illustrate the distinction between the packing conditions. They give no asymptotic estimates.

## Unions of fillings

Run [line_fibers.py](line_fibers.py) on the JSON produced by the construction scripts. It returns the largest filling counts and their positions (starting at zero), the two unions over rows and over columns, their intersection and their union. With two lines, `--rank-one` adds the size of the full ball. The union calculations take polynomial time. Counting every rank-one change this way can take exponential time and space.

```sh
python3 -IBS -Werror square_case.py 0 | python3 -BS -Werror line_fibers.py 2 --rank-one
python3 -IBS -Werror square_case.py 0 | python3 -BS -Werror line_fibers.py 3
python3 -IBS -Werror regular.py 6 9 3 --rank 5 | python3 -BS -Werror line_fibers.py 3
```

For rows $i,j$ let $t_{ij}$ count columns with entries $(1,0)$. By equal weights this is half the distance between the rows. There are $\binom{2t_{ij}}{t_{ij}}$ fillings. Any change other than the identity affects both rows.

For three rows let $m$ columns require one bit set and $\ell$ columns require two. If $b$ of the latter omit the first row, then the number of singletons assigned to it must be $a=b+(m-\ell)/3$. The other rows split the remaining $z=m+\ell-a-b$ mixed positions equally. Thus the count is

$$
\sum_b \binom ma\binom{\ell}b\binom z{z/2},
$$

summed over feasible choices. Sum the nonidentity counts over triples. A change on two rows occurs in every triple containing that pair. With $M$ rows subtract $M-3$ times the nonidentity pair sum, then add the identity once. Transpose to count column changes.

For a change on at most three lines on each side, every affected line flips exactly two bits. The flipped cells make an alternating four-cycle or six-cycle. The four-cycles number $\sum_{i<j}t_{ij}^2$. The six-cycles number $2\sum_{i<j<k}t_{ij}t_{jk}t_{ik}$. For each cyclic order of three rows, choose a column with entries $(1,0)$ for each directed edge. The columns are automatically distinct since any two edges demand opposite bits at their shared row. This gives the intersection count after including the center. For two lines omit the six-cycles.

For full rank-one counts, choose row signs $0,\pm1$ one at a time. Track their sum and the two sets of columns compatible with positive and negative signs on the other side. With zero sum, a nonempty support and final set sizes $a,b$, there are $\binom{a+b}a-1$ nonempty balanced choices by Vandermonde's identity. Divide the nontrivial count by two for simultaneous sign reversal. See [test_line_fibers.py](test_line_fibers.py).

## Exact rank-ball counts and lexicographic indices

[rank_index.py](rank_index.py) is a small reference implementation using Python 3.10+ and the standard library. Given a nonempty rectangular binary table $X$, it counts binary tables $Y$ with the same individual row and column sums and $\operatorname{rank}_{\mathbb R}(Y-X)\le r$. Any subset of the **output** cells can be prescribed.

Run these commands in this directory.

```sh
python3 -BS -Werror -m unittest discover
python3 -BS -Werror - <<'PY'
from rank_index import RankBall

x = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
ball = RankBall(x, radius=1)
print(ball.counts())                    # (1, 3)
print(ball.count())                     # 4

masked = RankBall(x, 1, fixed={(0, 0): 0})
print(masked.counts())                  # (0, 2)
y = masked.unrank(1)
print(y)                                # ((0, 1, 0), (1, 0, 0), (0, 0, 1))
print(masked.rank(y))                   # 1
PY
```

Use integer bits and a nonnegative integer radius. Positions and indices start at zero. The index order compares bits row by row with zero first. `counts()` gives one count per exact rank, starting at zero and ending at $\min(r,m-1,n-1)$ for an $m\times n$ table. The difference has zero line sums, so higher ranks are impossible. `count()` adds these counts. `rank(y)` returns a table's index and raises `ValueError` for a nonmember. `unrank(i)` returns a tuple of tuples and raises `IndexError` outside the index range. In particular a mask may leave no tables.

### How the index works

A ternary difference of rank at most $r$ has at most $3^r$ distinct rows and as many distinct columns. The program streams the patterns on these types and their positive multiplicities. It labels the small column types first, then the large ones, in order of first occurrence within each group. This fixes the column order, so sorting the pattern rows lexicographically gives a unique labeling. The center contributes the only possible rank-zero term.

Let $k$ be the smallest size of a constant square absent from $X$. Here the row and column sets can be arbitrary. A type with fewer than $k$ members is small. Each intersection of two large types has zero difference, since a nonzero block would force a constant square. Once the small types are placed, two independent dynamic programs count the remaining assignments at their prescribed capacities. Counting with successively longer prefixes gives both index conversions.

For fixed $r$ the program uses polynomial space and $(m+n)^{O_r(k)}$ bit operations, including the search for $k$. The bound is quasi-polynomial when $k=O(\log(m+n))$, as for typical dense regular centers. Large constant blocks can make $k$ much larger. The type bound is exponential in $r$, and enumerating patterns can be expensive even on a small table. Start with the order-three example or the order-four tests. Index conversion can make a separate count for each free cell.

The [tests](test_rank_index.py) compare against direct enumeration and ranks computed from determinant minors. They cover every binary center of sizes $1\times3$, $2\times3$ and $3\times3$, both degree-two regular orbits of order four, masks, and both directions of the index.

## A ball with 100,620,378 tables

For the degree-six square of order 14 from [square_case.py](square_case.py), the exact counts in Table 1 of the companion are as follows.

| Radius | At most r+1 rows | At most r+1 columns | Intersection | Union | Whole ball | Outside union |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 7,470 | 7,470 | 1,305 | 13,635 | 14,099 | 464 |
| 2 | 10,336,631 | 10,336,631 | 37,391 | 20,635,871 | 100,620,378 | 79,984,507 |

Here changing at most three rows or at most three columns reaches only 20.51% of the radius-two ball. The limit theorem concerns a growing **random** center. It gives no finite-size guarantee for this particular table.

### Reproduce the two counts

Use a C++20 compiler supporting unsigned 128-bit integers, such as GCC or Clang. In this directory choose a directory for temporary binaries and run

```sh
out=$(mktemp -d)
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank_two.cpp -o "$out/rank_two"
c++ -std=c++20 -O3 -Wall -Wextra -Werror pivot_check.cpp -o "$out/pivot_check"
python3 -BS -Werror rank_two_check.py "$out/rank_two" --pivot "$out/pivot_check"
```

Use `--small-only` to skip the order-14 calculation. Both counters read one square binary table of order 1 to 14, one bit string per row, from standard input. Both are exponential and can be very slow on a table with many repeated rows. The first stores all rank-one changes and tries all pairs of them. It prints the nonempty cells of the joint histogram in five columns giving the numbers of row directions, column directions, changed rows, changed columns and tables. The second uses independent row pivots. The [comparison script](rank_two_check.py) checks both against direct enumeration at small orders and against each other at order 14.

### Proof of the classification count

A direction is a nonzero ternary vector up to sign. Proportional nonzero ternary vectors determine the same direction. Write D = Y − X and (a,b) for its numbers of row and column directions. All line sums of D must vanish, and the sign of any nonzero cell is forced by the corresponding bit in X.

| a | b | Tables |
|---:|---:|---:|
| 0 | 0 | 1 |
| 1 | 1 | 14,098 |
| 2 | 2 | 15,899,933 |
| 2 | 3 | 21,349,592 |
| 2 | 4 | 5,447,793 |
| 3 | 2 | 21,349,592 |
| 4 | 2 | 5,447,793 |
| 3 | 3 | 31,111,576 |

**Rank one.** A nonzero rank-one change is uvᵀ with both factors ternary, nonzero and balanced. Require the first nonzero entry of u to be positive. This gives a unique representation. While choosing u, keep the column masks where v could be positive and negative. Enumerate matching positive and negative subset sizes in those masks.

**Two row directions.** Split the nonzero rows by direction. Because the directions are independent, the two signed row groups must separately balance in every column. Thus the change is uniquely an unordered pair of rank-one moves with disjoint row supports and independent row directions. Conversely any such pair works by disjointness. If v,w are their row directions, column directions are precisely the distinct nonzero pairs (v_j,w_j) up to simultaneous sign. There are four possibilities, the axes and the two diagonals. Discard pairs with fewer than two directions. Transposition counts the two-column-direction case. Compare the common (1,1) and (2,2) cells by support sizes and include each only once.

**Three or more directions on both sides.** Take two independent rows d,e as coordinates. The column directions project injectively to the four possibilities just listed. If both diagonals and an axis occur, a row αd+βe must satisfy α+β, α−β ∈ {−1,0,1}, with α or β also ternary. Then both are integers with |α|+|β| ≤ 1. Only two row directions are possible. Thus when a,b ≥ 3 exactly the two axes and one diagonal occur. Negate e if necessary to make it the equal-sign diagonal. Now α, β and α+β must be ternary. The only nonzero row directions are d,e,d−e. Each vanishes on exactly one column class, with a different missing class for each.

Order the three row classes by their first occurrence. Name each column class after the row class missing it. The direction pattern is the matrix

    K =  0  1 −1
        −1  0  1
         1 −1  0

up to individual signs. Indeed, pick one representative per class on each side. The two nonzero terms in the determinant of this 3 by 3 matrix must cancel. This is exactly the sign compatibility around the six-cycle of nonzero entries. Propagate signs from the first representative row, whose sign is fixed to +1. Connectivity gives uniqueness and the remaining members of each class are signed copies. Every nonzero row or column now has a signed type (i,u) or (j,v), and its intersection is u K_ij v. Since K has rank two with constants spanning both kernels, balance is equivalent to equal signed class totals on each side separately.

The program chooses the three first row occurrences and their signs. At each column try zero and every signed class compatible with those three entries. There are at most two nonzero options since after the row sign adjustments a class is allowed only when the two other bits differ. Retain balanced assignments using all three classes. They determine all possible signed row words. For each remaining row choose zero or a compatible class with earlier first occurrence. Keep equal signed totals. The ordering of the first occurrences and the initial positive sign remove all labelling multiplicities. No choice of pivot columns is needed.

For order n ≤ 14 a rank-two ternary matrix is determined by two independent rows and two independent columns and their positions. Hence there are at most binom(n,2)² 3^(4n−4) such matrices, below 2^96. The analogous rank-one count is at most n² 3^(2n−1). The 128-bit counters suffice.

### Independent checks

The second implementation `pivot_check.cpp` does not use the cycle classification. Take the first changed row d, then the first changed row e independent of d. Enumerate their binary replacements of the required weights. For rank one alone, if a later rows can copy d and b can take −d, then choosing one more negative than positive gives binom(a+b,a+1) possibilities.

For each independent pair, group the columns by the direction of (d_j,e_j), remembering the orientation. Use the first two present directions in a fixed ordering as coordinates. Try the eight possible nonzero ternary values on them. Solving two exact linear equations gives a candidate row in span(d,e). Check divisibility and the ternary range on every present direction, including determinant-two pivots. The C++ code precomputes these tests for the 16 possible direction masks. For each candidate, bit masks give all later rows admitting this change. Between d and e allow only copies of ±d and zeros. After e choose any compatible candidate or zero. Balance on the two coordinate columns is necessary and sufficient because all changes lie in this plane. All row weights hold since d,e have zero sum. The first independent row convention counts each rank-two difference once. A single pair has at most 9^(n−2) extensions, within 64 bits. Over 820,081,254 independent pivot pairs the rank-two counts by two, three and four column directions are 42,697,318, 52,461,168 and 5,447,793. All totals agree with the classification counter.

The Python check compares the entire direction and support histogram with direct minors for all 243 labelled centers in the models (n,d) = (1,0), (2,1), (3,1), (4,1), (4,2), (5,1). It checks the seed again after transposition and permutations, so the canonical first occurrences change. Separately it counts the erased-row and erased-column fibers by filling columns with a dynamic program and inverting by actual support size. For the intersection, if at most three rows and three columns change, each touched line flips two bits. Hence there are equally many touched rows and columns. Their flips form an alternating four-cycle or six-cycle, which the script counts directly.

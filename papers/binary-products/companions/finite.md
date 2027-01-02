# The ternary maximum through rank six

**EXPERIMENTAL AI PRODUCTION.** The following finite results use an exhaustive computation with integer arithmetic. They are separate from the [proof in sufficiently large rank](grid-products.pdf).

Let $S=\{-1,0,1\}$. The largest product of the numbers $a,b$ of distinct rows and columns of a rank-$r$ matrix on $S$, and all size pairs attaining the maximum up to exchange, are as follows.

| Rank | Largest product | Sizes | $(2r+1)3^r$ | First-row types | Candidate rows up to sign |
| ---: | ---: | --- | ---: | ---: | ---: |
| 1 | 9 | 3 by 3 | 9 | 0 | 0 |
| 2 | 49 | 7 by 7 | 45 | 1 | 2 |
| 3 | 195 | 13 by 15 | 189 | 3 | 16 |
| 4 | 729 | 9 by 81 | 729 | 14 | 352 |
| 5 | 2,673 | 11 by 243 | 2,673 | 67 | 13,360 |
| 6 | 9,477 | 13 by 729 | 9,477 | 804 | 2,087,676 |

These are also the sharp products of the lattice point counts in a symmetric convex body and its ordinary polar when both lists span. See [the correspondence in both directions](polar-pairs.pdf). At ranks four to six equality forces a coordinate table and therefore the cube or its polar in suitable lattice coordinates. Indeed the smaller list is exactly the zero and the two signs of a basis, and the opposite readings exhaust the grid. No inference for rank seven is made here.

## Lower bounds

For the ordinary product take all $3^r$ words opposite the zero and signed coordinate readings. In dimension two take $0,\pm e_1,\pm e_2$ on both sides, with $\pm(e_1+e_2)$ added on one side and $\pm(e_1-e_2)$ on the other. In dimension three take the zero and both signs of the following seven columns:
$$
       e_1,e_2,e_3,\quad e_2-e_3,\quad e_1-e_2,\quad
                           e_1-e_2-e_3,\quad e_1-e_3 .
$$
Use all the rows reading only letters of $S$ on them. These number thirteen by checking the 27 possible triples. Both lists contain a basis. Denote the applicable lower bound in the table by $T$.

## Candidate rows

A maximiser with repetitions removed has a zero and both signs on each side, since adding a missing line of that kind preserves rank. Order the sides so $a\le b$. Then $b\ge\sqrt T$. Fix among row bases one of largest absolute determinant on any fixed $r$ independent columns. The relative determinant of two such bases is independent of which independent columns were used.

Use the selected rows as coordinate readings on the columns. These column labels are distinct words in $S^r$ spanning $\mathbb R^r$. Each further row reads $x\cdot y$ at column $y$. For any one or two further rows every square minor of size one or two of their coefficient array has modulus at most one. Indeed it is, up to sign, the determinant ratio for replacing the corresponding one or two members of the selected basis.

Write $x=u/d$ in lowest terms with $u$ integral and $d>0$. By Cramer's rule, $d$ divides the determinant in absolute value of the chosen ternary pivot, so $d^2\le r^r$ by Hadamard. The single-row bound gives $|u_i|\le d$. Two more tests reduce this finite list.

* For any two coordinates, the nine sums $u_i v+u_j w$ with $v,w\in S$ cannot all be different modulo $d$. Otherwise fixing the other letters leaves at most one permitted pair, giving $b\le3^r/9<\sqrt T$ at all ranks in the table.
* For $1\le k\le d/2$, subtract the nearest integers from the coordinates of $kx$. Their absolute remainders must sum to at least one. The remainder vector is nonzero by the lowest-terms convention and takes integer readings on all actual columns. If the sum were smaller it would annihilate this spanning set. Negating the multiple covers the other half of the residues.

Write $C(x)$ for the nonzero column words, one per pair up to sign, passing $u\cdot y\in\{-d,0,d\}$. Put $b_0$ equal to the least integer with $(2b_0+1)^2\ge T$. Require $|C(x)|\ge b_0$ and $C(x)$ spanning. Readings valid on the entire grid need not be stored. The coordinate inputs first force integral coefficients, and then choosing their signs as inputs forces the sum of absolute values to be at most one. These rows are precisely zero and the signed coordinates already included.

The program generates the remaining rows in nondecreasing order of absolute coordinates, testing each such type once. It expands the survivors by distinct permutations and signs, identifying a row with its negative. The last two columns of the table count these types and rows. Spanning can be tested modulo 257 because every relevant ternary determinant has absolute value at most $6^3=216$.

## A search with a single symmetry choice

If there is any extra row, choose one with smallest $|C(x)|$ among those actually present. By permuting and changing signs of the **coordinate basis**, arrange its coefficients to be nonnegative and nondecreasing. These operations preserve the grid and its counts. Start a search for each such first-row type $x$. Keep further candidates $v$ with $|C(v)|\ge |C(x)|$, with enough common columns and satisfying the two-row minor test with $x$. Use an ordinary fixed ordering for the remaining choices.

At any search node let $B$ be the common column set of all chosen rows, and let $k$ be the number of chosen nonzero row pairs, including the $r$ coordinate pairs. If $|B|<b_0$ or $B$ fails to span, stop. A set with $2|B|+1>3^{r-1}$ automatically spans by projection.

1. Count as chosen every remaining row accepting all of $B$. Such a row can be added at this node and every descendant. It need not impose any extra minor test, since dropping that restriction only enlarges the search. If the product $(2k+1)(2|B|+1)$ now reaches $T$, record the sizes. The program aborts if it exceeds $T$. All readings used here are permitted on all of $B$ and are distinct since $B$ spans.
2. Any strict descendant with $d'<|B|$ surviving column pairs can use only rows with $|C(v)\cap B|\ge d'$. If their number in the remaining list is $h$, the product is at most $(2(k+h)+1)(2d'+1)$. Form all such bounds by summing counts from large intersections downwards. Stop if none can reach $T$.
3. Branch over the next row $v$ in the fixed order. Replace $B$ by $B\cap C(v)$ and retain later rows only. Apply the two-row minor test with $v$ and the lower cutoff on common columns. At any point stop if even taking all remaining rows and all remaining columns cannot reach $T$.

Every extremal table follows a branch. All its actual columns stay available. Counting rows valid on the whole current set is safe since a maximum necessarily uses them, and any extra pairs not yet chosen can be taken in increasing order. The exit at $k\ge |B|$ is safe by orientation, since equality can then only hold at the current sizes. With no extra row the ordinary construction covers the entire possibility. Thus this search gives an upper bound as well as the size pairs.

## Reproduction

From the parent of the tests directory, compile [the search](tests/frames.cpp) to a scratch location with a C++20 compiler and assertions enabled. For example, with an existing writable build directory:

~~~sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror tests/frames.cpp -o "$BUILD/frames"
"$BUILD/frames"
~~~

The six searches should visit 0, 1, 12, 406, 74,194 and 129,928,121 nodes respectively. The count includes entries pruned at the start of the recursive call. It depends on the stated implementation order. No floating point, numerical tolerance or solver is involved. The proof of the infinite family does not depend on any finite search.

For a different check at ranks one to four use [spanning frames and intersections](tests/closures.py). That computation fixes any $r$ independent rows and enumerates every spanning column basis up to signed permutations in the ternary grid. Each basis gives candidate rows by solving for their readings. For each further column, mark which of those candidates accept it. Intersecting all combinations of the masks reaches every full row set of a maximal table, since a maximal table contains every row compatible with all its columns. Recover all compatible columns from the intersection. At rank four this uses 517 basis orbits and 1,217,750 intersections.

# Principal blocks of symmetric binary matrices

Use Python 3.10 or later. These programs need only the standard library.

## Find the smallest achievable block rank

From this directory, enter the matrix as a list of binary rows.

```sh
python3 -IBS -Werror principal_blocks.py 001111 001111 110011 110011 111100 111100
```

```text
matrix rank 3
minimum block rank 3
block indices (one-based) 1 2 3 4 5
pivot indices (one-based) 1 3 5
```

This is the complete tripartite graph with three parts of size two. Deleting any one vertex leaves all three parts nonempty. The three distinct row types are independent because the indicated triangle has determinant two. The principal block need not be empty, even after choosing the best five vertices.

```sh
python3 -IBS -Werror principal_blocks.py 01111 10000 10000 10000 10000
```

```text
matrix rank 2
minimum block rank 0
block indices (one-based) 2 3 4 5
pivot indices (one-based)
```

Here removing the center of the star leaves four isolated vertices. An empty pivot has rank zero.

By default $t$ is the input rank over the rationals. For the cumulative event, supply `--t` between that rank and $n$. [principal_blocks.py](principal_blocks.py) searches the $\binom n{\lfloor t/2\rfloor}$ principal submatrices of order $n-\lfloor t/2\rfloor$, stopping early if zero is attained. Row elimination uses exact integers. The pivot certifies a lower bound on the selected block's rank. Minimality over all blocks is checked by enumeration. Use small inputs.

For use in Python, `minimum_block(matrix, t=None)` returns zero-based `indices` and `pivot`, both in the original order, with `rank` equal to the pivot size. For instance:

```python
from principal_blocks import minimum_block

block = minimum_block(((0, 1, 1), (1, 0, 0), (1, 0, 0)))
assert block.indices == (1, 2) and block.rank == 0
```

## Checks

```sh
python3 -BS -Werror -m unittest discover -v
```

[The tests](test_principal_blocks.py) independently evaluate all principal determinants for all symmetric binary matrices through order four. They also count the two symmetric sign models through order five and check the exact rank shifts against the binary models. For the [large-block proof](../../symmetric-rank-block.typ) they check complementary nullities and preservation of the pairing under the triangular change, the two-cube estimate on pairs of binary linear maps, and the codimension when two self pairings are prescribed. The latter test covers 8,281 pairs of bases in three dimensions.

The checks address finite identities only. The typical-rank estimates in the paper need its asymptotic hypotheses. No size threshold is supplied, and these examples do not estimate the unknown constants.

## Describe a cube set by a small affine space

[cube_hosts.py](cube_hosts.py) implements the first upper bound in the theorem on exact containment. Give every word you want to keep. A word need not be a basis point. Repetitions are removed before computing sizes.

```sh
python3 -IBS -Werror cube_hosts.py 000 011 101
```

```text
{"inputs": [0, 1], "signs": [0], "stored": [0, 1], "basis_words": [[0, 0, 0], [0, 1, 1], [1, 0, 1]]}
affine dimension 2 host dimension 2
```

The three words satisfy $x_3=x_1+x_2$. In this example the host is exactly that plane. In general it can be larger. The finite description is sufficient to test membership without the original inputs.

* `inputs` selects independent coordinates $x$. Other positions in their original order make up $y$.
* `signs` specifies the signed copy for each position of $y$. Zero means no copy, and a nonzero code gives the sign times the **one-based** position in $x$.
* `stored` selects **zero-based** positions in $x$. All other coordinate lists are also zero-based.
* `basis_words` describes the affine span of these stored coordinates together with the residuals after subtracting the signed copies. A word belongs to the host exactly when its image lies in this span.

```python
from cube_hosts import encode

host = encode([(0, 0, 0), (0, 1, 1), (1, 0, 1)])
assert host.contains((1, 0, 1)) and not host.contains((1, 1, 0))
```

The rank reduction needs a pair of minors that cannot be extended simultaneously. The code greedily enlarges both, then finds the 42-fold packing by shortest exchanges. It checks the final packing against the rank bound. This constructs a host for one set. It does not enumerate or optimize the catalogue.

## Compare two sets

```sh
python3 -IBS -Werror cube_hosts.py 000000 000101 000011 101000 101101 101011 011000 011101 011011 --second 000101 000011 101000 011000
```

```text
2^minimum_slack = 9/8, dimension = 3
```

The [two-flat criterion](../../paper.typ) uses all cube points of each flat. For arbitrary sets the same calculation uses their actual sizes. To avoid numerical rounding, the program reports $2^\epsilon$ as an exact fraction, where $\epsilon$ is the smallest common slack in bits. It minimizes over the integer dimension $m$ of a name inside the direction of the larger set. Writing $\ell$ for the dimension of the overlap, the candidate is $\max(1,|Z_1|2^{-m},|Z_2|2^{3m-4\min(m,\ell)})$.

[test_cube_hosts.py](test_cube_hosts.py) checks the encoder on every nonempty subset of the three-cube, and the two-set formula against a separate optimization over necessary dimension inequalities. It also compares the packing routine with brute force and checks both central binomial thresholds. Run the same discovery command above. These examples use rational rank throughout and do not require Lean.

## Optional exhaustive check

```sh
python3 -BS -Werror check_four_cube.py
```

```text
65535 subsets [((0, 0), 16), ((1, 1), 120), ((2, 2), 660), ((3, 3), 3860), ((4, 4), 60879)]
```

Each pair records the affine dimension of the input and the dimension of the decoded host. The calculation uses an independent integer row reduction on the stored basis words and on the full image of the set. In this small dimension the host always equals the affine hull. The 43-input test in the ordinary suite shows that the host may be strictly larger.

The same suite checks the two counts of free edges in the opening and the fixed-edge and unrooted rank-two graph counts by enumerating all labelled graphs through six vertices.

## Bound a finite exact-rank probability

[exact_mass.py](exact_mass.py) uses the rank-exposure argument of Lemma E in Section 8.1 of [Paper 11](../../paper.pdf). It gives a rigorous lower bound for one placement of each template. The probability of interest is for the entire matrix.

```sh
python3 -IBS -Werror exact_mass.py 6 5 3/5
```

```text
family active base-rank forced-zeros forced-ones probability-at-least -log2(bound)
block 3 2 1 11 4251528/30517578125 12.809371
hubs 1 3 2 8 419904/244140625 9.183437
```

Here the matrix has order six, rank exactly five, a zero diagonal and probability $3/5$ of a one in each position above the diagonal. The hub construction fixes a complete tripartite graph on five vertices, leaving a single vertex with all five incident edges free. The graph on the five vertices has nullity two. The chance that the hub increases rank by two is at least $1-(3/5)^2$. Multiply by the probability of the two forced zeros and eight forced ones. Use the larger of the two bounds. The events can overlap.

* Add `--free-diagonal` for i.i.d. diagonal entries with the same parameter. With $p\le1/2$ this particular lower construction prescribes zeros on the diagonal.
* Use `--family hubs --parts 3` or `--family block --parts 2` to set the number of parts in the dense hollow case. For hubs the number of parts must agree in parity with the target rank. The default number is on the square-root scale and need not be optimal.
* `lower(n, t, p, hubs=False, free_diagonal=False, parts=None)` returns the exact fractions `conditional` and `probability`. Pass a `Fraction` or a string for a rational parameter. Long fractions are omitted on the command line. The logarithm printed there is rounded.

For the block construction the program works backwards. At zero remaining steps the lower bound is one at zero nullity and zero elsewhere. At nullity $d>0$ the next nullity is $d-1$ with probability at least $1-q^d$, where $q=\max(p,1-p)$. Charge this much to the continuation for $d-1$, and put the rest on the least favorable continuation among $d-1,d,d+1$. At nullity zero use the probability of remaining invertible in Lemma E. An independent test uses the whole recurrence with fractions and compares it with the integer implementation. The exact-enumeration tests check every assignment of free entries for the two biases $1/3$ and $3/5$, both diagonal conventions, $2\le t\le n\le5$ and every admissible number of parts in the dense hollow case.

## Prescribe an exact rank and an exact edge count

### Construct a different graph at every index

Run these commands here. The first prints the family size. The second also prints a symmetric zero-diagonal adjacency matrix after checking its rank and number of edges.

```sh
python3 -BS -Werror rank_edges.py 100 60 1485 --parts 2 --incident --no-leaf
python3 -BS -Werror rank_edges.py 100 60 1485 --parts 2 --incident --no-leaf --index 12345
```

The family has $\binom{2407}{1188}>2^{2400}$ members. Indices start at zero. The [decoder](rank_edges.py) unpacks an index as a binary word with the required number of ones, in lexicographic order. It fills the edges needed for rank by testing successively larger minors. Each of these edges has a partner which takes the opposite value. This is the construction after Proposition 3.1 of the [companion](../../companions/symmetric-laws.pdf).

* Without `--incident`, use an active cycle with at least three active vertices. Try `python3 -BS -Werror rank_edges.py 12 10 24 --parts 3 --index 0`.
* With `--incident`, use free edges incident to the active vertices. The number of parts and the target rank must have the same parity. Only this case allows `--no-leaf`, which needs at least three active vertices.
* A placement may have no choices at the requested count. This says nothing about other placements. From Python, use `s = plan(n, t, m, w, hubs=incident, h=parts)`, where `w` is one with a leaf or zero without. Then call `count(s)` and `graph(s, index)` from `rank_edges`. The explicit output uses quadratic space. Repeated exact minor tests can be slow at high ranks.

### Counting more graphs than the decoder generates

In the example, keep the 29 active vertices and the complete bipartite background with parts 67 and 4. Take all $\binom{2465}{1217}$ choices before pairing any edges. The difference matrix has 29 rows and $71-2=69$ columns when all nonrepresentatives are used. If it loses rank modulo two, the sum of some nonempty subset of rows vanishes there. Once the subset and all other bits are fixed, the 69 bits of one selected row at the extra vertices are forced. Excluding all these cases leaves at least

$$
\binom{2465}{1217}-(2^{29}-1)2^{2465-69}>2^{2458}
$$

labelled graphs. Full row rank modulo two suffices over the reals. [The tests](test_rank_edges.py) check both bounds with integers, verify four indices of the large family by rational elimination and enumerate smaller families completely. The larger count gives no indexing algorithm.

### Earlier construction by exposure

[entry_counts.py](entry_counts.py) belongs to the [companion on prescribed counts](../../companions/symmetric-laws.pdf). Run it from this directory. It separates three outputs that answer different questions.

1. A prediction in bits from the leading exponent.
2. A rigorous finite lower bound from one placement, when `--reserve` is supplied.
3. An actual adjacency matrix, when `--witness` is supplied.

For example, count graphs on 100 vertices with exactly 1,485 edges and rank 60.

```sh
python3 -BS -Werror entry_counts.py 100 60 1485 --reserve 0 --hubs --parts 4
```

```text
allocation 1275 1275
leading count bits 2550.000000
leading cost bits 1812.389951
active 28 parts 68 2 1 1 full joins 0
forced core edges 277 free positions 2394 window 1208 1208 p 604/1197
guaranteed labelled graphs >= 2^2387
```

Only the last line is a lower bound at this size. Here the logarithmic prediction is 2,550 bits. The cost in the uniform graph of the given edge count is the entropy of all assignments minus that prediction. The rigorous construction gives at least $2^{2387}$ graphs, with no estimate of their fraction of all the graphs of this rank.

The remaining 72 vertices form a complete four-partite graph of rank four. Keep precisely 1,208 of the 2,394 positions touching the 28 hubs. The conditional failure probability before fixing the count is bounded using the first part of Lemma E. Subtract it from the probability of the required binomial count and divide by the mass of a single assignment. The function `guaranteed(plan(...))` returns the full integer. The command prints a power-of-two lower bound for large integers.

To see witnesses, each as rows of bits, run

```sh
python3 -BS -Werror entry_counts.py 100 60 1485 --reserve 0 --hubs --parts 4 --witness 5000
python3 -BS -Werror entry_counts.py 100 60 495 --reserve 9 --hubs --parts 4 --witness 50
python3 -BS -Werror entry_counts.py 32 25 232 --reserve 4 --witness 500
```

The second example uses twice nine vertices to adjust the count, giving a window of possible binomial counts. Any integer from 9 to 81 can be placed on the reserved vertices without changing their rank of 18. In all cases the program checks the final edge count and the rank over the rationals. The default seed is 2026. A search that runs out of tries or a bound of zero leaves existence undecided. Options choose a single construction, with no claim of optimality.

With multiple counts the program evaluates Theorem 4.1. Pass the count for **every** symbol including zero, when present.

```sh
python3 -BS -Werror entry_counts.py 100 60 1500 500 2950
```

```text
allocation 1025 500 1025
leading count bits 3870.738965
leading cost bits 2569.479368
```

The second symbol is in short supply, so it gets its full count. Split the remaining 2,050 places equally. The script does not infer the alphabet, the transpose convention or the existence of a primitive linear relation. Verify the hypotheses of Theorem 4.1 before interpreting this as a leading count. For example, a hollow symmetric table with entries 1 and 3 off the diagonal has rank at least $n-1$.

[test_entry_counts.py](test_entry_counts.py) uses a separate rational elimination, checks all assignments in small graph constructions against the finite bounds, verifies the three numerical witnesses, checks the bound for 1,485 edges by a second calculation and tests the short completion in Lemma 5.1 on matrices over $\{1,2\}$. It also compares the allocation rule with all integer allocations of three capacities at most three.

## Read entries of a low-rank matrix

[The six-page construction](../../companions/quadratic.pdf) works over every field. [quadratic.py](quadratic.py) illustrates Section 2 over the rationals or a prime field. Choose an order, a list of distinct letters, and one integer coefficient per letter. The coefficients must sum to one as integers and their weighted sum must vanish in the chosen field. The program checks a supplied relation. It does not search for one.

Here $-1+2=1$ in the integers and $-1+2\cdot3=0$ in the field with five elements. Only the two queried indices are decoded for each request. No row of this trillion-by-trillion matrix is stored.

```sh
python3 -IBS -Werror quadratic.py 1000000000000 --alphabet=1,3 --relation=-1,2 \
    --prime 5 --alternating --entry 205 970123456 --entry 970123456 205 --entry 0 1
```

```text
order 1000000000000, alternating over F_5
anchor 3, slots 1, digit radices (61, 11, 11, 7, 5, 2, 2)
rank at most 81218206
[205,970123456] = 1
[970123456,205] = 4
[0,1] = 3
```

Indices are zero-based. Alternating reflection negates entries below the diagonal, so the reverse entry here is $4=-1\bmod 5$. Omit `--alternating` for symmetric reflection. To see every entry of a small example, use

```sh
python3 -IBS -Werror quadratic.py 10 --alphabet=1,2 --relation=2,-1 --alternating --corner 10
```

### Reproduce the irrational example in Section 5.1

Run the same comparisons on each rational coordinate of $1,\sqrt2,(1+2\sqrt2)/4$ in the basis $1,\sqrt2$. The positions and the tests use only the coefficients $(-1,-2,4)$, so both calls select the same letter. The result is exact.

```sh
for letters in 1,0,1/4 0,1,1/2; do
    python3 -IBS -Werror quadratic.py 196 --alphabet="$letters" --relation=-1,-2,4 \
        --entry 0 1 --entry 0 4 --entry 0 5 --entry 0 145 --entry 0 173
done
```

| Column of row 0 | First run | Second run | Entry |
| ---: | ---: | ---: | --- |
| 1 | 1/4 | 1/2 | $(1+2\sqrt2)/4$ |
| 4 | 1/4 | 1/2 | $(1+2\sqrt2)/4$ |
| 5 | 1 | 0 | $1$ |
| 145 | 0 | 1 | $\sqrt2$ |
| 173 | 1 | 0 | $1$ |

### How to read the bound

The code minimizes the number $w$ of signed differences by choosing a letter of greatest absolute coefficient as the anchor. It stores repeated copies together. The radices $q_i$ are the numbers of values of each evaluation. Each position has $q_i^2$ labels. The first position where two words differ admits at most one agreement, found by solving a single linear equation. This identifies the only later term whose two bits might contribute.

The displayed rank cap is the smaller of the order and the bound in Lemma 3.1, computed by summing from the last position backwards. The auxiliary fields here are prime fields. The paper uses powers of two to simplify the proof of growth. A single position needs no auxiliary field. Trial division limits tested primes to those below $2^{31}$, including the output modulus.

[The tests](test_quadratic.py) compare the shortcut against the full two-bit sum for both reflections, force every possible first-position agreement on a four-position grid and compute exact small ranks by elimination. Run `python3 -BS -Werror -m unittest -v test_quadratic` in this directory. They also check the rank formula and indices at order $10^{200}$. These checks apply to the implementation. The [existence theorem](../../../../Review/SymmetricQuadratic/Challenge.lean) and [criterion](../../../../Review/SymmetricCriterion/Challenge.lean) have their own Lean proofs.

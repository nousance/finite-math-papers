# Checks of the counts and of the maximal pairs

These programs belong to [the paper](../../papers/binary-products/paper.pdf). They use exact integers and only the Python standard library, version 3.10 or later. The remark at the end of Section 10.2 on the number of polytopes at a maximal pair uses the result of `unique_threshold_graphs.py`. No proof relies on the other programs. Each one ends with an error if a check fails.

## Exact size and construction queries

Run these commands from this directory. The comparison names below identify formal results in the manuscript. The release lists the comparisons included with that version. The comparison `ProductSizes` covers both directions of the size rule and the simultaneous increase in Theorem S. The `ProductOrders` comparison covers the integer test, the greatest square order and the first twelve values. The comparison `ProductSizeEquality` covers the triangle in Section 4, the integral basis, the rank over every integral domain and the classification of entries.

`ProductParityGraphs` covers the parity graphs and Lemmas 5 and 6. `ProductReconstruction` proves correctness of Lean functions for recovering the graph and the integer basis. In Section 11, `ProductQuotas` and `ProductShortList` verify the operation counts and integer bit lengths for their own Lean programs, and `ProductOscillation` covers Theorem E. The calculation of one vertex or facet normal by index has a paper proof. `ProductComplete` proves the bounds of Theorem 15. These comparisons concern the mathematical results and Lean functions. The earlier Lean comparisons for Theorems A–D have separate scopes. The Python implementations below have separate tests, which do not certify a general theorem.

| Question | Command | Answer |
| --- | --- | --- |
| Largest basic square of real rank 8 | `python3 frontier.py --basic-rank 8 --square` | Order 37. One word is `UUUIIIU` |
| At least 14 facets in dimension 5 | `python3 frontier.py --dimension 5 --facets 14 --vertex 0 --facet 2` | 20 vertices, 14 facets. Vertex $(-1,-1,-1,0,-1)$ and normal $(1,0,0,-1,0)$ |
| At least 36,896 vertices in dimension 26 | `python3 frontier.py --dimension 26 --vertices 36896` | 36,896 vertices and as many facets, two affine classes |
| Most cliques and stable sets together, maximizing the smaller count | `python3 frontier.py --graph-order 25 --balanced` | 18,448 each. Two graph classes at that pair |
| Large dimension, certified interval | `python3 frontier.py --dimension 4097 --estimate` | Run lengths 7, 1, 2046, 2042 from I. Upper bound at most $1+4096/2^{40}$ times the achieved smaller count |

[frontier.py](frontier.py) takes an inclusive lower bound on one coordinate and maximizes the other. At a tie it maximizes the constrained coordinate. The reported multiplicity is the number of classes attaining the resulting **pair**. It need not count everyone who attains just the optimum of one coordinate. For example, the answer to “at least 15 facets” need not have exactly 15. Use `--cliques` and `--stable-sets` on graphs. Use `--vertices` and `--facets` on two-level polytopes.

The exact word omits the first graph vertex. Each later `I` or `U` adds an isolated or universal vertex. On the polytope side start from a segment in dimension one or a square in dimension two. Use a bipyramid for `I` and a prism for `U`. The zero-based indexing of vertices and normals is defined by `coordinates`. Normals give inequalities with right-hand side one. The approximation from Proposition 14 takes graph order at least 4,096 or dimension at least 4,097. Its run lengths **include** the initial letter. Large numbers above 2,000 bits are written in hexadecimal.

### Build a matrix, then check both ranks

```sh
python3 frontier.py --basic-rank 8 --shape 37 37 | python3 parity_witness.py
printf '1 1 0\n1 0 1\n0 1 1\n' | python3 parity_witness.py
printf '0 0 0 0\n0 0 1 1\n0 1 0 1\n' | python3 threshold_table.py
```

The first pipe writes 37 distinct nonzero rows and 37 distinct nonzero columns. It retains the eight singleton indicators on both sides, so an identity minor certifies attainment of rank eight. The rank cannot exceed eight because the entries are scalar products in eight dimensions. The checker finds real rank and rank modulo two both eight, and no shared edges. A requested rectangle is written row by row. The output can be much larger than the word.

[parity_witness.py](parity_witness.py) reads space-separated bits. It counts distinct types, including zero, and reports the graph obtained by edge replacement in Section 3.2 as a list of edges together with its order. Its clique and stable set counts dominate the two augmented sizes. The stronger simultaneous increase in Theorem S uses endpoint deletion and restoration instead. The script reports the carry rank of Lemma 3 independently of the choice of replacement. The second pipe gives ranks three over the reals and two modulo two. The common edge is `[0,1]`. Removing it and adding a vertex gives the empty graph on three vertices. Its four cliques and eight stable sets are enough. The option `--reverse` gives any surplus of singleton sets to the row side.

[threshold_table.py](threshold_table.py) takes a maximal table **including** both zero types. For the last example it finds the word `II`, masks $1,0,2$ and $0,2,3,1$, and column flips $0,0,1,1$. Here the word includes the first vertex. Each bit mask denotes a subset of the graph vertices numbered from zero. An entry of the input equals the size of the intersection of the two labels modulo two, with the two flip bits added modulo two. The program checks this identity entry by entry and checks that the size pair is maximal.

### Recover an integral basis without first finding the graph

The example from Section 4 has rank two. Extract a triangular submatrix and solve for all columns at once.

```sh
printf '0 0 0 0\n0 1 1 0\n0 1 0 1\n' | python3 threshold_table.py --basis
```

```json
{"rows": [2, 1], "columns": [3, 1], "coefficients": [[0, 0, -1, 1], [0, 1, 1, 0]]}
```

The indices start at zero. The indicated two rows and two columns give a unit upper triangular minor. The two full columns times the coefficient matrix give the input, including the third column as the second minus the fourth. Both checks still work after reduction modulo any prime. The all-zero table with one row and one column gives the empty basis.

`basis(table)` expects a maximal table with both zero types. On each side it tries columns with equally many zeros and ones until deleting one and keeping its zero half leaves distinct columns. Lemma 7 shows that any such choice works. In the displayed example the last column alone fails because columns two and three coincide on its zero half. After transposing, the column for original row two gives a valid first cut. The routine checks the final dimensions against the frontier. The separate function `verify_basis(table, result)` checks the indices, the minor and the product and returns the rank. The verifier works on nonempty binary tables even without maximality or zero types.

### Encode a complete table

[complete_table.py](complete_table.py) implements Section 12, Theorem 15. Its input is a nonempty rectangular array of space-separated zeros and ones. It keeps every distinct column in the real span of the original columns and then takes every distinct row in the resulting row span. This completion has the original real rank. A complete table can have a nonmaximal size pair. Transposing the input and transposing the result back can produce a different completion.

```sh
printf '0 1 1\n1 0 1\n1 1 0\n1 0 0\n' | python3 complete_table.py
printf '0 1 1\n1 0 1\n1 1 0\n1 0 0\n' | python3 complete_table.py | python3 complete_table.py --decode
python3 -m unittest -v test_complete_table
```

The first command prints the binary generators without padding and the upper triangle of the moment matrix in row order. Here a fourth generator enlarges the integer span at real rank three. The second command returns eight rows and four columns. The description preserves the completion up to permutations. Labels of the input and repeated lines are lost. Both passes can take exponential time in rank. The command is for small ranks.

The tests compare the decoded table with two successive intersections of a real span with a cube on all 512 three-by-three inputs. They check the cancellation example at the end of Section 12 and compare integer span membership to the greatest common divisor of two-dimensional minors.

### Replay the new checks

```sh
python3 -m unittest -v test_frontier test_parity_witness test_threshold_table
python3 test_parity_witness.py --census
python3 test_threshold_table.py --census
```

* [test_frontier.py](test_frontier.py) checks all labelled graphs through five vertices and all threshold words through fourteen vertices at the maximal pairs. It tests every quota through eleven vertices against the original recursion, constructs all vertex and normal sets through dimension seven, and checks the large-size crossing search against direct enumeration.
* [test_parity_witness.py](test_parity_witness.py) checks the two low layers by integer elimination using odd pivots. It tests all pairs of four-vertex graphs in the replacement step, including interactions with earlier new vertices. The census visits all 65,536 four-by-four zero-one matrices. In 3,000 the real rank exceeds the rank modulo two. Of these, 2,184 give a common pivot for the basis and order used here. The remaining 816 have a positive carry rank but no common pivot.
* [test_threshold_table.py](test_threshold_table.py) checks both the graph and the integral basis under changed pivots and permutations through rank nine. It also rejects incorrect indices, nonintegral coefficients and incorrect products. Its census fixes a parity basis of rows and tries every spanning set of column labels at a maximal pair up to transposition. Every additional row must belong to the rational span of the basis. For ranks one through four the checks recover respectively 1, 1, 13 and 271 tables in these coordinates. These are checks of the reconstruction with the equality of the two ranks as input. The counts are neither labelled multiplicities nor counts of isomorphism classes.

## Counts at maximal pairs

These commands use [boundary_counts.py](boundary_counts.py). Its input $d$ is the rank of the basic zero-one matrix. The sign rank is $d+1$. The maximal pair $a,q$ includes both zero types and $b$ counts the observed column types.

```sh
python3 boundary_counts.py 7
python3 boundary_counts.py 6 --pair 18 20
python3 boundary_counts.py 6 --pair 18 20 --columns 16
python3 boundary_counts.py 25 --pair 18448 18448
python3 -m unittest -v test_boundary_counts
```

* At sign rank eight the support has 1,431 positions. The profile value is the asymptotic leading coefficient at the given logarithmic phase. The support size itself comes from the exact recursion.
* The maximal pair $(18,20)$ at sign rank seven gives $C_6(17,19)=18!\,20!/15360$. With 16 column types the answer for $J_6(18,16,20)$ is $18!\,16!(\binom{20}{4}-5)/15360$.
* At sign rank 26 the two words give $J_{25}(18448,18448,18448)/(18448!)^2=1/25248635264434176000$. Counting just one word loses half the coefficient.
* For more deletions, `--spans` permits a direct enumeration of subsets. The cost can be prohibitive. The short formula needs no such enumeration. These computations enumerate all maximal pairs at each step. Use `frontier.py` for a single size query in large dimensions.

The [tests](test_boundary_counts.py) compare the support and all maximal coefficients through sign rank seven. They check the largest capacity at all 490 positions for rank seven and recover 108 refined counts using the deletion formula and 33 more by testing spans. Other checks compare the hyperplane formula to direct deletions, the simplified area to a strip count, and the profile to exact integration of its quadratic pieces.

## Earlier checks

| File | What it does |
| --- | --- |
| [spectrum.py](spectrum.py) | Checks the sizes in Appendix B.3 and the counts in Appendix B.4 by an enumeration that does not use the proofs. `python3 -IBS -Werror spectrum.py` takes four seconds, prints the numbers it finds and ends with `All spectrum checks passed.` |
| [test_two_orders.py](test_two_orders.py) | Tests Lemma 22, Proposition 23, Lemmas 25–27 and Proposition 32 on random pairs of sets with a triangle |
| [test_threshold_tables.py](test_threshold_tables.py) | Tests Lemmas 28–30 and Proposition 31, with the steps in the second half of its proof, on the sign tables of threshold graphs |
| [test_graphs.py](test_graphs.py) | Tests Lemma 2 on all graphs with at most seven vertices and the bounds of Corollary 10 on the sets $\mathcal F_m$ |
| [unique_threshold_graphs.py](unique_threshold_graphs.py) | Finds the threshold graphs that belong to each element of $\mathcal F_m$, for the remark at the end of Section 10.2 |
| [compare_polytope_lists.py](compare_polytope_lists.py) | Compares Theorem D with the published lists of all two-level polytopes of dimension 3 to 8 |
| [binary_pairs.py](binary_pairs.py) | Linear algebra, standard sets, graphs and the sets $\mathcal F_m$ for the other programs |

No program tests Lemma 1 (b) to (d) by itself, Proposition 24, or that the polytopes at the maximal pairs are sequentially Hanner. The times below are for one core, with Python 3.15.

The transcripts below retain the labels printed by the programs. In the current paper the former Proposition 21 and display (23) are Proposition 31 and display (24). The former Lemma 11 and Corollary 13 are Lemma 2 and Corollary 10.

## Random pairs

`python3 test_two_orders.py 1000 1` draws 1,000 pairs in each dimension from 1 to 7 with the random seed 1. It takes about nine seconds and prints

```
m=1: 1000 binary pairs with a triangle, 1000 of them tight, 1000 with sizes in F_1 (1 of its 1 elements), no failure
m=2: 1000 binary pairs with a triangle, 894 of them tight, 894 with sizes in F_2 (2 of its 2 elements), no failure
m=3: 1000 binary pairs with a triangle, 629 of them tight, 629 with sizes in F_3 (4 of its 4 elements), no failure
m=4: 1000 binary pairs with a triangle, 380 of them tight, 365 with sizes in F_4 (7 of its 8 elements), no failure
m=5: 1000 binary pairs with a triangle, 284 of them tight, 240 with sizes in F_5 (12 of its 14 elements), no failure
m=6: 1000 binary pairs with a triangle, 226 of them tight, 164 with sizes in F_6 (12 of its 22 elements), no failure
m=7: 1000 binary pairs with a triangle, 152 of them tight, 102 with sizes in F_7 (12 of its 34 elements), no failure
```

Lemma 22, Proposition 23, display (23) and Lemma 25 are checked for all pairs. Lemmas 26 and 27 are about tight pairs, which are the pairs with equality in both bounds of Lemma 22 for the lexicographic order, and they are checked for these. Proposition 32 is checked for the pairs with sizes in $\mathcal F_m$. In dimension 7 only 12 of the 34 elements of $\mathcal F_7$ occur. The seeds 2 and 3 also give no failure.

## Tables of threshold graphs

`python3 test_threshold_tables.py M REPETITIONS SEED` takes all threshold graphs on `M` vertices whose numbers of cliques and stable sets are an element of $\mathcal F_M$. For each of them it makes the checks `REPETITIONS` times, with random origins and random chains. The seven commands

```sh
python3 test_threshold_tables.py 1 5 1
python3 test_threshold_tables.py 2 100 1
python3 test_threshold_tables.py 3 200 1
python3 test_threshold_tables.py 4 200 1
python3 test_threshold_tables.py 5 200 1
python3 test_threshold_tables.py 6 100 1
python3 test_threshold_tables.py 7 20 1
```

take 28 seconds together and print

```
m=1: 1 threshold graphs with a pair in F_1, 5 chains, no failure. In the proof of Proposition 21 h_0 is zero on E 0 times and not 0 times, with 0 exchanges (23)
m=2: 2 threshold graphs with a pair in F_2, 200 chains, no failure. In the proof of Proposition 21 h_0 is zero on E 0 times and not 0 times, with 0 exchanges (23)
m=3: 4 threshold graphs with a pair in F_3, 800 chains, no failure. In the proof of Proposition 21 h_0 is zero on E 150 times and not 300 times, with 300 exchanges (23)
m=4: 8 threshold graphs with a pair in F_4, 1600 chains, no failure. In the proof of Proposition 21 h_0 is zero on E 542 times and not 464 times, with 686 exchanges (23)
m=5: 14 threshold graphs with a pair in F_5, 2800 chains, no failure. In the proof of Proposition 21 h_0 is zero on E 1251 times and not 728 times, with 1626 exchanges (23)
m=6: 22 threshold graphs with a pair in F_6, 2200 chains, no failure. In the proof of Proposition 21 h_0 is zero on E 1118 times and not 423 times, with 1276 exchanges (23)
m=7: 34 threshold graphs with a pair in F_7, 680 chains, no failure. In the proof of Proposition 21 h_0 is zero on E 427 times and not 116 times, with 486 exchanges (23)
```

For the second half of the proof of Proposition 31, where the vertex 1 is not isolated, the program takes every apex $\rho$ of $A'$ and checks that $h$ is given by an affine test on $A'$ obtained by restricting a test or its complement from $A$. If $h_0$ is zero on $E$, it checks that $\rho$ is an apex of $A$. Otherwise it checks (24) for all $t,t'$, the number of the differences $t-t'$, (25), the graph of a second triangle that begins with $\xi_1$ and $h$, (26) and the conclusion. An exchange is a pair $t,t'$ with $h_0(t-t')=1$.

## Graphs

`python3 test_graphs.py 7 30` takes 1.5 seconds and prints

```
Lemma 11: 1253 graphs with at most 7 vertices, 49368 compressions, no failure
Corollary 13: 26476 elements of F_m for m from 1 to 30, no failure
```

The graphs are one of each isomorphism type, and the program compares their number with the known one for each number of vertices. For each graph it checks both statements of Lemma 2, and for each ordered pair of vertices it makes the compression in the proof and compares the changes with (5). It also checks that the nested graphs are the threshold graphs. For Corollary 10 it checks both bounds for every element of $\mathcal F_m$ with $d=m+1$, and that the pairs in the last statement are elements of $\mathcal F_m$.

`python3 unique_threshold_graphs.py 25` takes 0.1 seconds and prints

```
m=25: the pair (18448, 18448) belongs to 2 threshold graphs: IIUIIIIIIIIIIUUUUUUIUUUU, UUIUUUUUUUUUUIIIIIIUIIII
m=25: the complement of each of these graphs is another one of them
For m from 1 to 25 every other element of F_m belongs to one threshold graph
```

A letter I stands for an isolated vertex and U for a universal one, in the order in which the vertices are added. The first vertex has no letter. For $m\le16$ the program also goes through all $2^{m-1}$ threshold graphs and finds the same.

## The lists of polytopes

Marco Macchia's page <https://mmacchia90.bitbucket.io/data.html> has a list of all two-level polytopes of each dimension up to 8, one slack matrix for each combinatorial type. The page names the program <https://github.com/ulb/tl> as their origin. The enumeration was begun by Bohn et al., reference [BF] of the paper, up to dimension 6, and carried to dimension 7 by Fiorini, Fisikopoulos and Macchia, reference [FFM]. Their count of 27,291 polytopes in dimension 7 misses one. The full version of the paper of Bohn et al., reference [BFF], says so and gives the right number 27,292, which is that of the list on the page. Load the files for dimension 3 to 8 into a folder of their own. They are not part of this repository. The largest one has 39 MB, and the program reads it without unpacking it to the disk. Their SHA-256 sums on 25 December 2026, which the program checks, are

```
b99d94a24d6445a32a6f9f81b1691cd90d2ded4c7ecd302ab0c690ebaec3ae11  3.tar.xz
c29855bf7bb7279072beece7a0ad11385161993e9764cdbdf8057bcedeef9c9b  4.tar.xz
307504fc17deee9ac1e64c2e03d2bd33b28c45833ced70a8c34d31b995e2af70  5.tar.xz
a0141caa0897e87eb453055afb7372e4fa9503923baecbc917b1c8d7ac6669e1  6.tar.xz
e02b2007ca8289e61632c1d3e5962062f15ce60e4804582b3329367080824543  7.tar.xz
8cda31a4bb13b76500844264e3d1a479715122626e8ba0ca5a4e4a40e9f11bd5  8.tar.xz
```

`python3 -I compare_polytope_lists.py FOLDER 8` takes twelve seconds. With 6 or 7 in place of 8 it leaves out the larger files. It prints the maximal pairs $(v,f)$ in each dimension and confirms that they are those of Theorem D and that just one polytope has each of them:

```
d=3: 5 polytopes with 5 different pairs (v, f). The 2 maximal pairs are those of Theorem D, and one polytope has each of them:
    (8, 6), (6, 8)
d=4: 19 polytopes with 19 different pairs (v, f). The 4 maximal pairs are those of Theorem D, and one polytope has each of them:
    (16, 8), (12, 10), (10, 12), (8, 16)
d=5: 106 polytopes with 75 different pairs (v, f). The 8 maximal pairs are those of Theorem D, and one polytope has each of them:
    (32, 10), (24, 12), (20, 14), (18, 16), (16, 18), (14, 20), (12, 24), (10, 32)
d=6: 1150 polytopes with 299 different pairs (v, f). The 14 maximal pairs are those of Theorem D, and one polytope has each of them:
    (64, 12), (48, 14), (40, 16), (36, 18), (34, 20), (28, 22), (26, 24), (24, 26), (22, 28), (20, 34), (18, 36), (16, 40), (14, 48), (12, 64)
d=7: 27292 polytopes with 995 different pairs (v, f). The 22 maximal pairs are those of Theorem D, and one polytope has each of them:
    (128, 14), (96, 16), (80, 18), (72, 20), (68, 22), (66, 24), (52, 26), (50, 28), (44, 30), (42, 32), (40, 36), (36, 40), (32, 42), (30, 44), (28, 50), (26, 52), (24, 66), (22, 68), (20, 72), (18, 80), (16, 96), (14, 128)
d=8: 1378453 polytopes with 2960 different pairs (v, f). The 34 maximal pairs are those of Theorem D, and one polytope has each of them:
    (256, 16), (192, 18), (160, 20), (144, 22), (136, 24), (132, 26), (130, 28), (100, 30), (98, 32), (84, 34), (82, 36), (80, 38), (74, 40), (72, 42), (70, 44), (68, 48), (56, 52), (52, 56), (48, 68), (44, 70), (42, 72), (40, 74), (38, 80), (36, 82), (34, 84), (32, 98), (30, 100), (28, 130), (26, 132), (24, 136), (22, 144), (20, 160), (18, 192), (16, 256)
```

The program does not check that the lists are complete. The rows for dimension 3 to 6 are those of Table 4 of the paper.

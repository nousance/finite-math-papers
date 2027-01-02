# Independent count by marking a basis and extending columns

**Result.** The calculation reproduced all **490** nonzero ordered counts for reduced zero-one matrices of ordinary real rank six, and all **3,111** counts refined by column capacity. It also reproduced the 220 earlier ordered counts, both sixth Whitney sequences and the square count. All five comparison files from `Next.md` agreed byte for byte. This is a computational check with a counting argument. It makes no external priority or Lean certification claim.

The main enumeration uses actual projective point sets on the shorter side. It does not use a census file, a product bound, a classification of maximizers, a recurrence on completed sets or greedy column-pivot profiles. The extra check of the large sizes uses the separate maximal-system census.

## Reproduction

From the enumeration directory, supply a disposable build directory and run

```sh
bash checks/dual.sh "$build" inputs/upstream/coefficients.txt checks
```

The two trailing arguments are optional references. All tables are written before the comparisons. The first reference is the coefficient file in `inputs/upstream`. The second reference directory supplies `next_coefficients.txt`, `next_joint.txt`, `next_whitney.txt`, `next_square.txt` and `next_powers.txt`. Omitting both runs the independent calculation alone. The build directory receives `dual6.txt`, `joint7.txt`, `whitney6.txt`, `power6.txt`, `powers6.txt` and `lower.txt`.

Use Python 3.10 or later with the standard library, and a C++20 compiler supporting signed 128-bit arithmetic. `DUAL_THREADS` sets one through four workers, default three. `DUAL_NATIVE=0` omits `-march=native`. The GCC run took about two minutes with three workers and roughly 1 GiB of working memory. See `reports/dual.txt`.

An alternate run changes the prime and disables pruning by the choice of the last point.

```sh
CXX=clang++ DUAL_ALTERNATE=1 bash checks/dual.sh "$other"
cmp "$build/profiles7" "$other/profiles7"
```

## What is counted

Let $r\le 7$ be the real rank of a sign matrix, $U$ the $2^{r-1}$ projective signs in $r$ coordinates with the last coordinate positive, and $G=2^{r-1}r!$. For a spanning $P\subseteq U$, write $Q(P)$ for all linear forms taking values in $\{-1,1\}$ on $P$, identified up to reversal. For any configuration $T$, let $N_j(T)$ count its spanning $j$-subsets.

Write $J(a,b,q)$ for the count of reduced ordered $(a-1)\times(b-1)$ zero-one matrices of rank $r-1$, with exactly $q$ binary vectors in the column span, including zero. Here reduced means distinct nonzero rows and distinct nonzero columns. Summing over $q$ gives $C_{r-1}(a-1,b-1)$. Border normalization gives $2^{a+b-1}J(a,b,q)$ reduced labelled sign matrices of rank $r$ with $a,b$ projective types and $q$ projective sign vectors in the column span. Indeed, after normalizing the border, orient each compatible sign to have first entry positive, subtract the all-positive first column and divide by $-2$.

Mark any ordered, oriented basis among all the compatible sign columns in the column space, whether observed or absent. Its rows determine a spanning $P$ after independent sign normalization. They are projectively distinct since they determine the observed rows. The compatible columns identify with $Q(P)$, preserving linear dependence. The number of markings is $2^r r! N_r(Q(P))$. Conversely choose the $a$ row labels and signs on $P$, then the $b$ observed columns as a spanning subset of $Q(P)$ with order and signs. Dividing by markings **inside the sum** and removing the border multiplicity gives

$$
 J(a,b,q)=\frac{a!b!}{G}
 \sum_{\substack{|P|=a\\|Q(P)|=q}}\frac{N_b(Q(P))}{N_r(Q(P))}.
$$

We enumerate only $P$ with $|Q(P)|\ge |P|$. This already gives every ordered coefficient by transposition, since $b\le q$. Transposition alone does not give the capacity refinement. The following inversion recovers that too.

## Recovering the missing capacities

For $r\le b\le k\le a$, extend an ordered rank-$r$ sign matrix by $k-b$ further columns so the rank and projective distinctness are preserved. At capacity $q$ there are $2^{k-b}(q-b)_{k-b}$ choices, with the subscript denoting a falling factorial. Conversely these are exactly the rank-$r$ arrays of width $k$ whose first $b$ columns span.

Count the latter arrays by marking after transposition. Now $P$ has $k$ points and the opposite side has $a$ types. Ordering $P$ with an initial spanning $b$-set gives $N_b(P)b!(k-b)!$ possibilities. The opposite side uses $N_a(Q(P))$ spanning subsets. Cancelling signs, markings and the extra $(k-b)!$ gives

$$
 \sum_{q\ge k}\binom{q-b}{k-b} J(a,b,q)
 =
 \frac{a!b!}{G}\sum_{|P|=k}
 \frac{N_b(P)N_a(Q(P))}{N_r(Q(P))}.
$$

Every nonzero summand has $|Q(P)|\ge a\ge k$, so the same census suffices. The equation at $k=a$ checks a known moment. For $k=a-1,\ldots,b$, the coefficient of $J(a,b,k)$ is one and all higher capacities are known. There were 2,187 positive entries from direct marking and 924 further positive entries from this inversion. The program checks integrality, nonnegativity, row and column factorial divisibility, and symmetry after summing capacities.

## Point orbits and exact tests

`checks/dual_cube.hpp` and `checks/dual_grow.cpp` start with all seven-point sets up to signed coordinate permutations at rank seven, keeping spanning sets as roots. Smaller ranks use the same procedure. Growing to size $r$ also visits deficient sets and checks every layer against the full binomial count. To obtain an orbit key, sort axes by the sorted lists of their projective distances to the other axes, try all orders within ties and all changes of origin making a point all-positive. Each output is an actual signed coordinate image. The number of transformations attaining the least mask equals the stabilizer size, since the choices are equivariant and every map to that image occurs. Divide $G$ by this number for the orbit weight.

On a row basis $B$, every compatible form is determined by a projective choice of signs $y$. For each point $x$ precompute the mask of $y$ for which $xB^{-1}y=\pm1$. Appending a point intersects the current mask with its precomputed mask. Reduction modulo 37, or 43 in the alternate run, is exact. Sign minors of order at most eight have absolute determinant divided by $2^{s-1}$ at most 32 at order $s$, by row subtraction and the determinant bound. This includes the bordered determinant testing $xB^{-1}y=z$ for $z=\pm1$.

The condition $|Q(P)|\ge|P|$ persists under all rank-preserving deletions. A point outside the fixed basis is removable. A basis point becomes removable exactly when an added point has nonzero coefficient in that basis position. Among removable points, the default search allows the last point to be any maximizer of the ordered pair of shell sizes at projective distances one and two. This criterion is invariant, and deleting a maximizing point supplies an eligible parent, proving coverage by induction. The alternate search allows every last point. Both runs produced the same 1,662 rank-seven histogram records.

The run visited **12,988,838** eligible point orbits representing **4,019,415,049,476** sets. Their sizes stop at 18 without imposing that as a limit. On the point side, $N_k(P)=1$ for $|P|=k$, and
$$
 (k-j)N_j(P)=\sum_{x\in P}N_j(P\setminus\{x\})\quad(j<k).
$$
Each spanning $j$-subset survives exactly $k-j$ deletions. A missing parent is checked to be deficient. The program checks exact divisions.

## Flat inversion on the test side

`checks/dual_flat.hpp` counts $N_j(Q)$ by a separate procedure. Encode the tests by their signs on the chosen basis. This preserves the linear matroid. Enumerate all flats of the projective sign cube with at least $r$ points. Hyperplane normals are generated from integer coefficients bounded by the maximal cofactor after dividing out $2^{r-2}$, at most six at rank seven. Keep the zero sets spanning a hyperplane. Intersect successive representatives with every hyperplane, taking one rank drop at a time. Every flat is reached since its basis extends to a cube basis and it is the intersection of the appropriate coordinate hyperplanes in that basis.

Put $\mu(U)=1$ and $\mu(F)=-\sum_{H\supsetneq F}\mu(H)$. Then
$$
 N_j(Q)=\sum_F \mu(F)\binom{|Q\cap F|}{j}\quad(j\ge r),
$$
because each subset receives weight zero unless it spans. In rank seven the proper flats retained number 128,786 of rank six, 92,064 of rank five and 2,800 of rank four. There are 636 distinct spanning-count vectors among the encountered test families. A histogram record retains both the vector and, by point-set size, the orbit-weighted values $N_i(P)$. A different row basis can change the test mask without changing these numbers.

All retained flats have codimension at most three, and fewer than 230,000 are used. These bounds are checked. The absolute sum of the Möbius coefficients is bounded by $(230001)^3<2^{54}$ by expanding chains. Binomial entries are at most $\binom{64}{32}<2^{61}$, so signed 128-bit sums suffice. The row recurrence checks each stored 32-bit quotient and guards its 64-bit weighted accumulation. Unmarking and inversion in `checks/dual_counts.py` use Python fractions and integers.

`checks/dual_test.cpp` verifies ranks and basis assignments by integer elimination and determinants. Through rank five it tests all point masks, checks orbit sizes by direct frequencies, and compares all spanning counts to the subset sum transform. At ranks six and seven it tests deterministic examples through fourteen points by enumerating all their subsets. The Clang integer tests also passed with undefined-behavior sanitization in trap mode. See `reports/dual_alternate.txt`.

## Consequences and large-system comparison

Applying the Stirling row and column partition factors gives 189 nonzero bases for the square sequence with least common denominator 5760. The unsigned first Whitney weight at row count $a$ is $\sum_{b,q}(-1)^{b-7}J(a,b,q)/(b-1)!$, by signed subset expansion. The second uses just $b=q$ with positive signs, one complete generating set per flat. Direct inclusion-exclusion in the Stirling factors gives 37 bases for each. The program also evaluates the sequences by the Stirling recurrence. The comparison includes all entries of both Whitney tables.

An optional second computation of the corner $\min(a,b)\ge14$ uses the 52,777 large supports and their verified maps to 174 systems from `BasicCensus.md`. Run

```sh
bash checks/basic.sh "$census"
bash checks/dual_large.sh "$build" "$census"
```

For one maximal system let $S,T$ be its two sides in basis coordinates. Count the spanning subsets of $S$ that retain exactly the tests $T$. Discard every subset contained in a hyperplane or in the proper restriction of another sign domain to $S$. `checks/dual_large.cpp` generates the latter domains from absolute residues modulo 37 and marks discarded subsets once. The opposite side may be any spanning subset of $T$. This chooses a unique completion order, filling columns first, which avoids counting a partial matrix twice when it has different maximal extensions.

If $W$ is the sum of the coordinate orbit weights of the class, its projective signed automorphism order is $G N_r(T)/W$. Indeed, ordered signed test bases map to the coordinate presentations, with equal presentations differing by exactly a signed automorphism. The action on bases is free because the rows and columns are projectively distinct. Quotienting simultaneous global reversal removes a factor two. Thus the count multiplies the two subset counts by $a!b!$ and divides by this order, unchanged by transposition. For unequal maximal sizes include the opposite orientation too. The calculation checks **61 ordered entries and 247 capacity entries** against the main result. See `reports/dual_large.txt`.

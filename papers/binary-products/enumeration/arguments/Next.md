# Ordered binary matrices of real rank six and both sixth Whitney numbers

**Result.** The full ordered table has 490 positive cells. Refining by column capacity gives 3,111 positive cells. Both Whitney sequences of the resonance arrangement have 37 nonzero exponential terms. The unrestricted binary square sequence has 189. This is an exact computational proof, with no claim of priority. The tables are not proved in Lean. The Verification section of the [counting paper](../../companions/counts.pdf) says which statements about them are.

## Files and conventions

From the enumeration directory, supply a disposable build directory. C++20 with unsigned 128-bit intermediates and Python 3.10+ standard library suffice.

```sh
bash checks/next.sh "$build" inputs/upstream/coefficients.txt
```

Omit the second argument to skip the historical comparison. All five tables are regenerated before comparing against the retained outputs. There is no input census. The wrapper also computes all lower ranks. A typical run uses one core for about two minutes and below 1 GiB of memory. See `reports/next.txt`.

* `checks/next_coefficients.txt` gives d i j C, where d=6, C counts i by j binary matrices of ordinary real rank six with ordered, distinct, nonzero rows and likewise columns. Missing cells are zero.
* `checks/next_joint.txt` gives a b q J. Here a=i+1 and b=j+1 are the two **sign** type counts, q is column capacity, and J is the corresponding refined **binary** coefficient. Thus sum over q gives C_6(a−1,b−1). Capacity counts all binary vectors in the real column span, **including zero**, or all projective sign vectors in the bordered column span. These definitions agree by normalizing the border and subtracting its first column. The number of reduced labelled sign matrices at this triple is 2^(a+b−1) J. A transpose swaps observed counts but changes which side's capacity is tracked.
* `checks/next_whitney.txt` gives a U_a V_a. Multiply each of the last two entries by S(n+1,a), a Stirling number of the second kind, and sum to get the unsigned first and second Whitney numbers respectively. At rank six the signed first number is also positive when n ≥ 6.
* `checks/next_powers.txt` gives x u_x v_x. Sum u_x x^n and v_x x^n respectively for the same two Whitney numbers.
* `checks/next_square.txt` gives a denominator 5760 followed by x c_x. Sum c_x x^n and divide by 5760 for all n by n binary matrices of real rank six, repetitions and zeros allowed.

All dimension formulas are valid for every nonnegative integer n. For arbitrary rectangles the binary count is the sum of C_6(i,j) S(m+1,i+1) S(n+1,j+1). The sign count for rank seven and positive m,n is the sum over triples of 2^(m+n−1) J(a,b,q) S(m,a) S(n,b). Both follow by partitioning equality classes and using the distinguished zero block in the binary case. Copying rows or inserting zero rows injects the column space with exactly the same compatible binary vectors. Copying columns and inserting zero columns preserves that space. Thus capacity is valid at every size.

## Growth by one point, with no inversion on the closure lattice

For a sign matrix of real rank r≤7 let U be the projective sign cube in r coordinates, oriented with final coordinate positive. It has N=2^(r−1) points. Consider any nonempty P in U, including rank-deficient P. On its real span let Q(P) be the linear forms, up to overall sign, evaluating to signs on every point of P. Define D(P) as the points of U in span(P) evaluating to signs under every form of Q(P). Then P is contained in D(P), their spans coincide, and Q(P)=Q(D(P)) by the two inclusions. In particular D is idempotent.

**One-point extension.** Every compatible form on span(P,x) restricts to a compatible form on span(P). Consequently adjoining x to P and adjoining x to D(P) give the same completion. If x lies in span(P), keep only the tests that accept x and retake their common domain inside that span. Otherwise the new completion is exactly D(P) union {x}. Indeed, each old test f extends freely with either sign on x. A new point u+cx with u in span(P) and c nonzero would require both f(u)+c and f(u)−c to be signs. This forces f(u)=0 for all f, hence u=0 by the coordinate tests, and c=±1. Thus the only new projective point is x.

Group completions in orbits under signed coordinate permutations. Write L_i(D) for the number of unordered i-subsets with completion in the orbit of D. For smaller completions E let m(E,D) count the points x outside one representative E that extend it to the orbit of D. Equivariance makes this independent of the representative. Starting with N singleton choices, for i≥2 the recurrence is

    i L_i(D) = (|D|−i+1) L_{i−1}(D) + sum_E m(E,D) L_{i−1}(E).

Every i-subset has i possible final points. An unused point already in the completion leaves it unchanged. Every other point strictly increases its size. Therefore processing in increasing completion size suffices, using increasing i within each orbit. Contributions from multiple points giving the same child are all retained. The last entry L_|D|(D) is exactly the orbit size. The implementation checks each division, orbit divisibility, and total binomial mass at every subset size. It enumerated 617,608 full-rank completion orbits and 9,475 nonempty deficient orbits. No cutoff on the shorter side or on products was imposed.

**Canonicalization.** For each possible distinguished point send it to all positive by coordinate sign changes. Its projective stabilizer permutes the axes. Keep origins with maximal ordered shell counts at projective distances 1 and 2. Color each axis by its incidence counts in the nearer orientations of points at distances 1, 2 and 3, ignoring orientation ties. Sort by color and try every permutation within ties. The smallest mask is invariant because the retained choices are equivariant, and equal masks imply an actual signed coordinate permutation. The bounded cache compares complete masks before reuse.

**Exact arithmetic.** At rank k choose k independent rows and k coordinates on which they form an invertible sign matrix B. This is implemented by elementary column operations, retaining the same change applied to the identity. Testing span uses sign minors of size ≤7. A test is determined by k assigned basis signs y modulo global reversal. On a further in-span row with selected coordinates u, the output equals the proposed sign z if and only if the sign matrix bordering B by y,u,z is singular. Its determinant is det(B) times (z−u B⁻¹ y). Finally at full rank the zero pattern of B⁻¹y is determined by sign determinants by Cramer's rule. Every h by h sign determinant is divisible by 2^(h−1) by row subtraction, with absolute integer quotient at most 32 for h≤8 by Hadamard. All three tests are exact modulo 37 or 41. Mere preservation of rank-seven minors alone would not justify the bordered tests. The C++ count additions and products use checked 128-bit intermediates before storing 64-bit counts. Subsequent arithmetic uses Python integers and fractions.

## Greedy columns and orientation

At full rank record all q projective tests with the support masks of their coefficients, retaining multiplicity. The supports are determined by D. For an axis set K let g(K) count tests supported in K, and put e(K)=g(K)−|K|. For each K count lists of |K|+t distinct projective tests whose greedy independent tests are exactly the axes in K, in any order. The axis labels refer to the coordinate tests themselves. Write this count as A(K,t), zero outside 0≤t≤e(K), with A(empty,0)=1. For nonempty K,

    A(K,t) = sum_{j in K} A(K minus j,t) + (e(K)−t+1) A(K,t−1).

The last independent step is the indicated axis. A dependent step can be any unused test in the span of K, which is detected exactly by support. Therefore the final list count A(all,b−r) is invariant under both permutations and sign changes of axes. Summing over all orders matters because the orbit representatives were chosen without a prescribed coordinate order.

For each q the ordered binary coefficient is

    J(a,b,q) = a! / (2^(r−1) r!) ×
               sum_{D of rank r and capacity q} L_a(D) A_D(all,b−r).

To see the normalization, order the projective rows in a! ways. Orient each row in 2^a ways, fixing the entries on the pivot columns. The remaining columns have 2^(b−r) orientations. Conversely a reduced labelled sign matrix has a unique greedy pivot list, and r! assignments of its pivots to coordinate axes. Each assignment determines all the row and column data including orientations. Divide by r! and by the sign-border factor 2^(a+b−1). This gives the formula above without choosing a basis in every spanning sublist or dividing by any unknown automorphism order.

## Sixth Whitney numbers in every dimension

Take all nonzero binary vectors in dimension n as the distinct normals of the resonance arrangement. Its rank-six flats correspond bijectively to the six-dimensional spans of such normals, by taking orthogonal complements. For a set of b−1 distinct normals of rank six, form the binary matrix with those normals as columns. Partition its n coordinate positions by equality of the rows after adjoining a distinguished zero row. With a blocks, the number of such sets with capacity q is

    S(n+1,a) J(a,b,q) / (b−1)!.

The k=6 coefficient of the characteristic polynomial is the signed sum over rank-six sets with sign (−1)^(b−1), equivalently (−1)^(b−7). This follows by expanding exclusion of the hyperplanes, or by grouping sets by their span. The alternating weights summed over all subspans of any nonzero generated span vanish because they sum over every subset of its nonempty set of contained normals. Hence the grouped weights satisfy the defining Möbius recurrence. For the second kind, each generated six-dimensional span has exactly one saturated set, consisting of all its nonzero binary points. This occurs exactly when b=q. Therefore

    U_a = sum_{b,q} (−1)^(b−7) J(a,b,q)/(b−1)!
    V_a = sum_q J(a,q,q)/(q−1)!.

Restricting either formula to one q refines the answer to flats lying on precisely q−1 hyperplanes. Keeping b as well gives the size distribution of generating sets for those flats. In particular the sum of their Tutte polynomials at x=1 is obtained by replacing the sign in U_a by (y−1)^(b−7). The relevant matroid here is the restriction to the normals of each flat.

| n | First | Second |
|---|---:|---:|
| 6 | 371909 | 1 |
| 7 | 169824305 | 4793733 |
| 8 | 30623870732 | 2244857503 |
| 9 | 3829831100340 | 523095824475 |
| 10 | 391868440890003 | 83929022113167 |

The first three terms in the first sequence are 64^n/720 − 48^n/24 + 29·40^n/288. In the second they are 64^n/720 − 5·48^n/48 + 157·40^n/288. The remaining terms in each are O(36^n). In particular the ratio first/second is 1 + 45·(3/4)^n + O((5/8)^n). These exact expansions follow because S(n+1,a) is a linear combination of x^n for integers 1≤x≤a by inclusion-exclusion. To isolate each candidate base x the program applies the product of forward-shift operators (E−y) over all other candidates y to the sequence at n=0 and divides by the product of (x−y). It checks the first 128 values of each sequence separately.

For the binary square count the leading terms are (16·448^n + 99·396^n + 288·384^n + 561·374^n)/5760. The formula is computed by multiplying the two Stirling expansions in each occupied cell and collecting matching bases. The program checks the first 378 entries directly by the partition recursion. Distinct positive exponential bases are linearly independent over the rationals by Vandermonde. Consequently 37, 37 and 189 are the minimal orders of homogeneous constant-coefficient recurrences for the two Whitney sequences and the binary square sequence respectively.

## Validation

The check regenerated all 220 lower-rank cells without using any upstream data during enumeration. All ordered totals agree across transpose. For each width 0 through 6 and each reduced height i, summing over ranks and permitting arbitrary zero or repeated columns gives exactly the falling factorial (2^width−1) down i, as required by choosing distinct nonzero rows. At each fixed a,q the fraction of subsets spanning the flat is nondecreasing in subset size and becomes one when the subset contains more nonzero vectors than a dimension-five space can hold. These facts follow by coupling nested subsets and projecting onto basis coordinates. The program checks both, nonnegative activity coefficients and the alternating characteristic sums through dimension six.

Default GCC and Clang runs gave identical 608,376 support profiles with multiplicities. A further run used rank seven modulo 41, choosing the row basis from the opposite end and reversing shell priority for orbit representatives. This produced 609,982 profiles, as expected for different representatives, and the same 3,111 capacity counts byte for byte. To repeat that check in a fresh directory use

```sh
mkdir -p "$alternate"
clang++ -std=c++20 -DNEXT_ALTERNATE -Wall -Wextra -Werror -O3 checks/next.cpp -o "$alternate/replay"
"$alternate/replay" > "$alternate/profiles7.txt"
python3 -IBS -Werror checks/next.py "$alternate" 7
cmp checks/next_joint.txt "$alternate/joint7.txt"
```

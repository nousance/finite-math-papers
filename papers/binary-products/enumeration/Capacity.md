# Observed and available types at every rank

A [formula for the observed types](Independent.md#two-more-terms) counts reduced matrices having a large side. This note keeps the number of types available in the column span as well as the number actually observed. The extra variable recovers both kinds of Whitney numbers for **two** arrangements, with the number of hyperplanes through the flat specified. The deduction below uses the stated classification of large domains. A [separate computation and support argument](Independent.md) checks the weights independently by observed pivot order and extends them to $7/16$. At that lower cutoff some families with five extra tests are no longer stars, so the five-test conclusion below retains the original $15/32$ hypothesis. All assertions here concern real rank.

## Counts with a large row side

Fix $r\ge2$, $N=2^{r-1}$, $g=Nr!$. In the [notation of the enumeration](arguments/Next.md), $J_{r-1}(a,b,q)$ counts basic zero-one arrays of real rank $r-1$ with $a-1$ rows, $b-1$ columns and exactly $q$ binary vectors in their column span. It counts reduced sign arrays of rank $r$ with $a,b$ projective row and column types and capacity $q$ after division by the border multiplicity $2^{a+b-1}$.

Let $I$ consist of the $r$ coordinate tests. An extra test is a projective linear form, other than a coordinate, evaluating to signs on some spanning subset of the projective sign cube. There are finitely many since each is determined by signs on a basis **chosen from that subset**. For a set $F$ of extra tests let $D_F$ be their common sign domain. Keep only spanning domains. Let $h_F$ count the hyperplanes $x_i=\pm x_j$ contained in $D_F$, by which we mean their intersections with the cube.

Write $P_T(z)=\sum_{u=0}^{|T|} p_u(T) z^u$ where $p_u(T)$ counts spanning $(r+u)$-subsets of $I\cup T$. Set
$$
 H(T)=y^{|T|}\frac{P_T(z)}{P_T(0)},\qquad
 \Delta(F)=\sum_{T\subseteq F}(-1)^{|F|-|T|}H(T).
$$
The exponent of $y$ counts available extra columns. The exponent of $z$ counts observed extra columns. At every integer $x\ge15N/32$ define
$$
 L_x(y,z)=\sum_{|D_F|=x}\Delta(F)
       -{\bf1}_{x=N/2}\sum_{|D_F|\ge N/2}h_F\Delta(F).
$$

**Theorem.** For every $a\ge15N/32$ and $0\le u\le t$,
$$
 \frac{g\,J_{r-1}(a,r+u,r+t)}{a!\,(r+u)!}
   =[y^t z^u]\sum_{x\ge15N/32}\binom{x}{a} L_x(y,z).
$$
The polynomials require only the families listed below, on at most nine coordinates apart from stars of arbitrary size. The restriction is on the row side. Transposing a matrix also interchanges which capacity we track.

**Proof.** For each spanning $a$-set $A$ of projective rows let $E_A$ be all its compatible extra forms. The [arbitrary-basis identity](arguments/Dual.md) gives the left side as the indicated coefficient in $\sum_A H(E_A)$. The denominator $P_{E_A}(0)$ counts all available unordered bases. It must be taken separately for each configuration.

Since $H(E_A)=\sum_{F\subseteq E_A}\Delta(F)$, it remains to count spanning $a$-sets contained in $D_F$. An equality or opposition of two coordinates contains $N/2$ cube points. A hyperplane using at least three axes contains at most $3N/8$. Indeed, fix the other bits, flip signs to make those three coefficients positive and use the fact that a level set on three bits is an antichain. A non-spanning set in range therefore lies in one pair hyperplane. Two such hyperplanes share at most $N/4$ points. On a pair hyperplane, any test that fails somewhere accepts at most three quarters of it. For two nonzero coefficients fix all the others and compare four possible sums. A form on one remaining coordinate is constant in absolute value. Thus the count is exactly
$$
 \binom{|D_F|}{a}-h_F\binom{N/2}{a}.
$$
Substitution proves the formula. All cancellations are finite.

## How to evaluate the polynomials

This step uses the classification of the families of tests. The separate enumeration of [single tests](Independent.md#enumerating-the-tests) and of [families](Independent.md#finite-enumeration-and-the-step-to-arbitrary-rank) proves it down to density $7/16$. Its [list of representatives](checks/large_orbits9.txt) contains the families below, with stars of up to seven leaves. The second section also covers larger stars. See also [the audit of the endpoint](arguments/WhitneyHalfAudit.md). See [Groenland and Johnston](https://arxiv.org/abs/1810.02729) for the intersection-size problem. In a word such as 123, add the indicated coordinates. The counts include the signed orientations modulo reversal. Put $c_j=\binom rj$. Multiply a density by $N$ to get $x$.

| Tests up to the indicated symmetries | Density | Number | $h_F$ |
| --- | ---: | ---: | ---: |
| Empty | $1$ | $1$ | $r(r-1)$ |
| One sum of $s=3,5,7,9$ signs | $\binom{s}{(s-1)/2}/2^{s-1}$ | $2^{s-1}c_s$ | 3 if $s=3$, otherwise 0 |
| 123 and 456 | $9/16$ | $160c_6$ | 0 |
| 123 and 145 | $9/16$ | $240c_5$ | 0 |
| 123 and 12345 | $9/16$ | $160c_5$ | 0 |
| 12 with $k$ separate leaves, $2\le k\le r-2$ | $1/2+2^{-k-1}$ | $2^{k+1}c_2\binom{r-2}k$ | 1 |
| 12345 and 167 | $15/32$ | $6720c_7$ | 0 |
| 123 and 1234567 | $15/32$ | $2240c_7$ | 0 |
| 12345 and 1234567 | $15/32$ | $1344c_7$ | 0 |
| 123, 124 and 567 | $15/32$ | $6720c_7$ | 0 |
| 123 and 45678 | $15/32$ | $3584c_8$ | 0 |

The only remaining contributions have density $1/2$ or $15/32$ and use exactly four, five or six axes. A family on a fixed set of $k$ active axes contributes $c_k$ times its value in dimension $k$. All other coordinate tests are compulsory in a spanning subset. Removing them changes neither the normalized polynomial nor the Boolean difference. The domains are cylinders on the free bits and retain their densities. At these two densities a spanning domain contains no pair hyperplane.

This observation gives **two finite evaluations** of the residual polynomials $R_k$, one for each active size $k=4,5,6$. Their [37 nonzero coefficients](reports/capacity.txt) have columns density, available excess, observed excess and signed weight. This count of 37 records is independent of the recurrence orders in [the full rank-six calculation](arguments/Next.md).

1. [Recover by inversion](checks/capacity.py). At rank $r=k$ invert the theorem's binomial transform in $a$ using $(-1)^{a-x}\binom ax$ for $a\ge x$. Missing dimensions below $r$ are zero. Subtract the displayed families and $\sum_{j<k}\binom kj R_j$. The coefficient of $R_k$ is one. This uses only sign matrices of ranks four through six. In particular the rank-seven census is available for a separate comparison.
2. [Enumerate directly](checks/capacity_direct.py). On each of four through six coordinates take all candidate test domains from [the endpoint classification](arguments/WhitneyHalfAudit.md). Intersect in turn, retaining every intersection large enough. A nonempty selection generating a given intersection can use only tests valid throughout that intersection. Try all subsets of those tests, check equality of the intersection, full rank and use of every axis. Calculate each difference, retaining multiplicities. Given a test matrix $A$ with the extra forms as rows, a subset of $[I\mid A^\mathsf{T}]$ spans exactly when the complementary columns of $[-A\mid I]$ are independent. Indeed rows of the latter are a basis of relations, and projecting relations onto the complement is surjective exactly when each omitted column is generated by retained ones. This computes the coefficients of $P_T$ using complementary independent sets. Scaling an extra form by a nonzero scalar for this matroid calculation is harmless. Domain tests use its actual normalization.

Both evaluations give the same residuals. At rank seven the formula reproduces **all 183 positive triples** in the range $a\ge30$, with every absent triple zero. The independent comparison covers both the original and the inverted tables. The values at ranks eight and nine are predictions from the classification, without a complete census at those ranks.

## When there are at least five extra types

For $5\le t\le r-2$ the formula simplifies. Any spanning domain in range supporting at least five extra tests has only a star, with each test the common sum of two signed coordinates plus one distinct signed leaf. No extra count larger than $r-2$ is possible when $r\ge7$. Put $h=N/2$. The number of spanning $a$-sets with exactly $t$ extras is
$$
 A_t=2^{t+1}\binom r2\binom{r-2}t
 \sum_{j=0}^{r-2-t}(-2)^j\binom{r-2-t}{j}
 \left[\binom{h+h/2^{t+j}}a-\binom ha\right].
$$
Indeed the sum counts contained stars and inverts on the number of leaves. Each $(t+j)$-star contains $\binom{t+j}t$ subfamilies of size $t$. Its main half is deficient, giving the subtraction. For a star, group the axes and extra tests in $t+1$ pairs, one central and one per leaf. Each spanning subset uses at least one member per pair and both members in at least one pair. To see sufficiency and necessity, quotient by the common sum of the two core coordinates. The pairs become independent directions, and any doubled pair recovers that sum. Thus
$$
 P_T(z)=\frac{(2+z)^{t+1}-2^{t+1}}z,\qquad
 [z^u]\frac{P_T(z)}{P_T(0)}=\frac{\binom tu}{(u+1)2^u}.
$$
The same polynomial formula applies to every subfamily, including sizes zero and one, using that subfamily’s size in place of $t$. Consequently the left side of the theorem is simply $A_t\binom tu/((u+1)2^u)$. For $t=r-2\ge5$ the largest possible row side with this capacity is $h+1$, attained by the full star domain.

## Four Whitney sequences

Put $L_{x,t}(z)=[y^t]L_x(y,z)$ and $q=r+t$. The resonance arrangement uses all nonzero binary normals in dimension $n$. The threshold arrangement uses all projective sign normals in dimension $n+1$. For ranks $r-1$ and $r$ respectively, keep flats incident with exactly $q-1$ and $q$ hyperplanes. Divide threshold counts by $2^n$. With this convention the coefficients of $x^n$ for $x\ge15N/32$ are as follows.

| Arrangement | Unsigned first kind | Second kind |
| --- | --- | --- |
| Resonance | $\frac{x}{g}\left.(r+z\partial_z)L_{x,t}(z)\right\vert_{z=-1}$ | $\frac{qx}{g}[z^t]L_{x,t}(z)$ |
| Rescaled threshold | $\frac{x}{g}L_{x,t}(-1)$ | $\frac{x}{g}[z^t]L_{x,t}(z)$ |

For resonance, a generating set has size $r+u-1$ and we divide by $(r+u-1)!$ to forget its order. The threshold divisor is $(r+u)!$, with the overall sign factor removed by the rescaling. Both first-kind signs are $(-1)^u$. For the second kind take the saturated set, so $u=t$. Apply $\sum_a \binom xa a! S(n+1,a)=x^{n+1}$. Terms at smaller $a$ cannot alter the higher bases since the Stirling expansion for a given $a$ has bases at most $a$. The formula also explains the factor $q$ between the second-kind answers, by marking one of the $q$ incident sign hyperplanes.

The [capacity census](arguments/Next.md) gives both kinds for resonance. The common polynomial here gives both kinds for both arrangements. This is a research note with exact finite tests. The Lean comparison `ProductCapacity` proves the theorem, the four expansions and the case of at least five extra types. The table of families and the residual polynomials are outside Lean.

# Whitney numbers at the boundary and the normal matroid of a rich flat

*An AI agent wrote this note. “I” in it is that agent, not the author of the papers.*

## Verdict and scope

I checked the proof in WhitneyGeneral.md, including both normalizations, the treatment of the mark, all coefficients above half, their ratio, the leading coefficient at each indicated richness, and the extension to $d=o(n)$. I find no mathematical error. Two points worth making explicit are the extension of the dense statistic to deficient samples and the distinction between observing a family of tests and observing its whole closure.

Below is a proof of a stronger statement. It determines **all rates strictly above $15/32$**, including the half term, and gives a uniform error even for $n-d\ge 3n/\log n$. It also counts the first non-graphic local matroids, and gives a positive formula for the main contribution of flats with any prescribed excess $t\ge3$. At $t=d-1$ it exhibits a change of behavior at $2^{d-1}$ comparable with $n$. Here $\log$ is natural.

These are mathematical arguments with separate finite checks. No Lean verification or claim of publication priority is intended. I give no general formula at $15/32$ or below it, no near-square assertion outside the stated range, and no classification of arbitrary local matroids at those smaller rates. None of the results below uses a conjecture.

## Normalization and audit of the strict part

Write $N=n+1,\ r=d+1,\ m=r-2=d-1$, and
$$
 W=d!\,2^{-dn}(b_d(n),f_d(n)).
$$
Here $f_d$ counts rank-$d$ flats of the resonance arrangement and $b_d$ weights each by its absolute Möbius number. The local matroid uses all nonzero binary normals of that flat over the reals. Write $t$ for their number minus $d$.

The sign sampling identity in WhitneyGeneral.md is correct. On a full-rank sample of $N$ independent uniform sign rows of length $r$, let $M$ be the $q$ antipodal pairs of sign points in its column space. Equivalently its representation consists of the $r$ axes and the extra projective linear forms taking sign values on every sampled row. Put
$$
 P(u)=\sum_{A\text{ spanning in }M}u^{|A|-r},\qquad
 G=\frac{(rP(-1)-P'(-1),q)}{P(0)} .
$$
Set $G=0$ at rank failure. Then $W=\mathbb E[G/r]$.

Indeed a marked point $e$, after row sign flips, can be taken all-positive. Orient the other representatives positively in the initial coordinate, subtract $e$, divide by $-2$ and drop the initial zero. This gives all binary normals, each once, and the matroid is $M/e$. Lifting the binary span together with $e$ inverts the construction. The sum over the marks of the unsigned Möbius numbers of the contractions is $\sum_A |A|(-1)^{|A|-r}$ over spanning $A$, by pairing a mark with a spanning subset containing it. This gives exactly the derivative and its sign. Möbius positivity after sign correction follows by deletion and contraction, as does the upper bound by the number of bases. A loop gives zero, a coloop is contracted, and the remaining case adds the results on the two minors. Summed over marks the basis bound is $rP(0)$. Also $q\le rP(0)$ since all points occur in bases. Thus both entries of $G/r$ lie in $[0,1]$. The factor from ordered signed bases and the transitive mark action is
$$
 \frac{2^r r!\,2^n}{r\,2^{Nr}}=d!\,2^{-dn}.
$$
The identity still holds if the contributions of marks are retained only for a specified property of the resulting binary span. In particular $t=q-r$.

For an extra family $S$ write $\lambda(S)$ for joint success on one uniform sign row, and $\Delta(S)=\sum_{T\subseteq S}(-1)^{|S|-|T|}G(T)$ for the difference on the configuration of axes and the indicated tests. Define the statistic on **all** samples
$$
 J=\sum_{\lambda(S)>1/2,\ S\text{ visible}}\Delta(S).
$$
A visible test takes sign values on all $N$ rows. This sum only uses the finite list of dense candidates, even when the sample admits infinitely many forms. At fixed $r$ all forms possible at full rank belong to a finite list by fixing their values on a row basis. A dense domain spans the whole row space, since a proper subspace meets at most half the cube. Thus the dense list is included in this finite universe. On a full-rank sample with a dense observed family, inversion gives $G=J$. The dense expansion $D_>$ of WhitneyGeneral.md, **including** $(1,1)$, is exactly $\mathbb E[J/r]$ since every event in the sum has probability $\lambda(S)^N$.

The overlap proof checks out. In any chosen coordinate, an edge with two successes forces the coefficient to be zero or have absolute value one. Above half, each coordinate direction has such an edge. Odd signed tests of lengths $3,5,7$ are the only dense extras. For independent fair signs let $D_l(x)$ be the law of their sum in length $l$ and $T_l(x)=D_l(1-x)+D_l(-1-x)$. For lengths $u\le v$, overlap $j$ and $k\le j/2$ sign disagreements there after possible reversal, the joint probability is
$$
 \sum_{x,y} D_{j-k}(x)D_k(y)T_{u-j}(x+y)T_{v-j}(x-y).
$$
This also handles disagreements and length nine directly. Here is the entire list above $15/32$ for distinct tests of lengths in $\{3,5,7,9\}$.

| Mass | $(u,v,j,k)$ |
|---|---|
| $5/8$ | $(3,3,2,0)$ |
| $9/16$ | $(3,3,0,0),(3,3,1,0),(3,5,3,0)$ |
| $1/2$ | $(3,3,2,1),(3,3,3,1),(3,5,2,0),(5,5,4,0)$ |

The table is a small binomial substitution. It rules out any additional pair involving length nine. At lengths $3,5,7$ a family with all pairs dense is a singleton, a five-term test with contained aligned triples, or triples only. Two contained triples cut disjoint pairs of strings from the twenty accepted by the five-term test. Three triples with pairwise overlaps at most one have mass at most $7/16$ by the first two terms of inclusion-exclusion on their failures. Otherwise choose $123,124$, where a list of indices means the sum of the indicated bits after signing the coordinates. Any third triple missing a core member succeeds with probability $3/4$ on $x_1=-x_2$, whereas the first two together have unconditional mass $1/8$ on $x_1=x_2$. This proves that the only remaining dense families are the aligned common-pair stars with $t$ private bits and mass
$$
 \lambda_t=\tfrac12+2^{-t-1},\qquad 1\le t\le m .
$$
It also proves the witness assertion for arbitrary larger families. The first failure of density occurs in at most three tests. **Every dense family is closed** in the sense that its entire acceptance domain admits no further extra. By the list, a strict enlargement within the dense list always lowers the mass. In particular the rich leading terms do describe actual closures.

For a direct audit of the constants, unused axes are coloops. Spanning sets are precisely complements of independent column sets of a fundamental relation matrix. The deletion sets for the two non-disjoint, non-star pairs have parallel classes $1,3,3$, hence $P=15+7u+u^2$. The other three computations give $s+1+u$ for a single length $s$, $(4+u)^2$ for disjoint triples and $((u+2)^{t+1}-2^{t+1})/u$ for a star. In the last computation there are $t+1$ distinct classes, each doubled, and any $t$ of them are independent. Thus, writing $G_t^*$ for a star and $G_0^*=(r,r)$,
$$
 G_t^*=\frac{(d(2^{t+1}-1)+t+1,r+t)}{2^t(t+1)},\qquad
 \Delta_t^*=\left(-\tfrac12\right)^t
 \left(1+\frac{d}{t+1},1+\frac{d(2^{t+1}-1)}{t+1}\right).
$$
The star multiplicity is $2^{t+1}\binom r2\binom mt$ for $t\ge2$, divided by three at $t=1$. The star pair and singleton five combine at $5/8$, and the three non-star pairs with multiplicities $160\binom r6,240\binom r5,160\binom r5$ combine with the three-leaf star at $9/16$. Substitution of $\lambda\Delta/r$ agrees with all the displayed coefficients in WhitneyGeneral.md. For the ratio the product correction at $9/16$ has a minus sign. It is present already at $d=2$, when the individual $9/16$ terms vanish. For richness at least $t$, the largest rate requires a family of at least $t$ tests, and the unique maximizing type for $1\le t\le m$ is the $t$-star. In that difference only $G_t^*$ survives. This verifies the equality and tail leading terms separately.

For fixed $d$, inclusion-exclusion on the observed projective row set gives a finite exact sum of powers, with bases integer multiples of $2^{-d}$. The original uniform argument for $d=o(n)$ is sound since $\binom Nr$, $3^r$ and all the stated factors $2^{O(r)}$ are subexponential. One should keep the additive qualifier there. A more precise uniform result follows.

## The next two terms

Uniformly as $n\to\infty$ for integers $1\le d\le n-3n/\log n$,
$$
 \boxed{\displaystyle
 W=D_>+c_{1/2}\,2^{-n}+c_{63/128}\,(63/128)^n
       +O\!\left(r^{30}(15/32)^n\right).}
$$
When $r\ge3$,
$$
\begin{aligned}
 2r\,c_{1/2}
 &=\binom r4(-3r-4,-25r+20)\\
 &\quad+\binom r5(-60r-180,-1020r+780)\\
 &\quad+\binom r6(120r+240,1560r-720)\\
 &\quad-r(r-1)(1,(-1)^{r-2}),\\
 c_{63/128}&=\frac{63\binom r9}{5r}(-r-1,1-9r).
\end{aligned}
$$
For $r=2$, $c_{1/2}=(-1,-1)$, the remaining correction vanishes, and the original counts are both $2^n-1$. The same expansion applies to $b_d/f_d$ using the ratio prescription of WhitneyGeneral.md for $D_>$ and the first entry minus the second for each new coefficient. There are no further product terms at this precision. The rank-six data have a nonzero term at $15/32$, so this last error base is attained.

In particular the dense-only additive error is $O(r^6 2^{-n})$ throughout this larger range, and $c_{1/2}\sim d^6(1,13)/12$ as $d\to\infty$. The first few half terms are

| $d$ | $c_{1/2}$ |
|---|---|
| 1 | $(-1,-1)$ |
| 2 | $(-1,1)$ |
| 3 | $(-7/2,-23/2)$ |
| 4 | $(-119/2,-965/2)$ |
| 5 | $(-220,-2115)$ |
| 6 | $(-851/2,-9649/2)$ |
| 7 | $(-336,-6041)$ |
| 8 | $(899,1929)$ |

Both entries remain positive for $r\ge9$. For example, divide $2r\,c_{1/2}$ by $\binom r5$, use $\binom r4/\binom r5\le1$ and $r(r-1)/\binom r5\le1$. The resulting lower bounds are $20r^2-123r-385$ and $260r^2-2465r+1399$. Thus the half term really occurs at every rank. The next term $63/128$ occurs for $d\ge8$.

## Classification at mass one half

Call a set of row signs a domain and identify antipodes throughout. Its mass is its fraction of the cube. The classification concerns common acceptance domains of tests, together with deficient hyperplane sections. An arbitrary observed half-subset can have a much larger closure. A cylinder depends only on specified coordinates, with all other bits free. For a full-rank cylinder, a compatible form using a free bit must be that axis up to sign. Indeed the two evaluations across that edge force the remaining linear part to vanish on the entire cylinder, and the cylinder spans. We count a cylinder on its essential coordinates, those whose bit flip can change membership. A full-rank cylinder described as the common domain of extra tests has exactly the union of their supports as essential coordinates.

**Short witnesses.** Suppose first that a single test has a nonzero coefficient of absolute value different from one. Across that edge at most one endpoint succeeds. If there are four more nonzero coefficients, orient them positively and fix the other bits. Their sixteen assignments give at least five distinct residual values along a chain. For success at either endpoint the residual must belong to a set of at most four values $\{\pm1\pm c\}$ for the chosen coefficient $c$. Thus success has mass at most $15/32$. With total support $s\le4$, a smaller-than-half mass is at most $3/8$, and a half-mass set has only $2^{s-2}$ projective rows, too few for full rank unless $s=4$. For unit nonzero coefficients the only singleton between $15/32$ and $1/2$ is the nine-term test of mass $63/128$. Length eleven already gives $231/512$.

If all singleton tests are dense, the first witness of mass exactly half is one of the pairs in the table or a triple with every pair dense. Same-support unequal triples at half give just a relation $x_i=\pm x_j$. Two triples with discordant signs on an overlap of two use at most four bits. The two other pairs use six. For a triple of tests, a five-term test with two contained triples gives half on five bits. In the all-triple case take $123,124$ as before with a third missing a core member. To attain half the third must succeed automatically on the slice
$$
 x_1=x_2=1,\quad x_3=x_4=-1 .
$$
It can use at most one fresh bit. A failure on that slice costs at least a quarter of the slice, since a signed triple fails exactly when all its terms agree. Thus a lower mass here is at most $1/2-1/32=15/32$. This proves the support reduction including the gap. Any family of mass exactly half with full-rank domain has the same domain as its half witness, since enlarging it cannot add points.

**Four bits.** The full-rank half domains are exactly the 58 independent four-subsets of the eight projective sign rows. To count these, a dependent four-subset has rank three by projection to independent coordinates. It saturates the three-coordinate cube. The remaining coordinate is a linear form taking signs on the whole cube, hence a signed copy of one of the other coordinates. This gives precisely $2\binom42=12$ distinct dependent subsets. Every independent four-subset admits all eight projective signs as test values on its basis. These tests have no other common row since a linear combination of all sign assignments taking only sign values must select a single signed coordinate. The core of $M$ is therefore the whole rank-four projective sign cube. Its polynomial is
$$
 P=58+56u+28u^2+8u^3+u^4.
$$
Every five-subset spans by the half bound for proper subspaces.

Across all 58 domains on a fixed support the number of compatible signed triples counted with multiplicity is $16\cdot12=192$. Each signed triple permits three independent projective restrictions on its three bits with two choices of the fourth bit. To span we use all three restrictions with one duplicated, giving $3\cdot2^2$ choices. The only compatible dense pairs here are stars. Each of the 48 such pairs accepts four ordinary projective rows on $x_1=-x_2$ after signing, plus one exceptional row. We need that exceptional row and any three ordinary rows. This gives 192 dense pairs counted with multiplicity.

**Five bits.** Here are all possibilities up to signed permutations. A minus sign changes just the following bit. Counts are on a fixed set of five labelled coordinates.

| Type | Tests | Count |
|---|---|---:|
| A | $123,124,135$ | 960 |
| B | $123,124,3{-}45$ | 480 |
| C | $123,124,12345$ | 480 |
| D | $123,145,12345$ | 240 |

For a third triple with one fresh bit to succeed automatically on the exceptional slice, the two old terms must cancel there. With one core bit this gives A. With no core bit it gives B. In A choose the central triple in ten ways and assign the two outside labels to replace distinct members in six ways. There are sixteen simultaneous signings modulo reversal. In B choose the common pair in ten ways and its two private bits in three, sign the first four bits in eight ways and choose the sign of the fresh bit in two. C and D have sixteen signings of the five-term test, and respectively thirty and fifteen unordered pairs of contained triples sharing two bits or one bit.

To check that these are the **whole** extra lists, cut on $x_1=-x_2$ in A, B, C and $x_2=-x_3$ in D. On the cut each domain consists of a free sign and three bits subject to a signed triple. This gives six projective rows of rank four and five projective tests on their span. They are the four surviving axes and the signed triple, respectively $135,3{-}45,345,145$. This count uses the three independent projective accepted rows of a triple. The other branch, with the equal bits oriented positively, consists of two rows. In A, B, C these have $x_3=x_4=-1$ and $x_5$ free. In D they have $x_1=-1,\ x_4=-x_5$. The domain has rank five. Lifts of a given test on the cut differ by a multiple of the sum of the two cut coordinates, adding the same constant on both exceptional rows. Three restricted tests take equal values on those rows under the indicated extensions, and two take unequal values. This gives at most $3\cdot2+2=8$ lifts. The five axes and the three displayed tests already attain that count. This proves closure and excludes double counting.

The three fundamental relations have columns in six projective directions, with opposite edges of a tetrahedron doubled. One can check this by taking all pair differences of the following four vectors. Write $e_i$ for the three units and $\mathbf{1}=(1,1,1)$.

| Type | Four vectors | Doubled directions |
|---|---|---|
| A | $0,e_2,e_1+e_2,\mathbf{1}$ | $e_2,e_3$ |
| B | $0,-e_1,e_2,e_3$ | $e_1+e_2,e_3$ |
| C | $0,e_1,e_1+e_3,\mathbf{1}$ | $\mathbf{1},e_3$ |
| D | $0,e_1,e_1+e_3,\mathbf{1}$ | $e_1+e_3,e_2+e_3$ |

There are $28-2=26$ independent pairs and $56-2\cdot6-4\cdot2=36$ independent triples. The second subtraction in the latter count comes from four triangles with one doubled edge each. Hence $P=36+26u+8u^2+u^3$.

**Six bits.** There are two families, $123,12456$ and $12345,12346$. Their multiplicities on six coordinates are $15\cdot4\cdot32=1920$ and $15\cdot32=480$. For the first cut on $x_1=-x_2$, leaving free $x_1,x_3$ and the signed triple $456$. For the second cut on $x_1+x_2+x_3+x_4=0$, leaving $x_5,x_6$ free. Both cuts have twelve projective rows of rank five and six compatible tests on their span. In the second case the balanced four signs give three independent projective points and four tests, the four axes. In the first case the four exceptional rows have $x_1=x_2=1,\ x_3=-1$, with sum of the last three signs $-1$ or $-3$. Only $x_1,x_3$ are constant there among the six tests on the cut. In the second the exceptional rows have first-four sum $2$ and $x_5=x_6=-1$. Only $x_5,x_6$ are constant there. The same lift bound is now $2\cdot2+4=8$, attained by the axes and the two displayed extras. Both domains retain rank six after deletion of **any** one projective point. Indeed the cut consists of three independent projective patterns with two free signs each. After losing one point, a complete pattern still spans both free directions by differences and all three patterns remain represented. At least one exceptional point remains off the cut. The deletion columns have parallel classes $2,2,4$ in dimension two, so $P=20+8u+u^2$.

## Boundary weights

For each of the full-rank cylinders $H$ just classified let $G_H$ use all compatible tests and let $J_H$ sum the differences of all compatible dense subfamilies. The following incidence table includes the empty family in the first column of counts. It follows immediately from the closed lists and the four-bit incidences above. Counts are summed over $H$ on one fixed support. The last three columns refer to dense pairs.

| Bits | Empty | Triple | Five | Star | Triples meeting once | Contained triple and five |
|---|---:|---:|---:|---:|---:|---:|
| 4 | 58 | 192 | 0 | 192 | 0 | 0 |
| 5 | 2160 | 5760 | 720 | 2880 | 2160 | 1440 |
| 6 | 2400 | 1920 | 2880 | 0 | 0 | 0 |

All other nonempty dense subfamilies have zero incidences here. In table order the differences are
$$
 (r,r),\quad \frac{(-r-1,1-3r)}4,\quad
 \frac{(-r-1,1-5r)}6,\quad
 \frac{(r+2,7r-4)}{12},\quad
 \frac{(3r+5,17r-11)}{30},\quad
 \frac{(r+5,39r-17)}{60}.
$$
For the three rows the respective $G_H$ are
$$
 \frac{(23r-20,r+4)}{58},\qquad
 \frac{(17r-13,r+3)}{36},\qquad
 \frac{(13r-6,r+2)}{20}.
$$
Subtract the incidence table times the differences from the domain counts times $G_H$. This gives precisely the three binomial coefficients' vector factors in $2r\,c_{1/2}$.

One more contribution is essential. A deficient sample lying on a signed pair hyperplane $H=\{x_i=\pm x_j\}$ has $G_H=0$. On the whole hyperplane the only dense tests are triples using that pair with cancelling signs and either sign of a private bit. Other tests would restrict to a linear form outside the signed axes of the quotient cube. The dense families choose at most one triple on each private bit. Thus
$$
 J_H=\sum_{t=0}^m\binom mt2^t\Delta_t^*
   =(1,(-1)^m)\qquad(m\ge1).
$$
For example, integrate $(1-x)^m$ and $2(1-2x)^m$ on $[0,1]$ in the two sums with denominator $t+1$. For $m=0$ the value is $(2,2)$. There are $r(r-1)$ hyperplanes. These are all deficient half domains. Indeed projection of a hyperplane meeting half the cube onto independent coordinates saturates the smaller cube, so the last coordinate is a signed copy. This accounts for the parity term and the exception $d=1$.

Each correction at half is multiplied by $2^{-N}/r$, accounting for $2r$ in the displayed formula. A signed nine-term test has mass $63/128$, and across a fixed support there are $256$ signings. Its domain spans by the pair-hyperplane bound below. The overlap table, the short-witness argument and the half-domain intersection bound below exclude any other extra compatible on the whole domain. Hence $G_H-J_H=(-r-1,1-9r)/10$, as for any single circuit of size ten, proving the coefficient at $63/128$.

At fixed rank the calculation refines to each richness by setting $G(T)=0$ unless $|T|=t$ throughout the differences. For a pair hyperplane the restricted $J_H$ then becomes
$$
 (-1)^{m-t}2^t\binom mt G_t^*
$$
for $0\le t\le m$, zero otherwise, by binomial inversion. This restriction can give large signed terms as $d$ grows. The positive formula below handles that regime directly.

## Uniform error and all closures above the new cutoff

Write $\eta=15/32$. The following details justify the precision simultaneously for all the ranks claimed.

**Long supports.** A point mass for a real signed sum on $k$ nonzero coefficients is bounded by $p_k=2^{-k}\binom{k}{\lfloor k/2\rfloor}$. Orient the coefficients positively. A level set is an antichain, and counting it along random increasing maximal chains gives the bound. In particular $p_k=O(k^{-1/2})$, also immediate from the central binomial product or Stirling's formula.

A minimally dependent set of $k\ge3$ sampled columns has rank $k-1$. Choose its support and $k-1$ rows spanning the restricted row space. Conditional on the chosen rows, the other rows obey a relation on all $k$ coefficients. For a visible extra of support $k$ at full rank, choose instead $k$ independent rows on those coordinates and prescribe their output signs. The respective union bounds are
$$
 \binom rk\binom N{k-1}p_k^{N-k+1},\qquad
 \binom rk\binom Nk\,2^k(2p_k)^{N-k}.
$$
Use the second only for $k\ge11$. Each bound is at most $0.46^n$ for sufficiently large $n$, uniformly under $n-d\ge3n/\log n$. To check uniformity consider any subsequence of $k$'s. Bounded $k$ have limiting upper $n$-th root at most $\max(3/8,231/512)$. For $k\to\infty$ pass to a limit of $k/n$. A limit below one gives root zero since the exponent is at least linear and $p_k\to0$. For limit one the two binomials are $\exp(o(n))$, and $N-k\ge3n/\log n$ gives upper log root at most $\log2-3/2<\log(0.46)$. This proves the assertion by subsequences. Summation over $k$ costs $O(n\,0.46^n)=O(\eta^n)$.

**Small intersections.** At full rank the possible extras of support at most ten belong to a fixed list of size $O(r^{10})$. On each support take all invertible square sign matrices of that size and all output sign vectors. A test of mass at most $\eta$ from this list is already an exceptional event if visible. A nonunit test of mass above $\eta$ at full rank has the four-bit half domain described above. Unit tests above $\eta$ are on the overlap list. The probability of seeing a family of at most three of the dense tests with joint mass at most $\eta$ is $O(r^{21}\eta^N)$.

For each full-rank or deficient half domain $H$, any further test failing somewhere on $H$ has intersection mass at most $\eta$. This statement also holds with a further signed pair equality instead of a test. Here is the gap argument.

* With two or more new bits the conditional mass is at most $3/4$. On a two-bit square a form with both coefficients nonzero cannot take sign values at all four corners. The pair equality gives a single target, with an even smaller bound.
* With at most six bits in total the projective mass step is at least $1/32$.
* The sole remaining case uses a six-bit $H$ and one new bit. A nonunit fresh coefficient permits at most one endpoint per edge. A unit fresh coefficient requires the old part of the form to vanish to admit both endpoints. A nonzero old part is nonzero on at least two of the sixteen projective rows, by the deletion property proved above. The loss is therefore at least two of the 64 projective rows of the seven-bit cube. An equality involving a fresh bit immediately loses at least half of $H$.

Distinct half domains thus meet in mass at most $\eta$ by taking a defining test or pair equality of one that fails somewhere on the other. The signed nine-term domain meets a signed pair hyperplane in mass at most $3/8$, since at least two of its bits are free there. Any proper linear subspace meeting that domain in full would have cube mass above $\eta$, and a linear equality with three or more nonzero coefficients has mass at most $3/8$ by the antichain argument. This proves full rank. Its intersection with a distinct signed extra has mass at most $\eta$ by the signed table or the singleton bound. A nonunit test visible at full rank has already been covered by the small singleton case or the four-bit domains. Thus simultaneous visibility in any conflicting case costs at most $\eta^N$ per choice from the short lists.

Combine these estimates into an exceptional event of probability $O(r^{21}\eta^n)$. In counting choices, there are $O(r^6)$ half domains, $O(r^9)$ nine-term domains and $O(r^{10})$ tests in the short list, in addition to the triples of dense tests. On deficient samples only the dense tests and the specified cylinders need checking. There is no finite-list assumption on arbitrary extra forms at deficient rank.

**Pointwise control.** The dense difference sum satisfies $\|J/r\|_\infty=O(r^7)$ even on deficient samples. The non-star contributions and the singletons have this bound by the table. For the stars fix a core pair and its relative sign. If the pair sum is nonzero on some sampled row, each visible private bit has one possible sign. Otherwise every private bit permits both signs. With $l$ visible bits and $a=1$ or $2$ possible signs, complete the star sum by temporarily including $t=0,1$. The full sum
$$
 \sum_{t=0}^{l}\binom lt a^t\Delta_t^*/r
$$
is bounded by an absolute constant. In the formula for $\Delta_t^*$ the sums reduce to $(1-a/2)^l$ and integrals of $(1-ax/2)^l$, $(1-ax)^l$ on $[0,1]$, all bounded by one in absolute value. Removing the two temporary terms costs $O(r)$ per signed core. This avoids an exponential absolute-value estimate in the near-linear rank range.

For a cylinder $H$ let $I_H$ indicate that all $N$ rows belong to it. Form the residual
$$
 \frac1r\left(G-J-\sum_H I_H(G_H-J_H)\right),
$$
where $H$ runs over the half and nine-term domains. Outside the exceptional event it is zero. Indeed a deficient sample then lies in a unique pair hyperplane, with the same dense tests as the whole hyperplane. At full rank either all visible tests form a dense family or the witness argument gives one of the listed cylinders. In the latter case no incompatible test occurs, so the observed closure is exactly that cylinder's list. The pointwise residual is $O(r^9)$ since each normalized cylinder correction is bounded and there are $O(r^9)$ cylinders. Taking expectations proves the claimed $O(r^{30}\eta^n)$ bound.

For the ratio, subtract the empty term and the observed triple singleton differences from $J/r$. The remainder vanishes unless a five- or seven-term test or two distinct dense tests occur, an event of probability $O(r^{14}(5/8)^N)$. Thus
$$
 W=(1,1)+c_{3/4}(3/4)^n+O(r^{21}(5/8)^n).
$$
The correction is uniformly small. In expanding the reciprocal denominator, the only second-order product above $\eta$ is the square of $3/4$. The next product $ (3/4)(5/8)=\eta$ costs $O(r^{24}\eta^n)$. Higher powers and products of two remainders are absorbed in the stated error, since their bases are strictly smaller and $r\le n+1$.

## A direct distribution formula without signed star differences

There is a useful alternative to subset inversion. It gives every richness, including growing richness, with uniform additive error. The following quantities approximate **probabilities in the ordered sign-basis sample**. The common additive error $O(r^{30}\eta^n)$ applies to the whole vector, including the rank-failure entry. To obtain $W$ multiply each full-rank class by its $G/r$, or use the corresponding sum over the desired marks divided by $rP(0)$. Put $C_i=\binom ri,\ h=2^{-N},\ z=(9/16)^N,\ K=r(r-1)$.

* Rank failure has leading mass $Kh$. The four-, five- and six-bit half classes have respective masses $58C_4h,\ 2160C_5h,\ 2400C_6h$.
* The dense non-star pairs have masses
$$
 D=160C_6 z,\qquad O=240C_5 z-2160C_5h,\qquad
 C=160C_5 z-1440C_5h
$$
for disjoint triples, triples overlapping once and the triple in a five-term test.
* For $2\le t\le m$ the full star class has mass
$$
 A_t=K\,2^{-N}\binom mt\sum_{j=1}^N\binom Nj
    (2^{1-j})^t(1-2^{1-j})^{m-t}
    -\mathbf{1}_{t=2}(192C_4+2880C_5)h .
$$
Use $0^0=1$ and $A_t=0$ outside this range.
* Write $T_s=2^{s-1}\binom rs\left(2^{1-s}\binom{s}{(s-1)/2}\right)^N$ for the expected number of visible signed singletons of length $s$. The probabilities of exactly one extra of lengths $7,9$ are $T_7,T_9$. For lengths $3,5$ they are
$$
\begin{aligned}
 T_3^\circ&=T_3-\sum_{t=2}^m t A_t-2D-2O-C\\
 &\hspace{16mm}-(192C_4+5760C_5+1920C_6+2mK)h,\\
 T_5^\circ&=T_5-C-(720C_5+2880C_6)h .
\end{aligned}
$$
* The probability of no extras at full rank is the balance to one after removing all the above masses, including rank failure.

The total absolute error in the entire probability vector, including the mass of all omitted closures, is $O(r^{30}\eta^n)$. This also proves the fixed-$d$ coefficients by expanding the powers in $A_t$.

Here is a pointwise proof. Replace each displayed expectation by its corresponding count of visible candidates in the sample. For subtractions involving half domains, count actual incidences in each visible domain, using the incidence table only after taking expectations. For each of the $K$ signed cores, let $j$ be the number of rows where its pair sum is nonzero. Given $j>0$, a private bit can support a visible triple with probability $2^{1-j}$, independently for the $m$ possible private bits. Its sign is forced by the first such row. A star with two or more private bits has a unique core. Under pair deficiency the relevant core has $j=0$ and no other core admits two distinct private bits on the whole pair hyperplane. At half the spurious visible stars have exactly two private bits and their total incidence is the star column of the table. Hence the displayed $A_t$ result from counting the cores with exactly $t$ visible private bits and removing those spurious incidences. The corrections to $O,C$ are precisely the last two columns of the table. The singleton subtractions remove the known counts on every larger closure, including $2m$ visible triples on each deficient pair hyperplane.

Off the exceptional event the resulting vector is exactly the indicator of the observed class. On the exceptional event its sum of absolute entries is $O(r^9)$ since the total over all core counts is at most $K$, even before restricting to a fixed $t$, and the remaining counts use the short lists. This proves the bound. No estimate on absolute sums of a long alternating binomial transform is needed.

## Graphic local matroids and the first obstruction

For every dense class, and also the nine-term, five-bit and six-bit boundary classes, $M$ is graphic. Unused axes are bridges. A singleton gives a cycle and disjoint triples give separate cycles. The two non-star overlapping pairs and the six-bit case are graphs with two endpoints joined by three internally disjoint paths of lengths $1,3,3$ or $2,2,4$. Indeed the relation space is generated by differences of path sums, with the three stated classes of parallel columns. A star gives $t+1$ paths of length two, namely $K_{2,t+1}$, by the same path-sum relations. In the five-bit case subdivide two opposite edges of a tetrahedron once each. Its four oriented face cycles have sum zero and any three are independent, as seen by an edge incident with the omitted face and each of the others. They generate the cycle space of dimension three. Their columns are the differences of the four face directions with opposite pairs doubled, precisely the relation representation above after an invertible change of basis and column scalings. This also proves the graphic assertion directly.

In contrast the four-bit class is non-binary after every marking. Contracting a point in its rank-four projective sign cube gives the seven nonzero binary vectors of rank three over the reals. In a representation over the two-element field the three pair sums of the basis must be the corresponding binary sums by their circuits with the basis. They would then be dependent, whereas their real determinant has absolute value two. Contracting a bridge instead retains the whole cube, with that same non-binary minor. Binary representability is preserved by quotienting a representation at a nonloop. Graphic matroids are binary by the ordinary graph incidence representation, since forests are independent and cycles dependent over the two-element field.

Consequently, for either restriction to **non-graphic** or to **non-binary** local matroids, the normalized pair is
$$
 \boxed{\displaystyle
 \frac{\binom r4}{2r}(23r-20,r+4)\,2^{-n}
 +O\!\left(r^{30}\eta^n\right).}
$$
The same leading term and error apply after dividing the two entries by their respective totals in $W$. This shows that the graphic conclusion for the strict dense range reaches its actual threshold. In particular the first obstruction has exactly $d+4$ normals. The two restrictions need not be identified outside the controlled classes.

## The law of a rich flat

A $t$-star has $m-t$ bridge edges and $2(t+1)$ other edges. Contracting one of the latter gives a book of $t$ triangles with a common edge, together with the bridges. Contracting a bridge retains $K_{2,t+1}$ and $m-t-1$ bridges. For a connected graphic representation the characteristic polynomial of the matroid counts proper colorings divided by the number of colors, by inclusion-exclusion on equalities across edges. Attaching each bridge contributes one factor $x-1$. Thus the two marked characteristic polynomials and Möbius weights are

| Mark | Characteristic polynomial | Weight |
|---|---|---:|
| On a length-two path | $(x-1)^{d-t}(x-2)^t$ | $2^t$ |
| A bridge, if present | $(x-1)^{d-t-1}((x-1)^t+(x-2)^{t+1})$ | $2^{t+1}-1$ |

For the second row separate equal and unequal hub colors. The parenthesized sum has no integer zero. Equality would force consecutive integers to have equal nonzero absolute powers and hence both absolute values one. These two alternatives therefore distinguish complete splitting over the integers.

At fixed $d$, conditional on exactly or at least $d+t$ normals for $1\le t\le m$, the corresponding limiting probabilities for a uniformly chosen flat are
$$
 \frac{2(t+1)}{r+t},\qquad \frac{m-t}{r+t}
$$
with exponentially small error. For a Möbius-weighted choice reweight by the last column of the table. This follows by retaining the indicated marks in the leading star contribution. In particular for all flats the leading normalized pair with local characteristic polynomial failing to split into linear integer factors is
$$
 \frac{d(d-1)(d-2)}{8}(3,1)(3/4)^n
 +O\!\left(r^{21}(5/8)^n\right).
$$
Indeed only a bridge mark of a single triple contributes at $3/4$.

**Growing richness.** For $3\le t\le m$ put
$$
 U_t=d\binom mt2^{-n}\sum_{j=1}^N\binom Nj
             2^{-tj}(1-2^{1-j})^{m-t},\qquad
 V_t=\frac{m-t}{2(t+1)}U_t .
$$
The normalized pair for exactly $d+t$ incident hyperplanes is
$$
\begin{aligned}
 W_t={}&(2^t,1)U_t+(2^{t+1}-1,1)V_t\\
 &+\frac{2^{-n}}{2r}\left[
  \mathbf{1}_{t=4}\binom r4(23r-20,r+4)
  +\mathbf{1}_{t=3}60\binom r5(17r-13,r+3)\right]
  +O\!\left(r^{30}\eta^n\right).
\end{aligned}
$$
The two main terms are the contributions of the two mark types. This follows from $A_t$ by multiplying by the respective mark counts over $r2^t(t+1)$. The two other terms use $G_H$ at the indicated richness. For $t\ge5$ there are no such other terms. In the range $d=o(n)$ the exact-richness mark law above therefore holds **uniformly for all $1\le t\le m$** with exponentially small additive error in the conditional probabilities. For $t\ge5$ the $j=2$ term already gives
$$
 U_t\ge d\binom N2\,2^{-n-m-t}=2^{-n+o(n)}.
$$
For $t=1,2,3,4$ the fixed-$t$ gap to the next family rate suffices uniformly, using the direct distribution above. In particular for fixed $t\ge2$ the factor $(1-2^{1-j})^{m-t}$ can be replaced by one at a cost bounded after extracting the prefactor by $2m(1+2^{-t-1})^N$. For $t=1$ the probability of two visible dense tests is $O(r^{14}(5/8)^N)$. For **at least** a growing $t$ one must sum the law over the higher richnesses. The fixed-$d$ tail statement alone would not justify the exact-richness conditional law for such tails.

**A crossover at $t=m=d-1$.** For $d\ge6$,
$$
 W_m=d(2^m,1)2^{-n}\left((1+2^{-m})^{n+1}-1\right)
       +O\!\left(r^{30}\eta^n\right).
$$
The same holds for at least $2d-1$ incident hyperplanes. The subtraction of one removes the entirely deficient core. When $d=o(n)$ and $n2^{-m}\to0$ this becomes asymptotic entrywise to
$$
 d(n+1)(1,2^{-m})\,2^{-n}.
$$
Using just the fixed-$d$ highest-rate term would miss the cancellation in that regime.

The core has a direct interpretation in the binary span. For $t=m\ge5$ let $Y$ have the $\operatorname{Binomial}(N,1/(2^m+1))$ law conditioned on $Y>0$. In a uniformly chosen flat of this richness with $d=o(n)$, all but an exponentially small fraction have the book matroid. Its central edge is intrinsic as the common element of the triangle circuits. The support size of this binary normal has, up to exponentially small total variation error, the following law. Given $Y=j$, take $j$ with probability $(N-j)/N$ and $N-j$ with probability $j/N$.

To see this, orient every length-two path so that its two sign forms sum to the same core sum. The two signs on each path coincide on the $j$ exceptional rows and are opposite elsewhere. Under a mark on either edge, the partner becomes the common edge of the book. Its binary coordinate is one precisely when this equality status changes from that of the initial row. The $j$-summands in $U_m$ give the stated conditioned binomial law, and row permutation symmetry selects the initial row uniformly. The exceptional-event proof applies to any restriction on the resulting support since the star counts and mark counts only decrease. In particular when $n2^{-m}\to0$ the central binary normal is a coordinate vector with probability tending to one. When $n2^{-m}\to\tau\in(0,\infty)$ its support size tends to a Poisson variable of mean $\tau$ conditioned to be positive, by the elementary binomial limit.

Equivalently, for $1\le s\le n$ the normalized **unweighted** contribution with book center of support $s$ at $t=m$ is, up to the same additive error,
$$
 d\,2^{-dn}\binom ns
       \left(2^{m(s-1)}+2^{m(n-s)}\right).
$$
The omitted model case $j=N$ has zero center and negligible mass. The two powers have a direct binary interpretation. In a binary triangle the vectors, in some order, consist of two disjoint supports and their union. For one triangle through a fixed center, the leaves either split the center or are an outside set and its union with the center. Both types cannot coexist in a book with no further binary normals, since one proper inside part plus an outside set is a new binary vector. It cannot be an existing leaf because it would then give a triangle on the three leaves avoiding the center, whereas every triangle circuit of a book contains the central edge. With the $m$ triangles ordered, an inside split has $2^s$ labelled choices divided by two for exchanging its parts, while an outside choice has $2^{n-s}$ possibilities. The factor $d$ comes from $d!/m!$. These pattern counts include degeneracies, whose negligible total effect here follows from the sign-sample proof.

## Finite checks and their limits

From the enumeration directory run

    python3 -IBS -Werror checks/whitney_review.py

The retained output is checks/whitney_review.txt. The program uses exact rational arithmetic. It checks the 126 overlap parameters for lengths $3,5,7,9$, enumerates the short half witnesses after the analytical support reduction, computes all compatible tests on each orbit representative by inverting a row basis, and enumerates all subsets of these tiny configurations for the spanning and difference polynomials. The four-, five- and six-bit orbit sizes are respectively $32,24,2$, $960,480,480,240$, and $1920,480$. It checks removal of each individual projective point on the six-bit domains.

The half coefficient agrees with the first-kind data in inputs/upstream/coefficients.txt in ranks one through five. The rank-six comparison against checks/next_joint.txt agrees in **both** kinds separately at each richness for every integer base $31$ through $64$, including the absent base $31$. The aggregated base $32$ also agrees with checks/next_powers.txt. I used the retained census, without rerunning its generation. The direct distribution and closed coefficients agree through $d=24$, and the half differences summed by richness agree with the aggregate formula through $d=49$. The center-support and star binomial sums were checked separately on the short ranges printed by the script. I also reran checks/whitney_general.py without a census directory and confirmed its algebraic comparisons through rank 39. These finite comparisons check the arithmetic independently of the arguments for arbitrary dimensions.

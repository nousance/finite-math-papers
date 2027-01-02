#import "../template/article.typ": *
#let release-file = release-file.with(tag: release)
#let comparison = comparison.with(tag: release)
#show: article.with(
  title: "Sharp group sizes for identifying mixtures with lost labels",
  short: "Mixtures with lost labels",
  category: "Probability",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  version: 2,
  keywords: ("mixture models", "identifiability", "grouped samples", "moment problems", "invariants of finite groups"),
  msc: ("62E10", "44A60", "13A50", "14N07"),
  abstract: [
    A group of $n$ trials shares a random vector of slot probabilities, its type. Counts lose their labels inside fixed blocks of maximum size $b$. For mixtures of at most $h$ types the sharp group sizes are $b(2h-1)$ against each other and $2b h$ against arbitrary laws. A line segment in elementary symmetric coordinates characterises the mixtures needing each size. For a permutation group let $d$ be the size needed to distinguish single types. These formulae with $d$ in place of $b$ hold for every $h$ exactly when the group can rotate and reflect the same $d$ slots. Losing the starting point of a cycle of $m>=3$ slots gives sizes $m h$ and $max(4,m h)$. For any group $G$ permuting $m$ slots, suppose $h$ types are drawn independently from a positive density on the simplex. We locate both ends of the almost-sure range for identification against arbitrary laws to within $2(m-1) abs(G)$ trials. Deviations of order $h^(1 slash (m-1))$ from a median have exponentially small probability. For $h>=2$ and $n>=b(2h-1)$ the minimax expected transport error from $N$ groups has order $N^(-1 slash 2)+n^(-1 slash 2) N^(-1 slash (2b(2h-1)))$. One deterministic algorithm attains this rate without knowing $h$, in time polynomial in $m,N,log(2n)$. For $b,h>=2$, spreading $T$ trials over several group sizes chosen in advance improves on equal sizes, giving optimal order $sqrt(log(2T) slash T)$. Choosing all remaining sizes from a first set of reports gives order $T^(-1 slash 2)$. Lean verifies the block thresholds, a general identification principle, the cyclic thresholds for $m>=4$, the stability exponents and the common-size risk bounds.
  ],
)

= Introduction <intro>
#opening[
  In each round draw one of two loaded three-sided dice at random and throw it several times. Report the three counts without saying which count belongs to which side. If we knew the exact probability of every report, could we recover the dice in use and their chances of being drawn? We count dice that differ only by renaming sides as the same. Nine throws per round always suffice. With eight, two different pairs of dice can give identical report probabilities. With labels, three throws suffice by Vandermeulen and Scott (@previous). Losing the labels triples the required number.
]

Divide $m>=2$ slots into blocks. A _type_ is a vector $p=(p_1,dots,p_m)$ of slot probabilities, up to renaming slots within each block. A _mixture_ is a Borel probability law on types. Each _group_ draws one type from the mixture and makes $n$ independent trials with that type. Each trial lands in slot $i$ with probability $p_i$. The _report_ gives the unordered counts in each block. Groups of size $n$ _tell two mixtures apart_ if the report laws differ.

#theorem(main: true)[
  Let $b$ be the number of slots in the largest block, and let $h>=1$.
  + Groups of size $n$ tell all mixtures of at most $h$ types apart if and only if $n>=b(2h-1)$.
  + Groups of size $n$ tell every mixture with at most $h$ types apart from every other mixture, with finitely many types or not, if and only if $n>=2b h$.
] <main>

#caveats[
  These are worst-case thresholds for exact report probabilities. A particular mixture may need fewer trials (@typical). With finitely many groups, identification alone gives no accuracy guarantee (@risk). We assume that all trials in a group share a type and that the blocks are known.
]

*Which mixtures need all these trials?* For two distinct dice to need nine throws, their probabilities must have the same sum of squares. With this sum fixed the possible products form an interval. Nine throws are then necessary exactly when the two products leave at least one endpoint unused. Against arbitrary competitors twelve are necessary exactly when both endpoints are unused. The mixing weights can be any positive numbers summing to one.

The two sizes in @main follow from labelled results applied to batches of $b$ trials and moment matching in one variable (@previous). The test for a particular mixture requires a converse. For $h>=2$, if identification in either part of @main fails one trial below the threshold, both laws must lie on one line in elementary symmetric coordinates. The proof of @extreme also constructs competitors for prescribed weights.

How does the answer depend on which labels are lost? In all but one row of @cases the same rule applies, with $b$ replaced by the size needed to distinguish individual types. For permutation groups @sharp-groups tests whether this holds for every $h$. If it fails, the savings in both sizes grow linearly in $h$. The exception in the table is a cycle with known direction. Suppose the report gives the three counts in cyclic order without a starting point. Now six throws identify a pair of dice even against arbitrary laws (@triangle). This cannot be deduced by first identifying a single die against arbitrary laws with three throws. That takes four.

#figure(
  table(columns: 3, align: (left, left, left),
    tcell[What is lost], tcell[At most $h$ types], tcell[Any competitor],
    [the labels inside blocks of at most $b$ slots], [$b(2h-1)$], [$2b h$],
    [the labels inside $k$ blocks of $b$ slots, and the names of the blocks], [$b k(2h-1)$], [$2b k h$],
    [the starting point of a cycle of $m>=3$ slots], [$m h$], [$max(4,m h)$],
    [the starting point and the direction of a cycle of $m>=3$ slots], [$m(2h-1)$], [$2m h$],
    [the order and the signs of $b$ numbers], [$2b(2h-1)$], [$4b h$],
    [the position of $k$ vectors in space, up to rotation and reflection], [$4h-2$], [$4h$],
  ),
  caption: [Exact sizes for some kinds of lost information. In the last two lines a report of size $n$ shows the means of all invariant polynomials of degree at most $n$. See @reflection, @nameless, @cyclic and @triangle.],
) <cases>

Two further questions keep the block model. How accurately can we recover a mixture? For $h>=2$, $n>=b(2h-1)$ and at most $h$ types on each side, total variation error at most $epsilon<=1$ in report probabilities gives worst-case mean transport cost $W_1$ of order $epsilon+n^(-1 slash 2) epsilon^(1 slash (b(2h-1)))$. The argument after @stable gives sharp bounds for all transport orders. With finitely many groups @risk separates the costs of estimating weights and resolving nearby types, leading to a choice of group sizes under a trial budget (@budget). Using an initial set of reports to choose later group sizes can save a logarithmic factor in the trial budget. The optimal rates are attainable in polynomial time. Already at $n=b(2h-1)$ we can recover the types and weights symbolically from a table of exact report probabilities (@exact-fit).

How much can the worst case overstate the threshold in Part 2? For $h$ independent random types with a positive density in one block of fixed size $b>=2$, the threshold grows as $h^(1 slash (b-1))$ (@constants). For any permutation group each endpoint estimate in @constants is attained to within the stated error with positive probability. If we independently redraw $d$ of the $h$ types, the threshold changes by at most $O(d^(1 slash (m-1)))$ almost surely. This gives concentration around a median (@fluctuations). For three unlabelled slots the threshold is almost surely $6$, $8$ and $9$ for one, two and three types (@three). For four types it is $10$ or $12$, never $11$ (@four). For five types it is almost surely $11$ or $12$, according to whether a polynomial keeps one sign on the set of feasible types or takes both signs there (@five). For six or seven types the corresponding test on a cubic gives $13$ or $14$ and $14$ or $15$, respectively (@six-seven).

== Previous work <previous>
*Reports with labels.* For $b=1$, Vandermeulen and Scott #cited("VS")[Theorems 4.1–4.4, Corollaries 7.1 and 7.2] proved the thresholds $2h-1$ and $2h$ for arbitrary component laws, the second against finite mixtures. For Polish observation spaces Newman #cited("Newm")[Corollary A.5 and Lemma A.6] extends the second to arbitrary mixing laws. Smaller groups suffice under partial linear independence #cited("VSa")[preprint, Theorems 4.1–4.4].

With finitely many possible reports one can pass directly from finite competitors to arbitrary laws. If a competitor puts mass outside the target support, apply Bayer and Teichmann #cited("BT")[Corollary 2] to the report probabilities and the indicator of the complement of that support. The resulting finite mixture still puts mass outside and gives the same reports.

To obtain the upper bounds in @main, randomly split $b t$ trials into $t$ batches of size $b$. The joint law of their reports given the counts is unchanged by relabelling within blocks. Conditional on the type these reports are independent and their common law determines the type (@reports and the proof of @main).

For one block, deleting zero counts gives the integer partition in Kingman’s paintbox model with finitely many colours #cited("Kin")[§1]. Dalla Pria, Ruggiero and Spanò #cited("DRS")[preprint v4, Proposition 2, p. 8 and proof of Proposition 4, p. 31] obtain the joint law of two such batches by a hypergeometric split of the combined partition. Iterating gives the one-block split above. Kingman’s representation uses the laws for all sample sizes. Our question is how much one size can determine.

For binomial mixtures of order at most $h$, Vandermeulen and Scott #cited("VS")[pp. 6 and 25] credit Teicher #cited("Tei") with proving that $2h-1$ trials suffice. For multinomial mixtures they cite Kim and an alternative proof by Elmore and Wang. A mixture with $h$ distinct binomial parameters strictly between $0$ and $1$ is determined among all mixtures exactly when there are at least $2h$ trials. Zhang #cited("ZhaZ")[pp. 11–12 and Theorem 2.3] proves a more general result and credits this case to Lindsay's 1995 book. For finite outcome sets Rabani, Schulman and Swamy #cited("RSS")[preprint, Theorems 4.1 and 6.1] give an algorithm using groups of at most $2h-1$ trials and show that $2h-2$ can fail.

*Orbit recovery.* For $h=1$ the first threshold is the least degree at which invariant polynomials separate orbits in the simplex (compare Kohls and Kraft #cited("KK")[Definition 2]). An unordered list of $b$ numbers is determined by its first $b$ elementary symmetric polynomials, and fewer can fail. Bandeira et al. #cited("BBK") study noisy signals transformed by an unknown group element. They treat lists in §4.1, rotations in §4.2 and cyclic shifts in Remark 3.41, where degree $m$ is needed. Hordan et al. #cited("HDPD")[Proposition 3] obtain lower bounds from a rotation in the group. Mallik #cited("Mal")[Proposition 3.1] expresses invariant moments of finite mixtures as averages of component moments. For nameless blocks, polarising the elementary symmetric functions also gives the upper bound $b k$ at $h=1$ (Draisma, Kemper and Wehlau #cited("DKW")[Corollary 3.7] and #cited("KK")[Lemma 2]).

*Generic mixtures of signals.* How many signals can moments through degree three identify? For cyclic shifts Bandeira et al. #cited("BBK")[§4.4.2] give Conjecture 4.9 and computer checks. The preprint #cited("Sci")[Theorems 1–3 and 6] reports the leading term $m slash (6c)$ for length $m>=3$ under a uniformly random element of the cyclic ($c=1$) or dihedral ($c=2$) group. For any fixed positive weights and $h$ generic real signals the second and third moments determine their orbits and weights among mixtures of $h$ signals if $h<=m slash (6c)-64 sqrt(m)$ or $m>=60 ceil(c h slash 2)+240$. If $h>m slash (6c)+4$, even the first three moments and known weights leave infinitely many possibilities.

These sufficient conditions give recovery among $h$-type mixtures from three trials for almost every choice of types and weights _together_. For types represented by $x_i$ with weights $w_i$, put $y_i=w_i^(1 slash 3) x_i$. The report law gives the group average of $sum_i y_i^(⊗3)$ by @reports. From this average the argument of #cited("Sci")[§§2.2 and 4.8] recovers generic $y_i$ up to the symmetries and cube roots of unity. Positivity rules out the nonreal roots. To see why genericity suffices, allow a common scale $a>0$. The vectors $a y_i$ parametrise all positive signal tuples. The inverse is smooth since the coordinate sums recover the scale and, after cubing and normalising, the weights. Ambiguity is unchanged by common scaling.

The obstruction transfers too. For $h>m slash (6c)+4$ there are at most $m^2 slash (6c)+m slash 2+1<h(m-1)$ independent cubic entries by #cited("Sci")[§2.3]. Even at fixed weights the $h$ types have $h(m-1)$ free coordinates. Thus at generic interior points the constant rank theorem gives a positive-dimensional fibre. Our thresholds in @cyclic, @triangle and @nameless concern _every_ choice of types and weights and include comparison with arbitrary laws.

For odd $m$, Bandeira, Niles-Weed and Rigollet #cited("BNR")[preprint, Proposition B.2] vary the phase of a single harmonic as in @curve to match the moments of uniform cyclic shifts through order $m-1$. For $m>=4$, Sharon and Xu #cited("SX")[Theorem 17 and Appendix D.3] match these moments under uniform shifts and reflections, although only one of their two signals has reflection symmetry.

*Lower bounds.* For $h=1$ and $b>=2$ the failure of $2b-1$ trials in Part 2 follows also from Timofte's half-degree principle #cited("Timo")[Corollary 2.1(1), p. 177], see Riener #cited("Rie")[Theorem 1.3] for $b>=3$. To check nonnegativity of a symmetric polynomial of degree at most $2b-1$ in $b$ nonnegative variables, it suffices to test points with at most $b-1$ distinct nonzero entries. A type $p$ with $b$ distinct positive entries must share its reports with some mixture of these test types. Otherwise separation gives a symmetric polynomial of degree at most $2b-1$ negative at $p$ and nonnegative on all test types. Homogenising with powers of $p_1+dots.c+p_b$ contradicts the principle. For reflection groups see Acevedo and Velasco #cited("AV")[Theorem 1.1] and Friedl, Riener and Sanyal #cited("FRS")[Corollary 13].

For all $h$ the lower bounds reduce to the labelled case. Vandermeulen and Scott #cited("VS")[Lemma 6.5] construct matching mixtures on any $t>=3$ distinct points of a segment at size $t-2$. With two slots in one block a report of $n$ trials reveals only the moments of $(p_1-p_2)^2$ up to order $floor(n slash 2)$, and this number ranges over $[0,1]$. For general $b>=2$ vary only the last elementary symmetric polynomial $e_b$ of a largest block. Its values can fill an interval, and its degree limits visible moments to order $floor(n slash b)$. For $h>=2$ take $2h$ or $2h+1$ points on a segment of Bernoulli laws and carry the matching moments to this interval by an affine map.

*A parallel in genetics.* Bhaskar and Song #cited("BhS") study population size histories with at most $K$ constant pieces. The expected frequency spectrum of $n>=2K$ samples determines the history up to a common scale of time and size #cited("BhS")[Corollary 7 and Theorem 11]. With the older of two variants unknown, $n>=2(2K-1)$ suffices #cited("BhS")[Theorem 12]. This has the form $b(2h-1)$ with $b=2$, $h=K$, in a different model.

*Points on a line.* Nagel and Trok #cited("NT")[Theorem 5.3] show that polynomials of degree $n$ take arbitrary values at given points of a projective space if every linear subspace of dimension $l>=1$ contains at most $n l+1$ of the points. See also Li and Liu #cited("LL")[Theorem 1.3 and Corollary 2.2]. Applied to $E$ in @principle this gives the first bound of @lines. For ordinary degree in $E$ it also gives Part 3 for $h>=2$, as does Bastianelli, Cortini and De Poi’s earlier lemma #cited("BCD")[Lemma 2.4].

In Part 2 of @extreme with $h>=2$, squared distance confines any competitor to the affine span of the target. In dimension $l>=2$ García et al. #cited("GHJV")[Theorem 1.2(1)] give uniqueness there at ordinary degree $2(h-l+1)<=2h-2$. Thus a collision forces a line. In the weighted case @extreme forces all lower-weight coordinates to be constant. The full converse in @lines for a general filtration follows also from Li and Liu’s bound on tensor products, as we explain after the proof.

*Endpoints.* On a chord the tests of @extreme follow from Karlin and Studden, Chapter II, as reviewed by Huybrechs #cited("Huy")[Theorems 2.1–2.4 and (10)–(13)]. Counting each endpoint as half a node, fewer than $(d+1) slash 2$ nodes give uniqueness through degree $d$. At $d=2h-2$ an interior moment vector has two principal representations on $h$ nodes, one using the left endpoint and one the right. At $d=2h-1$ they use $h$ interior nodes and $h+1$ nodes including both endpoints. In either case we can choose a principal representation different from the given one. Its nodes are disjoint from the given nodes by interpolation on any $d+1$ points. For $h>=2$ the affine line of root polynomials in Part 1 also follows from Goldman, Salman and Yomdin #cited("GSY")[Theorem 2.3 and Proposition 2.2] since the Hankel matrix is positive definite by Vandermonde interpolation.

*Stability.* For two laws on at most $h$ points each in a fixed bounded interval, errors at most $epsilon$ in the first $2h-1$ moments give a sharp worst-case $W_1$ bound of order $epsilon^(1 slash (2h-1))$ (Wu and Yang #cited("WY")[preprint, Proposition 1 and Remark 1]). Heinrich and Kahn #cited("HK")[Theorem 6.3, (19)] obtain the same exponent from the uniform distance between mixture distribution functions under regularity and strong identifiability assumptions. For one type Ostrowski's root bound gives the exponent $1 slash b$, see Hundrieser, Manole, Litskevich and Munk #cited("HML")[Theorem 10 and Lemma 12].

Let $k=2h-1$ and write $W_k^k$ for the least mean of the $k$-th power of the distance over couplings. For two laws on at most $h$ points each in a compact subset of Euclidean space, Wei, Mukherjee and Nguyen #cited("WMN")[Lemma 3.16, (31)] bound $W_k^k$ by a constant times the largest moment error through degree $k$. For labelled multinomial mixtures the corresponding bound by total variation holds exactly when there are at least $k$ trials #cited("WMN")[Example 5.6, (55)].

This gives a stronger form of Part 1 of @stable. Let $E(p)$ list the elementary symmetric polynomials within the blocks. For $n>=b k$, report laws within $epsilon$ in total variation give moment errors $O(epsilon)$ through degree $k$ for the laws of $E$ (@integrals). Couple these laws using (31). Since $E$ determines the type and $d(p,q)^b<=C abs(E(p)-E(q))$ by @roots, this gives $W_(b k)^(b k)<=C epsilon$.

Both $W_1$ upper bounds in @stable also follow by projection. Apply Wu and Yang #cited("WY")[preprint, Propositions 1 and 2] to unit line projections of $E$, using moments through degree $2h-1$ or $2h$, respectively. For two laws with at most $h$ atoms each, Doss, Wu, Yang and Zhou #cited("DWYZ")[preprint, Lemma 3.1] bound $W_1$ by a constant times the largest projected distance. Even against an arbitrary law, Koide #cited("Koi")[v2, Corollary 3.2 and p. 12 after Lemma 6.2] gives this comparison for every transport order with one constant. In dimension $d$ take $h(d-1)+1$ directions with every $d$ independent. Thus the bounds for the laws of $E$ have orders $epsilon^(1 slash (2h-1))$ and $epsilon^(1 slash (2h))$. Passing back to types by @roots multiplies each exponent by $1 slash b$.

Under regularity conditions Balanov, Bendory and Edidin #cited("BBE")[Proposition 2.5] obtain chi-squared divergence of order $t^(2j)$ at signal amplitude $t$ for a fixed pair first differing in likelihood moments at order $j$. Our bound @shrink tracks group size as two mixtures coalesce.

*Samples and designs.* For fixed $n>=b k$, fitting the moments of $E$ through degree $k$ already gives expected $W_1$ error $O(N^(-1 slash (2b k)))$ from $N$ groups. Indeed @integrals gives bounded statistics for these finitely many moments, so the largest absolute error of their sample means has expectation $O(N^(-1 slash 2))$. Minimise the largest discrepancy over laws with at most $h$ atoms on the image of $E$. By #cited("WMN")[Theorem 3.19(a)] the expected $W_k^k$ there is $O(N^(-1 slash 2))$. Apply @roots. To exploit growing $n$ we change the coordinates before fitting.

Wei and Nguyen #cited("WN")[(21), (23), Theorem 8.6 and Remark 8.7] distinguish the costs of estimating locations and weights from repeated observations. Their inverse bounds are local at a fixed mixing law. Li et al. #cited("LRSS")[preprint, Theorem 6.1] and Fan and Li #cited("FL")[Theorem 6] combine labelled samples of sizes $1,2,2h-1$. Lee and Valiant #cited("LVc")[Table 1 and Appendix A] study estimation of the proportion $p$ of coin biases above a known gap. For error $epsilon$, $p>=epsilon^2$ and constant failure probability they derive a nonadaptive lower bound with a $log(1 slash p)$ factor. For preassigned sizes in @budget the loss is transport of the whole law and the logarithm depends on the total trial budget.

The two-round design for labelled data in #cited("R10") suggests removing this logarithm. In fact it gives a randomised upper bound here. Write $G$ for the within-block permutation group. Label each report uniformly inside its blocks, independently each time. This simulates a labelled mixture on at most $h abs(G)$ vectors, spreading the weight of each type uniformly over its orbit. Passing the estimate back to orbits can only reduce transport distance. We give a direct deterministic construction in @design with running time polynomial even when $abs(G)$ is large.

Lin et al. #cited("LZH")[Theorem 3.6, Appendix D.2.1] bound the cost of choosing between two arms. Liu #cited("YLiu")[§2.3] uses one arm of their construction to study transport error for a population of means with no bound on the number of types. With $T>=2$ observations and no further recruitment limit, Liu #cited("YLiu")[Theorem 1 and Proposition 3] obtains order $(T log T)^(-1 slash 4)$ for equal sizes and $T^(-1 slash 3)$ for preassigned sizes. Even adaptive revisits cannot improve the latter order. Below @budget we adapt this lower bound to exactly $h$ types.

*Computation.* We use the denoised method of moments of Wu and Yang #cited("WY")[preprint, Algorithm 2] on a line. To recover a mixture from projections, Doss et al. #cited("DWYZ")[preprint, §3.2, Algorithm 1] form a Cartesian product of marginal supports. Fan and Li #cited("FL")[Theorem 5] combine one- and two-dimensional projections without a separation assumption. We interpolate quantiles along a curve of directions, using only scalar projections. For the related problem of recovering the uncentred second moment of a positive measure on at most five points in $RR^k$, $k>=4$, Tanzawa #cited("TanP")[Theorem 1.1] shows that $2k$ suitably chosen scalar projections suffice and no smaller family works for every such measure. Each projection gives the entire projected measure. Heinrich and Kahn #cited("HK") (#link("https://arxiv.org/pdf/1507.04313v1#page=12")[preprint, (10)–(11)]) and Wei, Mukherjee and Nguyen #cited("WMN")[§4.1, (40)] select the smallest model fitting the data within a tolerance. In @estimator we compare each fit with all larger fits, following the selection principle of Lepskii #cited("Lep"). The proof accounts for both sample sizes, including the cost of working directly with counts from very long groups.

*Points in general position.* García, Hernández, Junca and Velasco #cited("GHJV")[Theorems 1.2 and 1.3] bound the moment degree determining a positive measure on $k$ general points of a compact set $K subset RR^r$ among all positive measures on $K$. We use their ideas of sums of squares and singular points in @typical. For $abs(G)=1$ their Theorem 1.3 with $K=Delta$ gives both almost-sure bounds in @constants to leading order. In large degrees the maximal rank needed for their lower bound follows from the Alexander–Hirschowitz theorem #cited("Ros")[Theorem 1.1]. We discuss their comment after Remark 3.5 below @constants. The condition $N(d)>=h+b$ in @typical is a weighted version of one used by Blekherman, Iliman and Kubitzke #cited("BIK")[Propositions 1.3 and 1.5]. For $b=2$ the result is classical #cited("GHJV")[Remark 3.1].

For one block with $t>=b$ and $N(t)>=h$ (@random), the $h$ report laws at size $t$ are almost surely linearly independent. Four batches give $s<=4t$ by #cited("VS")[Theorem 4.6] and #cited("Newm")[Lemma A.6]. Newman's method gives $s<=2(t+b)$ (@both). For general permutation groups @constants gives both ends of the range to within an additive constant. Open sets of types witness both estimates.

*Special points.* The nodes in @gauss come from the cubature rule of Berens, Schmid and Xu #cited("BSX") as presented by van Diejen and Emsiz #cited("DE")[Proposition 4.2 and Remark 4.1]. The sum of squares $f_0$ in the proof of @manyzeros is the one that di Dio and Kummer #cited("DK")[Proposition 5.3] use for a full grid.

== Outline
@principle[Section] relates the two thresholds to interpolation. @labels[Section] identifies the functions determined by reports and proves @main and all but the third line of @cases. @cycle[Section] handles that line using the circle.

@stability[Section] bounds the effect of errors and states the finite-sample results proved in @sampling[Appendix] for a common group size and @design[Appendix] for several. @random[Section] returns to exact identification for random types. @both[Appendix] proves @constants and @fluctuations. @five-examples[Appendix] constructs the examples for @five. @limits[Section] lists open questions.

= A general principle <principle>
What matters about a report is which integrals it determines. Let $K$ be a compact metric space with at least two points. Let $A_0 subset.eq A_1 subset.eq A_2 subset.eq dots$ be finite-dimensional linear spaces of continuous real functions on $K$ with $1 in A_0$ and $A_i A_j subset.eq A_(i+j)$. A report of size $n$ on a Borel probability law $mu$ reveals exactly the integrals $integral f dif mu$ for $f in A_n$.

An _atom_ of a finitely supported law is a point of its support. A law with at most $h$ atoms is carried by at most $h$ points. Write $s_1 (h)$ for the least $n$ at which agreement on $A_n$ forces equality of two such laws. Write $s_2 (h)$ for the least $n$ that works when the second law is arbitrary. Thus $s_1 (h)<=s_2 (h)$.

The starting point is $beta=s_1 (1)$, the least $d$ for which $A_d$ separates the points of $K$. Assume $1<=beta<infinity$. Let $1,f_1,dots,f_r$ span $A_beta$, and put $E=(f_1,dots,f_r)$. The map $E:K arrow.r RR^r$ is injective, and the members of $A_beta$ are the affine functions of $E$.

To prove sharpness we will seek points where every report reduces to moments in one variable. We say that a set $C subset.eq K$ is _in line_ if there is $f in A_beta$ such that for every $n$ each member of $A_n$ agrees on $C$ with a polynomial in $f$ of degree at most $n slash beta$. As $A_beta$ separates points, $f$ is then injective on $C$.

Collinearity in $E$ alone need not suffice. On $[0,1]$ let $A_n$ be spanned by $x^(i+3j)$ for $i+2j<=n$, with $i,j$ nonnegative integers. Then $beta=1$ and $E=x$. But four distinct points cannot be in line, since $x^3 in A_2$ agrees with no quadratic in $x$ on all four.

#theorem[
  Let $h>=1$.
  + $s_1 (h)<=beta(2h-1)$ and $s_2 (h)<=2beta h$.
  + If $K$ contains $2h$ points in line, then $s_1 (h)=beta(2h-1)$. If it contains $2h+1$ points in line, then $s_2 (h)=2beta h$.
  + Conversely, if $s_1 (h)=beta(2h-1)$, then $K$ contains $2h$ points in line.
] <lines>
#proof[
  *Part 1. Isolating an atom.* Let $mu$ and $nu$ have at most $h$ atoms and agree on $A_n$ with $n=beta(2h-1)$. Let $Z$ be the set of atoms of $mu$ or $nu$, so $abs(Z)<=2h$, and let $y in Z$. For each other $z in Z$ choose $g_z in A_beta$ with $g_z (y)!=g_z (z)$. The product of the functions $g_z-g_z (z)$ lies in $A_n$ and vanishes on $Z$ except at $y$. So $mu({y})=nu({y})$. Hence $mu=nu$.

  For an arbitrary competitor we must first locate its support. Let $n=2beta h$, let $mu$ have the atoms $x_1,dots,x_k$ with $k<=h$, and let $nu$ be any law that agrees with $mu$ on $A_n$. The function $F=product_(s=1)^k sum_(i=1)^r (f_i-f_i (x_s))^2$ lies in $A_n$, is nonnegative, and vanishes at the points $x_s$ only. As $integral F dif nu=integral F dif mu=0$, the law $nu$ is carried by $x_1,dots,x_k$. So both laws have at most $h$ atoms, and $n>=beta(2h-1)$ gives $mu=nu$.

  *Part 2. Matching moments on a line.* Let $x_1,dots,x_N$ be in line with $f(x_1)<dots.c<f(x_N)$. The weights $w_i=product_(j!=i) 1 slash (f(x_i)-f(x_j))$ satisfy $sum_i w_i q(f(x_i))=0$ for every polynomial $q$ of degree at most $N-2$, by Lagrange interpolation, and their signs alternate. If $n<beta(N-1)$, then every member of $A_n$ is on these points a polynomial in $f$ of degree at most $N-2$. So the points with positive and those with negative weights carry, after scaling, two different laws that agree on $A_n$. For $N=2h$ both have $h$ atoms. For $N=2h+1$ one has $h+1$ and the other $h$.

  *Part 3. Why sharpness forces a line.* More generally, let $N>=2$, $n=beta(N-1)-1$ and suppose $A_n$ fails to interpolate arbitrary values on a set $Z$ of at most $N$ points. Choose $f in A_beta$ injective on $Z$, avoiding the finitely many proper subspaces given by ties between two points. The powers $1,f,dots,f^(N-2)$ belong to $A_n$. By Vandermonde interpolation the failure forces $abs(Z)=N$, and these powers span the restriction of $A_n$ to $Z$.

  Write $g in A_j$ on $Z$ as $q(f)$ with $deg q<N$. If $D=deg q>j slash beta$, then $f^(N-1-D)g in A_n$ since $j+beta(N-1-D)<beta(N-1)$. But it has degree exactly $N-1$ in $f$, outside the span above. Thus $Z$ is in line. Now take $N=2h$. Sharpness gives two different laws with at most $h$ atoms agreeing on $A_n$, so interpolation fails on the union of their supports.
]

*Part 3 from the bound of Li and Liu.* Keep $Z$ and $f$ from the proof. Fix $j$ and put $r=floor(j slash beta)$. If $r>=N-1$, interpolation suffices. Otherwise let $q=N-2-r$ and let $v(x)$ list the values at $x$ of a basis of $A_j$. Form the $N$ tensors $(1,f(x))^(⊗ q) ⊗ v(x)$ for $x in Z$, omitting the first factor for $q=0$. The coordinates lie in $A_n$ since $q beta+j<=n$, so failure of interpolation gives dependence. Since $A_j$ contains $1,f,dots,f^r$, the coordinates span the powers of $f$ through $q+r=N-2$. Thus any $N-1$ tensors are independent. If the $v(x)$ span a space of dimension $l$, Li and Liu #cited("LL")[Theorem 2.5] give $N>=2+q+(l-1)$, so $l<=r+1$. Thus $1,f,dots,f^r$ already span the restriction of $A_j$ to $Z$.

For polynomial reports a segment varying only the highest-weight coordinates will do.

#proposition[
  Let $g=(g_1,dots,g_r):K arrow.r RR^r$ be injective and continuous, give $g_i$ a whole number $d_i>=1$ as its weight, and let $D$ be the largest weight. Let $A_n$ be spanned by the monomials in $g_1,dots,g_r$ of weight at most $n$. If $g(K)$ contains a nondegenerate segment along which only coordinates of weight $D$ change, then $beta=D$, and for every $h>=1$
  $ s_1 (h)=D(2h-1), quad s_2 (h)=2D h. $
  This holds in particular if $g(K)$ has an interior point.
] <free>
#proof[
  The $g_i$ lie in $A_D$, while $A_(D-1)$ is constant on the segment. Thus $beta=D$. Each monomial of weight at most $n$ has at most $n slash D$ factors of weight $D$, so on the segment its degree in the parameter is at most $n slash D$. The parameter is affine in a varying $g_i$. Hence the segment is in line and @lines applies. From an interior point we can vary one coordinate of weight $D$ alone.
]

== Which mixtures need the full size?
Identify $K$ with its image in the coordinates of @free. Fixing all coordinates of weight less than $D$ gives a _fibre_. For ordinary degree there is just one fibre. A _chord_ is the full intersection of a fibre with a straight line, provided this is a nondegenerate segment.

#theorem[
  Suppose every fibre is convex. Let $mu$ have exactly $h$ atoms, with support $S$.
  + At size $D(2h-1)-1$, a different law with at most $h$ atoms agrees with $mu$ if and only if $S$ lies on a chord and misses at least one of its endpoints.
  + At size $2D h-1$, a different law agrees with $mu$ if and only if $S$ lies on a chord and misses both endpoints.

  In either case one can take a competitor disjoint from $S$, with $h$ atoms in Part 1 and $h+1$ in Part 2. For $h>=2$ every competitor at the indicated size in its class lies on the same chord as $S$.
] <extreme>
#proof[
  *Why a chord is necessary.* Let $nu!=mu$ be a competitor. Part 1 forces $D(2h-1)<=s_1 (h)<=beta(2h-1)$, hence $beta=D$. By the proof of Part 3 of @lines the supports are disjoint and give $2h$ points in line. Each $g_i$ is affine in the line parameter, constant for $d_i<D$. Convexity gives the chord.

  In Part 2 let $h>=2$. Take any $y$ in the support of $nu$ outside $S$. Such a point exists since on $S$ the weights are determined. Every polynomial of degree at most $h-1$ vanishing on $S$ vanishes at $y$, by integrating its square of weight at most $2D(h-1)$. Hence $y$ lies on every line through two points of $S$. If such a line misses $y$, multiply an affine function vanishing on the line by one for each remaining point, all nonzero at $y$, a contradiction. Thus both supports lie on a single line.

  Let $t$ be a varying coordinate on this line. We know the moments through order $2h-1$. If a coordinate of weight less than $D$ varied, multiplying it by $t^(2h-1)$ would give the moment of order $2h$ as well. This forces equality, by integrating the square of the monic polynomial with roots at the $h$ atoms of $mu$, then interpolating their weights. So the line stays in a single fibre wherever it meets $K$.

  For $h=1$ in Part 2, zero variance fixes all coordinates of weight less than $D$. Split $nu$ at the mean of a varying coordinate. The conditional means lie in the compact convex fibre on opposite sides of the split, with the atom of $mu$, their weighted mean, strictly between them.

  *The endpoints.* This settles necessity in Part 2 for $h=1$. In all other cases both laws lie on the chord, so agreement means matching moments through order $2h-2$ or $2h-1$, respectively (@free). If $S$ contains both endpoints in Part 1 or either in Part 2, put simple zeros there and double zeros at the remaining atoms. The polynomial has one sign on the chord and degree within the available order. Its integral forces $nu$ onto $S$, a contradiction.

  *Prescribing the weights.* Conversely let $p_i>0$ be the masses at $x_1<dots.c<x_h$ on such a chord. Put $P(t)=product_i (t-x_i)$ and take $deg R<h$ with $p_i P'(x_i) R(x_i)=1$.

  In Part 1 take $Q=P-lambda R$ for $lambda!=0$. Its signs alternate at the $x_i$, so it has one root in each gap. The remaining root is to the right for $lambda>0$ and to the left for $lambda<0$, by the signs at infinity. Choose a free end and $abs(lambda)$ small enough to keep this root on the chord. In Part 2 take $Q=(t-a)P-lambda R$ for an interior point $a<x_1$. For small $lambda>0$ the signs at the endpoints and the $x_i$ give one root in each gap and one on either side.

  Whenever the roots lie on the chord, use at each root $u$ of $P Q$ the signed weight $lambda slash (P Q)'(u)$. The weights are $-p_i$ at the $x_i$ and positive at the other roots by alternation. By the interpolation identity in @lines they annihilate polynomials through degree $deg(P Q)-2$, exactly the required order. Thus the positive weights form the desired law.

  Every competitor in Part 1 has this form. Let $Q$ be its monic root polynomial on the common chord. The $2h-1$ independent moment equations on $2h$ weights force $nu-mu$ to have weights $lambda slash (P Q)'(u)$ for some nonzero real $lambda$. Evaluating at the $x_i$ gives $Q=P-lambda R$.
]

= Lost labels <labels>
We apply @lines to the functions that can be read from unordered counts. Let $Delta$ be the simplex of slot probabilities. Suppose a report gives the counts up to a group $G$ of permutations of the $m$ slots. In @main these are all permutations preserving each block. The orbits form a compact metric space $K=Delta slash G$. Let $A_n$ consist of the $G$-invariant polynomials of degree at most $n$ on $K$. They separate orbits for large $n$ since $G$ is finite.

#lemma[
  Two mixtures have the same law of the report for groups of size $n$ if and only if they agree on $A_n$.
] <reports>
#proof[
  Counts $a=(a_1,dots,a_m)$ with sum $n$ have probability $c(a)p^a$, where $c(a)$ is the multinomial coefficient. A report is an orbit of $G$ on such vectors, and $c$ is constant on it. So the probability of a report is a positive constant times the sum of $p^a$ over the orbit. These orbit sums span the $G$-invariant forms of degree $n$. Every invariant polynomial of degree at most $n$ agrees with such a form on $Delta$. Average a polynomial representative over $G$, preserving its restriction to $Delta$. Its homogeneous parts are now invariant. Multiply the part of degree $j$ by $(p_1+dots.c+p_m)^(n-j)=1$ on $Delta$.
]

#proof(of: [@main])[
  For each block $B$ take the elementary symmetric polynomials $e_(B,j)$ in its slot probabilities, with weight $j$ for $1<=j<=abs(B)$. These generate the invariants. Thus $A_n$ is spanned by the monomials of weight at most $n$. The coordinates separate orbits since the coefficients of $product_(i in B)(y+p_i)$ recover the entries of the block up to order.

  On $Delta$ we have $sum_B e_(B,1)=1$, so omit $e_(B_0,1)$ for one block $B_0$. The other $m-1$ functions give the coordinates $g$ of @free with largest weight $b$. For $b=1$ this uses $m>=2$.

  At a vector $p$ with positive entries that are different inside each block, the map that takes $p$ to all $e_(B,j)$ is a local diffeomorphism of $RR^m$, because its derivative has for each block a Vandermonde determinant up to sign. It maps the hyperplane $sum_i p_i=1$ into the hyperplane $sum_B e_(B,1)=1$. So $g(K)$ has an interior point. By @free and @reports the two sizes are $b(2h-1)$ and $2b h$.
]

*Applying @extreme to the blocks.* For $b=1$ the fibre is the simplex. For $b>=2$ fix all elementary symmetric coordinates of weight below $b$. Only products in the largest blocks remain free. Their possible values form a box, since each varies independently over a closed interval, possibly a point.

Indeed, for one such block the polynomial $product_(i in B)(y-p_i)$ is fixed except for its constant term. At $0$ and the $b-1$ ordered zeros of its derivative its values alternate weakly in sign, starting with sign $(-1)^b$, by interlacing with its nonnegative roots. Between any two distinct feasible constants these signs are strict, since changing the constant translates every value equally. Thus there is a positive root in each successive interval, including the last one to infinity. This proves the interval assertion. For the dice of the introduction, fixing $e_2$ fixes $sum_i p_i^2=1-2e_2$, and the chord is the interval of products $e_3$.

For $b>=2$ we can exhibit the segment behind both lower bounds. Among the elementary symmetric coordinates only the product in one largest block varies. Number the slots of the block by $i=0,dots,b-1$, let $0<rho<=1$, and put
#eq[$ p_i (theta)=1/b (1+rho cos(theta+(2pi i)/b)) $] <curve>
there and $0$ in all other slots. An invariant polynomial of degree at most $n$ is on this curve a trigonometric polynomial of degree at most $n$ in $theta$. Replacing $theta$ by $theta+2pi slash b$ or by $-theta$ permutes the slots of the block. So only the functions $cos(b j theta)$ with $b j<=n$ occur, and these are polynomials of degree $j$ in $cos b theta$. The product of the entries is
#eq[$ product_(i=0)^(b-1) p_i (theta)=b^(-b)(-rho)^b 2^(1-b)(T_b (-1 slash rho)-cos b theta), $] <product>
where $T_b$ is the Chebyshev polynomial, because $product_i (u-cos(theta+2pi i slash b))=2^(1-b)(T_b (u)-cos b theta)$. So different values of $cos b theta$ belong to different types.

== Examples
Each pair in @pairs has the same reports below the size in the last column and different ones at that size.

#figure(
  table(columns: 4, align: (left, left, left, right),
    tcell[Labels lost in], tcell[First mixture], tcell[Second mixture], tcell[Size],
    [one block of 3], [$3 slash 14$ at $(1,17,18) slash 36$, \ $11 slash 14$ at $(3,11,22) slash 36$], [$11 slash 14$ at $(2,13,21) slash 36$, \ $3 slash 14$ at $(6,7,23) slash 36$], [9],
    [one block of 3], [$49 slash 187$ at $(1,32,51) slash 84$, \ $138 slash 187$ at $(7,21,56) slash 84$], [$5175 slash 39083$ at $(0,35,49) slash 84$, \ $17150 slash 26741$ at $(5,24,55) slash 84$, \ $6762 slash 29887$ at $(11,16,57) slash 84$], [12],
    [blocks of 2 and 1], [$3 slash 8$ at $(1,5 thin | thin 2) slash 8$, \ $5 slash 8$ at $(3,3 thin | thin 2) slash 8$], [$1 slash 16$ at $(0,6 thin | thin 2) slash 8$, \ $15 slash 16$ at $(2,4 thin | thin 2) slash 8$], [6],
  ),
  caption: [Pairs of mixtures whose reports first differ at the size of @main.],
) <pairs>

Why can eight trials fail? With three unlabelled slots the report probabilities span a space of dimension $10$, the number of partitions of $8$ into at most three parts. The first row of @pairs involves only four types. Even in this ten-dimensional space their four report laws are linearly dependent.

== Other kinds of confusion
#block(breakable: false)[
  #corollary[
    + Let $W$ be a finite group generated by reflections of $RR^d$, let $D$ be the largest degree in a set of basic invariants, and let $K$ be the set of $W$-orbits in a compact $W$-invariant set with an interior point. For the $W$-invariant polynomials of degree at most $n$ as $A_n$, the sizes are $D(2h-1)$ and $2D h$.
    + Let all orthogonal maps of $RR^d$, $d>=1$, act on $k>=1$ vectors, and let $K$ be the set of orbits in a compact invariant set of $k$-tuples with an interior point. For the invariant polynomials of degree at most $n$, the sizes are $4h-2$ and $4h$.
  ] <reflection>
]
#proof[
  *Part 1.* By Chevalley’s theorem #cited("Che") the invariants are polynomials in $d$ algebraically independent homogeneous invariants. Their Jacobian determinant is not identically zero, so the image of $K$ has interior. Finite-group invariants separate orbits. Apply @free.

  *Part 2.* By Weyl’s first fundamental theorem for the orthogonal group #cited("Wey"), as recalled by Villar et al. #cited("VHSYB")[Lemma 1 and discussion, pp. 5–6], the scalar products of the vectors generate the invariants and determine the orbit. They all have degree $2$, so comparing homogeneous parts gives the required spanning by monomials of weight at most $n$. For a nonzero interior tuple $v$, the tuples $s v$ remain interior for $s$ near $1$. Their scalar products are $s^2$ times those of $v$, giving the segment of @free.
]
For the order and the signs of $b$ numbers $W$ is the group of signed permutations, and $D=2b$.

#proposition[
  + Let the slots form $k>=1$ blocks of $b>=1$ slots with $b k>=2$, and let the labels inside the blocks and the names of the blocks be lost. Then the sizes are $b k(2h-1)$ and $2b k h$.
  + Let $m>=3$ slots form a cycle, and let its starting point and its direction be lost. Then the sizes are $m(2h-1)$ and $2m h$.
] <nameless>
#proof[
  Both lower bounds use the same symmetry. With $N=b k$ or $N=m$ slots, number them modulo $N$ so that $G$ contains both $i arrow.r.bar i+1$ and $i arrow.r.bar -i$. In Part 1 take the residue classes modulo $k$ as blocks. In Part 2 use the given cycle. Use the curve @curve with $N$ in place of $b$. By the argument given there, every member of $A_n$ is on the curve a polynomial of degree at most $n slash N$ in $x=cos N theta$, and by @product different $x$ belong to different orbits even under all permutations. So $A_(N-1)$ does not separate orbits, and $beta>=N$. It remains to show $beta<=N$. Then the product of the entries belongs to $A_beta$ and is affine in $x$ by @product, so the curve is in line and @lines applies.

  *Part 1, $beta<=N$.* For the $j$-th block let $E_j=(e_(j,1),dots,e_(j,b))$ be the list of its elementary symmetric polynomials. The coefficients of $product_(j=1)^k (T+lambda_1 e_(j,1)+dots.c+lambda_b e_(j,b))$ as a polynomial in $T,lambda_1,dots,lambda_b$ are invariants of degree at most $b k$. As polynomials factor uniquely, they determine $E_1,dots,E_k$ up to order, and these determine the orbit.

  *Part 2, $beta<=N$.* This is the case of one vector in the following lemma.
]

#lemma[
  Let the dihedral group of order $2k$, $k>=3$, act on $(RR^r)^k$ by rotating and reflecting the $k$ places. Its ring of invariants is generated by invariants of degree at most $k$.
] <dihedral>

This follows from Cziszter and Domokos #cited("CD")[Corollary 5.6, Definition 6.1 and Proposition 6.4]. Over $CC$ the general degree bound is $k+1$, a case they credit to Schmid. At degree $k+1$ an indecomposable sum of a rotation-invariant monomial and its reflection requires one rotation weight zero and $k$ copies of a generator modulo $k$. Here each weight-zero variable is itself invariant, so factors out of the sum. Hu #cited("Hu")[Lemma 2.4(1)] uses this argument on a different representation from polygon deformations. We give a direct proof.

#proof[
  Work over $CC$, since complex invariants in each degree are complex combinations of real ones. Write $x_j in CC^r$ for the vector at place $j$. The coordinates of $sum_j e^(2pi i a j slash k)x_j$ are our variables of weight $a$ modulo $k$. Rotation multiplies these by $e^(2pi i a slash k)$, and reflection exchanges corresponding variables of weights $a$ and $-a$. Write $M^*$ for the reflected monomial. The invariants are spanned by $[M]=M+M^*$ for _balanced_ monomials, those of total weight zero. Modulo sums of products of two positive-degree invariants we will show $[M] equiv 0$ for $deg M>k$.

  Let $A,B,C,D$ be monomials of equal weight, at most one constant. Put $R_B=[A B(C D)^*]$ and define $R_C,R_D$ by permuting $B,C,D$. Since $A B^*$ and $C D^*$ are balanced and nonconstant,
  $ R_C+R_D=[A B^*][C D^*] equiv 0. $
  Thus the three classes are pairwise negatives, hence zero. In particular $[X Y Z] equiv 0$ for nonconstant balanced $X,Y,Z$, by taking $(A,B,C,D)=(X,Y,Z^*,1)$.

  Suppose $M$ is balanced and $[M] equiv.not 0$ with $deg M>k$. No variable in $M$ has weight zero since it would factor out of $[M]$. In any ordering the partial sums of weights before the last, including the empty sum, must repeat. Thus $M=X Y$ with $X,Y$ nonconstant and balanced. Neither splits further into balanced factors. In any ordering of each, the nonempty proper partial sums are therefore distinct and nonzero.

  The two lists are disjoint. Indeed, if $X=X'X''$ and $Y=Y'Y''$ have nonempty proper prefixes $X',Y'$ of equal weight, take $(A,B,C,D)=(X',Y',X''^*,Y''^*)$ above to get $[M]=R_B equiv 0$. The lists have $deg M-2>=k-1$ entries, so $deg M=k+1$ and each nonzero residue occurs once.

  Swapping the first two variables of either factor changes at most its first sum, which must therefore stay fixed. Thus all variables within each factor have the same weight. In the factor whose list contains $1$, this weight generates the group, so balance requires at least $k$ variables. The other factor has at least two, contradicting $deg M=k+1$.
]

== Which groups attain both bounds?
For permutation groups the symmetries in @nameless explain every case of persistent equality in @lines. They need act only on a subset of the slots.

#theorem[
  Let $G$ permute $m$ slots, $beta=s_1 (1)$ and $L=floor(m(m-1) slash beta)$. Suppose there are $beta$ distinct slots $i_j$, indexed modulo $beta$, and $r,s in G$ with
  $ r(i_j)=i_(j+1), quad s(i_j)=i_(-j) quad "for all " j. $
  Then $s_1 (h)=beta(2h-1)$ and $s_2 (h)=2beta h$ for every $h$. Otherwise for every $h$
  $ s_1 (h)<=beta(2h-1)-floor((2h-1) slash L), quad s_2 (h)<=2beta h-2floor(h slash L). $
] <sharp-groups>
#proof[
  *From a cycle to a line.* If $beta=1$ then $G$ is trivial since invariant linear forms read only the totals on slot orbits. Apply @main. Suppose $beta>=2$. Any cycle of length $d>=2$ in a permutation in $G$ gives $beta>=d$. Use @curve on its slots with $b=d$ and zeros elsewhere. Only frequencies divisible by $d$ survive, so all invariants below degree $d$ are constant on infinitely many orbits. With the displayed symmetries and $d=beta$ the orbits are in line as in @nameless. The $beta$-th elementary symmetric polynomial in all slots restricts to @product. Apply @lines.

  *From a long line to a complex orbit.* We show that $L+1$ orbits in line already force the two symmetries. Assume $m>=3$, as both groups on two slots satisfy the condition. Put $D=binom(m,2)$ and let $e$ list the elementary symmetric polynomials in the $m$ variables $x_i$.

  We use Artin’s basis #cited("Art")[§II.G, (3)–(6)] of $CC[x]$ over $CC[e]$, the monomials $b=product_i x_i^(a_i)$ with $0<=a_i<i$. Indeed, adjoining $x_m,dots,x_1$ in turn, each $x_i$ satisfies a monic equation of degree $i$ by dividing $product_j (T-x_j)$ by the factors already known. This gives spanning. At any $m$ distinct real entries the $m!$ monomials must thus interpolate arbitrary values on the $m!$ permutations. This gives independence since such $e$ fill an open set. Averaging over $G$ shows that the $e_i$ and the averages of the $b$ generate the invariants. This gives Göbel’s bound #cited("Goe") on generator degrees, $max(m,D)=D$, so $beta<=D$.

  Let $t$ be the parameter on $L+1$ orbits in line. For a form $P$ of degree $d<=2D$, its average over $G$ agrees there with a polynomial $q_P (t)$ of degree at most $d slash beta$, unique since $L=floor(2D slash beta)$. Apply this to real and imaginary parts separately. Define $c(P)$ as the coefficient of $u^d$ in $q_P (u^beta)$ and extend linearly. It is real for real forms and zero unless $beta$ divides $d$. For an invariant form $F$ of degree $j$ with $j+d<=2D$, averaging and uniqueness give $q_(F P)=q_F q_P$. After substitution the factors have degrees at most $j,d$ respectively, so comparing coefficients of $u^(j+d)$ gives $c(F P)=c(F)c(P)$.

  Extend $c$ linearly to all polynomials by $c(g(e)b)=g(c(e))c(b)$ on the Artin basis, where $c(e)=(c(e_1),dots,c(e_m))$. This agrees through degree $2D$ by homogeneity of the basis expansion and the product rule. For any invariant form $F$ of degree at most $D$, we have $c(F b)=c(F)c(b)$ since $deg b<=D$. Multiplying $b$ by any $g(e)$ preserves this identity by the extension rule. Thus the ideal generated by all such $F-c(F)$ lies in the kernel of $c$ and is proper since $c(1)=1$.

  The Artin monomials span the quotient since $e_i=c(e_i)$ there. A maximal ideal therefore has residue field $CC$, giving $v in CC^m$ with $F(v)=c(F)$ for all these $F$. Homogenising $t in A_beta$ to degree $beta$ with $e_1$ gives $c(F)=1$, so $v!=0$.

  *Finding the reversal.* First we obtain the rotation by Springer’s eigenspace criterion #cited("Spr")[Proposition 3.2(i)]. Put $zeta=e^(2pi i slash beta)$. The vectors $v,zeta^(-1)v$ agree on the invariant generators since $c$ vanishes in degrees not divisible by $beta$. As averaging interpolating polynomials separates disjoint finite orbits, $r v=zeta^(-1)v$ for some $r in G$. Pick $i_0$ with $v_(i_0)!=0$ and put $i_j=r^j (i_0)$. Since $v_(i_j)=zeta^j v_(i_0)$ the cycle length is divisible by $beta$, hence equals $beta$.

  Choose a positive probability vector $p^0$ taking one value on this cycle and a different value on the remaining slots, if any. For small $epsilon>0$ put
  $ p(theta)=p^0+epsilon Re(e^(i theta)v). $
  These are probability vectors as $sum_i v_i=c(e_1)=0$. A real invariant of degree at most $beta$ with degree-$beta$ part $F$ restricts to a constant plus a multiple of $cos(beta theta)$. Indeed $r$ permits only frequencies $0,plus.minus beta$, and the coefficient at $beta$ is $(epsilon slash 2)^beta F(v)$, real by construction.

  Hence $p(theta)$ and $p(-theta)$ belong to one orbit by separation at degree $beta$. Some $s in G$ takes one to the other for infinitely many $theta$ modulo $2pi$. Comparing constant terms shows that $s$ fixes $p^0$, hence preserves the chosen cycle. Comparing coefficients of $e^(i theta)$ gives $v_(s(i_j))=overline(v_(i_j))$, so $s(i_j)=i_(k-j)$ for some $k$. Use $r^(-k)s$ for the required reversal.

  *Saving trials.* Without these symmetries $A_(beta L-1)$ interpolates arbitrary values on any $L+1$ or fewer orbits. Indeed failure would force $L+1$ orbits in line by the proof of Part 3 of @lines with $N=L+1$. To isolate one orbit from $k$ others, group the others in batches of $L$ and a remainder. For each full batch interpolate a function equal to one at the chosen orbit and zero on the batch. Use degree $beta$ separately for each remaining orbit. The product costs at most $beta k-floor(k slash L)$. Use $k<=2h-1$ to recover the masses in the first problem. In the second problem, square the product with $k<=h$ target orbits to exclude each outside point from the competitor's support by continuity. On the target support the unsquared product with at most $h-1$ other orbits recovers each mass.
]

= When the direction of a cycle is known <cycle>
Keep the direction of the $m$ slots on a cycle but lose the starting point. Both sine and cosine survive on @curve. The remaining parameter runs around a circle, so the line argument for @nameless no longer gives the threshold. For the upper bound we use the fact that all vectors in an orbit lie on one sphere.

*An upper bound for any permutation group.* Let $G$ act on the slots and let $mu$ be a mixture of at most $h$ types. Write $X$ for the union of their orbits in $Delta$. Suppose $R(p)=sum_i p_i^2$ takes $r$ distinct values on $X$. For each such $a$ put $X_a={v in X:R(v)=a}$ and $N_a=abs(X_a)$. To identify $mu$ against every other law it suffices to take
$ n=max(4r, max_a (2(r-1)+N_a)). $
In particular, if the largest orbit has size $M$, then $h max(4,M)$ trials suffice. On one sphere squared distance to a fixed point of the sphere is affine. Bendory, Dekel and Feuer #cited("BDF")[(5.8)] use a product of such factors on the unit sphere. Reale #cited("Rea")[Theorem 3 and §7] uses the same construction for orthogonal projectors.
#proof[
  Let $nu$ agree with $mu$ on $A_n$. The invariant $product_a (R-a)^2$ has degree $4r$ and integral zero, so $nu$ is carried by orbits on these $r$ spheres. To select one sphere, let $L_a$ be the polynomial of degree at most $r-1$ equal to one at $a$ and zero at the other values. Consider
  $ L_a (R(p)) product_(v in X_a) (a - chevron.l p,v chevron.r). $
  This is invariant since $G$ permutes $X_a$, and its degree is at most $2(r-1)+N_a$. On the sphere $R=a$ each factor in the product is $norm(p-v)^2 slash 2$. The polynomial is therefore nonnegative on the union of the spheres, and its integral against $mu$ is zero. Thus on this sphere $nu$ is carried by the orbits in $X_a$.

  Repeat for every $a$. To read the mass of one orbit in $X_a$, omit all its factors from the product. The result is a positive constant on that orbit by invariance and zero on the rest of $X$. Hence the masses agree. Finally, at most $h-r+1$ orbits can share one sphere, so $N_a<=(h-r+1)M$, giving the stated uniform bound.
]

#theorem[
  Let the slot labels be known up to a cyclic shift of $m>=4$ slots. Then #box[$s_1 (h)=s_2 (h)=m h$] for every $h>=1$.
] <cyclic>
#proof[
  *Upper bound.* For cyclic shifts $M=m$ since no nonidentity shift fixes a vector with distinct entries. As $m>=4$, the bound above gives $s_2 (h)<=m h$.

  *Lower bound.* This part works for $m>=3$. Let $omega=e^(2pi i slash m)$ and $z_j=sum_k p_k omega^(j k)$ for $j$ modulo $m$. Then $z_0=1$ and $z_(-j)=overline(z_j)$, and a shift multiplies all $z_j$ by $c^j$ for some power $c$ of $omega$. So $A_n$ is spanned by the real and imaginary parts of the monomials in $z_1,dots,z_(m-1)$ of degree at most $n$ whose exponents satisfy $sum_j j a_j equiv 0$ modulo $m$.

  On the curve @curve with $b=m$ we have $z_(plus.minus 1)=(rho slash 2)e^(minus.plus i theta)$, and $z_j=0$ for all other $j!=0$. An invariant monomial of degree at most $n$ is there a constant times $e^(i a theta)$ with $abs(a)<=n$ and $m | a$. So with $phi.alt=m theta$ every member of $A_n$ is a trigonometric polynomial of degree at most $n slash m$ in $phi.alt$, and different $phi.alt$ modulo $2pi$ belong to different orbits, since $z_1^m$ is invariant. The weights $(-1)^j$ at $phi.alt=pi j slash h$, $0<=j<2h$, give sum zero for every $e^(i l phi.alt)$ with $abs(l)<=h-1$. So for $n<m h$ the uniform laws on the points with $j$ even and with $j$ odd agree on $A_n$. Both have $h$ atoms. Hence $m h<=s_1 (h)<=s_2 (h)$.
]
If we allow unequal weights, any $2h$ distinct phases $phi.alt$ modulo $2pi$ give the same lower bound by Reale #cited("Rea")[Theorem 4]. The entries of the planar projector onto the line at angle $phi.alt slash 2$ are affine in $cos phi.alt$ and $sin phi.alt$, and conversely. Rotate all lines to avoid vertical slopes. Reale partitions the lines into two sets of $h$ carrying laws with matching projector moments through order $h-1$. Rotating back preserves this agreement and hence all the trigonometric moment equalities used above.

Combining the two bounds for $m=3$ gives $3h<=s_1 (h)<=s_2 (h)<=4h$. For $h=1$ the two sizes are $3$ and $4$. Noether's degree bound for invariants gives the first upper bound. For the second question three trials can fail. The type $(4,1,1) slash 6$ has the same reports of three trials as the mixture of $(1,0,0)$ with weight $5 slash 32$ and $(1,4,4) slash 9$ with weight $27 slash 32$, by direct computation.

For $h$ distinct radii the sphere argument uses degree $4h$. To reach $3h$ we group the atoms in twos and threes, allowing a few extra zeros and recovering their weights too.

#theorem[
  With the labels of three slots known up to cyclic shift, $s_1 (h)=s_2 (h)=3h$ for $h>=2$.
] <triangle>
#proof[
  The lower bound was proved on the circle in @cyclic. For the upper bound put $z=z_1$ in the Fourier coordinates above. A type is determined by
  $ u=abs(z)^2, quad w=z^3, quad abs(w)^2=u^3, $
  since the other nonconstant coordinate is $overline(z)$ and the three cube roots differ by shifts. The real variable $u$ has weight two, the complex variable $w$ and its conjugate weight three. A polynomial of weight at most $n$ in these variables has real and imaginary parts in $A_n$.

  Suppose $mu$ has $k<=h$ atoms and $nu$ agrees with it on $A_(3h)$. If all atoms have the same $u$, their vectors lie on one sphere since $sum_i p_i^2=(1+2u) slash 3$. The bound for one sphere gives the result as $max(4,3k)<=3h$.

  *Reducing to finitely many points.* Now there are two or more values of $u$. Partition the atoms into pairs, taking out one triple first if $k$ is odd. Choose the triple to include two different values of $u$. For each part we construct a nonnegative polynomial vanishing there.

  + For a pair take the squared Euclidean distance in $(u,Re w,Im w)$ to the line through the pair. It is quadratic, hence has weight at most six. If $u$ varies along the line, $w$ is affine in $u$, so $abs(w)^2=u^3$ has at most three solutions there. A line at fixed $u$ meets the circle at most twice.
  + For a triple with three distinct values of $u$, interpolate $w=q(u)$ by a complex polynomial of degree at most two. Then $abs(w-q(u))^2$ has weight at most eight. Its zeros satisfy $abs(q(u))^2=u^3$, a nonzero polynomial equation of degree at most four since a nonzero squared modulus has even degree.
  + For a triple with just two values $a,b$ of $u$, take the sum of $(u-a)^2(u-b)^2$ and the squared distance to the plane through the triple. The two distinct points at one level and the point at the other span a plane meeting each level in a line. This polynomial has weight at most eight and at most four zeros on the surface.

  The product over all parts has weight at most $3k$ and integral zero. Hence both laws are carried by a set of $N<=floor(3k slash 2)$ points, counting at most three per pair and four for the triple.

  *Resolving repeated radii.* Let these points have $d$ distinct values of $u$. To isolate one level containing $c$ points, use a polynomial of degree $d-1$ in $u$ equal to one there and zero on the other levels. On this level the powers of $w$ and $overline(w)$ through order $floor(c slash 2)$, together with $1$, interpolate arbitrary values. Indeed on a nonzero circle they give consecutive Laurent powers, at least $c$ in number, so this is Vandermonde interpolation. At zero $c=1$. Multiplying by the isolating polynomial costs at most
  $ 2(d-1)+3 floor(c slash 2)<=2(d-1+c)<=2N<=3h. $
  Thus all masses agree.
]

If the direction of the cycle is lost as well, the sizes are $m(2h-1)$ and $2m h$ for every $m>=3$ by @nameless. For the second question losing the direction exactly doubles the size except at $m=3$ and $h=1$, when it raises the size from $4$ to $6$. Reale #cited("Rea")[Theorems 3 and 4] proves equality of the two sizes for mixtures of orthogonal projectors in dimension at least two.

= Reports that are known approximately <stability>
Return to @main with largest block size $b$ and group $G$ of all within-block permutations. Once the report law identifies a mixture, how much uncertainty in that law can we tolerate? Measure the distance between types by
$ d(p,q)=min_(g in G) max_i abs(p_i-(g q)_i). $
Sorting each block realises this minimum, since uncrossing an inverted pair never increases the largest difference. The Wasserstein distance $W_1$ between mixtures is the least mean of $d$ over couplings. Write $"TV"_n (mu,nu)$ for total variation distance between their report laws at group size $n$.

#theorem[
  Let $h>=1$.
  + Let $n>=b(2h-1)$, and let $mu$ and $nu$ be mixtures with at most $h$ types and $"TV"_n (mu,nu)<=epsilon$. Then $W_1 (mu,nu)<=C epsilon^(1 slash (b(2h-1)))$.
  + Let $n>=2b h$, let $mu$ be a mixture with at most $h$ types and $nu$ any mixture, and let $"TV"_n (mu,nu)<=epsilon$. Then $W_1 (mu,nu)<=C epsilon^(1 slash (2b h))$.
  + For every $n>=1$ and $0<epsilon<=1$ there are two mixtures with $h$ types each such that $"TV"_n (mu,nu)<=epsilon$ and $W_1 (mu,nu)>=c thin n^(-1 slash 2) epsilon^(1 slash (b(2h-1)))$. There are also a mixture with $h$ types and one with $h+1$ types such that $"TV"_n (mu,nu)<=epsilon$ and $W_1 (mu,nu)>=c thin n^(-1 slash 2) epsilon^(1 slash (2b h))$.
  Here $C$ depends only on $m$ and $h$, and $c>0$ only on $b$ and $h$.
] <stable>

Setting $epsilon=0$ recovers the two upper bounds of @main. At each fixed $n$ above the corresponding threshold the exponents are sharp. Part 3 also records how the obstruction changes as $n$ grows. Its squared-density estimate will bound the distance between laws of _many_ reports in the lower bound of @risk.

We prove the upper bounds in the coordinates $E(p) in [0,1]^m$ of all $e_(B,j) (p)$. First we control their moments, then interpolate Lipschitz functions, then pass from the coefficients of a polynomial to its roots. Constants $C$ may change from line to line.

#lemma[
  Let $k>=1$ and $n>=b k$, and let $f$ be a polynomial of degree at most $k$ on $RR^m$ whose coefficients, except the constant one, are at most $A$ in absolute value. If $"TV"_n (mu,nu)<=epsilon$, then $abs(integral f(E(p)) dif (mu-nu))<=C A epsilon$, with $C$ depending on $m$ and $k$.
] <integrals>
#proof[
  A uniform subset of $b k$ trials gives a report of size $b k$. We can draw this smaller report knowing only the full one. Given all counts $a$, the subset counts have a hypergeometric law, and renaming slots in $a$ merely renames them in the subset. Thus the conditional report law depends only on the orbit of $a$, giving $"TV"_(b k)<="TV"_n<=epsilon$.

  Each monomial of degree at most $k$ in $E$ is invariant of degree at most $b k$ in $p$. By @reports it is a linear combination of size-$b k$ report probabilities. There are finitely many monomials, so the coefficients of these combinations are bounded. The constant term of $f$ integrates to zero.
]

#lemma(name: "Kergin interpolation")[
  Let $k>=2$, let $z_1,dots,z_k in [0,1]^m$, with repetitions allowed, let $phi.alt:RR^m arrow.r RR$ be $1$-Lipschitz, and $0<delta<=1$. There is a polynomial $P$ of degree at most $k-1$ whose coefficients, except the constant one, are at most $C delta^(2-k)$, such that for all $z in [0,1]^m$
  $ abs(phi.alt(z)-P(z))<=delta+C delta^(1-k) product_(i=1)^k abs(z-z_i). $
  Here $C$ depends on $m$ and $k$.
] <kergin>
#proof[
  Let $psi_0$ be the convolution of $phi.alt$ with a smooth probability density supported in the ball of radius $delta$, a scaled copy of a fixed one. Then $abs(phi.alt-psi_0)<=delta$, and the derivatives of order $j>=1$ of $psi_0$ are at most $C delta^(1-j)$. For a smooth function $psi$ and points $y_0,dots,y_j$ let $[y_0,dots,y_j]psi$ be the integral of $psi(t_0 y_0+dots.c+t_j y_j)$ over all $t_i>=0$ with sum $1$, with respect to $dif t_1 dots.c dif t_j$. With $partial_v$ for the derivative in direction $v$,
  $ [y_0,dots,y_(j-1),z]psi-[y_0,dots,y_(j-1),y_j]psi=[y_0,dots,y_j,z] partial_(z-y_j)psi. $
  Indeed, the left side is the integral of $psi(dots.c+t_j z)-psi(dots.c+t_j y_j)$, which is the integral over $0<=s<=t_j$ of the derivative $(partial_(z-y_j)psi)(dots.c+s z+(t_j-s)y_j)$. Fix $z$ and put $psi_i=partial_(z-z_i)psi_(i-1)$, where the directions are held fixed during integration. Applying the formula repeatedly gives
  $ psi_0 (z)=[z_1]psi_0+[z_1,z_2]psi_1+dots.c+[z_1,dots,z_k]psi_(k-1)+[z_1,dots,z_k,z]psi_k. $
  Let $P(z)$ be the sum without the last term. The term with $psi_j$ is a $j$-linear expression in $z-z_1,dots,z-z_j$, with coefficients that are integrals of derivatives of order $j$. So $P$ is a polynomial of degree at most $k-1$. The term with $j=0$ is constant, and the others have coefficients at most $C delta^(1-j)$ with $1<=j<=k-1$. The last term is at most $C delta^(1-k) product_i abs(z-z_i)$.
]
Micchelli #cited("Mic")[Theorems 1–3 and p. 497] gives the integral formula for Kergin’s interpolant #cited("Ker") and credits Milman with an independent derivation.

We include the following form of Ostrowski's root bound, see @previous and #cited("HML")[Lemma 12].

#lemma[
  If $abs(e_(B,j) (p)-e_(B,j) (q))<=eta$ for all $B$ and $j$, then $d(p,q)<=4b thin eta^(1 slash b)$.
] <roots>
#proof[
  Let $eta>0$, and let $r=2eta^(1 slash b)$. As $d<=1$ we may assume $r<1$. Let $B$ have $s$ slots, $f_p (z)=product_(i in B)(z-p_i)$ and $f_q (z)=product_(i in B)(z-q_i)$. For complex $z$ with $abs(z)<=2$ we have $abs(f_p (z)-f_q (z))<=eta(1+2+dots.c+2^(s-1))<2^b eta=r^b$. Let $r<r'<=1$, and let $U$ be the union of the open discs of radius $r'$ around the $p_i$, $i in B$. On the boundary of $U$ we have $abs(z)<=2$ and $abs(f_p (z))>=r'^s>=r'^b>abs(f_p (z)-f_q (z))$. By Rouché’s theorem $f_p$ and $f_q$ have the same number of zeros in each component of $U$. A component meets the real line in an interval of length at most $2b r'$. So the entries of $p$ and $q$ in $B$ can be matched with distances at most $2b r'$. Let $r'$ tend to $r$.
]

#proof(of: [@stable])[
  *Part 1. Interpolate at both supports.* We may assume $0<epsilon<=1$. Let $z_1,dots,z_(2h)$ be the images under $E$ of the types of $mu$ and $nu$, with repetitions if there are fewer, and put $delta=epsilon^(1 slash (2h-1))$. Let $phi.alt$ be $1$-Lipschitz on $RR^m$, and take $P$ from @kergin with $k=2h$. At the points $z_i$ we have $abs(phi.alt-P)<=delta$. With @integrals, which applies because $n>=b(2h-1)$,
  $ integral phi.alt(E) dif (mu-nu)<=2delta+C delta^(2-2h)epsilon=(2+C)delta. $
  By the duality of Kantorovich and Rubinstein, the images of $mu$ and $nu$ under $E$ have a coupling with mean distance at most $C delta$. As $E$ is injective on orbits, it is a coupling of $mu$ and $nu$. By @roots, $d(p,q)^b<=C abs(E(p)-E(q))$. So the mean of $d^b$ is at most $C delta$, and by Jensen’s inequality the mean of $d$ is at most $C delta^(1 slash b)$.

  *Part 2. An unrestricted competitor.* We now know only one support, so we interpolate twice at each of its points. Let $z_1,dots,z_h$ be the images of the types of $mu$, with repetitions if there are fewer. Put $delta=epsilon^(1 slash (2h))$, and take $P$ from @kergin for the $k=2h$ points $z_1,z_1,dots,z_h,z_h$. The polynomial $Pi(z)=product_i abs(z-z_i)^2$ has degree $2h$ and bounded coefficients, and it vanishes at the types of $mu$. So $integral Pi(E) dif nu=integral Pi(E) dif (nu-mu)<=C epsilon$ by @integrals. Hence
  $ integral phi.alt(E) dif (mu-nu)<=2delta+C delta^(1-2h) integral Pi(E) dif nu+C delta^(2-2h)epsilon<=C delta. $
  The end is as in Part 1.

  *Part 3. Shrinking the examples from @lines.* Move the types towards a common centre while preserving the cancellations below the threshold. Use $N=2h$ or $N=2h+1$ interpolation points and put $L=b(N-1)$. If $b>=2$, let $p^0$ be $1 slash b$ on a largest block and $0$ elsewhere, and for $x in [-1,1]$ let $u(x)$ be $cos(theta+2pi i slash b) slash b$ on this block, with $theta=arccos(x) slash b$, and $0$ elsewhere. If $b=1$, let $p^0=(1 slash 2,1 slash 2,0,dots)$ and $u(x)=(x slash 2,-x slash 2,0,dots)$. In both cases $G$ fixes $p^0$, $sum_i u_i=0$ and $abs(u_i)<=p_i^0$.

  Choose $N$ different numbers $x_i$ in $[-1,1]$, depending on $N$ only, with the interpolation weights from the proof of @lines. The positive and the negative weights give two laws $mu_1$ and $nu_1$ on the vectors $u(x_i)$. Their difference $sigma$ gives integral zero to all $G$-invariant forms in $u$ of degree less than $L$. For $b=1$ this is clear, since a form of degree $k$ in $u(x)$ is a multiple of $x^k$. For $b>=2$ it follows from the discussion of @curve, because such a form of degree $k$ is a polynomial of degree at most $k slash b$ in $x=cos b theta$.

  For $0<rho<=1$ let $mu$ and $nu$ be the mixtures of the types $p^0+rho u$ with $u$ drawn from $mu_1$ and $nu_1$. We show
  #eq[$ "TV"_n (mu,nu)<=(n rho^2)^(L slash 2) e^(n rho^2 slash 2) slash sqrt(L!). $] <shrink>

  For $b=1,2$ only two slots are active. Assign any lost labels in uniformly random order. With $p=1 slash 2$ and $t=n$, Kania, Wasserman and Balakrishnan #cited("KWB")[Lemma 3] give $"TV"_n (mu,nu)^2<=sum_(j>=L) binom(n,j) rho^(2j)$ since the centred moments agree below $L$ and differ by at most $2(rho slash 2)^j$ at order $j$.

  For general $b$ let $P_0$ be the law of the labelled counts $a$ for the type $p^0$. For the type $p^0+rho u$ the counts have the density $Lambda_u (a)=product_i (1+rho u_i slash p_i^0)^(a_i)$ with respect to $P_0$, where $i$ runs over the slots with $p_i^0>0$. As $sum_i u_i=0$, the multinomial formula gives $integral Lambda_u Lambda_v dif P_0=(1+rho^2 chevron.l u,v chevron.r)^n$ with $chevron.l u,v chevron.r=sum_i u_i v_i slash p_i^0$. Averaging $Lambda_(g u)$ over $g in G$ gives a density $overline(Lambda)_u$ with the same report law as $Lambda_u$. With $D=integral overline(Lambda)_u dif sigma(u)$ we get $2 "TV"_n (mu,nu)<=(integral D^2 dif P_0)^(1 slash 2)$ and
  $ integral D^2 dif P_0=sum_(k>=0) binom(n,k)rho^(2k) integral.double S_k (u,v) dif sigma(u) dif sigma(v), $
  where $S_k (u,v)$ is the mean of $chevron.l u,g v chevron.r^k$ over $g in G$. For fixed $v$ this is a $G$-invariant form of degree $k$ in $u$, so the terms with $k<L$ vanish. As $abs(chevron.l u\,g v chevron.r)<=sum_i p_i^0=1$ and the absolute weights of $sigma$ sum to $2$, the sum is at most $4 sum_(k>=L) (n rho^2)^k slash k!<=4(n rho^2)^L e^(n rho^2) slash L!$. This proves @shrink.

  Take $rho=1/2 n^(-1 slash 2)epsilon^(1 slash L)$. Then $n rho^2<=1 slash 4$, and @shrink gives $"TV"_n (mu,nu)<=2^(-L)e^(1 slash 8)epsilon<=epsilon$. As $G$ fixes $p^0$, distances of types $p^0+rho u$ are $rho$ times those for $rho=1$. So $W_1 (mu,nu)=rho c_1$, where $c_1>0$ depends on $b$ and $N$ only.
]

*Keeping the group size in the bound.* Put $r=2h-1$ in Part 1 of @stable and $r=2h$ in Part 2, with $L=b r$. For each $n>=L$ and each admissible pair with $"TV"_n (mu,nu)<=epsilon<=1$, there is a coupling of $p tilde mu$ and $q tilde nu$ with
$ EE min(1,sqrt(n) d(p,q))^L<=C_(m,h) epsilon. $
In the examples of Part 3 every move has length at most $n^(-1 slash 2)$, so Jensen’s inequality gives the reverse bound up to a constant for every coupling there.

*Reading the slots.* Put $K=floor(n slash L)$. For each slot value $x$ of a target type, take $K$ independent Bernoulli trials of parameter $u$. Independently replace each bit $X$ by a bit with probability $(1+X-x) slash 2$ of being one. Let $f_x (u)$ be the probability of a majority of ones, breaking ties fairly. The new bits have parameter $(1+u-x) slash 2$. Thus $f_x (x)=1 slash 2$ and $2 abs(f_x (y)-f_x (x))$ is the total variation distance between the binomials with parameters $(1 plus.minus (y-x)) slash 2$. Indeed above $K slash 2$ the higher parameter gives at least as much mass at each count, and reflection swaps the two tails.

By Qiao and Valiant #cited("QV")[Lemma B.3], a parameter gap at least $a$, with $0<a<1 slash (15 sqrt(K))$, gives distance at least $a sqrt(K) slash 15$. Let $a$ increase to the smaller of the gap and this cutoff. The same bound up to constants follows by applying Kontorovich #cited("Kon")[preprint, Theorem 1] to the product laws, since the count determines the conditional law of the string. Thus for every $y in [0,1]$,
$ min(1,sqrt(K) abs(x-y))<=C abs(f_x (x)-f_x (y)). $
For a direct proof, when $K$ is even drop a uniformly chosen bit. This preserves strict majorities and breaks ties fairly. For the resulting odd size $2j+1$ let $B(t)$ be the majority probability at parameter $(1+t) slash 2$. Differentiating the binomial tail gives $B'(t)=c_j (1-t^2)^j$. Since $B(1)-B(-1)=1$, we have $c_j^(-1)=integral_(-1)^1 (1-t^2)^j dif t<=C slash sqrt(K)$ by comparison with $exp(-j t^2)$ for $j>=1$, and $c_0=1 slash 2$. On $abs(t)<=1 slash sqrt(K)$ the factor is at least $1-j slash K>=1 slash 2$. Integrate and use $f_x (u)=B(u-x)$ and monotonicity.

Average the $f_x$ over at most $m h$ centres to obtain $f$. All increments from $x$ to $y$ have the same sign. Thus $min(1,sqrt(n) abs(x-y))<=C_(m,h) abs(f(x)-f(y))$ since $n<2L K$. Conditioning on the original count $U$ gives $f(u)=EE g(U slash K)$ for a function $g$ with values in $[0,1]$. Only the target centres are needed. In @sampling[Appendix] we estimate the centres from a first sample and use the ramps of @pilot.

Let $Z=X slash (m b)$ for the power sums in @power-read. Sorting, Newton’s identities on a bounded box and @roots on the transformed slots in $[0,1]$ give, for each target type $p$ and any $q$,
$ min(1,sqrt(n) d(p,q))^b<=C_(m,h) abs(Z(p)-Z(q)). $
To read any monomial in $Z$ of degree at most $r$, use $b$ fresh batches per factor $Z_i$ in @power-read, taking $v$ equal to twice the $i$-th unit vector. Conditional on the type these factors are independent. Averaging their product over the ordering and choices gives a statistic in $[0,1]$, so each monomial mean differs by at most $epsilon$. In Part 1 this suffices by #cited("WMN")[Lemma 3.16, (31)] as in @previous.

*An explicit coupling for both cases.* Project by $a(z)=sum_(i=1)^m t^(i-1) z_i slash m$, $t in [0,1]$. Require $abs(z-w)<=C_(m,h) abs(a(z)-a(w))$ on the target images in $Z$, including the rival images in Part 1. On a fixed grid of $(m-1)binom(2h,2)+1$ distinct values, at most $m-1$ fail per pair for sufficiently large $C_(m,h)$, by interpolation at any $m$ values. Choose a surviving $t$.

Draw $q tilde nu$ and put $y=a(Z(q))$ with distribution function $H$. Draw a uniform rank between $H(y-)$ and $H(y)$, using their common value if equal. This is precisely the conditional law of a uniform rank given its $H$-quantile $y$. At that rank take the projected target quantile $x$. It determines $p$ by the two distance bounds.

We adapt the sign polynomial in Wu and Yang #cited("WY")[preprint, second proof of Proposition 10, (53)–(55)] to control a power of each move. Let $F$ be the projected target distribution function minus $H$. Ignoring zeros, it changes sign at most $r-1$ times. In Part 1 there are at most $2h-1$ gaps. In Part 2 it is nonpositive before the first target atom, nonnegative from the last and nonincreasing on each intervening interval including its left endpoint. This gives at most $1+2(h-1)+1$ pieces of constant sign. Take $R(u)=plus.minus product_c (u-c)$ with one separating point $c$ per sign change and overall sign giving $R F>=0$. Projected moments through degree $r$ differ by at most $epsilon$ since the weights in $a$ sum to at most one. An antiderivative of $R$ has degree at most $r$ and bounded coefficients, so integration by parts gives
$ EE integral_(min(x,y))^(max(x,y)) abs(R(u)) dif u = integral_0^1 R(u) F(u) dif u <= C_h epsilon, $
since the probability of $min(x,y)<=u<max(x,y)$ is $abs(F(u))$ by the common rank. On a move of length $l$, the intervals of radius $l slash (4r)$ about the roots cover at most half the move. Thus the integral on that move is at least $(l slash 2)(l slash (4r))^(r-1)$, giving $EE abs(x-y)^r<=C_h epsilon$.

In Part 1 the two distance bounds finish the proof. In Part 2 the scalar estimate works for every $t in [0,1]$, so Koide’s projection bound in @previous at order $2h$ suffices. Our grid has at least $h(m-1)+1$ directions, with any $m$ independent by Vandermonde interpolation. To keep the coupling from the single chosen direction, list the target images $z_1,dots,z_h$ with repetitions as needed. For $D$ the distance from $Z(q)$ to the nearest $z_i$,
$ EE D^(2h)<=EE product_i abs(Z(q)-z_i)^2<=C_(m,h) epsilon $
by the monomial bounds, since the product vanishes on the target. Applying the projection bound between $Z(p)$ and that nearest point gives $abs(Z(p)-Z(q))<=C_(m,h)(abs(x-y)+D)$. This proves the coupling estimate for arbitrary Borel rivals.

*Sharp transport errors.* Write $W_s$ for the least $L^s$ norm of $d$ over couplings. In Part 1 with $h>=2$ and Part 2 with $h>=1$, the supremum over admissible pairs satisfies
$ sup W_s asymp epsilon^(1 slash s)+n^(-1 slash 2) epsilon^(1 slash L), quad 1<=s<infinity, $
with constants depending only on $m,h$. Moves longer than $1 slash sqrt(n)$ have probability at most $C epsilon$. For $s<=L$, the power mean inequality on the shorter moves therefore gives $W_s<=(C epsilon)^(1 slash s)+n^(-1 slash 2)(C epsilon)^(1 slash L)$. For $s>=L$ use $d^s<=min(1,sqrt(n)d)^L$. Part 3 gives the second lower bound by $W_s>=W_1$. For the first, move mass $epsilon$ from a single type to another at distance $1 slash 2$, changing report probabilities by at most $epsilon$ in total variation. This also keeps $sup W_infinity$ bounded away from zero for every $epsilon>0$.

*Two single types.* In Part 1 with $h=1$ the move is deterministic. Thus for sufficiently small $epsilon$ the sharp order is $n^(-1 slash 2) epsilon^(1 slash b)$ for every $s$, including infinity. For $b=1$ this already follows from Qiao and Valiant #cited("QV")[Lemmas B.1–B.2] since TV of the labelled string equals TV of its counts. For the lower bound take Bernoulli parameters $(1 plus.minus epsilon slash sqrt(2n)) slash 2$. Over the full range put $A=sqrt(-log(1-epsilon^2))$, with $A=infinity$ at one. Then $sup W_s asymp min(1,(epsilon^(1 slash b)+A) slash sqrt(n))$. Indeed the test choosing the type nearer to the sorted empirical proportions has sum of errors between $1-epsilon$ and $4m exp(-n d^2 slash 2)$ by total variation and Hoeffding’s bound for each slot. This gives the upper bound for $epsilon$ bounded away from zero. Conversely compare $(1 slash 2,1 slash 2)$ and $(1 slash 2+t,1 slash 2-t)$, padding by zeros, for $t=min(1,A slash sqrt(n)) slash 2$. Their distance is $t$ and the squared affinity of one labelled trial is $(1+sqrt(1-4t^2)) slash 2>=1-2t^2>=exp(-4t^2)$. By Cauchy–Schwarz and independence the report distance in total variation is at most $sqrt(1-exp(-4n t^2))<=epsilon$. Combine with Part 3.

== How many groups to collect <number-groups>
Now the report probabilities themselves must be estimated. Let $n$ denote trials per group and $N$ the number of independent groups. Put $L_h=b(2h-1)$, the threshold in Part 1 of @main. An estimator returns a law on types. Let $R_h (n,N)$ be the infimum over estimators of the worst expected $W_1$ error over mixtures of at most $h$ types. We write $asymp$ for bounds above and below by positive constant multiples depending only on $m,h$. Both $n$ and $N$ can vary. We impose no minimum separation or mixing weight.

#theorem[
  For all $n>=L_h$ and $N>=1$,
  $ R_h (n,N) asymp cases(
    n^(-1 slash 2) N^(-1 slash (2b)) & h=1,
    N^(-1 slash 2)+n^(-1 slash 2) N^(-1 slash (2L_h)) & h>=2.
  ) $
  Given the $N$ reports and the blocks, one deterministic algorithm attains these upper bounds without knowing $h$, in time polynomial in $m,N,log(2n)$. Given $h$, it can return a law on at most $h$ types. If $n<L_h$, the risk is bounded below by a positive constant independent of $N$.
] <risk>

For $h>=2$ the term $N^(-1 slash 2)$ is the cost of estimating the weights, even if we could see the type drawn in each group. The second term is the cost of resolving nearby types. For $n<N^2$ the algorithm in @sampling[Appendix] uses batches of trials to magnify differences of order $1 slash sqrt(n)$ in slot probabilities. To see how it assembles a mixture, project a point $(x,y)$ to $x+t y$. Two points exchange order at most once as $t$ increases. Between exchanges, each quantile of the projected law follows one straight line. Its intercept and slope recover the point. In higher dimensions the lines become polynomials.

We count bit operations on individually listed reports in sampling order, with integers in binary. The finite-sample estimator returns rational slot probabilities and mixing weights. The degree of the time bound is absolute. The error constants can grow rapidly with $m,h$.

#note[*Two three-sided dice.* Nine throws per round suffice for exact identification. Yet for any fixed $n>=9$, worst-case expected error $epsilon$ requires order $epsilon^(-18)$ rounds. The following pair illustrates the difficulty even at a specific sample size.]

*An obstruction at thirty billion groups.* In the first row of @pairs, move all four types halfway to the uniform vector. Keep the weights. Even with $30 dot 10^9$ independent groups of nine throws, every estimator has expected error at least $5 slash 504$ on at least one of these two mixtures.

Indeed, in the order printed the four costs for matching a type on the left to one on the right are $4,10,2,4$ in units of $1 slash 72$. The least-cost coupling sends masses $3,0,8,3$ in units of $1 slash 14$, by minimising over the single free entry. Thus the mixtures are $5 slash 126$ apart.

Write $P,Q$ for the laws of strings $x in {0,1,2}^9$ with a fresh uniform relabelling in each group. Sorting the counts gives the report. The probability of $x$ is a symmetric form of degree nine in the type. All four types have $e_1=1$ and $e_2=1637 slash 72^2$. Writing $72^3 e_3=11640+30 y$ gives $y=-11,3,-3,11$ in order. The first two moments of $y$ match and the third moments differ by $-528$. Thus only the coefficient of $e_3^3$ contributes to $P-Q$. Read this coefficient at $(1,omega,omega^2)$ with $omega=e^(2 pi i slash 3)$, where $(e_1,e_2,e_3)=(0,0,1)$. Permutations give this vector or its conjugate up to a cube root of unity, so
$ P(x)-Q(x)=-frac(528 dot 30^3,72^9) Re(omega^(sum_j x_j)). $
The real part has mean square $1 slash 2$ over all strings since the sum is uniform modulo three. By the arithmetic–geometric mean inequality over relabellings each string has probability at least $e_3^3>3^(-9) slash 2$ at each type. Hence the squared Hellinger distance for all groups is at most
$ 30 dot 10^9 sum_x frac((P(x)-Q(x))^2,(sqrt(P(x))+sqrt(Q(x)))^2) <= frac(30 dot 10^9,4) (frac(528 dot 30^3,24^9))^2 < 0.219. $
Thus the report laws have total variation below $1 slash 2$. Apply the two-point argument of @risk-lower[Section]. This calculation gives only a necessary sample size for this particular pair.

== How to spend a fixed number of trials <allocation>
Long groups help resolve nearby types. Many groups help estimate their weights. How should we divide $T$ trials between these aims? Each group costs its positive integer size and draws its type independently from the same law. The total cost may never exceed $T$. Write $R_h^"equal" (T)$ and $R_h^"any" (T)$ for the least worst-case expected errors with equal sizes and with any list of sizes chosen in advance. Write $R_h^"seq" (T)$ for the corresponding error when the choice of each new size may use all earlier reports. All designs may use $h$ and independent randomisation. Logarithms are natural.

#theorem[
  For $T>=1$,
  $ R_h^"equal" (T) asymp cases(
    T^(-1 slash 2) & h=1,
    T^(-L_h slash (4L_h-2)) & h>=2,
  ) $
  $ R_h^"any" (T) asymp cases(
    T^(-1 slash 2) & h=1 " or " (b,h)=(1,2),
    sqrt(frac(log(2T),T)) & "otherwise".
  ) $
  $ R_h^"seq" (T) asymp T^(-1 slash 2). $
  In the last case it suffices to choose a first list of sizes, see its reports, then choose the rest of the list. Deterministic algorithms attain the upper bounds in time polynomial in $m,h,T$, with at most $h$ types in the output.
] <budget>

*Equal sizes.* For $h>=2$, put $L=L_h$. For a fixed common size, substituting $n N<=T$ in @risk leaves a lower bound of order
$ max(sqrt(n slash T),n^(-1 slash 2) (n slash T)^(1 slash (2L))). $
The two terms balance at $n=T^((L-1) slash (2L-1))$. Round to whole trials and use $N=floor(T slash n)$, for $T$ large enough that $n>=L$. For $h=1$ use $n=T$. The single-type bound and the lower bound for a random common size are in @design[Appendix]. The rounding uses comparisons of integer powers. For budgets too small for any of our constructions, a fixed one-point estimate suffices since this affects only the constants.

*Several sizes.* For two three-sided dice the best equal-size error has order $T^(-9 slash 34)$. In @design[Appendix] we spend comparable numbers of trials at sizes $9,36,144,dots$ up to a cutoff set by $T$. This gives order $sqrt(log(2T) slash T)$. We prove the logarithm is necessary here for preassigned sizes. Two types with all labels kept admit a fixed design without this loss.

*One interim choice.* The first round estimates where the types are. A long group gives an accurate location if its type occurs, but may miss rare types. Shorter groups offer more chances to see them. Once we have a list of candidate locations, we can concentrate the rest of the budget on the few sizes that measure mass differences across gaps in this list.

*Dependence on the number of types.* Even for exactly $h$ equally likely types, the worst expected error of any sequential design is at least
$ c min(sqrt(h slash T), T^(-1 slash 3)) $
with an absolute $c>0$. In particular the constant in the sequential upper bound must grow at least as $sqrt(h)$. We vary the number of centres in the sign experiment of Lin et al. #cited("LZH")[Appendix D.2.1] and Liu #cited("YLiu")[§2.3].

Put $M=min(h,floor(T^(1 slash 3)))$ and $a=sqrt(M slash T) slash 32<=1 slash (32M)$. Divide $[1 slash 4,1 slash 2]$ into $M$ equal intervals. Shift their midpoints by $a omega_i$ for independent fair signs $omega_i$. Divide $h$ atoms as evenly as possible among the shifted centres, using distinct fixed offsets of magnitude less than $a slash 4$ at each centre. Each resulting point $p$ gives a type $(p,1-p,0,dots)$ of mass $1 slash h$. Since $5a slash 4<1 slash (8M)$, each point stays inside its interval. Sorting within blocks preserves distances $abs(p-q)$ throughout $[1 slash 4,1 slash 2]$. The atoms stay ordered, so by quantile coupling each differing sign contributes at least $2a floor(h slash M) slash h >= a slash M$ to $W_1$.

Reveal the atom index of each group and every labelled trial. Let $T_i$ count trials at centre $i$. Flipping sign $i$ changes only those trials. By $log x<=x-1$ each contributes at most $(2a)^2 slash (q(1-q))<=22a^2$ to relative entropy, where $q$ is the changed Bernoulli parameter. Indeed $1 slash 4<=q<=1 slash 2$. Given the past, the design uses the same rule and each new index is uniform. Padding after stopping, the chain rule thus bounds the relative entropy between transcript laws by $22a^2$ times the expected $T_i$. Averaging over signs and indices gives at most $22a^2 T slash M$. By Pinsker's inequality and concavity of the square root, average total variation is at most $sqrt(11) slash 32$. Pairing opposite signs shows that every decoder errs on average on at least a third of the signs. Decode an estimate by its nearest law in this family. By the triangle inequality the estimate is at least half as far from the truth as the decoded law, giving mean error at least $a slash 6$. This proves the bound since $M>=min(h,T^(1 slash 3)) slash 2$.

= Types chosen at random <random>
We return to exact report probabilities and Part 2 of @main. The competitor can be any law. This time we ask for the group size needed by a _particular_ mixture of $h$ randomly chosen types. The types are drawn once to specify that mixture.

First let the slots form one block, $b=m>=2$. Since $e_1=1$, a type up to order is given by $E=(e_2,dots,e_b)$. Give $e_j$ weight $j$. By the fundamental theorem on symmetric polynomials, the invariant polynomials of degree at most $n$ form the space $V_n$ spanned by monomials in $E$ of weight at most $n$. Write $N(n)$ for their number, the count of nonnegative integer vectors $(k_2,dots,k_b)$ with $2k_2+3k_3+dots.c+b k_b<=n$.

#theorem[
  Choose $h>=1$ types independently from a law with a density on the simplex, and give them any positive weights with sum one. Let $s$ be the least $n$ such that no other law on $K$ has the same reports of size $n$ as this mixture. With probability one:
  + $s<=2d$ for every $d>=b$ with $N(d)>=h+b$.
  + $s<=max(4h,2b)$.
  + $s>=2b$.
  + $s>n$ whenever $N(n-2)<=h$. More sharply, $s>n$ if for one choice of $h$ points $(e_2,dots,e_b)$, real or complex, no polynomial in $V_n$ except zero vanishes there together with its first derivatives in these coordinates. For complex points take complex coefficients as well.
] <typical>
#proof[
  Let $K$ be the compact set of values of $E$. At a type with distinct positive entries, $p arrow.r.bar E$ is a local diffeomorphism since the derivative of $(e_1,dots,e_b)$ has a Vandermonde determinant up to sign. The image point is interior to $K$. Thus $dim V_n=N(n)$ and a nonzero polynomial in the coordinates of $h$ types is nonzero almost surely. Denote the points by $x_1,dots,x_h$ and the mixture by $mu$. By @reports we must decide whether the integrals on $V_n$ determine $mu$.

  *Part 1. Locating the support by polynomials of weight $d$.* Let $phi$ map a complex point $(e_2,dots,e_b)$ to the list of all monomials of weight at most $d$, as a point of projective space of dimension $M=N(d)-1$. The list contains $1$ and, as $d>=b$, every $e_j$, so $phi$ is injective. The closure $X$ of its image is irreducible of dimension $b-1$ and lies in no hyperplane.

  For such a variety the generalized trisecant lemma #cited("RSW")[preprint, Theorem 1.1] says that the span of $h$ general points meets $X$ in these points only, provided $h<=M-dim X=N(d)-b$. Here _general_ means outside a proper closed algebraic subset of $X^h$. Since $phi$ is polynomial with dense image, failure requires a nonzero polynomial in the coordinates of the $x_i$ to vanish. This has probability zero. For the same reason the evaluations at $x_i$ are linearly independent on $V_d$.

  Suppose every $f in V_d$ vanishing at all $x_i$ also vanishes at $x in K$. Then evaluation at $x$ is a linear combination of evaluations at the $x_i$. Thus $phi(x)$ lies in the span of the $phi(x_i)$, forcing $x$ to be one of the $x_i$. Let $f_1,dots,f_k$ be a basis of the polynomials in $V_d$ that vanish at all $x_i$, and $F=f_1^2+dots.c+f_k^2$. Then $F in V_(2d)$ is nonnegative and vanishes on $K$ at the $x_i$ only. If $nu$ has the same reports as $mu$ for some $n>=2d$, then $integral F dif nu=integral F dif mu=0$, so $nu$ is carried by the $x_i$. As $V_d$ separates them linearly, $nu=mu$.

  *Part 2. Interpolation using a single coordinate.* With probability one the values $u_i=e_2(x_i)$ are distinct. For $j>=3$ let $Q_j$ be the polynomial of degree at most $h-1$ with $Q_j (u_i)=e_j (x_i)$. Put $F=product_i (e_2-u_i)^2+sum_(j>=3) (e_j-Q_j (e_2))^2$. It has weight at most $max(4h,2b)$, and it vanishes at the $x_i$ only. Conclude as before, with $1,e_2,dots,e_2^(h-1)$ for the weights.

  *Part 3. Splitting one atom.* Replace $x_1$ by the two points that differ from it by $plus.minus epsilon$ in the coordinate $e_b$, each with half of the weight. For small $epsilon$ they lie in $K$. A monomial of weight at most $2b-1$ contains $e_b$ at most once, so no integral changes.

  *Part 4. A necessary condition for uniqueness.* Suppose that no nonzero $f in V_n$ vanishes at all $x_i$ together with its first derivatives. The functionals $f arrow.r.bar integral f dif nu$ on $V_n$ for finite positive measures $nu$ on $K$ form a convex cone. Compactness of $K$ and $1 in V_n$ give closedness. Independence of the monomials gives nonempty interior. If the functional of $mu$ were on its boundary, there would be a nonzero $f in V_n$ with $integral f dif nu>=0$ for all $nu$ and $integral f dif mu=0$. So $f>=0$ on $K$ and $f(x_i)=0$. As $x_i$ is an interior point of $K$, the derivatives vanish there too, which is a contradiction.

  Thus the functional of $mu$ lies in the interior. Take a point $x in K$ that is not among the $x_i$. For small $epsilon>0$ the functional of $mu$ minus $epsilon$ times the evaluation at $x$ still belongs to a measure $nu'$. Then $nu'+epsilon delta_x$ has the same reports as $mu$, and it is not $mu$.

  The condition on values and derivatives is full rank $N(n)$ of a polynomial matrix. One choice of points suffices to prove this rank almost surely. In particular, suppose $N(n-2)<=h$. The derivative of $f$ by $e_j$ lies in $V_(n-j) subset.eq V_(n-2)$ and vanishes at $h$ general points. As $dim V_(n-2)<=h$, it is zero. So $f$ is constant, and $f(x_1)=0$.
]

For $h<=b slash 2$, Parts 2 and 3 give $s=2b$. For $b=2$, a polynomial of weight at most $n$ has degree at most $n slash 2$ in $e_2$, and $h$ double zeros require degree $2h$. Thus Parts 2 and 4 give $s=4h$.

For fixed $b>=3$ the required size grows more slowly than $h$. The next theorem gives both ends of its range as $h$ grows, for any permutation group. It assumes a positive density so that every open set of types has positive probability.

#theorem[
  Let $G$ be a group of permutations of $m>=2$ slots, and let reports show the counts only up to $G$. Choose $h$ types independently from a law with a positive density on the simplex, and give them any positive weights with sum one. Let $s$ be the least $n$ such that groups of size $n$ tell this mixture apart from every other law, and let
  $ s_-=(m! thin abs(G) thin h)^(1 slash (m-1)), quad s_+=2((m-1)! thin abs(G) thin h)^(1 slash (m-1)). $
  With $C=2(m-1) abs(G)$, for every $h>=1$ we have
  $ s_- - C <= s <= s_+ + C quad "almost surely". $
  Each of the events $s<=s_- + C$ and $s>=s_+ - C$ has positive probability.
] <constants>

The proof is in @both. For $m=2$ we have $s_-=s_+$. For $m>=3$ the ratio $s_+ slash s_-=2 slash m^(1 slash (m-1))$ exceeds one, reaching $1.15$ at $m=3$ and $1.26$ at $m=4$. Thus for large $h$ no single size is almost surely the least sufficient one.

With labels kept, $abs(G)=1$. Losing labels therefore multiplies the leading terms at both endpoints by $abs(G)^(1 slash (m-1))$. For one unlabelled block the factor is $(m!)^(1 slash (m-1))$, about $m slash e$ for large $m$. The worst-case factor in @main is $m$.

How much probability can lie near both ends? Let $D(t)$ count the possible outcomes of one report of size $t$, that is, the orbits of count vectors of sum $t$. Thus $D(0)=1$. Put $D(t)=0$ for $t<0$. For one block $D(t)=N(t)$. Put $r=m-1$, $k=abs(G)$ and $a=min(k,m)$. Recall that $beta=s_1 (1)<=k$ (@both). The next result is proved only on paper.

#block(breakable: false)[
  #theorem[
    Sample as in @constants with any density on the simplex. Take integers $n,t>=0$.
    + Almost surely $s>n$ if $h>=D(n)-r ceil(D(n-a) slash m)$.
    + Almost surely $s<=2(t+beta)$ if $D(t)>=h$, and $s<=2t$ if $t>=beta$ and $D(t)>=h+m$.
    + For every real $z$,
      $ PP(s<=z) PP(s>z+2(t+beta))<=exp(-(D(t)+1)^2 slash h). $
  ] <fluctuations>
]

For any median $M_h$ and any $u>0$, this gives
#eq[$ PP(abs(s-M_h)>2beta+u s_+)<=4 exp(-u^(2r) h). $] <median-bound>
Each orbit has at most $k$ count vectors. Thus for $t=floor(u s_+ slash 2)$ we have $D(t)>=binom(t+r,r) slash k>=(t+1)^r slash (r! thin k)>u^r h$. In Part 3 use $z=M_h$ for the upper tail. For the lower tail let $z$ increase to #box[$M_h-2(t+beta)$] from below, so the second probability tends to $PP(s>=M_h)>=1 slash 2$. Integration gives $EE abs(s-M_h)=O(h^(1 slash (2r)))$.

For $m>=3$ and $0<u<1-m^(1 slash r) slash 2$, the events in @constants are more than $2beta+u s_+$ apart for large $h$. The bound $exp(-u^(2r) h)$ on the product makes at least one probability exponentially small, without saying which.

For three unlabelled slots, positive density and $h=10^6$, we have $s_-=6000$, $s_+=4000 sqrt(3)$ and $C=24$. Thus $s<=6024$ and $s>=6905$ each have positive probability. The product is below $exp(-256)$ since $6024+2(437+beta)=6904$ and $D(437)>=binom(439,2) slash 6>16000$.

García, Hernández, Junca and Velasco #cited("GHJV")[after Remark 3.5] suggest that the least degree for general points may equal their Theorem 1.3 lower bound. A two-point example rules this out. Take two interior points $x-v$ and $x+v$ of a convex compact set in $RR^r$, $r>=2$, with weights $1 slash 2$. For every $a>1$ the law with weights $1 slash (2a^2)$, $1-1 slash a^2$ and $1 slash (2a^2)$ at $x-a v$, $x$ and $x+a v$ has the same integrals of all polynomials of degree at most $3$, and for $a$ near $1$ it is carried by the same set. So the least degree is at least $4$, and their lower bound is $2$. This concerns only the comment following their remark. By @constants with $abs(G)=1$ the least degree for many general points of a simplex of dimension at least two is not determined by their number.

For one block the leading term in the almost-sure lower bound also follows from Part 4 of @typical and the theorem of Alexander and Hirschowitz #cited("AH")[Theorem 1.1], applied to the projective space with weights $1,2,dots,b$ and to the $n$ that are divisible by $2,3,dots,b$. For every such $n$ large enough in terms of $b$, and every $h$, the $h b$ conditions of vanishing with first derivatives at $h$ general points are independent on $V_n$ or force $f=0$. For other $n$ this can fail. When $b=4$, $h=4$ and $n=8$ the square of a polynomial of weight $4$ satisfies all $16$ conditions, although $N(8)=15$. For $b=3$ it never fails, by a theorem of Roshan Zamir on $PP(1,2,3)$ #cited("Ros")[Theorem 6.1].

#figure(
  table(columns: 5, align: (right, right, right, right, right),
    tcell[$b$], tcell[$h$], tcell[$s$ is at least], tcell[$s$ is at most], tcell[Worst case $2b h$],
    [3], [1], [6], [6], [6],
    [3], [2], [8], [8], [12],
    [3], [3], [9], [9], [18],
    [3], [4], [10], [12], [24],
    [3], [10], [17], [20], [60],
    [3], [20], [24], [28], [120],
    [3], [50], [40], [46], [300],
    [4], [5], [10], [12], [40],
    [4], [20], [18], [22], [160],
    [5], [10], [13], [16], [100],
  ),
  caption: [Almost-sure bounds for one block of $b$ slots. The first three rows follow from @three. The remaining rows use the rank test below for the lower bounds and the least $d$ allowed in Part 1 of @typical for the upper bounds.],
) <table>

*Checking the lower bounds.* For each $h>=4$ in @table take $n$ one below the lower bound. Scan the exponents $k=(k_2,dots,k_b)$ of $V_n$ in lexicographic order, starting with $S={0}$. If $v=(1,k)$ modulo two lies outside $S$, remove $k$ and adjoin $v+S$ to $S$. Repeat on the remaining exponents with a fresh $S$. Writing $r^a$ for $a$ passes of size $r$, we get in order
$ 3^4, quad 3^10, quad (3^18,2), quad 3^49, quad (4^4,2), quad (4^17,3,1), quad (5^8,4,3). $

Why do the passes suffice? In Part 4 of @typical use one indeterminate point $X_i$ per pass. Scale derivative rows by their coordinates, giving column $k$ the block $X_i^k (1,k)^top$. Keep rows giving an odd square minor on the vectors of that pass.

Expand by row blocks modulo two. Assigning each pass its own columns gives the unique least monomial in lexicographic order by point then coordinate. At the first differing block any nonzero competitor must also select independent vectors. The scan picks a basis of each prefix, so the competitor’s $j$-th choice is always at least ours. Any change strictly increases the exponent sum by translation invariance of the order. Thus the minor is nonzero even after removing the coordinate factors. Append arbitrary points if fewer than $h$ were used. This gives $s>n$. The same argument certifies full column rank for any finite set of distinct monomials whenever the scans finish in at most the available number of points.

== Three slots
Let $b=3$, and write $x=e_2$ and $z=e_3$, with weights $2$ and $3$.

#proposition[
  Let all labels be lost among three slots. In the setting of @typical, with probability one $s=6$, $8$ and $9$ for $h=1$, $2$ and $3$.
] <three>
#proof[
  For $h=1$ use Parts 2 and 3 of @typical. For $h=2$, Part 2 gives $s<=8$.

  _Seven trials are not enough for two types._ The two points lie on a line $z=alpha x+beta$, and with probability one they are interior points of $K$. On this line a member of $V_7$ is a polynomial of degree at most $3$ in $x$. If it is nonnegative on the part of the line in $K$ and vanishes at both points, it has two double zeros, so it is zero there. The argument of Part 4, used on that part of the line, gives a second law.

  _Eight trials are not enough for three types._ With probability one the points have different $x$ and lie on a curve $z=q(x)$ with $q$ of degree at most $2$. If $2i+3j<=8$, then $i+2j<=5$. So on the curve a member of $V_8$ has degree at most $5$ in $x$, and three double zeros need degree $6$. The points are interior points of $K$, so the argument of Part 4, used on the part of the curve in $K$, gives a second law.

  _Nine trials are enough for three types._ With probability one the values $u_1,u_2,u_3$ of $x$ are distinct and $q(x)=a x^2+beta x+gamma$ with $a!=0$. Put $c=z-q(x)$ and $Pi=(x-u_1)(x-u_2)(x-u_3)$. In $Pi^2$ replace $x^2$ by $(z-beta x-gamma) slash a$ as often as possible, and call the result $R$. The replacement never raises the weight, $x^6$ becomes a multiple of $z^3$, and $x^5$ a multiple of $x z^2$, each plus terms of lower weight. So $R$ has weight at most $9$. It equals $Pi^2$ wherever $c=0$. Write $R$ in powers of $c$ with coefficients in $x$, and subtract $c dot ell(x)$ with $ell$ of degree at most $2$, chosen so that the coefficient of $c$ then vanishes at $u_1$, $u_2$ and $u_3$. The subtracted term has weight at most $8$. Now $R=Pi^2+c Pi a_1 (x)+c^2 A_2 (x,c)$ with polynomials $a_1$ and $A_2$. For a constant $M$ put
  $ F=R+M c^2=(Pi+1/2 c a_1)^2+c^2 (M+A_2-1/4 a_1^2). $
  It has weight at most $9$. If $M$ is large, the last bracket is positive on $K$, and $F$ is nonnegative and vanishes at the three points only. So a second law would be carried by the three points, and $1,x,x^2$ determine the weights.
]

For four types the required size can depend on the configuration. The position of a pole on the curve through the four points distinguishes the two cases.

#proposition[
  Let all labels be lost among three slots, and let $h=4$. In the setting of @typical, with probability one $s$ is $10$ or $12$, and never $11$. If the law of the types has a positive density, both values have positive probability.
] <four>
#proof[
  Almost surely the points $(u_i,z_i)$ are interior to $K$ with distinct $u_i$. Put $w_i=1 slash product_(j!=i)(u_i-u_j)$. A polynomial of degree at most two takes prescribed values $v_i$ at the $u_i$ exactly when $sum_i w_i v_i=0$, by interpolation. For fixed distinct $u_i$ the equation $sum_i w_i z_i=0$ defines a hyperplane in the $z_i$, hence has probability zero by the joint density and Fubini. Thus up to scale a unique nonzero $g in V_5$ vanishes at the four points, namely $g=(x-x_0)z-Q(x)$ with $deg Q<=2$ and $x_0=(sum_i w_i u_i z_i) slash (sum_i w_i z_i)$. Almost surely $x_0!=u_i$ for every $i$, by the same argument with coefficients $w_j (u_j-u_i)$ for $z_j$.

  If $Q(x_0)=0$, division by $x-x_0$ makes the $z_i$ affine in $u_i$, contradicting $sum_i w_i z_i!=0$. Thus $g$ is irreducible and $g=0$ is the graph of $z=psi(x)=Q(x) slash (x-x_0)$ with one pole. Let $C$ be the part of this graph in $K$. We show that $s=10$ if $C$ lies on one side of the line $x=x_0$, and $s=12$ otherwise.

  *Restriction to the curve.* If $2i+3j<=11$, then $j<=3$ and $i+j<=5$. So on the curve $x^i z^j$ is $P(x) slash (x-x_0)^3$ with a polynomial $P$ of degree at most $i+j+3<=8$. The elements of $V_10$ that vanish on the curve are the products of $g$ with elements of $V_5$. So $V_10$ restricts to a space of dimension $14-5=9$, which consists of all $P slash (x-x_0)^3$ with $deg P<=8$. If $2i+3j<=9$, then $i+j<=4$, and on the curve only $deg P<=7$ occurs.

  *A relation.* Take $k$ points of the curve with the distinct values $t_1<dots.c<t_k$ of $x$, and let $lambda_i=(t_i-x_0)^3 product_(j!=i)(t_i-t_j)^(-1)$. By Lagrange interpolation $sum_i lambda_i f(t_i,psi(t_i))=0$ for all $f in V_11$ if $k=10$, and for all $f in V_9$ if $k=9$. The products alternate in sign, and the first factor changes the sign once more at $x_0$.

  *Points of $C$ on both sides.* Take the four types and six more points of $C$, on each side of $x_0$ one more than there are types, such that types and new points alternate there and the first and the last are new. This is possible, because $C$ contains an arc around every type, and on a side without types one point is enough. Then all $lambda_i$ at new points have one sign and those at the types the other. So the mixture plus a small multiple of the relation is another law with the same integrals over $V_11$, and $s>=12$. As $N(6)=7=h+b$, Part 1 of @typical gives $s<=12$.

  *$C$ on one side.* In the same way four types and five new points on this side give $s>=10$. Some $q in V_10$ restricts to $product_i (x-u_i)^2 slash (x-x_0)^3$. On $C$ it has one sign and vanishes at the types only. If a law $nu$ has the same integrals over $V_10$ as the mixture, then $integral g^2 dif nu=0$, so $nu$ is carried by $C$. Then $integral q dif nu=0$, so $nu$ is carried by the four types, and $1,x,x^2,x^3$ determine the weights. So $s<=10$.

  *Both cases occur.* For $(4,16,40)$, $(7,13,40)$, $(5,26,29)$, $(4,6,50)$, divided by $60$, the formula gives $u_1=6 slash 25<x_0=1493957 slash 6104400<99 slash 400=u_2$. For $(4,12,44)$, $(13,18,29)$, $(6,7,47)$, $(4,20,36)$, divided by $60$, it gives $x_0=13328371 slash 38185200>1 slash 3$. As $x<=1 slash 3$ on $K$, here $C$ lies on one side. These strict inequalities persist on open sets.
]

Five types can need exactly eleven trials. A single cubic in $z$ decides when this happens.

#proposition[
  Let all labels be lost among three slots, and let $h=5$. In the setting of @typical the following holds with probability one. Up to scale there is a unique nonzero $f in V_11$ vanishing with its first derivatives at the five types. Then
  $ s=cases(11 & "if " f " has one sign on " K, 12 & "if " f " takes both signs on " K.) $
  Here one sign allows zeros. If the law of the types has positive density, both values have positive probability.
] <five>
#proof[
  *Twelve trials suffice.* With probability one the five points admit interpolation in $V_5$, of dimension five. Hence there are $A,B in V_5$ such that $x^3-A$ and $z^2-B$ vanish at them. The sum of their squares belongs to $V_12$, confining any competitor to their common zeros. There, replacing $x^3$ by $A$ and $z^2$ by $B$ strictly lowers weight at each step. Thus all polynomials reduce to combinations of the six monomials $x^i z^j$ with $i<3$, $j<2$. There are at most six common zeros since polynomials interpolate arbitrary values on any finite set. The six monomials have weight at most seven, so determine all the masses.

  *The sign test.* There are fifteen vanishing conditions on $V_11$, of dimension sixteen. Almost surely they are independent, the coefficient of $x z^3$ in $f$ is nonzero, so $f$ has weight exactly eleven, and its Hessian at each point is nonsingular. Taking the signed maximal minors as coefficients of $f$ makes these tests polynomial. They hold at the configurations in @five-examples. The ranks on $V_10$ and $V_11$ also follow from #cited("Ros")[Theorem 6.1]. Thus Part 4 of @typical gives $s>=11$, and its cone argument gives $s>11$ if $f$ takes both signs. Di Dio and Schmüdgen #cited("DS")[Examples 8.3 and 8.5, numbered 65 and 67 in the preprint] use the same sign-change obstruction for a univariate system with gaps and for ternary sextics. Here the converse also requires control of additional zeros in the feasible region.

  *Excluding extra zeros.* Write $S=(p_1,dots,p_5)$ with $p_i=(x_i,z_i)$ and take $f_S$ given by the minors. The polynomials in $V_11$ vanishing at $S$ form a space of dimension eleven. A basis consists of $f_S$ and its ten partial derivatives in the coordinates of $S$. Indeed each partial vanishes at $p_i$ by differentiation of $f_S (p_i)=0$, since $nabla f_S (p_i)=0$. Differentiating this last identity gives the matrix of gradients of the ten partials at the five points. It is block diagonal with invertible blocks $-nabla^2 f_S (p_i)$.

  Almost surely the $x_i$ are distinct. The basis has no common zero outside $S$, since its span contains $product_i (x-x_i)$ and $z-Q(x)$ for $deg Q<=4$ with $Q(x_i)=z_i$. Thus at any extra zero $y$ of $f_S$ some parameter derivative $partial_j f_S (y)$ is nonzero.

  Let $B$ be the closed set of tuples $S in RR^10$ with $f_S>=0$ on $K$. Fix $j$. The tuples in $B$ admitting $y in K$ with $f_S (y)=0$ and $abs(partial_j f_S (y))>=1 slash l$ form a closed set by compactness of $K$. Take the union over positive integers $l$. For any tuple in this union hold its witness $y$ fixed. The function $t arrow.r.bar f_(S+t e_j) (y)$ has a simple zero at zero, so on one side of $S$ a whole interval of this coordinate line lies outside $B$. Thus $S$ is an endpoint of a complementary interval. There are only countably many endpoints on each such line. Fubini gives measure zero. Take the union over $j$ and repeat for $-f_S$. The tuple has a density by @typical.

  In the one-sign case, almost surely every competitor agreeing through weight eleven is therefore supported on the five points, and $V_5$ determines the masses. The two open sets in @five-examples prove the last assertion.
]

#block(breakable: false)[
  For six and seven types the sign test takes place on a cubic through the types. We only need derivatives along that curve.

  #proposition[
    With three unlabelled slots as in @typical, take $h=6$ or $7$ and put $n=h+7$. Almost surely a unique nonzero $g in V_h$ up to scale vanishes at the types, and $g=0$ is a cubic. Let $C$ be its part in $K$. Among restrictions of $V_n$ to $C$, those vanishing with their tangential derivatives at the types form a space of dimension $h-5$. Then almost surely
    $ s=cases(n & "if some nonzero member has one sign on " C, n+1 & "otherwise".) $
    With a positive density both values have positive probability for each $h$.
  ] <six-seven>
]
#proof[
  Write the types as $(u_i,z_i)$. Almost surely they are interior with distinct $u_i$. We use the following generic facts, verified below. The unique equation in $V_h$ up to scale can be written
  $ g=z^2+A(x) z+B(x), quad deg A<=h-5, quad deg B<=3. $
  It is irreducible, has weight $h$ and $g_z!=0$ at the types. Thus we can use $x$ as a local parameter there.

  *Counting zeros on the cubic.* For $f in V_d$ form the product of its values at the two roots in $z$ of $g=0$. By symmetry this is a polynomial in $x$. It is nonzero unless $g$ divides $f$, by irreducibility. For $h=6$ both roots are $O(abs(x)^(3 slash 2))$ at infinity, so the product has degree at most $d$. For $h=7$ the quadratic term of $A$ is nonzero. One root is of order $abs(x)^2$ and the other is $O(abs(x))$ by their sum and product. Thus the degree bound is $floor(2d slash 3)+floor(d slash 2)$, bounding $i+2j$ and $i+j$ for $2i+3j<=d$.

  For a nonzero restriction each zero contributes at least one to the degree bound, even over a repeated root in $z$. Over two distinct roots the factors are analytic locally and their orders add. At a type $g_z!=0$, so vanishing with the tangential derivative contributes at least two. On any arc with $x$ varying the kernel of restriction in $V_d$ is $g V_(d-h)$. Indeed vanishing there forces the product to vanish identically, and weights add under multiplication. Such arcs lie in $C$ near the types.

  We can prescribe values on any nine or fewer points of the cubic in $V_12$. To isolate one point, group the others by the lines joining them to it. Each group has size at most two since the cubic has no line component. List each group consecutively and pair entry $j$ with entry $j+4$ when present, for $1<=j<=4$. Each pair lies on a line missing the chosen point. Take such a line also for each singleton. The product of these at most four linear polynomials isolates the point.

  *Deciding the size.* We verify below that no nonzero restriction from $V_(n-1)$ vanishes doubly at all the types. Work in the dual of the restriction space, spanned by point evaluations on $C$. The arcs through the types give both directions of differentiation and supply a new point for the perturbation in Part 4 of @typical. Thus the cone argument there gives $s>=n$, since a nonnegative restriction vanishing at the types must vanish doubly there. It gives $s>n$ if the sign test fails. At size $n$ any competitor is carried by $C$ since $g^2 in V_n$. If the test succeeds, it is carried by the zeros of the one-sign restriction. The degree bounds above are $13$ and $16$ respectively, leaving at most one and two extra points after counting the types twice. Interpolation recovers every mass.

  At size $n+1$ take $q in V_(h+1)$ vanishing at the types and independent of $g$, omitting $x^4$ when $h=7$. This is possible since the spaces so allowed have dimensions eight and nine, and the only multiples of $g$ there are scalar multiples. For $h=6$ use $q^2 in V_14$. For $h=7$ the only possible term of weight sixteen in $q^2$ is a multiple of $x^2 z^4$. On $C$ replace $x^2 z$ using $g=0$, reducing the weight to at most fifteen. So in either case agreement forces support on the zeros of $q$ in $C$, at most seven or nine points respectively. Again interpolation gives the masses.

  *Checking the ranks.* Take the types at distinct $t_i$ close to $2$ on the curves
  $ (x,z)=(t^2,t^3) quad (h=6), quad (x,z)=(t+1 slash t,t^2-2t) quad (h=7). $
  Their equations are $z^2-x^3=0$ and $z^2-(x^2-2x-2)z+5-2x=0$. Their discriminants $4x^3$ and $(x-2)^2 (x^2-4)$ are nonsquares. Both $g_z$ and $x'(t)$ are nonzero near $2$ on the parametrised branch.

  On the first curve $V_d$ gives exactly the polynomials of degree at most $d$ with derivative zero at $0$, since every integer at least two is a sum of twos and threes. On the second, for $d=7,13,14$ we get exactly the Laurent polynomials with exponents in $[-3,4]$, $[-6,8]$, $[-7,9]$ respectively, with derivative zero at $1$. Indeed the monomials have these bounds and both coordinates have derivative zero at $1$. The dimensions $N(d)-N(d-7)=7,14,16$ give equality.

  Write $P(t)=product_i (t-t_i)$. On the first curve vanishing at the types in weight six would require a multiple of $P$, and double vanishing in weight twelve a multiple of $P^2$. Both have nonzero derivative at $0$. On the second curve the corresponding candidates in weights seven and thirteen are $t^(-3) P$ and $t^(-6) P^2$, both with nonzero derivative at $1$. Thus $g$ is unique in weight $h$ and the $2h$ tangential conditions, including values, have full rank in weight $n-1$. In weight $n$ the rank stays $2h$, leaving dimension $h-5$.

  These tests suffice almost surely. The coefficients of the monic $g$ are rational functions of the data by interpolation. The rank tests use values and $g_z partial_x-g_x partial_z$ and are polynomial after clearing denominators. For $h=6$ the discriminant $A^2-4B$ has degree three generically, so cannot be a square. For $h=7$ being a square is a polynomial condition after clearing denominators. Choose the leading coefficient of the putative square root to be that of $A$ and match coefficients in descending order. The examples pass all the tests.

  *Both outcomes.* In weight $n$ the nonzero doubly vanishing restrictions in the examples have the forms
  $ P^2 thin (1+c t) quad (h=6, " up to scale"), quad t^(-7) P^2 thin R(t) quad (h=7), $
  where $c=2 sum_i 1 slash t_i$, and $deg R<=2$ with $R'(1)=a R(1)$ for $a=7+2 sum_i 1 slash (t_i-1)$. These are the derivative conditions at $0$ and $1$. Take $R=1+a(t-1)$. Both displayed functions are positive near $2$ except at the types, where their second derivatives are positive. As in @five-examples, place a small copy of $K$ around the point at $2$, inside a neighbourhood where the cubic is a smooth graph. Choose the $t_i$ close enough to $2$ that the types are interior. The test succeeds there.

  Conversely on the first curve the factor $1+c t$ takes both signs. On the second, nonnegativity for all real $t!=0$ would require $t R(t)>=0$ everywhere. This forces $R$ to be a nonnegative multiple of $t$, impossible for nonzero $R$ since $a>1$. Thus for either curve every nonzero candidate takes both signs, even using just regular points of the parametrisation. Finitely many such points suffice by compactness of the unit sphere of candidates and strictness of the signs. Use a large copy of $K$ containing these points and the types in its interior. The test fails there.

  Both conclusions persist on open sets. A fixed complement to $g V_(n-h)$ in $V_n$ remains a complement nearby. The ranks stay fixed, so solving for the $2h$ pivot coefficients gives a continuous basis of doubly vanishing restrictions.

  Around the small copy choose a closed rectangle in the graph neighbourhood. The branch and its first two derivatives vary continuously there since $g_z!=0$. On fixed neighbourhoods of the types the second derivative of the chosen restriction stays positive, giving strict positivity except at the moving double zeros. A sequence of further zeros or negative values elsewhere in the small copy would limit along a subsequence to a nonpositive value on the original compact intersection outside those neighbourhoods.

  In the large copy the finitely many regular points move continuously on the cubic. A sequence of one-sign candidates, oriented to be nonnegative and normalized in the continuous basis, would have a subsequential limit contradicting the strict sign tests at these points. Translation and scaling back to $K$ preserve all the spaces $V_d$.
]

= Limits and open questions <limits>
- *How much can the sizes drop?* For groups failing the symmetry test of @sharp-groups, what are the leading terms of the two sizes as $h$ grows? Losing only the starting point of a cycle gives $beta h$ in both problems for $m>=3$ and $h>=2$.
- *Types chosen at random.* For $m>=3$, does $M_h slash h^(1 slash (m-1))$ converge, and to which limit? By @median-bound this is equivalent to convergence of $s slash h^(1 slash (m-1))$ in probability to a constant. It would even give almost sure convergence since the tail bounds are summable for each fixed $u>0$. What are the exact values for one block of three slots and eight or more types?
- *Exactness of the model.* All results assume that the trials of a group are independent given the type and that the blocks are known.

#show: appendices

= Both constants for random types <both>
Put $r=m-1$ and $k=abs(G)$. Identify $p_1+dots.c+p_m=1$ with $RR^r$, sending $(1 slash m,dots,1 slash m)$ to $0$. Then $G$ acts linearly and faithfully. The simplex $Delta$ becomes a compact convex invariant set containing $0$ in its interior. We prove @constants also for any finite group of invertible linear maps of $RR^r$, $r>=1$, and any such set $Delta$, with $m=r+1$. In this extension the types are orbits of points drawn independently from a positive density on $Delta$, and a report reveals invariant polynomial integrals as in @principle.

Write $P_n$ for real polynomials of degree at most $n$ on $RR^r$ and $A_n$ for the $G$-invariant subspace. A _target_ $S$ consists of $h$ distinct $G$-orbits in $Delta$. Vanishing on $S$ means vanishing on those orbits. The _$1$-jet_ at a point consists of the value and the $r$ first derivatives. We call values or $1$-jets _independent_ on a polynomial space if they can be prescribed freely. This is full row rank of a matrix polynomial in the point coordinates, on either $P_n$ or $A_n$. Thus independence at one choice of points, even complex ones, implies independence at almost every real choice.

#lemma[
  Let $s(S)$ be the least $n$ such that a mixture with positive weights on $S$ agrees on $A_n$ with no other law.
  + $s(S)$ does not depend on the weights, and $S subset.eq S'$ implies $s(S)<=s(S')$.
  + If no nonzero $f in A_n$ is nonnegative on $Delta$ and vanishes on $S$, then $s(S)>n$.
  + If some $f in A_n$ is nonnegative on $Delta$ with zero set exactly $S$, and the values at the orbits in $S$ are independent on $A_n$, then $s(S)<=n$.
] <targets>
#proof[
  *Part 1.* Let $mu$ on $S$ and $nu!=mu$ agree on $A_n$, and let $mu'$ have positive weights on $S' supset.eq S$. For small $epsilon>0$ the law $mu'-epsilon mu+epsilon nu$ agrees with $mu'$ on $A_n$ and differs from it.

  *Part 2* follows from the argument with the convex cone in Part 4 of @typical.

  *Part 3.* If $nu$ agrees with $mu$ on $A_n$, then $integral f dif nu=0$. So $nu$ is carried by $S$, and the values at $S$ determine the weights.
]

Write $underline(s) (h)$ and $overline(s) (h)$ for the largest almost-sure lower bound and the smallest almost-sure upper bound for $s$. They increase weakly in $h$ by Part 1 and are the same for every positive density. For measurability take equal weights by @targets and fix a metric for weak convergence of laws on the compact orbit space. At any given $n$ the tuples admitting a competitor form a countable union of compact sets, restricted to tuples of distinct orbits. Indeed, for each integer $j>=1$ project the compact set of tuples and matching laws at distance at least $1 slash j$ from the target law. Our goal is
#eq[$ abs(underline(s) (h)-s_-)<=2r k, quad abs(overline(s) (h)-s_+)<=2r k. $] <goal>
For the positive-probability assertions in @goal it suffices to find a nonempty open set of targets near each end, by positivity of the density.

== Changing a few types
For permutations the $D(n)$ orbit sums in @reports form a basis of $A_n$. Indeed they have disjoint monomial supports and a homogeneous form vanishing on the simplex vanishes on the positive orthant by scaling. Their span includes the constant function, so $dim A_n=D(n)$ even though the report probabilities sum to one. For general finite linear groups use $D(n)=dim A_n$ for $n>=0$, zero otherwise, and take $a=k$.

In either setting $beta<=k$. For $x in Delta$ and $y in CC^r$ outside its orbit, choose a real linear form $ell$ nonzero on every $g y-x$, $g in G$. Then $q_x (z)=product_(g in G) ell(g z-x)$ lies in $A_k$ and $q_x (x)=0!=q_x (y)$.

#proof(of: [@fluctuations])[
  *Part 1.* In $A_a$ there are $r$ functions with independent differentials at a general point. For $a=k$ take the map of @folding below. For permutations with $a=m$ use the elementary symmetric functions $e_2,dots,e_m$ as in @typical.

  Put $j=ceil(D(n-a) slash m)$. We claim that the jet map on $A_n$ gains rank $m$ at each of $j$ successive interior points. After $i<j$ points the $m i<D(n-a)$ homogeneous jet conditions leave a nonzero $f in A_(n-a)$ with zero jets there. Choose the next point on a new orbit where $f!=0$ and the differentials above are independent. Both conditions hold on dense open sets. With constants, $A_a$ gives arbitrary jets at this point. For $g in A_a$ the product $f g in A_n$ has zero earlier jets and new jet
  $ (f g, f nabla g + g nabla f). $
  We can solve first for $g$ at the point and then for $nabla g$. Thus the kernel of the earlier jet map supplies all $m$ new entries.

  The remaining kernel in $A_n$ has dimension $D(n)-m j$. While it is nonzero, add an interior orbit where some member is nonzero. Each such value condition drops the dimension by one. So $j+D(n)-m j=D(n)-r j$ orbits suffice for the jet map to have zero kernel, even when $j=0$. By the polynomial rank test the same holds almost surely for $h>=D(n)-r j$. A nonnegative polynomial vanishing at interior points has zero jets there. Apply Part 2 of @targets.

  *Part 2.* With probability one the values at any $d<=D(t)$ of the sampled points are independent on $A_t$. Indeed evaluations span the dual since a polynomial vanishing on the interior is zero. Choose $d$ independent ones and apply the rank test. When $d=h$, $t>=beta$ and $D(t)>=h+m$, the trisecant argument of Part 1 of @typical gives $s<=2t$. Use a basis of $A_t$ including $1$ as projective coordinates. The complex image closure is irreducible of dimension at most $r$ and lies in no hyperplane. On $Delta$ the coordinates separate orbits by $t>=beta$, which suffices to identify the common zeros there.

  For the other bound we adapt #cited("Newm")[Proposition A.4]. Given independent evaluations at $x_1,dots,x_d$, choose $f_i in A_t$ with $f_i (x_j)=bold(1)_(i=j)$ and $sum_i f_i=1$, taking $f_d=1-sum_(i<d) f_i$. The products
  $ f_i (x)(q(x)-q(x_i)), quad q in A_beta, $
  have just these orbits as common zeros on $Delta$. At any other point some $f_i$ is nonzero and some $q$ separates the point from $x_i$. Sum the squares of a basis of the span of these products to obtain $P in A_(2(t+beta))$ positive off the chosen orbits and zero there. For $d=h$ use Part 3 of @targets. For one block use $e_2,dots,e_b$ as $q$, giving $2(t+b)$ by batches of sizes $t,t,b,b$.

  *Part 3.* Let $X,Y$ be lists of $h$ distinct orbits differing in $d<=D(t)$ places. Suppose the new entries of $Y$ have independent evaluations on $A_t$. Then
  $ s(Y)<=s(X)+2(t+beta). $
  For $d=0$ this is immediate. Otherwise form $P$ for just the $d$ new entries. If two laws, one on $Y$, agree through the size on the right, multiplying both by $P$ gives measures agreeing on $A_(s(X))$. They are equal, by normalising and using Part 1 of @targets on the unchanged subset of $X$, or because both masses are zero. Thus the original laws agree off the changed entries and the $f_i$ recover the remaining masses.

  For permutations and $d>=1$ one can take $t=ceil((r! thin k thin d)^(1 slash r))-1$, since $k D(t)>=binom(t+r,r)>=(t+1)^r slash r!$. When $Y$ comes from independently redrawing $d$ entries of a random $X$, the comparison applies in both directions almost surely.

  Now fix $t$ as in the theorem. Take a nonempty compact subset $B$ of the lists of distinct orbits with $s<=z$. Let $H$ count the fewest entries to change to reach $B$. Its sublevel sets are closed by compactness and changing one entry changes $H$ by at most one. For a random list $Y$, almost surely every subset of at most $D(t)$ entries has independent evaluations on $A_t$. Thus if $H(Y)<=D(t)$ we can compare $Y$ with a nearest list in $B$, giving $s(Y)<=z+2(t+beta)$.

  Let $X$ be an independent copy of $Y$. The event $X in B$, #box[$s(Y)>z+2(t+beta)$] therefore implies $H(Y)-H(X)>=D(t)+1$ almost surely. The difference has mean zero. Expose the $2h$ independent entries in turn. Each increment of the conditional mean lies, given the past, in an interval of length at most one. Iterating Hoeffding's lemma gives
  $ EE exp(lambda(H(Y)-H(X)))<=exp(h lambda^2 slash 4). $
  Use Markov's inequality with $lambda=2(D(t)+1) slash h$ and approximate the probability of $s<=z$ from inside by compact sets.
]

By separation with $q_(x_i)$ above, the products in Part 2 with $q in A_k$ have just the target orbits as common zeros even over $CC$. Almost surely no $g!=1$ fixes $x_i$. Hence the differentials of $f_i q_(x_i)$ there include nonzero multiples of all general $ell$, giving simple zeros. Invariance gives the same at all orbit points. For $k j>t$ the degree-$k j$ polynomials #box[$F_l^j-sum_i F_l (x_i)^j f_i$] also vanish on the target and exclude common zeros at infinity by @folding.

== Double points on a grid
Let $NN$ contain $0$. For $q in NN^r$ write $abs(q)=q_1+dots.c+q_r$ and $abs(q)_oo=max_i q_i$. For integers $n>=0$ put $X(n)={q in NN^r: abs(q)+abs(q)_oo<=n-1}$. Then
$ n^r slash (r+1)! <=abs(X(n))<=(n+r)^r slash (r+1)!. $
For $n=0$ the set is empty. For $n>=1$ consider the region ${x>=0:abs(x)+abs(x)_oo<1}$. The part with $x_1>=dots.c>=x_r$ is given by $x_j=u_j+dots.c+u_r$, $u_l>=0$ and $sum_l (l+1)u_l<1$. So it has volume $1 slash (r!(r+1)!)$, and there are $r!$ such parts. The half-open unit cubes based at points of $X(n)$ cover the dilate of the region by $n$, since rounding each coordinate down gives an integer point with $abs(q)+abs(q)_oo<n$. The cubes lie in its dilate by $n+r$. In particular $abs(X(n))=n^r slash (r+1)!+O(n^(r-1))$ as $n arrow.r infinity$.

For each coordinate $i$ choose real numbers $alpha_(i,0)<alpha_(i,1)<dots$, and put $alpha(q)=(alpha_(1,q_1),dots,alpha_(r,q_r))$.

#lemma[
  The $1$-jets at the points $alpha(q)$ with $q in X(n)$ are independent on $P_n$.
] <grid>
#proof[
  Use the Newton polynomials $p_(i,v)(x)=product_(j<v)(x-alpha_(i,j))$ and $pi_q (x)=product_i p_(i,q_i)(x_i)$. On the grid indexed by $X(n)$ only the $pi_q$ with $q in X(n)$ can be nonzero since the index set is closed under coordinatewise decrease. They give a triangular evaluation matrix with nonzero diagonal in order of increasing $abs(q)$. Thus in $f=sum_(abs(q)<=n) c_q pi_q$ the prescribed values fix exactly these coefficients.

  For $partial_i f$ group the indices by the tuple $u$ left after omitting coordinate $i$. Write $(u,v)$ for the index with $v$ inserted at $i$ and $w_u$ for the Newton product over the other coordinates. Then
  $ partial_i f=sum_u w_u g'_u (x_i), quad g_u=sum_(v=0)^d c_(u,v) p_(i,v), quad d=n-abs(u). $
  Put $b=abs(u)_oo$, with $b=0$ for the empty tuple, and $L=min(floor((d+1) slash 2),d-b)$. The indices $(u,v)$ in $X(n)$ are exactly those with $0<=v<L$. Skip groups with $L<=0$. By the same triangular matrix, prescribing the values of $partial_i f$ on the grid is equivalent to prescribing its Newton coefficients indexed by $X(n)$. For fixed $u$ these are the first $L$ Newton coefficients of $g'_u$, equivalent to its values at $alpha_(i,0),dots,alpha_(i,L-1)$.

  Reserve for this group the $L$ coefficients with
  $ B<=v<B+L, quad B=max(L,b+1). $
  These fit since $2L<=d+1$ and $b+L<=d$. They are free since $v>=L$, and reserved only once since $v$ is the unique largest coordinate. After reserving coefficients for all groups, set the remaining free ones to zero.

  Solve the groups in order of increasing $b$, across all $i$. For $L<=v<B$, a coefficient reserved elsewhere has a unique largest coordinate equal to $b$, so all its other coordinates are smaller than $b$ and it has already been found. For $v>=B+L$ no other group can reserve the coefficient. Thus only the reserved block remains to be found. Its contribution before differentiation is $p_(i,B) Q$ for arbitrary univariate $Q$ of degree less than $L$. At the first $L$ nodes $p_(i,B)$ has simple zeros, so interpolation of $Q$ prescribes all the required derivatives.
]

#lemma[
  Let $n>=2$ be even, and let $U subset.eq RR^r$ be open and not empty. There is $f in P_n$ that is zero at exactly $abs(X(n))$ points of $RR^r$, all of them in $U$, and positive elsewhere. Its second derivative at the zeros is positive definite, and the $1$-jets at the zeros are independent on $P_n$.
] <manyzeros>
#proof[
  We start with a polynomial vanishing on a full grid and remove the unwanted zeros by perturbation. Let $kappa=n slash 2$ and $B={0,dots,kappa-1}^r$. Choose the $alpha_(i,j)$ such that $alpha(B) subset U$. As $2abs(q)_oo<=n-1$ for $q in X(n)$, we have $X(n) subset.eq B$. For $a in NN^r$ with all $a_i<=kappa$ let $pi_a (x)=product_i product_(j<a_i)(x_i-alpha_(i,j))$. For $q in B$ we have $pi_a (alpha(q))>0$ if $q_i>=a_i$ for all $i$, and $pi_a (alpha(q))=0$ otherwise. Put
  $ f_0=sum_i product_(j<kappa)(x_i-alpha_(i,j))^2, quad g=sum_a pi_a, $
  where $a$ runs over the minimal elements of $NN^r without X(n)$ in the coordinatewise order. If $a$ is one of them and $a_i$ is a largest coordinate, then lowering $a_i$ by $1$ gives an element of $X(n)$. So $(abs(a)-1)+(abs(a)_oo-1)<=n-1$, and $abs(a)<=n$ because $abs(a)_oo>=1$. Also $abs(a)_oo<=kappa$ since otherwise the lowered element still has a coordinate at least $kappa$. Thus $g in P_n$. The set $X(n)$ contains every point coordinatewise below any of its elements. So $g=0$ on $alpha(X(n))$ and $g>0$ on $alpha(B without X(n))$. The function $f_0 in P_n$ is nonnegative with zero set $alpha(B)$, its second derivative there is positive definite, and $f_0 (x)>=c abs(x)^n$ for large $abs(x)$ with some $c>0$.

  For small $t>0$ the function $f_0+t g$ has exactly one critical point $y_q (t)=alpha(q)+O(t)$ near $alpha(q)$ for $q in X(n)$. Its value there is $O(t^2)$. By @grid the $1$-jets at the points $y_q (t)$ are independent on $P_n$ for small $t$. So there is $c_t in P_n$ with coefficients $O(t^2)$ that has the same $1$-jets there as $f_0+t g$. Put $f=f_0+t g-c_t$, with $t$ small. Near $alpha(q)$ with $q in X(n)$ its second derivative is positive definite, so it is positive except at $y_q (t)$. Near $alpha(q)$ with $q in B without X(n)$ it is at least $t g-c_t>0$. Elsewhere $f_0$ is at least a positive constant times $(1+abs(x))^n$, and $abs(t g-c_t)$ is at most $O(t)(1+abs(x))^n$.
]

#lemma[
  Let $f in A_D$ be nonnegative on $Delta$ with zero set exactly $S$. Let the points of $S$ be interior points of $Delta$ that no element of $G$ except $1$ fixes, let the second derivative of $f$ be positive definite there, and let the $1$-jets at $S$, with one point for each orbit, be independent on $A_D$. Then $s(S')<=D$ for all targets $S'$ in a neighbourhood of $S$.
] <near>
#proof[
  For $S'$ near $S$ the jet map still has full row rank. Subtract from $f$ an element of $A_D$ matching its $1$-jets at $S'$. Choosing a fixed invertible minor gives a correction tending to $0$ as $S'$ tends to $S$. The difference has zero $1$-jets at $S'$. Near $S$, positive definite second derivative gives positivity except at $S'$. Elsewhere on $Delta$ use compactness. Now apply Part 3 of @targets.
]

== From no group to a finite group
We need to replace each ordinary point by many orbits while controlling the degree. The map $F$ in @folding replaces a point $y$ by its inverse image, consisting locally of $k^(r-1)$ orbits. Composition with $F$ multiplies degrees by $k$. In the reverse direction summing over each fibre divides the degree bound by $k$ (@lifting). To transfer interpolation we must also separate the points of a single fibre. This costs at most $r(k-1)$ additional degrees, independent of the number of fibres.
#lemma[
  There are invariant polynomials $F_1,dots,F_r$ on $RR^r$, all of degree $k$, whose leading forms have only the common zero $0$ in $CC^r$, and a nonempty open set $U subset.eq RR^r$ such that for every $y in U$ the equation $F(x)=y$ has exactly $k^r$ solutions $x in CC^r$. All of them are real interior points of $Delta$, and no element of $G$ except $1$ fixes any of them. So they form $k^(r-1)$ orbits.
] <folding>
#proof[
  For linear forms $ell_1,dots,ell_r$ let $F_i (x)=product_(g in G)(ell_i (g x)-1)$. The solutions of $F(x)=0$ are the solutions of the systems $ell_i (g_i x)=1$, $i=1,dots,r$, for the $k^r$ tuples $(g_1,dots,g_r)$. For general $ell_i$ we want each system to have a unique solution solving no other system. The first condition requires a nonzero determinant. Given it, the second requires at least one of $r$ polynomials in the coefficients of the $ell_i$ to be nonzero. It suffices to exhibit a choice for each condition separately. We can then impose them all at once, since a finite product of nonzero polynomials is nonzero.

  For the tuple $(g_i)$ take $ell_i=x_i compose g_i^(-1)$. Then the forms $ell_i compose g_i$ are independent, and there is one solution. Now let $(g'_i)$ be another tuple with, say, $g'_i!=g_i$. Let $x^0$ be a point that no element of $G$ except $1$ fixes. Then $g_i x^0!=g'_i x^0$. Choose $ell_i$ with $ell_i (g_i x^0)=1$ and $ell_i (g'_i x^0)!=1$. The forms taking value one at $x^0$ span the dual space. So we can complete $ell_i compose g_i$ to a basis with further forms $ell_j compose g_j$ taking that value. Thus $x^0$ solves the first system and not the second.

  If an element $g!=1$ of $G$ fixed the solution $x$ for $(g_i)$, then $x$ would also be the solution for $(g_i g)$, a contradiction. The leading forms $product_g ell_i compose g$ have only the common zero $0$, because the $r$ forms $ell_i compose g_i$ are independent. By Bézout’s theorem $F(x)=y$ has $k^r$ solutions, counted with multiplicity. For $y=0$ these are distinct real points. At each point just one factor of each $F_i$ vanishes, so the rows of the derivative are nonzero multiples of the independent forms for its tuple. By the implicit function theorem the conclusions persist for all real $y$ near $0$. If we replace $F(x)$ by $F(x slash lambda)$ with small $lambda>0$, the solutions move into the interior of $Delta$.
]

#lemma[
  Let $F$ and $U$ be as in @folding, and $L=k^r$.
  + There are real polynomials $b_1,dots,b_L$ of degree at most $r(k-1)$ such that every polynomial $f$ on $RR^r$ can be written in exactly one way as $f=sum_j b_j a_j (F)$ with polynomials $a_j$.
  + For a polynomial $f$ of degree at most $n$ let $(T f)(y)$ be the sum of $f$ over the solutions of $F(x)=y$, with multiplicity. Then $T f$ is a polynomial of degree at most $n slash k$.
  + Let $Y subset U$ be finite. If the $1$-jets at $Y$ are independent on $P_n$, then the $1$-jets at the orbits in $F^(-1)(Y)$ are independent on $A_D$ with $D=k n+r(k-1)$. The same holds for values in place of $1$-jets.
] <lifting>
#proof[
  *Part 1. An explicit basis.* For the map constructed in @folding write the leading form of $F_i$ as $H_i=product_(j=1)^k L_(i,j)$ with linear factors. Choosing one factor from each row $i$ always gives independent linear forms. For $0<=alpha_i<k$ put
  $ b_alpha=product_(i=1)^r product_(j=1)^(alpha_i) L_(i,j). $
  For fixed $d$ we claim that the $b_alpha H^gamma$ with $abs(alpha)+k abs(gamma)=d$ span the homogeneous polynomials of degree $d$. Start with empty products and a polynomial of degree $d$. At each step, if the remaining homogeneous polynomial has positive degree, write it as a sum of the next factors $L_(i,alpha_i+1)$ times polynomials of degree one less. This is possible by independence. Append each factor in its row, moving a completed row into $H^gamma$ and restarting that row at zero. After $d$ steps only constants remain.

  These products are as numerous as the monomials of degree $d$, by writing each exponent vector uniquely as $alpha+k gamma$. They therefore form a basis. Replacing $H$ by $F$ preserves the highest homogeneous parts, so the $b_alpha F^gamma$ with $abs(alpha)+k abs(gamma)<=d$ form a basis through degree $d$. Grouping by $alpha$ proves the assertion.

  More generally, without the factorisation, the $H_i$ have only the common zero $0$, so form a homogeneous system of parameters. By the Cohen–Macaulay property of a polynomial ring they form a regular sequence. Thus quotienting by each in turn multiplies the Hilbert series by $1-t^k$, giving $(1+t+dots.c+t^(k-1))^r$ for the final quotient. Lift a homogeneous basis of it to $b_j$. Reduction modulo the $H_i$ and induction on degree give spanning by the $b_j H^gamma$. The same count and leading term argument apply.

  *Part 2. Summing over a fibre.* Expand $f b_j$ in this basis. Its coefficient at $b_j$ is a polynomial in $F$ of degree at most $n slash k$, since any contributing term has $deg b_j+k abs(gamma)<=deg b_j+n$. Summing these diagonal coefficients gives the trace of multiplication by $f$.

  Setting $F=y$ leaves the $b_j$ as a basis of the complex polynomial ring modulo the equations $F_i-y_i$. At a simple fibre, evaluation identifies this quotient with the functions on the fibre and the trace is the sum of the values of $f$. In general the quotient splits by the Chinese remainder theorem into local algebras at the solutions. On the summand at $x$, multiplication by $f-f(x)$ is nilpotent, since the maximal ideal of a finite-dimensional local algebra is nilpotent. Thus the contribution to the trace is $f(x)$ times the dimension of this summand, the multiplicity at $x$.

  *Part 3. Interpolating on all fibres at once.* Let $x_l (y')$, $1<=l<=L$, be the local inverse branches near $y in Y$. At $y$ all $L$ points are simple by Bézout’s count. Thus $B(y')=(b_j (x_l (y')))_(l,j)$ is invertible at $y$ by Part 2. Prescribing jets on the fibre is equivalent, by the chain rule, to prescribing the jets of the vector $w=(f compose x_l)_l$ at $y$. For $f=sum_j b_j a_j (F)$ and $a=(a_j)_j$ we must solve there
  $ B a=w, quad B partial_i a=partial_i w-(partial_i B)a quad (1<=i<=r). $
  Solve first for the values and then for each derivative. Independence at $Y$ supplies polynomials $a_j in P_n$ realising all these data, so $deg f<=D$. For invariant interpolation extend the desired jets from one representative per orbit by the group action. The stabilisers are trivial, so this is unambiguous. Averaging the interpolant over $G$ preserves these jets. For values alone use just the first system.
]

== Points of Gaussian type
A quadrature rule with positive weights gives the obstruction we need for the upper endpoint. A nonnegative polynomial vanishing at all nodes has zero integral whenever the rule is exact.
#lemma[
  Let $M>=0$ be an integer and let $U subset.eq RR^r$ be open and not empty. There are an open set $Omega subset.eq U$ and a set $Y subset Omega$ of $binom(M+r,r)$ points such that the only $f in P_(2M+1)$ with $f>=0$ on $Omega$ and $f=0$ on $Y$ is $0$.
] <gauss>
#proof[
  Put $q=M+r$. The Gauss rule on $[-1,1]$ with nodes $tau_1,dots,tau_q$ has positive weights and is exact through degree $2q-1$. For $t in RR^r$ let $e(t)=(e_1 (t),dots,e_r (t))$ be the elementary symmetric polynomials and $delta(t)=product_(i<j)(t_i-t_j)^2$. The choices of $r$ distinct nodes as entries of $t$ give $binom(q,r)$ distinct points $e(t)$ forming $Y_0$. For $f in P_(2M+1)$, $f(e(t))$ has degree at most $2M+1$ in each $t_i$ since each $e_j$ has degree one in each entry separately. So $f(e(t))delta(t)$ has degree at most $2M+1+2(r-1)=2q-1$ in each $t_i$, and the product rule gives its integral over $[-1,1]^r$. The factor $delta$ removes repeated nodes. If $f=0$ on $Y_0$ and $f>=0$ on $e([-1,1]^r)$, the integral is $0$, so $f=0$ on $e([-1,1]^r)$. This set has an interior point, so $f=0$. This recovers the rule of Berens, Schmid and Xu #cited("BSX") as described by van Diejen and Emsiz #cited("DE")[Remark 4.1]. An affine map takes an open ball that contains $e([-1,1]^r)$ into $U$. Let $Omega$ and $Y$ be the images of the ball and of $Y_0$.
]

== The two endpoints
#proof(of: [@constants])[
  Use $C=2r k$, put $v=(r! thin k thin h)^(1 slash r)=s_+ slash 2$ and write $B(n)=binom(n+r,r)$ for $n>=0$, zero otherwise. Take $F,U$ from @folding.

  *Almost-sure lower bound.* Restrict $A_n$ to the hyperplane $ell(x)=1$ for a general linear form $ell$. An invariant vanishing there is divisible by the $k$ distinct factors $ell(g x)-1$, $g in G$, and the quotient by their product is invariant. Thus
  $ D(n)-D(n-k)<=B(n)-B(n-1), quad k D(n)<=B(n+k-1). $
  Indeed the restriction has kernel of dimension $D(n-k)$ and rank at most $binom(n+r-1,r-1)$. For the second bound sum the first over all nonnegative $n,n-k,dots$, using that each first difference of $B$ is at most the mean of $k$ consecutive differences starting there.

  #block(breakable: false)[
    Write $H=D(n)-r ceil(D(n-a) slash (r+1))$. Since $a<=k$, the same increasing differences give
    $ (r+1) k H &<= k D(n)+r k (D(n)-D(n-k)) \
      &<= B(n+k-1)+r k (B(n)-B(n-1)) \
      &<= B(n+k-1+r k)<=(n+C)^r slash r!. $
    The last inequality uses $k-1+r k+r=C-(r-1)(k-1)<=C$. Thus for $0<=n<=s_- -C$ we have $H<=h$ and $s>n$ almost surely by @fluctuations.
  ]

  *Positive probability near the lower end.* Let $n$ be the least even integer at least $s_- slash k$, so $n>=2$. Take $f in P_n$ and its zeros $Y subset U$ from @manyzeros. The polynomial $f(F)$ is invariant and nonnegative of degree at most $k n$. By the cube bound above @grid its zeros form
  $ k^(r-1) abs(X(n)) >= k^(r-1) n^r slash (r+1)! >= h $
  orbits. The Hessian there is positive definite since $F$ is a local diffeomorphism. By Part 3 of @lifting the jets are independent on $A_D$ for $D=k n+r(k-1)$. If $r>=2$, rounding up to an even integer gives $D<s_-+(r+2)k-r<=s_-+C$. If $r=1$, then $s_- slash k=2h=n$ and $D=s_-+k-1$. Apply @near to the full list of zero orbits, where both the jet and Hessian conditions hold. Now discard surplus orbits. Coordinate projection is open, and by Part 1 of @targets deletion cannot raise $s$ for any positive weights on the remaining $h$ orbits. This proves $s<=s_-+C$ on a nonempty open set.

  *Almost-sure upper bound.* Put $t=ceil(v)-1$, so $B(t)>=(t+1)^r slash r!>=k h$. For permutations $k D(t)>=B(t)$ by counting reports. Thus @fluctuations gives $s<=2(t+beta)<s_++2k<=s_++C$ almost surely.

  For a general finite linear group we use $k D(t+k-1)>=B(t)$. To see this, let $R$ denote averaging over $G$ and choose a linear form $ell$ with distinct translates, possible by faithfulness. The map
  $ p arrow.r.bar (R(ell^j p))_(j=0)^(k-1) $
  injects $P_t$ into $k$ copies of $A_(t+k-1)$. Indeed, at a general $x$ the $k$ numbers $ell(g x)$ are distinct, so Vandermonde inversion recovers the values $p(g x)$ from these averages. By @fluctuations, #box[$s<=2(t+k-1+beta)<s_++4k-2$] almost surely, enough for $r>=2$. For $r=1$ only $plus.minus 1$ can act, so $k<=2$. Then $t=k h-1$ and #box[$s<=s_++4k-4<=s_++C$].

  *Positive probability near the upper end.* Let $M=floor(v slash k)-r$. If $M<0$, then $s_+<C$ and there is nothing to prove. Otherwise take $Omega,Y$ from @gauss. The orbits in $F^(-1)(Y)$ form a target $S$ of size $k^(r-1) B(M)<=h$ since $r! B(M)<=(M+r)^r<=(v slash k)^r$. Put $n=2k(M+1)-1$ and let $f in A_n$ be nonnegative on $Delta$ and vanish on $S$. By Part 2 of @lifting the trace $T f$ has degree at most $floor(n slash k)=2M+1$. Over $Omega subset.eq U$ all the points of every fibre are in $Delta$, so $T f>=0$ there. It vanishes on $Y$ since we kept every orbit over each node. So $T f=0$ by @gauss. Every summand is nonnegative on these fibres. Thus $f$ vanishes on the open set $F^(-1)(Omega)$ and is zero.

  The unit-norm polynomials in $A_n$ nonnegative on $Delta$ form a compact set. The maximum of such a polynomial on $S$ therefore has a strictly positive minimum, which stays positive for all nearby targets. By Part 2 of @targets these targets have $s>n$. Now add any further distinct interior orbits to reach $h$. By Part 1 this cannot decrease $s$, so $s>=2k(M+1)>s_+ - C$ on a nonempty open set. Both open sets have positive probability by the density assumption.
]

= Five double zeros for three slots <five-examples>
For @five we need five isolated points close together on a real curve of weight eleven. Each will come from two conjugate values of a complex parameter.

Choose distinct real $s_i$ near $1$, $1<=i<=5$, with elementary symmetric functions $E_j$. Put
$ k=E_5 frac(E_2+sqrt(E_2^2-4 E_4),2 E_4), quad a=k^2 slash E_5. $
Put $C=E_1$, $D=k E_4 slash E_5$, $J=a E_3-k(a+C)$. These choices give the identity
$ (s^3-C s^2+D s-k)(k+a s^2)-J s^2=a product_i (s-s_i), $
by comparing coefficients, using $D+k slash a=E_2$. Take
$ X(t)=t^2-a t-k slash t, quad Z(t)=t^3+c t^2+d t+J slash (t-a), $
where $2a+c=C$ and $a^2+a c+d=D$.

*The three branches.* For a value $x=X(s)$ the other roots $u,v$ of $X(t)=x$ have $u+v=a-s$ and $u v=k slash s$. At the limiting choice $s_i=s=1$, we have $k=1+2 slash sqrt(5)$, $a=k^2$, $J!=0$ and $(a-1)^2<4k$. Thus near this choice the three roots are simple, one real and two nonreal conjugates, and none is a pole of $Z$. They vary smoothly with real $x$. Now
$ frac(Z(u)-Z(v),u-v)=s^2-C s+D-k slash s-frac(J s,k+a s^2)
  =frac(a product_i (s-s_i),s(k+a s^2)). $
Thus $Z(u)$ is real just at the five distinct values $x_i=X(s_i)$ nearby, and its imaginary part has a simple zero at each. The third value $Z(s)$ differs there, even in the limit. Indeed equality of all three would give the same divided difference zero with $u$ in place of $s$, impossible since $u$ is nonreal.

*The equation.* Write
$ f(x,z)=(x-X(a)) product_(X(t)=x) (z-Z(t)). $
This is a polynomial. Multiplication by $x-X(a)$ leaves symmetric polynomials in the roots since $product_(X(t)=x)(t-a)=a(x-X(a))$. For $x arrow.r infinity$, scaling $t$ by $sqrt(x)$ in $t^3-a t^2-x t-k=0$ gives two roots asymptotic to $plus.minus sqrt(x)$. The third tends to zero since the product is $k$. Hence the coefficient of $z^j$ grows at most as $O(abs(x)^(1+3(3-j) slash 2))$, giving weight at most eleven. The term $x z^3$ attains it.

Near the five points $(x_i,z_i)$, with $z_i$ the common value at $x_i$, the product of the conjugate factors is
$ (z-Re Z(u))^2+(Im Z(u))^2. $
Its Hessian is positive definite at the zeros by simplicity, and the remaining factors are nonzero there. The five points approach one point as all $s_i$ tend to $1$. A fixed small rectangle around this limit excludes the real branch $z=Z(s)$ and $x=X(a)$, so $f$ has one sign there and no other zeros.

*Uniqueness.* If $g in V_11$ vanishes doubly at the five points, $g(X(t),Z(t))$ has ten double zeros. Its only possible poles at $infinity,0,a$ have orders at most $11,5,3$. Hence it vanishes identically. For general $x$ the three values of $Z$ are distinct, so $g$ is proportional to $f$ in $z$. Its coefficient of $z^3$ is affine in $x$ and vanishes at $X(a)$, by dividing by $Z(t)^3$ and taking $t arrow.r a$. Thus $g$ is a constant multiple of $f$.

*Two open sets.* Put a small copy of $K$ inside the rectangle with the limiting point in its interior. Choose the $s_i$ close enough that all five points are interior. Alternatively use a larger copy also containing $(x_1,Z(s_1))$ in its interior, where $f$ changes sign at a simple root in $z$. Pull back to $K$ by translation and scaling, preserving each $V_n$. The coefficients given by minors vary continuously, so both signs persist in the second case. In the first, after fixing the sign, positive definite Hessians give strict positivity off the moving zeros in small balls, and compactness gives positivity elsewhere.

= Estimation with a common group size <sampling>
We prove @risk. Throughout this appendix put $delta=n^(-1 slash 2)$. We start with the two lower bounds. For the estimator the key step is to recover the coordinates of all types by interpolating quantiles. The statistical argument uses bounded functions of the counts. We defer their exact computation to @implementation.

== Why the two costs are necessary <risk-lower>
To compare the laws of many reports we use the squared Hellinger distance $H^2(P,Q)=sum_x (sqrt(P(x))-sqrt(Q(x)))^2$. It bounds squared total variation from above, cannot increase under a randomisation and is subadditive for independent products. These facts follow from Cauchy–Schwarz and multiplication of the affinities $sum_x sqrt(P(x) Q(x))$. If two laws on types have distance $w$ and their data have total variation at most $1 slash 2$, the larger expected error is at least $w slash 4$. Integrate the triangle inequality against the common part of their data laws.

#proof(of: [lower bound of @risk])[
  *Nearby types.* Use the first pair in Part 3 of @stable, with $2h$ interpolation nodes including zero, and write $L=L_h$. For $n rho^2<=1 slash 4$, the calculation of @shrink also gives
  $ H^2 <= C(n rho^2)^L. $
  Indeed the sum of the two densities with respect to $P_0$, after averaging over $G$, is bounded below by a positive constant. For $b=1$ one mixture puts fixed positive mass at $p^0$ by our choice of nodes. For #box[$b>=2$] the mean over $G$ of each displacement $g u$ is zero. In the logarithm of the likelihood use #box[$log(1+x)>=x-2x^2$] for $abs(x)<=1 slash 2$ and average over $G$. Jensen bounds each averaged density below by $exp(-2n rho^2)$. Consequently the squared difference of square roots integrates to at most a constant times the squared-density integral already bounded in @shrink. Forgetting the labels can only decrease this distance.

  Take $rho=c delta N^(-1 slash (2L))$ with $c>0$ small enough. The product distance in total variation is at most $1 slash 2$, and the laws on types are separated by a constant times $rho$.

  *Unknown weights.* For $h>=2$, use two fixed different orbits with weights $1 slash 2,1 slash 2$ and perturb them by $plus.minus c slash sqrt(N)$. Even observing the type identities gives squared Hellinger distance at most $C c^2 slash N$ per group, yielding the other term. Below $L_h$ use the two indistinguishable mixtures of @main. There are only finitely many such positive group sizes.
]

== Recovering a mixture from scalar moments

For the upper bound we need to solve two problems. The first is geometric. Given approximate moments of some projections of a random vector, recover its distribution without searching over possible sets of atoms. The second is statistical. Find a vector whose projected moments are easy to measure from a report and whose coordinates distinguish close types on the scale $delta$.

*From moments to quantiles.* Let $X$ take at most $h$ values in $[0,m]^m$ and let $q>=h$. Suppose the scalar projections $Y_v=v dot X slash (2m b)$ used below take values in $[0,1]$. The normalisation will be convenient for counts. Put $J_q=2(m-1)binom(q,2)+1$. Take
$ v(t)=(1,t,dots,t^(m-1)), quad t=j slash (m J_q) quad (1<=j<=m J_q). $
Divide the grid into $J_q$ runs of $m$ consecutive values. Call a run good if its $m$ projections put the support in the same strict order. A strict majority are good. For each pair with difference $u$, the nonzero polynomial $v(t) dot u$ has degree at most #box[$m-1$]. Each root spoils at most one run since the closed intervals of the runs are disjoint. Sum over pairs.

Suppose we have rational estimates of the projected moments through order $2q-1$ with errors at most $e>=1 slash N$. For each run we construct a rational law on at most $m q$ points. For each good run the resulting $hat(X)$ admits a coupling to $X$ satisfying, for $s=h+q-1$,
#eq[$ (EE norm(hat(X)-X)_oo^s)^(1 slash s)<=C_m q^(C_m) e^(1 slash s). $] <recover-points>
The procedure uses only the moment estimates, $q,N,m$ and $b$. It is defined even if $q<h$. The improved exponent for $h<q$ lets us adapt to the unknown order.

For each projection we seek a law on at most $q$ points of the grid $0,1 slash N,dots,1$. We use a rational version of moment projection and Gauss quadrature #cited("WY")[preprint, Algorithm 2]. Minimise the largest moment error over all laws on this grid by linear programming. Tian, Kong and Valiant #cited("TKV")[Algorithm 1] fit binomial moments on a similar grid by minimising a weighted sum of absolute errors. Rounding the true law to the grid gives error at most $e+2q slash N$.

If the fit has more than $q$ points, form its monic orthogonal polynomial of degree $q$ by linear equations. The Gram matrix on degrees below $q$ is positive definite by the support size. Its $q$ simple zeros in $[0,1]$ carry a probability law giving exactly the fitted moments through order $2q-1$. Indeed, if fewer than $q$ sign changes occur in the support interval, multiply by the product of the corresponding linear factors. This gives one sign and a nonzero value at some support point, contradicting orthogonality. Division by the polynomial reduces integration to interpolation of degree below $q$, with positive weights by testing squares of the Lagrange polynomials. Round the roots down to the grid. For a grid point $t$, count the roots strictly above $t$ by Descartes’ rule as explained in @ordered, adding one for a root at $t$ to count those at or above it. Refit on these rounded points by linear programming. Rounding the quadrature rule costs at most $2q slash N$. Thus the fitted moments differ from the true ones by at most $2e+4q slash N<=6q e$.

*Controlling the coupling.* The scalar bound we need follows from Wu and Yang #cited("WY")[preprint, (49)] by summing over the gaps. For fixed $h,q$ it follows also from Koide #cited("KoiG")[v1, (2.1) and Proposition 3.1]. Put the signed difference of the two laws at Gaussian sites $(0,v)$ with $v$ the scalar coordinate. For at most $h+q$ sites the cost in that proposition is $sqrt(abs(v-w))^(2s)=abs(v-w)^s$. The coefficient of $z^(2j)$ in $exp(v z^2 slash 2)$ is $v^j slash (2^j j!)$ and the odd coefficients vanish. Thus moments through order $s$ control the required coefficients through order $2s$. Leave common mass fixed, then uncross moves to obtain the quantile coupling without increasing the cost. We give the gap argument to track the dependence on $q$.

For a projected law and its fit, couple their quantiles using the same uniform variable on $(0,1)$. There are at most $s$ gaps between successive distinct points of the combined support. Across a gap of width $g$ the probability of crossing equals the absolute difference of cumulative masses. Interpolate the indicator of one side on that support in increasing order. In Newton's formula the divided differences of order $j$ are at most $(2 slash g)^j$ in absolute value, since any interval of nodes with differing values spans the gap. Each Newton product of degree $j$ has absolute coefficient sum at most $2^j$. Thus the interpolant has absolute coefficient sum at most $(8 slash g)^s$. Integrating it bounds the crossing probability by $(8 slash g)^s 6q e$ since $s<=2q-1$. Write $g_j$ for the gap widths and $A_j$ for their crossing events. Since each move crosses at most $s$ gaps, Hölder’s inequality gives
$ EE abs(hat(Y)_v-Y_v)^s<=s^(s-1) sum_j g_j^s PP(A_j)<=(8s)^s 6q e<=(96q)^s e, $ since $q<=s<=2q$ and $6q<=6^s$.

*Interpolating quantiles.* In a good run the same uniform variable generates all the true projections from one $X$. Thus at each quantile, interpolation of the $m$ values $2m b Y_(v(t))$ in $t$ gives the coordinates of $X$ as coefficients. Use the fitted quantiles instead and clip each coefficient to $[0,m]$. Each Lagrange numerator has absolute coefficient sum at most $2^(m-1)$ and each denominator has magnitude at least $(m J_q)^(1-m)$. By the triangle inequality in $L^s$ the left side of @recover-points is therefore at most $192m^2 b q (2m J_q)^(m-1) e^(1 slash s)$, with $J_q<=m q^2$. The fitted quantiles together have at most $m(q-1)$ breakpoints and require no matching between atoms.

== Projected moments from counts

Take batches of $K>=1$ trials. Let $g:[0,1] arrow.r [0,1]$ and put $f(x)=EE g(U slash K)$ for $U tilde "Bin"(K,x)$. Use the $m$ coordinates
#eq[$ X_(B,j)(p)=sum_(i in B) f(p_i)^j, quad 1<=j<=abs(B). $] <power-read>
For $0<=v_(B,j)<=2$, the projected moment of any order $l$ with $l b K<=n$ has a statistic in $[0,1]$ on a single report. To estimate $Y_v^l$, multiply $l$ independent factors given $p$. For each factor choose a uniform slot $i$ and independently a uniform $j$ from $1,dots,b$. If $j>abs(B)$ for its block, return zero. Otherwise return $v_(B,j) slash 2$ times the product of $g$ applied to the proportions of this slot in $j$ disjoint batches of size $K$. Reserve $b$ batches per factor, making fresh choices each time. For fixed $i,j$ with $j<=abs(B)$ the conditional mean is $v_(B,j) f(p_i)^j slash 2$. Averaging over $i,j$ gives $Y_v$ per factor. Given the counts, uniformly order the trials and average over this order and the choices. Renaming slots inside blocks makes no difference, so this is a statistic of the report. We give a polynomial-time formula in @implementation.

== Reading sorted slots from power sums <ordered>
Newton’s identities take power sums to the coefficients of a monic polynomial. With noisy data it may have nonreal roots. We give a simple procedure that returns real slot estimates in all cases.

Let $P$ be monic of degree $a<=m$ with roots $x_1>=dots.c>=x_a$ in $[0,1]$. For a monic polynomial $Q$ of the same degree let $V_Q (t)$ count sign changes in
$ Q(t),Q'(t),dots,Q^((a))(t), $
ignoring zeros. By Descartes’ rule, $V_P (t)$ counts the roots greater than $t$, with multiplicities. Indeed the upper bounds for positive and negative roots of $P(t+z)$ sum to at most its degree after removing factors $z$. Two adjacent nonzero coefficients with powers differing by $j$ contribute at most $j$ to this sum. As all roots are real both bounds must be exact. Thus
$ x_i=integral_0^1 bold(1)_(V_P (t)>=i) dif t. $
Use the same integrals for $Q$, whether or not its roots are real. If its coefficients differ from those of $P$ by at most $eta$, the error is at most $C_m eta^(1 slash a)$. Indeed, assume $0<u=(2(m+1)! eta)^(1 slash a)<=1$, the other cases being immediate. On $[0,1]$ each derivative changes by at most $(m+1)! eta$. Outside the intervals of radius $u$ about the zeros of $P$ and its derivatives, $abs(P^((j)))>=u^(a-j)>=u^a$ by real factorisation and Rolle’s theorem. Thus the signs agree except on a set of length at most $m(m+1)u$.

For rational $Q$ and $0<gamma<=1$ rational, we can compute the integrals to additive error $C_m gamma$ in polynomial time in the input length and $log(2 slash gamma)$. Work from the highest derivative down. On each remaining open interval the next polynomial is strictly monotone, so by endpoint signs and bisection remove an interval of length at most $gamma$ around each interior zero. Ignore endpoints. Each degree $j$ creates at most $j$ such intervals. Add lengths where the required signs hold, omitting removed intervals. Bisection uses dyadic endpoints with polynomially many bits.

== Fitting at the sampling scale

Assume $n>=L_h$, use fixed tie breaking and put $D=ceil(sqrt(n))$, $M=ceil(log_2(2N))$. For $b<=n<N^2$ use one half of the sample to choose the function $g$ in @power-read and the other to fit the projected moments of $X$. Combine the runs at each order, choose an order if necessary and readjust the masses using all observations. For $n>=N^2$ skip these steps. Use the root polynomial estimate in @long-groups with an empirical fallback unless $h=1$ is given. When $h$ is given we use @merging for the final support bound.

Suppose first $b<=n<N^2$. Let $W_*$ use the cost $min(M,D d)$ in place of $d$. The cap limits the effect of weight errors while we estimate nearby locations.

*Choosing where to magnify.* Split the observations into two nearly equal halves. In the first, pool all slot proportions and round each to the nearest grid point $z=j slash D$. For each occupied bin take $a_z$ equal to its fraction of the pool raised to the power $1 slash 8$, rounded up to a power of two, and put $A=sum_z a_z$.

If $h$ is unknown, try each $q$ from one to $M$ with $L_q=b(2q-1)<=n$. Given $h$, use just $q=h$ even if $h>M$. In either case, for each order tried take $K=floor(n slash L_q)$ and
#eq[$ g(y)=A^(-1) sum_z a_z min(1,max(0,1 slash 2 + floor(sqrt(K))(y-z) slash 16)). $] <pilot>
The power $1 slash 8$ keeps the slope large enough near types of small weight to control a second moment below. We first check that the normalising factor stays small, in the sense that $EE A^2<=C_(m,h)$. To see this, let $u_z$ be the expected bin fraction. The binomial tail bound gives
$ u_z<=C sum_(p,i) exp(-c D^2(z-p_i)^2), $
summing over the true types and their slots. Thus $sum_z u_z^(1 slash 8)<=C m h$. Apply the triangle inequality in mean square, using $(EE a_z^2)^(1 slash 2)<=2 u_z^(1 slash 8)$ by Jensen’s inequality, with $a_z=0$ in empty bins.

Let $cal(G)$ be the event that all observations in both halves lie within $M slash (4D)$ of their latent types, and every slot value $x$ of every type of weight $w>=M^2 slash N$ has a bin within $3 slash D$ of $x$ with $a_z>=c_m w^(1 slash 8)$. We have $PP(cal(G)^c)<=C_(m,h)N^(-8)$. Indeed Hoeffding’s bound and a union bound give failure probability at most $2m N exp(-M^2 slash 32)$ for the first assertion. For the second, given the type, the probability of missing $x$ by more than $2 slash D$ is at most $D^2 slash (16 n)<=1 slash 4$ by the variance. The first half has at least $N slash 3$ groups, so the expected number of successes for this type and slot is at least $w N slash 4$. A binomial lower tail bound gives at least $w N slash 8$ successes except with probability $exp(-w N slash 32)$. After rounding these successes occupy at most seven bins within $3 slash D$, so one holds at least $w slash (56m)$ of the pool. The first assertion limits the number of occupied bins to $C m h M$, giving $A<=C_(m,h) M$.

On $cal(G)$, for each slot $x$ of a type of weight $w>=M^2 slash N$ and every $y in [0,1]$,
#eq[$ min(1,D abs(x-y))<=C_m sqrt(q) A w^(-1 slash 8) abs(f(x)-f(y)). $] <slot-speed>
Indeed $f'(u)=K EE [g((V+1) slash K)-g(V slash K)]$ for $V tilde "Bin"(K-1,u)$. For $abs(u-x)<=1 slash D$ and $V$ within $sqrt(K)$ of its mean, both arguments are within $4 slash D+1 slash sqrt(K)+1 slash K<=6 slash sqrt(K)$ of the chosen bin centre, inside the linear interval of radius $8 slash floor(sqrt(K))$. This event has probability at least $3 slash 4$ by the variance. The chosen ramp contributes slope $a_z floor(sqrt(K)) slash (16A)$ and the others are nondecreasing, so $f'(u)>=3 a_z sqrt(K) slash (128A)$. Integrate for a distance of $min(abs(x-y),1 slash D)$, using monotonicity elsewhere and $D<=2 sqrt(n)<=4 sqrt(m q K)$ since $n<L_q (K+1)$. The derivative formula and $g(1)>g(0)$ give strict increase of $f$ on $(0,1)$. For $K=1$ one may simply use $g(y)=f(y)=y$, which gives @slot-speed directly.

*Returning to types.* Apply @recover-points to @power-read using sample averages on the second half. Let $e_q$ be $1 slash N$ plus the largest error of these averages at order $q$. For the bounds take $N$ large enough that $h<=M$. Let $cal(F)$ be the information in the first half. Given $cal(F)$ the functions $g$ are fixed and the second half retains its original law. Thus
$ EE [e_h^2 thin | thin cal(F)]<=C_(m,h) slash N, quad e_q<=C_m M slash sqrt(N) " for all orders tried", $
where the second bound fails with conditional probability at most $C_m N^(-8)$. Indeed at order $q$ there are $m J_q (2q-1)$ averages of variables in $[0,1]$. Sum their variances at $q=h$ and use Hoeffding’s bound and a union bound over $q<=M$ for the second assertion. We use these bounds before intersecting with $cal(G)$.

For each estimated vector use Newton’s identities block by block to obtain a monic polynomial for the transformed slots. Apply the procedure of @ordered with $gamma=1 slash N$. Against a true $X$, coefficient errors are at most $C_m norm(hat(X)-X)_oo$ by polynomiality on a bounded box. Thus the sorted transformed slots have errors at most
$ C_m (norm(hat(X)-X)_oo^(1 slash b)+1 slash N). $
Clip to the range of $f$ and invert by bisection to slot error $1 slash (D N)$. Project to a nearest point of the simplex with sorted blocks in maximum norm by linear programming. This projection costs at most a factor two in error, since the true sorted vector is feasible.

*Paying for small weights.* Fix the data on $cal(G)$, an order $q>=h$ and a good run. Use its common rank in @recover-points. Since $f$ is strictly increasing, $X$ determines $p$ by Newton’s identities and sorting. Carry $hat(X)$ through the preceding inversion and projection to get $hat(p)$. All expectations until we combine the runs are over this coupling. Write $R=b(h+q-1)$ and $t=min(1,D d(p,hat(p)))$. For $p$ of weight $w>=M^2 slash N$, @slot-speed gives
$ t<=C_m sqrt(q) A w^(-1 slash 8) U, quad U=norm(hat(X)-X)_oo^(1 slash b)+1 slash N, quad
 (EE U^R)^(1 slash R)<=C_m q^(C_m) e_q^(1 slash R). $
Here $A>=1$ absorbs the bisection error after scaling by $D$, and the moment bound follows from @recover-points since $R slash b=h+q-1$. Set $t$ to zero on types below the weight cutoff for this calculation. Its root mean square is then at most
$ B_q=C_m q^(C_m) A e_q^(1 slash R). $
Indeed for $R>=3$, Hölder gives
$ EE [w^(-1 slash 4) U^2] <= (EE U^R)^(2 slash R) (sum_w w^(1-R slash (4(R-2))))^((R-2) slash R), $
where the sum runs over atoms. The exponent of $w$ is positive, so the sum is at most $h<=q$. If #box[$R<=2$], there is just one true type of weight one. For $R=1$ the fit too is a single point.

The retained types cost at most $B_q+M B_q^2$ in $W_*$ since $min(M,v)<=min(1,v)+M min(1,v)^2$ for $v>=0$. Restore the omitted types in the same coupling. They have total mass at most $h M^2 slash N$ and cost at most $h M^3 slash N$.

*Combining the runs.* Use transport linear programs to find the pairwise $W_*$ distances between the $J_q$ candidates. Choose a candidate $nu_q$ minimising the radius of a closed ball about it containing a strict majority. This multiplies the error bound by at most three. A good candidate needs at most twice the bound for that radius, and the chosen ball contains a good candidate. In particular
#eq[$ EE W_*(nu_h,mu)<=C_(m,h) N^(-1 slash (2L_h)). $] <fit-mean>
Indeed $A$ is fixed given $cal(F)$ and $R=L_h$ at $q=h$. Thus $EE [e_h^(2 slash L_h) thin | thin cal(F)]<=(EE [e_h^2 thin | thin cal(F)])^(1 slash L_h)<=C_(m,h) N^(-1 slash L_h)$. With $EE A^2<=C_(m,h)$ this gives $EE B_h^2<=C_(m,h) N^(-1 slash L_h)$, enough to absorb $M$ on the squared term. Outside $cal(G)$ pay at most $M$. Intersect $cal(G)$ with the event of the simultaneous bounds on $e_q$. This costs probability at most $C_(m,h) N^(-8)$ in all. Using $A<=C_(m,h) M$ gives, for every order tried with $q>=h$,
#eq[$ W_*(nu_q,mu)<=C_(m,h) M^(C_m) N^(-1 slash (2b(h+q-1))). $] <fit-tail>

== Selecting the order and adjusting masses <estimator>

If given $h$, put $k=h$. Otherwise choose the smallest order $k$ tried such that for every larger order $q$ tried,
$ W_*(nu_k,nu_q)<=2^(ceil(sqrt(M))-floor(M slash (2b(2q-2)))). $
The highest order tried always qualifies. On the event of @fit-tail and for sufficiently large $N$, $h$ qualifies. Indeed $h+q-1<=2q-2$ for $q>h$, and $2^sqrt(M)$ dominates every fixed power of $M$. If $k<h$, comparison with $q=h$ costs $o(N^(-1 slash (2L_h)))$ because $b(2h-2)<L_h$. Thus @fit-mean holds for $nu_k$ too, using the bound $M$ on the exceptional event.

Write $z_i$ for the orbit of the observed proportions in group $i$ and $p_i$ for its latent type. Form the graph on the $z_i$ and the atoms of $nu_k$, joining points within $r=M slash D$. Give each component its observed fraction of groups, distributed proportionally among its fitted atoms, or at one observation if it has none. Write $hat(mu)$ for the adjusted law and $lambda$ for the empirical law of the $p_i$.

On the event used to prove @fit-tail, $k<=h$ and each graph component has diameter at most $C_(m,h)r$. A shortest path visits at most two observations per type since these form a clique, and there are at most $m h$ fitted vertices. Then
$ W_1(lambda,hat(mu))<=C_(m,h) D^(-1) W_*(lambda,nu_k). $
Indeed take an optimal coupling on the right, splitting its rows by group so each carries mass $1 slash N$. Moves of length at most $r slash 2$ land in the component of the corresponding observation, and all other moves have mass at most $2W_*(lambda,nu_k) slash M$. Keep the short moves up to the new mass at each fitted atom. Their ordinary cost is at most $W_*(lambda,nu_k) slash D$. In a component losing mass all its fitted weights decrease proportionally. Its excess of fitted over observed mass can come only from long moves arriving from outside. Trimming therefore removes at most as much mass as the long moves, leaving at most $4W_*(lambda,nu_k) slash M$ to be moved. Each component now has equal remaining supply and demand, counting a group in its observation’s component. Complete the coupling there at cost at most $C_(m,h)r$ per unit, including the distance to the latent type.

Write $V$ for total variation between $lambda$ and $mu$. Hence on this event
$ W_1(hat(mu),mu)<=V+C_(m,h) D^(-1) (M V+W_*(nu_k,mu)), $
by the triangle inequality and $W_*(lambda,mu)<=M V$. The weight variances give $EE V<=sqrt(h slash N) slash 2$, and $V=0$ for $h=1$. Apply @fit-mean, using $M slash sqrt(N)<=C N^(-1 slash (2L_h))$ for $h>=2$. On the exceptional event pay at most one. Its probability $O_(m,h)(N^(-8))$ suffices even for $h=1$ since $n<N^2$. For bounded $N$ this same restriction bounds $n$, so enlarging the constants proves @risk throughout this range.

== Very long groups <long-groups>

Now let $n>=N^2$. For $h>=2$ the empirical law of the $z_i$ already suffices, by the slot variances and the latent weight bound. It costs $O_m (delta)$ in expectation to move the observations to their latent types. We need to improve it for a single type. We give a direct estimator of one type taking polynomial time in $m,N,log(2n)$ whenever $n>=b$.

The idea is to estimate the root polynomial of a block. The fluctuations in its coefficients are correlated. The expansion below keeps cancellations near repeated roots that would disappear in a uniform coefficient bound.

On a block $B$ of size $a$ write $P(t)=product_(i in B)(t-p_i)$. Average over the $N$ reports the polynomial
$ sum_(j=0)^a (-1)^j t^(a-j) e_(B,j)(c) slash (n)_j $
for counts $c$, with $e_(B,0)=1$ and $(n)_j$ a falling factorial. Denote the result by $Q$. For one type we have
$ Q-P=sum_(nothing != S subset.eq B) c_S P_S, quad
 P_S (t)=product_(i in B without S)(t-p_i), quad EE c_S^2<=C_m delta^(2 abs(S)) slash N. $
Indeed the displayed statistic per group is the average of $product_(i in B)(t-bold(1)_(X_(l_i)=i))$ over injections $i arrow.r.bar l_i$ into the trial indices, for labelled trials $X_l$. Expand around the means. The coefficient $c_S$ averages products of $p_i-bold(1)_(X_(l_i)=i)$ over injections of $S$ and groups. In a given group the expectation of the product for two injections is zero unless their images coincide, since otherwise some independent centred factor occurs only once. The fraction of pairs with equal images is $abs(S)! slash (n)_(abs(S))<=C_m n^(-abs(S))$. Averaging over independent groups proves the estimate.

Put $H=max_(S!=nothing) abs(c_S) delta^(-abs(S))$. The ordered-root procedure applied to $Q$ with $gamma=1 slash (D N)$ incurs error at most
$ C_m (gamma+delta(H^(1 slash a)+H)). $
To see this, deleting one factor interlaces the roots, and the same holds after any number of differentiations. Indeed if $P=(t-x)R$ and $j>=1$, then $P^((j))=(t-x)R^((j))+j R^((j-1))$. For simple roots use the alternating signs at the zeros of $R^((j))$ and the signs at infinity, then take limits. Thus with $s=abs(S)$ the ordered roots $y_i$ of $P_S^((j))$ lie between the roots numbered $i$ and $i+s$ of $P^((j))$ in increasing order. For #box[$y_i<=t$] bound $abs(t-y_i)$ by the distance to the former, otherwise by the distance to the latter. These choices have distinct indices. Consequently, outside distance $u>0$ of all zeros of $P^((j))$,
$ abs(P_S^((j))(t)) <= u^(-s) abs(P^((j))(t)). $
The leading coefficient ratio is at most one, and the inequality is immediate for a zero derivative. If $H>0$, set $u=C_m delta(H^(1 slash a)+H)$. Away from those zeros we obtain
$ abs(Q^((j))(t)-P^((j))(t)) <= abs(P^((j))(t)) sum_(s=1)^a binom(a,s) H(delta slash u)^s. $
Each $H(delta slash u)^s$ is at most $C_m^(-s)$, using $H^(1 slash a)$ when $H<=1$ and $H$ otherwise. Taking $C_m=2m$ gives #box[$(1+1 slash C_m)^m-1<1$]. The derivative signs then agree, giving the asserted error bound by @ordered. For $H=0$ the polynomials agree. Since $EE H^2<=C_m slash N$, projecting the resulting vector to the simplex gives an estimate $p'$ with expected error at most $C_m delta N^(-1 slash (2b))$.

Return a single atom at $p'$ if it is within $M slash D$ of every observation, otherwise return the empirical law. For $h>=2$ this changes the empirical law by at most $M slash D<=C slash sqrt(N)$. For one type, when all observations are within $M slash (2D)$ of the truth, a failed test implies $p'$ is farther from the truth than every observation. Thus on this event either output costs at most $d(p',p)$ for true type $p$. The event fails with probability $a<=2m N exp(-M^2 slash 8)$. Since $EE max_i d(z_i,p)^2<=m N slash (4n)$, the empirical fallback on failure contributes at most $delta sqrt(m N a) slash 2$ by Cauchy–Schwarz.

== Computing with counts <implementation>
For the statistic of @power-read write $Y_v=sum_i F_i (p_i)$, where for $i in B$
$ F_i (x)=frac(1,2m b) sum_(j=1)^abs(B) v_(B,j) f(x)^j. $
Let $a_i$ be the counts and $(z)_t$ a falling factorial. Write $[x^t]$ for coefficient extraction. The average over order and choices for $Y_v^l$ is
$ sum_(d=0)^n frac(l!,(n)_d) [u^l z^d] product_i sum_(r=0)^l sum_(t=0)^n frac((a_i)_t,r!) ([x^t]F_i (x)^r) u^r z^t. $
In the expansion the exponents $r$ at the slots sum to $l$, so the factorials give the multinomial coefficient for choosing the summands. The exponents $t_i$ of the slot probabilities sum to $d$. Counting ordered selections of distinct trials at fixed $p$ gives
$ EE product_i (a_i)_(t_i)=(n)_d product_i p_i^(t_i). $ Thus the formula has expectation $Y_v^l$. Such a function of counts is unique. A homogeneous polynomial vanishing on the simplex vanishes on the positive orthant by scaling. Thus the coefficient formula computes the bounded statistic. Multiplying truncated bivariate polynomials takes polynomial time in $m,n$ and the bit lengths of the rational grid values of $g$ and $v$. A common denominator for these inputs raised to a polynomial power, together with factorials, suffices throughout.

When $n<N^2$ this gives time polynomial in $m,N$ for the measurements, since $q<=n$ even with a supplied bound. The bin weights are found by comparing eighth powers. The scalar fits, simplex projections and transport problems are rational linear programs of polynomial size, solvable in polynomial time by Khachiyan’s theorem #cited("Kha")[Russian original, §6]. The coefficient operations use powers and products of polynomial degree and linear systems of polynomial order, so common denominators and determinants have polynomial bit lengths.

For #box[$n>=N^2$] multiply linear factors to obtain the elementary symmetric functions of the counts in $O(m^2)$ arithmetic operations per report. The falling factorials have orders at most $b$. The coefficient bit lengths and the number of bisection steps in @ordered are polynomial in $m,log(2n),log(2N)$. This proves the claimed running time.

== Exact report probabilities

With exact report probabilities we can omit the grid for the scalar fits. A one-dimensional moment inversion of Prony type suffices.

#proposition[
  Suppose $n>=L_h$ and a list of $S$ reports with their probabilities gives the full law of a mixture on at most $h$ types. A symbolic description of all types and weights can be found using polynomially many field operations and equality tests in $S,m,h$, given also $n$ and $h$. For rational probabilities the bit cost is polynomial in the input length and $h$. The description uses ordered real roots of polynomials of degree at most $max(h,b)$, in two successive stages.
] <exact-fit>
#proof[
  Use @power-read with $K=1$ and $f(x)=x$. For the grid directions with $q=h$, compute the first $2h-1$ projected moments by weighting the single-report statistics by the given probabilities. In the formula for the statistic all degrees can be truncated at $L_h$ since $F_i$ has degree at most $b$. The rank of the matrix $(EE Y_v^(i+j))_(0<=i,j<h)$ is the number of projected atoms, by Vandermonde independence and positive weights. Take a direction of highest rank $r$. Since every direction in a good run separates all atoms, this direction does too.

  Write $Y=Y_v$, $a(y)=(1,y,dots,y^(r-1))^top$ and $H=EE a(Y)a(Y)^top$. The monic polynomial of degree $r$ orthogonal to all lower degrees under $Y$ is obtained by solving with $H$. It vanishes at every projected atom by interpolation. Its ordered roots $y$ have weights $1 slash (a(y)^top H^(-1)a(y))$, by factoring $H$ using the square Vandermonde matrix.

  For each coordinate $X_i$, recover $EE a(Y)X_i$ by differentiating $EE Y_(v+t e_i)^j$ at zero for $1<=j<=r$, using polynomial interpolation at $j+1$ rational points in $[0,1]$. The derivative is $j EE Y^(j-1) X_i slash (2m b)$. Only degrees up to $b r<=n$ in slot probabilities occur. At a projected root $y$ the value of $X_i$ is
  $ a(y)^top H^(-1) EE a(Y)X_i $
  by the same interpolation. Newton's identities now give the monic polynomial of each block, whose ordered roots are its slot probabilities with multiplicity. No root evaluation is needed to produce this representation. Common denominators, the factorials through order $L_h$, falling factorials of order at most $L_h$, and determinants of polynomial size have polynomial bit lengths.
]

*An approximate table.* If the listed rational report law is within total variation $0<epsilon<=1$ of the truth, the error in every projected moment used in @recover-points is at most $epsilon$, since the statistics lie in $[0,1]$. Again use $K=1$, $f(x)=x$, taking $q=h$ and grid denominator $N=ceil(1 slash epsilon)$. On each good run the ordered-root estimate and Jensen's inequality applied to @recover-points give $W_1$ error at most $C_(m,h) epsilon^(1 slash L_h)$. Use the same majority rule with $W_1$ and reduce to at most $h$ types by @merging. This attains the exponent in Part 1 of @stable in time polynomial in the input length, $h$ and $1 slash epsilon$ for rational $epsilon$.

= Groups of several sizes <design>
We complete the proof of @budget. Several sizes let us measure each separation at its own scale. Constants $C,c$ may depend on $m,h$.

== A lower bound across scales
#proof(of: [lower bounds of @budget])[
  *One type.* Take $(1 slash 2,1 slash 2,0,dots)$ and transfer $c slash sqrt(T)$ from the second entry to the first. Their orbit distance is $c slash sqrt(T)$ and the squared Hellinger distance for $T$ labelled trials is at most $C c^2$. Reading successive pieces of these trials simulates even a sequential experiment, so @risk-lower gives a lower bound $c' slash sqrt(T)$. One group and its empirical proportions suffice for $h=1$.

  *A random common size.* Take $h>=2$, $L=L_h$ and $n_0=T^((L-1) slash (2L-1))$. Condition on whichever of $n>=n_0$ and $n<n_0$ has probability at least one half. In the first case there are at most $T slash n_0$ groups. Use the two fixed types of @risk-lower with a weight change of $c sqrt(n_0 slash T)$. In the second case use the nearby types of @risk-lower with $rho=c sqrt(n_0 slash T)$. Here $n rho^2<=c^2$ and
  $ N(n rho^2)^L<=T n_0^(L-1) rho^(2L)=c^(2L). $
  In either case one fixed pair at distance at least $c' sqrt(n_0 slash T)$ gives data of total variation at most one half throughout the conditioning event for small $c$. Average the two-point bound there.

  *Arbitrary preassigned sizes.* Suppose now $b>=2,h>=2$ or $b=1,h>=3$. Every preassigned list gives little information at some scale. For #box[$0<r<=1 slash 2$] and $0<a<=1 slash 12$, we construct laws at distance at least $c a r$ whose reports of size $l$ satisfy
  $ H^2 <= C a^2 min(1,(l r^2)^s), quad s=cases(b & b>=2,2 & b=1). $
  For $b>=2$ take two distinct orbits $p^0+r u(x_i)$ from the construction of @shrink. Compare equal weights with weights $1 slash 2 plus.minus a$. Invariant forms of degree less than $b$ have the same value on both displacements. For $b=1$ take the three types at $x=-1,0,1$ in that construction with amplitude $r$. Perturb equal weights by $a(1,-2,1)$, which preserves the first moment. These changes move at least mass $a$ between points separated by at least $c r$.

  Revealing the latent identity bounds $H^2$ by $C a^2$ at every size. For $l r^2<=1$ repeat the density argument of @risk-lower. The signed displacement law has total absolute weight at most $4a$ and annihilates all invariant forms of degree below $s$. The reference density bound is uniform since $r<=1 slash 2$ and the unlabelled orbit average cancels the linear term, or, for $b=1$, because the centre retains positive mass. In the squared-density integral of @shrink the remaining terms sum to at most $16a^2 sum_(j>=s) (l r^2)^j slash j! <=16 e a^2 (l r^2)^s$.

  Fix any list $l_i$ with $sum_i l_i<=T$. For large $T$ put $J=floor(log_2 (T) slash 4)$ and $r_j=2^(-j)$ for $1<=j<=J$. For each $l$,
  $ sum_(j=1)^J r_j^(-2) min(1,(l r_j^2)^s)<=C l. $
  For $l r_j^2>=1$ the terms $4^j$ sum to at most $4l slash 3$. The remaining terms start below $l$ and decay by the factor $4^(1-s)$. Sum over groups and take expectation over any randomisation of the list. Averaging over the $J$ scales gives some $j$ for which the expected sum of $min(1,(l_i r_j^2)^s)$ over groups is at most $C T r_j^2 slash J$. Set $a=c sqrt(J slash T) slash r_j$, which is at most $1 slash 12$ for large $T$ because $r_j>=T^(-1 slash 4)$. Squared Hellinger distance for the list and reports together is the average of the conditional squared distances, since the list has the same law under both mixtures. Hence total variation is at most $1 slash 2$ for small $c$. Their separation gives the required order $sqrt(log(2T) slash T)$.
]

== Estimating only at distances that occur
#proof(of: [the logarithmic and sequential upper bounds])[
  Put $L=L_h$. At level $j=0,dots,J$ use groups of size $n_j=L 4^j$. Write $N_j=4^(J-j)$, $delta_j=2^(-j)$ and $epsilon=2^(-J)$. We give two designs with expected error at most $C epsilon$.

  With sizes fixed in advance take two independent sets of $N_j$ groups per level. Each level costs $2 L 4^J$ trials. Taking the largest $J$ allowed gives $epsilon asymp sqrt(log(2T) slash T)$.

  For the sequential design take only $ceil(2^(3(J-j) slash 2))$ groups in the first set at level $j$. These cost at most $5 L 4^J$ trials in total by geometric summation. The second sets, chosen after seeing the first, will cost at most $3 L 4^J$. Take the largest $J$ with $8 L 4^J<=T$, so $epsilon asymp T^(-1 slash 2)$. Assume $T$ large enough that $J>=1$ in both designs.

  *Finding candidate types.* Process the first sets from $j=J$ down to zero, retaining an empirical type if its distance from all those already retained exceeds $2r_j$, where $r_j=4 delta_j ceil(sqrt(1+2(J-j)))$. Call the list $P$, its size $a$, and move each true type to its nearest point of $P$ to obtain $mu'$. We claim
  $ EE exp(C a)<=C' quad "for every fixed " C, quad EE W_1(mu,mu')^2<=C' epsilon^2. $

  An empirical type is within $r_j$ of its latent type except with probability $C_m N_j^(-3)$ by the slot tails. At most one such good observation per type is retained since the radii increase. The independent failures have bounded total mean since there are at most $N_j$ observations at level $j$ and $sum_j N_j^(-2)<=4 slash 3$. Multiply their moment generating functions.

  Condition on the latent identities. If an atom of weight $w$ first appears at $j=J-l$, its first observation lies within $2r_j$ of $P$ whether retained or rejected. The slot variances therefore bound the atom’s expected squared distance to $P$ by $C (n_j^(-1)+r_j^2)<=C epsilon^2 4^l (l+1)$. For $l>=1$ the probability of no earlier appearance, times $w^2$, is at most $w^2 exp(-w 2^(3(l-1) slash 2))<=C 8^(-l)$ by the preceding level alone. Never appearing costs at most $w^2 exp(-w 2^(3J slash 2))<=C epsilon^3$. Sum over $l$ and use Cauchy–Schwarz over at most $h$ atoms.

  *Estimating masses.* For each pair in $P$ at distance $s>=epsilon$ select the least $j>=1$ with $delta_j<=s<=2delta_j$.

  The sequential design takes $ceil(N_j slash a^2)$ fresh groups at each selected level only. Before rounding each of at most $a^2$ levels costs $L 4^J slash a^2$. Rounding adds at most $sum_j L 4^j<=2 L 4^J$ trials altogether.

  At each selected level use @power-read with $K=4^(j-1)$, so #box[$2b h K<=n_j$] and #box[$sqrt(K) delta_j=1 slash 2$]. Use the average of the ramps in @pilot centred at all $m a$ slot values of $P$ with equal weights. Among the grid directions used for @recover-points with $q=a$, take one maximising the smallest projected gap over pairs of points of $P$ at distance at least $delta_j$.

  This gap is at least $g=c_(m,h) a^(-C_m)$. Indeed the derivative argument for @slot-speed with weight $1 slash (m a)$ gives a transformed slot gap at least $c_m slash a$ after sorting. Newton's identities and the proof of @roots apply block by block since the entries are in $[0,1]$, giving a power sum gap of at least $c_m a^(-b)$. For each nonzero difference $u$ of two power sum vectors, interpolation at any $m$ grid values shows that at most $m-1$ satisfy
  $ abs(v(t) dot u)<norm(u)_oo slash (m(2m J_a)^(m-1)). $
  Sum over pairs to obtain the stated gap for the best projection. Also $delta_j Y_v^l$ is $C_(m,h)$-Lipschitz for $l<=2h$ since $f$ is $sqrt(K)$-Lipschitz.

  By linear programming fit a law $nu$ on _all_ of $P$. Minimise the largest error in the second sets’ projected moments up to order $2h$ at selected levels, scaling each by $delta_j$. An empty maximum is zero. The corresponding discrepancy $E$ between $nu$ and $mu'$ satisfies
  $ EE [E thin | thin P]<=C_(m,h)(a^3 epsilon+W_1(mu,mu')). $
  Indeed $mu'$ is feasible with bias bounded by Lipschitz continuity. The triangle inequality bounds $E$ by twice its largest scaled discrepancy from the fresh averages. In either design each selected level supplies at least $N_j slash a^2$ fresh groups, giving expected sampling error at most $a delta_j slash sqrt(N_j)=a epsilon$ per scaled statistic. Sum over the at most $a^2$ levels.

  Take any cut of $P$ at separation at least $delta_j$ for a selected $j$. Its indicator on the projection has opposite values separated by at least $g$. Interpolate it twice at each projected atom $x_i$ of $mu'$ with derivative zero. The degree is at most $2h-1$, the absolute coefficient sum at most $C_h g^(-2h)$ and the error at each other projected point $t$ at most
  $ C_h g^(-2h) product_i (t-x_i)^2. $
  Indeed the same divided difference bound as for @recover-points applies to sorted nodes, using zero on constant runs. Add $t$ to the interpolation list for the remainder. Repeated nodes follow by taking limits of two nearby nodes with equal values. The product has degree at most $2h$, bounded coefficients and zero integral under the projected $mu'$. Its integral under the projected $nu$ is therefore at most $C_h E slash delta_j$. Bounding the difference of integrals of the interpolant by its coefficient sum times $E slash delta_j$ gives a mass discrepancy across the cut at most $C_(m,h) a^(C_(m,h)) E slash delta_j$.

  *Moving mass.* Take a minimum spanning tree on $P$. Removing an edge of length $s$ cuts the tree into two parts at distance at least $s$, by minimality. Move the absolute imbalance across each edge, as seen by eliminating leaves. An edge with $s>=epsilon$ has a level selected, so it costs at most $C_(m,h) a^(C_(m,h)) E$ since $s<=2delta_j$. Shorter edges cost at most $epsilon$ each. Hence
  $ W_1(mu',nu)<=C_(m,h) a^(C_(m,h)) (E+epsilon). $
  The moment estimates on $a$ and $W_1(mu,mu')$, with Cauchy–Schwarz, give the required expected error. All operations take polynomial time in $m,h,T$.
]

== Two types with all labels kept
#proof(of: [the remaining upper bound in @budget])[
  Suppose $b=1,h=2$. With labels the overall mean and one observed component determine the direction of the other. We need several group sizes only to estimate how far to move along that direction. A rare second component is harder to locate, but its distance error enters the risk multiplied by its weight.

  Put $epsilon=2^(-J)$. From one group of length $4^J$ take the vector $z$ of empirical proportions. From $4^J$ singleton groups take an estimate $v_0$ of the overall mean by empirical frequencies. At each level $l=0,dots,J$ also take $ceil(2^(3l slash 2))$ groups of length $4^(J-l)$. The sum of the lengths is at most $C 4^J$ by a geometric series, so choose $J$ with $epsilon asymp T^(-1 slash 2)$. All norms here are maximum norms.

  Condition on the type $x$ drawn in the first group. Let the other type be $y$ of weight $w$ and let #box[$r=norm(y-x)$]. A one-type law allows $w=0$ and $y=x$. In expectation both $norm(z-x)$ and $norm(v_0-x-w(y-x))$ are $O(epsilon)$. Write $z_i$ for the additional empirical types, $l_i$ for their levels. Estimate the distance $r$ by
  $ R=max(0,max_i (norm(z_i-z)-A_(l_i))), quad A_l=4 epsilon 2^l ceil(sqrt(l+1)). $
  We show $w EE abs(R-r)<=C epsilon$. For overestimation, the excess is at most $norm(z-x)$ plus the maximum positive part of $norm(z_i-p_i)-A_(l_i)$ for the latent types $p_i$. The expected excess per observation at level $l$ is at most $C_m epsilon 2^l exp(-16(l+1))$ by integration of the coordinate tail bound. The sum over observations is $O_m (epsilon)$.

  For underestimation use the first level observing $y$, starting at $l=0$. Given the identities, the first such observation estimates $r$ from below within expected error at most $C epsilon 2^l sqrt(l+1)$ including the penalty. For $l>=1$ multiply by $w exp(-w 2^(3(l-1) slash 2))<=C 2^(-3l slash 2)$. The resulting geometric sum with a square root factor converges. Missing $y$ altogether contributes at most $w exp(-w 2^(3J slash 2))<=C epsilon$.

  Write $v=v_0-z$ and take $u=v slash norm(v)$, or zero if $v=0$. Then
  $ w norm(r u-(y-x))<=2 norm(v-w(y-x)). $
  This follows by inserting $v$ and comparing norms. Take $y'$ nearest to $z+R u$ on the simplex. The estimates give $w EE norm(y'-y)<=C epsilon$, since projection to a nearest point costs at most a factor two against $y$.

  Finally take $t in [0,1]$ minimising $norm(z+t(y'-z)-v_0)$. On this fitted pair the cost of changing the weight $w$ to $t$ is $abs(t-w) norm(y'-z)$, at most twice the residual at $w$. Its expectation is $O(epsilon)$ by the same estimates. Adding the cost of moving the two points proves the result. Both minimisations are rational linear programs. Integer square roots suffice for the rounding in the design.
]

== Returning at most $h$ types <merging>
While more than $h$ atoms remain, merge the cheapest pair, moving the lighter to the heavier. Each step at most doubles the error. Indeed, assign each atom to its nearest true type. This costs at most the current error. Two atoms must share an assignment, and merging that pair costs at most the assignment cost by the triangle inequality.

In @estimator the good event leaves at most $m h$ fitted atoms and $h$ components without one. For $n>=N^2$ use $p'$ directly if $h=1$. Otherwise first compress any empirical output to one observation per component at radius $M slash D$. On the good event there are at most $h$ components of diameter at most $C_h M slash D<=C_h slash sqrt(N)$. All exceptional bounds survive merging since it adds no locations. In the several-size fit the factor $2^a$ is absorbed by the exponential moment bound before taking expectations.

#verification[
  #lean-intro

  *Checked in Lean.* #comparison("LostLabels", public: true) contains @main, for blocks of any sizes and for mixtures that are arbitrary Borel laws. The two parts are `bounded_threshold` and `any_competitor_threshold`. By `collision`, below either size there are two finite mixtures with positive weights and no type in common that have the same reports for every group size up to $n$. One has $h$ types, and the other has $h$ types, or $h+1$ for the second size.

  #comparison("LostPrinciple", public: true) contains @lines and @free. `enough` is Part 1 of @lines. `bounded_sharp_iff` says that $s_1 (h)=beta(2h-1)$ if and only if $K$ contains $2h$ points in line, which is Part 3 and one half of Part 2. `any_sharp` is the other half. `free_segment` and `free_interior` are @free.

  #comparison("LostCycle", public: true) contains @cyclic, with the same names for the statements on the two sizes. Moreover, `any_competitor_enough` shows that $h dot max(4,m)$ trials are enough for every $m$, and `size_needed` that at least $m h$ are needed for $m>=3$. For $m=3$ this gives $3h<=s_1 (h)<=s_2 (h)<=4h$. The exact three-slot thresholds are settled on paper. By `collision` there are, for $m>=3$ and $n<m h$, two mixtures of $h$ types with equal weights and no type in common that have the same reports for every group size up to $n$.

  #comparison("LostReports", public: true) proves @reports for any group of slot permutations. #comparison("LostReflection", public: true) proves @reflection on compact sets with interior, even without invariance of the set. Part 1 takes a finite linear group with basic invariants given. Chevalley’s theorem supplying them for reflection groups is outside the proof. #comparison("LostNameless", public: true) proves both parts of @nameless and #comparison("LostDihedral", public: true) proves @dihedral.

  #comparison("LostStable", public: true) proves Parts 1 and 2 of @stable and @roots. #comparison("LostStableSharp", public: true) proves Part 3, and #comparison("LostStableSteps", public: true) proves @integrals and @kergin. The Lean proof of @stable bypasses @kergin. The proof of @kergin interpolates two points at a time and leaves Kergin’s formula unchecked. The uniform coupling and the sharp $W_s$ bounds following @stable are additional arguments on paper.

  *Sampling and budgets.* #comparison("LostRisk", public: true) proves both rates in @risk, the positive lower bound below $L_h$ and the existence of one estimator for all admissible $h$. #comparison("LostRiskLower", public: true) gives the same lower bounds separately. These statements allow the estimate to be any probability law. The Lean proof chooses a list of $N$ equally weighted types close to the observations, allowing repetitions. It fits a discrepancy measured by count thresholds in $j$ consecutive batches of $floor(n slash j)$ trials, averaging uniformly over trial sequences giving the observed report and weighting the discrepancies by $2^(-j)$. #comparison("LostEmpirical", public: true) bounds the mean empirical discrepancy by $C_m slash sqrt(N)$ and gives a tail bound. For two mixtures of at most $h$ types each and $n>=L_h$, #comparison("LostMoves", public: true) uses the discrepancy to control mass differences across gaps, the mass moved farther than $1 slash sqrt(n)$ and the cost of shorter moves.

  In @budget the Lean statements optimise over deterministic lists chosen in advance. #comparison("LostBudget", public: true) gives both rates, including the upper bound for $h>=3$ with several sizes. #comparison("LostBudgetEqual", public: true) proves both bounds for equal sizes. For arbitrary such lists #comparison("LostBudgetLower", public: true) proves all lower bounds and the upper bound for $h=1$. #comparison("LostBudgetTwo", public: true) proves both bounds for $(b,h)=(1,2)$. Its proof uses $3^l$ groups at level $l$ for the distance estimate and fits a pair by a different criterion from @design[Appendix].

  *Random types.* #comparison("LostTypicalGeneral", public: true) proves Part 1 of @typical under the generalized trisecant lemma #cited("RSW")[Theorem 1.1], named `TrisecantLemma`. #comparison("LostTypicalBounds", public: true) proves Parts 2 to 4 of @typical, including the real and complex rank tests. #comparison("LostTypicalThree", public: true) proves @three and #comparison("LostTypicalFour", public: true) proves @four without Part 1 of @typical. These statements cover all positive weights simultaneously. For the two positive-probability assertions in @four the sampling law is assumed to have a positive density. #comparison("LostRandomTargets", public: true) proves @targets and #comparison("LostRandomGrid", public: true) proves @grid.

  #comparison("LostRandomZeros", public: true) proves @manyzeros, #comparison("LostRandomNear", public: true) proves @near, #comparison("LostRandomFolding", public: true) proves @folding, and #comparison("LostRandomGauss", public: true) proves @gauss. #comparison("LostRandomLifting", public: true) proves @lifting for the $F$ and $U$ of the proof of @folding, together with the properties in that lemma. #comparison("LostRandomConstants", public: true) proves the four bounds of @constants with relative errors tending to zero as $h$ grows, for every group of permutations, and #comparison("LostRandomCount", public: true) the asymptotic formula for the number of points in @grid.

  *Proved only on paper.* The permutation group criterion @sharp-groups, the additive error bound in @constants, the bounds in @fluctuations, @five with its examples in @five-examples and @six-seven have written proofs only. Other such results include @extreme for prescribed supports and weights, the bound by radii in @cycle[Section], the sharp three-slot upper bound in @triangle and @lifting for arbitrary $F$ and $U$ satisfying the stated conditions. The algorithms of @sampling[Appendix] and @design[Appendix], including @exact-fit, recovery from an approximate table, the running times and reduction to at most $h$ types, have written proofs only. So do the lower bounds allowing randomised lists, the sequential result with its two-round construction and the lower bound for exactly $h$ equally likely types.

  *Other differences.* In #comparison("LostLabels", public: true) and #comparison("LostCycle", public: true) two mixtures count as equal if they agree on every measurable set of vectors closed under the allowed renamings. In #comparison("LostReports", public: true), #comparison("LostNameless", public: true) and #comparison("LostStable", public: true) the types are orbits and mixtures are Borel laws on them. The Lean proof of @main separates types by the products of $u+p_i$ over a block for $u=0,dots,b-1$, independently of @lines and @free. For @cyclic it multiplies one polynomial per target orbit. The lemma `LostCycle.peak` uses Fourier coordinates to construct a shift-invariant polynomial of degree at most $max(4,m)$ nonnegative on the simplex and zero there exactly on the specified orbit. The Lean proof of @folding does not use Bézout’s theorem. In @constants the almost sure upper bound uses algebraic independence and a valuation ring in place of compactness. The Lean lower bound uses coefficients from @lifting. For the almost sure lower bound here we add orbits to eliminate the remaining kernel.

  *Computed.* For $h>=4$ the lower bounds in @table use the seven lists of pass sizes given there. The program `random_types.py` checks the ranks independently at explicit points modulo a large prime. The programs `collisions.py` and `four_types.py` check @pairs and the two examples in @four respectively with exact fractions. The Lean proof of @four also checks the pole inequalities for those same examples. The program #release-file("scripts/lost_labels/lost-labels-cycle.py")[`lost-labels-cycle.py`] checks the example for $m=3$ after @cyclic with exact fractions. The program `group_sizes.py` computes the preassigned allocations in @budget. For the finite example following @risk the paper bounds the distance directly using symmetry. The program `nine_trials.py` gives an independent check by twelve multinomial sums with exact fractions. No other proof depends on a computation.

  #lean-checks(statements: 66, "LostLabels", "LostPrinciple", "LostCycle", "LostReports", "LostReflection", "LostNameless", "LostDihedral", "LostStable", "LostStableSharp", "LostStableSteps", "LostEmpirical", "LostMoves", "LostRiskLower", "LostRisk", "LostBudgetEqual", "LostBudgetTwo", "LostBudgetLower", "LostTypicalBounds", "LostTypicalThree", "LostTypicalFour", "LostRandomTargets", "LostRandomGrid", "LostBudget", "LostTypicalGeneral", "LostRandomZeros", "LostRandomNear", "LostRandomFolding", "LostRandomGauss", "LostRandomLifting", "LostRandomConstants", "LostRandomCount")
]

#ai-disclosure(
  read: 13, of: 66,
  written: [The criterion for permutation groups in @sharp-groups, the sharp upper bound for a cycle of three slots in @triangle, the additive error for random types in @constants, @fluctuations, @five and @six-seven have written proofs only. So have the algorithms with their running times, the lower bounds for randomised lists and the results on sequential designs.],
  assumed: [In Lean Part 1 of @typical assumes the generalized trisecant lemma #cited("RSW")[Theorem 1.1].],
)

#pagebreak(weak: true)
#references()

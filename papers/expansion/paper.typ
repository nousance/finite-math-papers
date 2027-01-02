#import "expansion-common.typ": *
#let release = "finite-math-v4.3"
#let release-file = release-file.with(tag: release)
#let comparison = comparison.with(tag: release)
#show: article.with(
  title: "A strict exponential gap for sign matrix singularity and a finite expansion for corank",
  display-title: [A strict exponential gap for#linebreak()sign matrix singularity and a#linebreak()finite expansion for corank],
  short: "Singularity and the finite expansion",
  issued: datetime(year: 2027, month: 1, day: 2),
  status: "published",
  version: 3,
  keywords: ("random matrices", "corank", "rank deficiency", "anticoncentration"),
  msc: ("60B20", "15B52", "60C05"),
  abstract: [
  For an $n times n$ matrix of independent fair signs we give four terms of the singularity probability, at bases $1/2$, $3/8$, $5/16$ and $35/128$. They come from vanishing signed sums of two, four, six or eight rows or columns. The remainder consists of twelve further explicit terms, an error $O(n^7 (3/16)^n)$ and the probability $Q_n^*$ that the matrix is singular with every cofactor nonzero. The remainder is asymptotic to $(4/3)n^5 4^(-n)$, from the pattern $21111$, but for $14≤n≤1849$ the term from signed sums of ten rows or columns is larger than this. For singular matrices with every cofactor nonzero, deleting any two columns leaves a two-dimensional lattice of integer normals. We also bound a moment of the divisor count of a square minor. At fixed row and column deficiencies $a,b$ we expand the rank probability through any fixed cutoff above $2^(-a-b)$ with exponentially smaller error. At corank two we compute six terms and locate three changes in the dominant contribution to the sixth as zeros become less rare. For $r<n$ fair sign rows of length $n$ we prove the extra-vertex estimate claimed by Irmatov, despite a false intermediate bound in its proposed proof. For $r≥5$ the error after triples is asymptotic to $16 binom(r,5)(5/8)^n$. Lean 4 checks the strict gap below $1/2$, the expansion through $2^(1-a-b)$ and the corank-two formulas. A companion verifies the first two singularity terms in Lean. The four-term estimate and deeper cutoffs have written proofs only.
  ],
)

= Introduction <intro>

#opening[
  Fill a $20 times 20$ matrix by fair coin tosses, writing $1$ for heads and $-1$ for tails. Two of the $2^20$ possible second rows match the first up to sign. There are 380 row or column pairs to check. Hu, Song and Wu #cited("HSW") proved that such matches account for the leading singularity probability as the size grows. What happens without a match? Four given rows sum to zero in one column in six of sixteen cases. Across $n$ columns the chance is $(3/8)^n$. Allowing sign changes and both sides gives the next term.
]

Let $M_n$ be an $n times n$ matrix of independent fair signs and put $C_j=binom(n,j)$. Corank is $n-rk M_n$ over the reals. Logarithms are natural.

*Four terms.* For singularity or exact corank one, @four-result gives the probability
#eqn("1.1")[$
   4 C_2 (1/2)^n + 16 C_4 (3/8)^n
    + 64 C_6 (5/16)^n + 256 C_8 (35/128)^n + R_n,
$] <four-formula>
with $R_n$ given in @remainder. The strict gap below $1/2$ and the six terms at corank two do not use the outside bound cited there.

#theorem(main: true, number: "1")[
  For some $gamma<1/2$,
  $
    pr(M_n " is singular") = 4 C_2 dot 2^(-n) + O(gamma^n).
  $
  The same holds for exact corank one. For some common $theta<1/8$, the probabilities of corank at least two (tail) and exactly two (point) each equal
  $
    sum_(p) P_p (n) p^n + O(theta^n).
  $
  The table gives $(p,P_p)$ with $e=1$ for the tail and $e=0$ for the point.
] <gap>
#block(width: 100%, breakable: false)[#align(center)[
  #set text(size: 10.55pt)
  #table(columns: (57pt, 342pt), align: (center,left),
    tcell[Base], tcell[Polynomial $P_p (n)$ for both sides],
    [$1/4$], [$24 C_4+8 C_3$],
    [$3/16$], [$480 C_6+320 C_5$],
    [$5/32$], [$3584 C_8+2688 C_7+960 C_6$],
    [$9/64$], [$4480 C_8+8960 C_7$],
    [$35/256$], [$23040 C_10+18432 C_9$],
    [$1/8$], [$53760 C_8+6720 C_7+(4560+240e)C_6$ #linebreak() $quad -(1600-160e)C_5-(112-16e)C_4$],
  )
]]
For both corank-two probabilities the error after five terms is asymptotic to $frac(4,3) n^8 dot 8^(-n)$. @probabilities[Section] gives explicit, unoptimized choices of $gamma$ and $theta$.

*The remainder after four terms.* In @four-formula
#eqn("1.2")[$
  R_n = 1024 C_10 (63/256)^n + S'_n + 4^(-n) P(n) + Q_n^* + O(n^7 (3/16)^n) .
$] <remainder>
Here $S'_n$ collects ten explicit terms of smaller base and $P(n)=(4/3)n^5+O(n^4)$ is an explicit polynomial, mainly from $2X_1+X_2+X_3+X_4+X_5=0$ on five rows or columns. We do not evaluate $Q_n^*$, the probability that $M_n$ is singular with every cofactor nonzero. By the covering bound of Hu, Song and Wu #cited("HSW")[Lemma 5.3] it is $O_epsilon (n^(5/2+epsilon)4^(-n))$ for every $epsilon>0$, hence $R_n tilde.op (4/3)n^5 4^(-n)$. Without that bound we have only $limsup (Q_n^*)^(1/n)≤1/4$. The rest of @remainder does not use it.

This limit describes $R_n$ only at large sizes. The term with ten labels exceeds $(4/3)n^5 4^(-n)$ for $14≤n≤1849$, by a factor above $10^5$ at $n=100$. @term-sizes compares all sixteen terms. Excluding an initial segment of the four families removes the corresponding terms and changes $P$ only in degrees at most four.

#caveats[
  At base $1/4$ the coefficient of $n^2$ remains open. The only undetermined contribution comes from singular matrices with every cofactor nonzero (@quarter). The estimates give no practical size threshold. The terms in @term-sizes add up to about a third of the sampled singularity frequency at $n=24$. At $n=3$ the six-term sum for corank two is $1/8$, twice the true probability $1/16$. Rank one requires both later rows to copy the first up to sign, each with probability $1/4$. Even the share of singularity explained by pairs can vary widely. In a simulation, 87% of singular matrices had such a pair at $n=6$, 15% at $n=20$ and 22% at $n=24$ (counts and sampling details in #verification-link).
]

The proof of @gap starts with an $m times (m+1)$ fair sign matrix. Except with exponentially small probability, the columns span $bb(R)^m$ and every integer vector is a combination of them with common denominator below $exp(kappa m)$ for any fixed $kappa>0$ (@exponent and @primes). One consequence of the square result concerns $n-1$ independent fair sign vectors of length $n$. Except with exponentially small probability, the only sign vectors in their span are themselves and their negatives (@span-count).

== Previous work <previous>

*Singularity.* Hu, Song and Wu #cited("HSW")[#link("https://arxiv.org/pdf/2609.39463v2#page=2")[Theorem 1.1 and Corollary 1.2]] give the leading singularity asymptotic for the uniform law on every fixed finite real set of at least two elements. For fair signs their error around the pair sum is $O_epsilon (n^(1+epsilon)2^(-n))$. He and Cheng #cited("HC")[#link("https://arxiv.org/pdf/2611.32090v1#page=1")[Theorem 1.1]] and Gong #cited("G")[#link("https://arxiv.org/pdf/2612.05941v2#page=3")[Theorem 1.1]] bound the probability that the least singular value is at most $u/sqrt(n)$ by $u+exp(-c n)$ and $u+2^(-n+C n^(1-alpha))$, respectively, for $u≥0$, $c,C>0$ and $0<alpha<1$. At $u=0$ Gong’s bound has base $1/2$, as does the error bound of Hu, Song and Wu. We obtain the strict gap in @gap from @fresh and @exponent. The weaker estimate in @converse uses #cited("HSW"). The fair square gap also follows at $k=1$ from the copy law in #cited("RB")[§12]. The higher terms in @gap distinguish the two corank-two probabilities.

Irmatov #cited("Ir20")[Theorem 1] stated the leading asymptotic for fair signs. Jain, Sah and Sawhney #cited("JSS2")[#link("https://arxiv.org/pdf/2010.06554v2#page=3")[p. 3]] report unresolved issues in that argument. For each fixed finitely supported real law nonuniform on its support, #cited("JSS2")[#link("https://arxiv.org/pdf/2010.06554v2#page=2")[Corollary 1.3]] gives the signed-pair sum with exponentially small relative error after subtracting the zero-row and zero-column terms. The entropy inequality in #cited("JSS2")[#link("https://arxiv.org/pdf/2010.06554v2#page=31")[§6]] becomes equality at uniformity. The case $a=b=1$ of @expansion allows the law to approach fair signs.

Kahn, Komlós and Szemerédi #cited("KKS")[#link("https://scholarship.libraries.rutgers.edu/esploro/outputs/journalArticle/On-the-probability-that-a-random/991031549866504646")[§1.1]] proposed a second term from four rows or columns. Arratia and DeSalvo #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=2")[(2) and footnote 1]] give the corrected coefficient $16 C_4$. Their #link("https://arxiv.org/pdf/1105.2834v1#page=4")[2011 preprint] gives all four polynomials of @four-formula and $160 C_5 4^(-n)$ from $21111$ for a union of eight events #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=5")[Theorem 1]]. We compare the overlaps in @quarter. Our exclusion bounds in @four-result prove the first four lines of #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=4")[Conjecture 1, (4)]]. The fifth asks for upper base at most $63/256$ after excluding $21111$ as well. By the count in @quarter the probability after these exclusions is $S_n+Q_n^*+O(n^7 (3/16)^n)$, with $S_n$ as in @four-result. Hence the fifth line is equivalent to $limsup (Q_n^*)^(1/n)≤63/256$, which we do not prove.

For #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=4")[preprint v2, Conjecture 2]], @four-result suffices for each $r>1/4$. In any enumeration of the novel partitions, take an initial segment containing $1^2,1^4,1^6,1^8$. Conversely, every fixed segment uses fewer than $n$ labels once $n$ is large. A relation on those labels forces a zero cofactor by deleting an unused row or column. Thus the full conjecture would imply $limsup (Q_n^*)^(1/n)=0$.

For $4≤r≤n-C$ independent fair sign vectors of length $n$, with an absolute $C$, the first correction to the pair term in the dependence probability is $(1+o(1))8 binom(r,4)(3/8)^n$ #cited("KKS")[Corollary 4(a) and the remark after (b)]. In fact, for each $0<T<1$, #cited("KKS")[Corollary 2 and Lemma 2] imply that for some fixed $s,g$ and all $r≤n-g$, the probability of a relation on more than $s$ labels is $o(T^n)$. Pad to $n$ vectors. For some $0<q<1$, Corollary 2 gives this bound for relations holding in one coordinate with probability above $q^n$. For the remaining relations on the first $n-g$ labels, Lemma 2 gives $binom(n,g+1) q^(n(g+1))$. Take $g$ with $q^(g+1)<T$.

For fair signs Blinovsky #cited("B")[#link("https://arxiv.org/pdf/1511.05283v3#page=12")[version 3] and #link("https://arxiv.org/pdf/1511.05283v4#page=12")[version 4], Theorem 2, (35)] claimed an upper base at most $mu_(2m+2)$ for singularity outside specified relations on at most $2m$ rows or columns, for each fixed $m≥2$. Here $mu_s=2^(-s)binom(s,floor(s/2))$. Every such relation forces a zero cofactor for large $n$. Thus at $m=4$ the claim would give upper base at most $63/256$ for the exceptional term $Q_n^*$ in @quarter and settle even the lower-degree coefficients at $1/4$. Letting $m$ grow after taking the upper limit would give base zero for $Q_n^*$. We could not verify two steps.

At $m=4$ the sum in #link("https://arxiv.org/pdf/1511.05283v3#page=13")[version~3, (39), p.~13] ends at $k=n-floor(n(log 8) slash log n)$. Since $log binom(n,k)=o(n)$ and $p_k=2^(-k)binom(k,floor(k slash 2))=Theta(n^(-1/2))$, the last summand $binom(n,k)^2 p_k^(n-k+1)$ has $n$th root tending to #box[$1/sqrt(8)>63/256$]. #link("https://arxiv.org/pdf/1511.05283v4#page=13")[Version~4,~p.~13]~replaces $log 8$ by $log 32$ in the cutoff. In that version (43) covers $j≤sqrt(n)$ while the sum in (41) extends to an index of order $n$ for fixed $m$ and small $epsilon$.

Blinovsky #cited("B")[#link("https://arxiv.org/pdf/1511.05283v5#page=5")[version 5, (14)], #link("https://arxiv.org/pdf/1511.05283v6#page=4")[version 6] and #link("https://arxiv.org/pdf/1511.05283v7#page=4")[version 7], (11)] claims the upper bound $4 C_2 dot 2^(-n)+(1+o(1))16 C_4 (3/8)^n$. The #link("https://arxiv.org/pdf/1511.05283v5#page=17")[last display in version 5] suggests the stronger error $O(((3-epsilon)/8)^n)$ after the two terms, reading the power inside the $O$. Version 7 suggests an extension to any fixed number of terms. Our proofs are independent of the steps examined in @claims.

The companion #cited("RS2")[Theorems 1.1 and 2.1] isolates the first two terms for singularity and exact corank one with error of base strictly below $3/8$, also for the varying law of @expansion. Its Theorem 2.2 bounds the tail of the common denominator of a rectangle. For the additional estimate @few-divisors we adapt its column replacement, modular counting and Fourier arguments to bound divisibility of a square determinant at a prescribed order. We give the arguments needed here in full.

*Spans and integer quotients.* For $1≤r≤n-1$ independent fair sign vectors in $bb(R)^n$, Xie #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=3")[Theorem 3 and Remark 4]] bounds the probability of dependence or an extra sign vector in the span by $O_A (n^(-A))$ for every fixed $A>0$. For dependence alone, #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=5")[Theorem 7]] gives the pair term with exponentially smaller error. At $r=n-1$, @span-count gives exponentially small failure for the span.

At this endpoint Xie #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=8")[Proposition 1 and Lemmas 6–7]] reduces span failure, up to exponentially small error, to a large normalized gcd of maximal minors. By #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=14")[(43)]] this gcd is the order of the cokernel of an $N times (N+1)$ fair bit matrix, $N=n-2$. His #link("https://arxiv.org/pdf/2609.29756v2#page=10")[Proposition 2] bounds the order by $exp(b N)$ for each fixed $b>0$, except with probability $O_b (N^(-99))$. In @exponent we bound the exponent of the original ternary quotient on full row rank with exponentially small failure. The number field estimate in #cited("RF")[§22, Squares at all weights] also gives @exponent by taking the rational field and the alphabet $lr({-1,0,1})$. The largest atom is eventually below $3/4$. We give a direct proof here.

For fair signs #cited("RS2")[Theorem 1.2] gives the probability of an extra sign vector as $4 binom(r,3)(3/4)^n+O(nu^n)$ for some $nu<3/4$, uniformly in $1≤r<n$. Its Proposition 9.1 treats the varying law and its Corollary 9.2 refines the mean in @span-count at $r=n-1$. Odlyzko #cited("O")[#link("https://www-users.cse.umn.edu/~odlyzko/doc/arch/random.vectors.pdf#page=2")[(1.1)–(1.3)]] obtained the extra-vector formula with error $O((7/10)^n)$ for $3≤r≤n-(10n)/(log n)$. Kahn, Komlós and Szemerédi #cited("KKS")[Corollary 4(b) and following remark] extended it to $3≤r≤n-C$. Irmatov #cited("I")[#link("https://arxiv.org/pdf/2405.05082v1#page=3")[Theorem 1.2]] claims an error of upper base $5/8$ after triples through $r=n-1$. Xie #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=3")[p. 3, before Theorem 3]] reports unresolved issues with that proof. We disprove the intermediate bound #cited("I")[(2.18)] for every $n≥18$ and exhibit the two different events equated in (3.13) there (@extra-objection).

@beyond-triples proves the main estimate of #cited("I") independently. For $5≤r<n$ its error base is exact. @triple-expansion counts the overlaps among triples. In particular the coefficient at $(5/8)^n$ in the full probability is $16 binom(r,5)-48 binom(r,4)$. At $r=19$ it vanishes, and the next correction has base $9/16$.

Voigt and Ziegler #cited("VZ")[#link("https://arxiv.org/pdf/math/0308050v3#page=2")[Theorem 1.1 and Corollary 1.2]] relate the conditional mean size of a binary cube section to square singularity. Their equivalence and the fair-bit case of Hu, Song and Wu #cited("HSW")[Corollary 1.2] give a mean asymptotic to $d^2/2$ for $d-1$ fair binary vectors in dimension $d$ conditioned on linear independence. Normalizing $n-1$ fair sign rows of length $n$ on full row rank gives this model with $d=n-1$. Orient the first row and column to be positive, subtract the first row from the others and divide by $-2$. After deleting the first row and column the remaining binary rows are i.i.d. before conditioning. Each binary point in their span corresponds to two opposite sign points. @span-count gives the unconditional sign mean with exponentially small additive error and allows rare zeros.

*Corank two.* Groenland and Johnston #cited("GJ")[#link("https://arxiv.org/pdf/1810.02729#page=7")[Theorem 9]] list the binary section sizes above half the maximum for codimension two and dimension at least six. The binary-to-sign conversion of #cited("RE")[§3] gives the five bases strictly above $1/8$. Arratia and DeSalvo #cited("AD")[Theorem 1 and #link("https://arxiv.org/pdf/1105.2834v2#page=14")[Proposition 5]] include the integer pattern $21111$ in their lower bound for singularity. The supplement #cited("RE") gives the first five polynomials in §2 and the maximal-support count in Theorem F. We count the distinct labelled spaces at the cutoff, correct for overlaps there and bound the contribution from unlisted matrices at a strictly smaller base. In a different model, random permutation matrices, Jiang #cited("J")[#link("https://arxiv.org/pdf/2609.05581v2#page=2")[Theorem 1.3]] determines the first three exponential orders of the probability that $d+s$ random samples fail to span their space of dimension $d$, for each fixed $s≥0$.

*Methods.* Tao and Vu #cited("TV2")[#link("https://arxiv.org/pdf/math/0501313v2#page=5")[§3]] credit Kahn, Komlós and Szemerédi #cited("KKS") with replacing some vectors by samples from a more concentrated law. Maples #cited("M")[#link("https://arxiv.org/pdf/1301.1239v2#page=15")[Lemma 4.5] and #link("https://arxiv.org/pdf/1301.1239v2#page=18")[§4.5]] uses this idea for nonsparse submodules. Nguyen and Wood #cited("NW")[#link("https://arxiv.org/pdf/1806.00596#page=6")[Propositions 2.1–2.3] and §§6–7] study small, medium and large primes in random integral cokernels. Wang #cited("W")[§3.1] uses the largest Smith invariant and a primitive normal when adding an integer row. His Lemma 4.2 bounds a negative moment on squares with a growing entry range. @exponent bounds an upper tail for rectangles with entries close in law to fair signs. These comparisons do not establish priority.

== Outline <outline>

*The strict gap.* In a singular square without matching pairs, the main case is rank $n-1$. Let $x,z$ be left and right normals. Delete a row where $abs(x_i)$ is largest, leaving a rectangle $A$.

+ The exponent $E_A$ clears the denominators of the missing row's coefficients in the retained basis. Thus $x$ can be scaled to an integer vector in $[-E_A,E_A]^n$ (@arithmetic). Sections #no(<modular>)–#no(<primes>) bound the probability of $E_A≥exp(kappa(n-1))$ by $exp(-c_kappa (n-1))$ for each fixed $kappa>0$.
+ Sections #no(<fresh>)–#no(<scalar>) bound the largest atom against a fresh vector by $(1/2+eta)^n$ for both normals, apart from cases treated separately in @exclusion. For $x$ this forces a large $E_A$, since the rescaled test takes at most $2n E_A+1$ values. For $z$, determined up to scale by $A$, it bounds the cost of testing the deleted row. The product gives base below $1/2$ for small $eta$.

*Corank two.* @finite-sum[Section] states the expansion for fixed deficits $a,b$. Sections #no(<localization>)–#no(<bounded-set>) combine @square-gap and $a+b-2$ fresh tests unless a bounded set supplies the deficit. For the coefficients alone go from @finite-sum to the overlaps in @probabilities and the count in @sixth, which completes @gap.

*Four terms.* From @probabilities go to @four-orders. A vanishing cofactor reduces the count to @local at deficits $(1,2)$ or $(2,1)$. Otherwise delete two columns. A gcd estimate (@small-gcd, proved in @mod-zeros) confines the possible left normals to a lattice disk with subexponentially many primitive points. Two tests at cost $beta^n$ each, for every $beta>1/2$ close to $1/2$, give upper base $1/4$ in @two-inputs. This suffices for @deeper-list.

*The unevaluated part.* For fair signs @fair-quarter replaces the candidate count by $O(sqrt(n))$ on average and the cost per test by $O_epsilon (n^(1+epsilon/2)2^(-n))$. Only the latter step uses #cited("HSW")[Lemma 5.3], through @polynomial-atom in @converse. Multiplication gives the bound on $Q_n^*$.

*Other results.* @span[Section] counts extra sign vectors. @extra-fair[Section] uses the last exclusion in @four-result to compute the probability of an extra vector for fair signs. @converse[Section] reverses the reduction and gives an alternative fair-sign estimate using also #cited("X"). Sections #no(<half>)–#no(<connections>) treat the half-mass terms, rare zeros and the leading term. Sections #no(<divisor-mean>)–#no(<new-words>) use a divisor moment to transfer an exponential saving from a square minor by testing one row and one column.

= A finite sum with the cutoff included <finite-sum>

Let $m=t+a$ and $n=t+b$. Rank at most $t$ in an $m times n$ matrix requires $a$ independent row relations and $b$ independent column relations. We count matrices for which a bounded set of labels on one side supplies all the required relations on that side.

Fix positive integers $a,b$, let $t→infinity$ and take independent entries with common law
$
  pr(X=0)=rho_n, quad pr(X=±1)=(1-rho_n)(1/2±delta_n),
  quad rho_n→0, quad sup_n n delta_n^2 < infinity.
$
Submatrices inherit this law. We allow either orientation. The cutoff $B=2^(1-a-b)$ is $1/2$ for square singularity and $1/8$ for square corank two. We first include this cutoff using the strict square gap. With @four-result we can lower it to any fixed value strictly above $B/2$ (@deeper-list).

A relation space $H subset.eq bb(R)^l$ accepts words in $H^perp$. A coordinate is active if some vector in $H$ is nonzero there. Take $D=lr({-1,0,1})$, allowing $D=lr({-1,1})$ if $rho_n=0$ throughout. Put
$
  overline(H)=("span"(H^perp ∩ D^l))^perp,
  quad h(H)=pr(Y in H^perp), quad h_n (H)=pr(Y_n in H^perp),
$
where $Y$ has independent fair signs and $Y_n$ has independent entries of the actual law. Closure adds all relations satisfied by the accepted words in $D^l$, preserving both masses even for laws omitting a letter. Call $H$ closed if $H=overline(H)$.

For $k≥1$ list the following spaces, correcting each weight for smaller spaces on the list.
$
  cal(P)(l,k)=lr({H: H=overline(H), dim H≥k, h(H)≥B}),
  quad w_k (H)=1-sum_(U in cal(P)(l,k), U subset.neq H) w_k (U).
$
For $f$ independent words of the actual law the probability that all pass the test for $H$ is $h_n (H)^f$. Put $Z(l,k,f)=sum_(H in cal(P)(l,k)) w_k (H) h_n (H)^f$. Keep the law and $B$ fixed even when subtracting the next tail.

#theorem(number: "2")[
  For some $0<theta<B$, an $m times n$ matrix $M$ of this law satisfies
  $
    pr(rk M≤t) &= Z(m,a,n)+Z(n,b,m)+O(theta^n), \
    pr(rk M=t) &= Z(m,a,n)+Z(n,b,m) \
      &quad -Z(m,a+1,n)-Z(n,b+1,m)+O(theta^n).
  $
  There are only finitely many spaces up to placement and relabelling. If $d=dim H$ then $d≤a+b-1$ and the number of active coordinates is at most $d ell_(a+b-d)$, where
  $
    mu_s=2^(-s)binom(s,floor(s/2)), quad ell_j=max lr({s≥1:mu_s≥2^(-j)}).
  $
] <expansion>
The first sum tests $n$ columns for row relations. The second tests $m$ rows for column relations. At $a=b=1$ the only terms are signed pairs, with masses
$
  p_± = rho_n^2+(1-rho_n)^2 dot (1/2±2delta_n^2).
$
The singularity probability is $2 C_2 (p_+^n+p_-^n)+O(gamma^n)$ for some $gamma<1/2$. Each choice of side and relative sign gives $C_2$ pairs.

#note[*How to use the two masses.* Use the fair mass $h$ for the list and the actual mass $h_n$ for the power. With $delta_n=0$ and $rho_n=1/n$ the mass of a prescribed pair is below $1/2$ for large $n$. Its ratio to $1/2$ is $1-2/n+3/n^2$. Its contribution relative to that of the same pair for fair signs tends to $exp(-2)$. Either dropping the pairs or using $h$ in the power would change the leading term.]

*Why some coefficients are negative.* Take $a=b=2$ and use fair signs, so $B=1/8$. On the row side, three specified equal rows impose two independent relations and receive weight one. Four equal rows impose three. The space $K$ of these three relations contains seven closed planes on the list. A nonconstant sign pattern splits the four positions into two classes in seven unordered ways. Each split gives the plane requiring equality within each class. Conversely any permitted extension by one dimension must add a nonconstant sign pattern, by closure.

The tail counts seven planes, then adds $1-7$ at $K$ to count the outcome once. The subtracted tail at deficit three has the same cutoff and gives $K$ weight one. The resulting weight at $K$ for exact corank two is $-7$, cancelling all seven occurrences. @sixth[Section] does this for every block shape.

= The arithmetic step <arithmetic>

Delete a redundant row from a square of corank one. How large a denominator is needed to express it in terms of the other rows?

Let $A$ have $m$ rows and $m+1$ columns, with independent entries in $lr({-1,0,1})$. On full row rank define
$
  G_A=bb(Z)^m slash A bb(Z)^(m+1), quad E_A=min lr({h≥1:h G_A=0}).
$
The exponent $E_A$ of this finite group is the largest invariant factor in Smith normal form. Equivalently, it is the least positive integer such that every $E_A e_i$ is an integer combination of the columns.

#theorem(number: "3")[
  For the entry laws of @expansion, indexed by $n=m+O(1)$, and every fixed $kappa>0$, there is a $c_kappa>0$ such that, for all sufficiently large $m$,
  $
    pr(rk A=m, E_A≥exp(kappa m)) ≤ exp(-c_kappa m).
  $
] <exponent>
For fair signs every column is all ones modulo two. Thus $2^(m-1)$ divides $abs(G_A)$ on full rank. The group can be large even when the integer needed to clear denominators is small.

== Why a large invariant appears

Let $x$ be a left normal of a square integer matrix of rank $n-1$. Delete row $i$ at a largest $abs(x_i)$, leaving $A$ of full row rank. The deleted row is $y=sum_(j≠i)c_j A_j$ with $c_j=-x_j/x_i$ and $abs(c_j)≤1$. Put $h=E_A$. For each retained label $j$ take an integer vector $u$ with $A u=h e_j$. Then $h c_j=y u$ is integral.

Thus $h x/x_i$ is integral with coordinates in $[-h,h]$. Its scalar product with a fresh ternary column takes at most $2n h+1$ values. Rescaling preserves the largest atom, so for any fixed $kappa>0$ and $beta<exp(-kappa)$ we have eventually
$
  sup_w pr(⟨x,Y⟩=w)≤beta^n quad ==> quad
  2n E_A+1≥beta^(-n) quad ==> quad E_A>exp(kappa(n-1)).
$
Here $Y$ is independent and $x$ is held fixed. The first implication needs control at every center.

Sections #no(<modular>)–#no(<primes>) prove @exponent. The square argument resumes in @fresh.

#include "expansion-index.typ"
#include "expansion-kernel.typ"
#include "expansion-locality.typ"
#include "expansion-count.typ"
#include "expansion-notes.typ"
#include "expansion-orders.typ"

= Extra sign vectors beyond triples <extra-fair>

Sample $r$ rows independently and uniformly from $lr({±1})^n$, with $1≤r<n$. Let $P$ be the probability that their real span contains a sign vector other than a sampled row or its negative. Let $P_3$ be the probability that some three rows have an extra sign vector in *their* span, relative to those three. These are the probabilities of #cited("I")[#link("https://arxiv.org/pdf/2405.05082v1#page=2")[(1.1)] and #link("https://arxiv.org/pdf/2405.05082v1#page=3")[(1.7)]]. On linearly dependent samples the two events need not be nested. We use the definition of $P_3$ on pp. 1–2 there. Asking instead for exactly three nonzero coefficients as on p. 8 affects at most the probability of linear dependence, within our error term.

To see where the next term comes from, add five specified rows. In one coordinate their sum is a sign in $20$ of $32$ cases. In two of those cases the first three signs agree, so the sum of the first three fails the sign test. Requiring the triple to succeed in every coordinate leaves $(18/32)^n$. We have to remove this overlap for each of the ten triples. Write $H_j=binom(r,j)$, zero for $j>r$.

#block(width: 100%, breakable: false)[
#theorem(number: "21", name: "the error after triples")[
  Uniformly for $1≤r<n$,
  $
    P-P_3 &= 16 H_5 ((5/8)^n - 10 (9/16)^n) + 64 H_7 (35/64)^n \
          &quad + O(n^6 2^(-n)).
  $
  In particular, uniformly for $5≤r<n$, the difference is asymptotic to $16 H_5 (5/8)^n$.
] <beyond-triples>
]

This proves #cited("I")[Theorem 1.2] by another route and gives the sharp error base $5/8$ as soon as five rows are available. @extra-objection explains the obstruction in the proposed proof. We use the completion argument of #cited("RS2")[§9] with the fourth exclusion in @four-result in place of the second.

== Completing the square <span-completion>

A *test* on $j$ labels asks whether a signed sum of the corresponding rows is a sign vector. Identify coefficients up to simultaneous negation. In one coordinate the success probabilities for three, five and seven labels are $3/4,5/8,35/64$. For any list of tests, raise the probability of joint success in one coordinate to the $n$th power to obtain the probability of success on all coordinates.

Pad the sample with fresh independent rows to $n-1$ rows. The chance these are linearly dependent is $O(n^2 2^(-n))$ by adding one more row and using @gap. The chance of a vanishing signed sum of two, four, six or eight columns of the padded rectangle has the same bound. Indeed for each even size $j$ we have at most $2^(j-1) binom(n,j)$ tests of probability $mu_j^(n-1)$, with $mu_2=1/2$ and $mu_j≤3/8$ for the other sizes.

Outside these exceptions every successful test on at least two labels gives an extra sign vector, by linear independence of the rows. Moreover three independent rows have an extra sign vector exactly when a triple test succeeds. Restrict to three invertible columns. Up to sign, the three rows occupy three corners of the square $lr({1}) times lr({±1})^2$. The fourth corner is a signed sum of the other three. The coefficients determined on these columns are unique on the full rows.

If there is an extra vector $y$ not given by a three-, five- or seven-label test, choose the first such $y$ in a fixed order, using the original sample alone. An independent last row equals $±y$ with probability $2^(1-n)$. The square is then singular. It still has no short column sum of the indicated sizes. Any such vanishing row sum would use the last row, and could use no padding row by uniqueness of the expansion of $y$ in the padded basis. It would make $y$ an original row up to sign or the result of one of the excluded tests.

The square therefore lies outside $cal(E)_4$. By @four-result with $k=4$, this costs $O(n^5 4^(-n))$. Dividing by $2^(1-n)$ bounds the exceptional span probability by $O(n^5 2^(-n))$, without counting the possible choices for $y$. On the remaining samples an extra vector exists exactly when some test succeeds. Thus up to $O(n^5 2^(-n))$ the difference $P-P_3$ is the probability of a successful five or seven with no successful triple.

== Removing the overlaps

*Distinct fives and sevens.* Their joint probability in one coordinate is at most $1/2$, strictly less when the union has more than six labels. Indeed if one test has at least two fresh labels, conditioning on all other signs bounds its chance by $3/4$. Together the tests then cost at most $15/32$.

On equal supports split the labels according as the two prescriptions agree or disagree. The even part must sum to zero and the odd part to a sign. The first condition costs at most $1/2$, with equality only on two labels, when the second costs strictly less than one.

Otherwise each test has one fresh label. Given the shared signs, success has conditional probability $1$ at shared sum zero, $1/2$ at absolute sum two, and zero elsewhere. The two fresh signs are independent. Cauchy–Schwarz bounds the joint probability by the second moment of this conditional probability. For four shared signs this is $(6+8/4)/16=1/2$, and for six it is $(20+30/4)/64=55/128$.

*One triple.* With a seven the joint cost is at most $(3/4)(5/8)$, since four fresh signs hit any two values with probability at most $10/16$. With a five the same bound holds if the triple has two or more fresh labels. With just one fresh label the triple succeeds with conditional probability $1/2$, plus $1/2$ if its other two terms cancel. Given these two terms the five still has three fresh signs, so the joint cost is at most
$
  (1/2)(5/8)+(1/2)(1/2)(3/4)=1/2.
$

Now fix a five and absorb its signs into the inputs. Of its twenty successful patterns, a contained triple with mixed coefficients fails on six. Indeed either of its two failing assignments leaves three choices on the other two labels. A triple with equal coefficients fails on just one opposite pair, with the remaining two signs against the three. The ten such triples remove ten distinct pairs. Keeping one triple successful together with the five thus costs $(18/32)^n$, keeping any two costs at most $(16/32)^n$. The first two inclusion-exclusion bounds give
$
  (5/8)^n-10 (9/16)^n+O(2^(-n))
$
for the five to succeed without a contained triple.

There are $16 H_5$ fives and $64 H_7$ sevens. The errors from joint tests using at most six labels sum to $O(n^6 2^(-n))$. With more labels there is a fixed strict saving below $1/2$ and only polynomially many tests. This proves @beyond-triples. The asymptotic equivalent follows since $H_7/H_5=O(n^2)$ for $r≥5$. #qed

== Counting repeated triples <triple-count>

If two rows agree in just one coordinate, every other row completes a successful triple with them in one of its two orientations. Counting successes separately can then greatly overstate their probability. The following formula groups the successes by the pair they share.

#block(width: 100%, breakable: false)[
#theorem(number: "22", name: "the triple probability")[
  Write $b_t=1/2+2^(-t-1)$. Uniformly for $1≤r<n$,
  $
     P_3 &= 4 H_3 (3/4)^n -(240 H_5+160 H_6)(9/16)^n \
         &quad + 2 H_2 sum_(t=2)^(r-2) (-1)^(t-1) 2^t binom(r-2,t) b_t^n + O(n^6 2^(-n)),
  $
  with an empty sum for $r≤3$.
] <triple-expansion>
]

*Counting a success once.* A mark is a pair of labels with its relative sign. Each signed triple has three marks, and two distinct triples share at most one. Let $T$ count the successful triples, $T_g$ those carrying mark $g$, and $D$ the unordered pairs of successes sharing no mark. Use the estimate
$
   T-D-sum_g (T_g-1)_+ .
$
For $T>0$ fix a success. The pairs in $D$ containing it and the deductions at its three marks subtract each other success once. The remaining deductions are nonnegative. Bound each remaining $(T_g-1)_+$ by $binom(T_g,2)$. Every pair charged now gives, with the fixed success, three tests without a common mark. No pair is charged twice. Thus the estimate falls short of $bold(1)_(T>0)$ by at most the number of such sets of three. For $T=0$ it is exact.

*The expectations.* We have $bb(E)T=4 H_3(3/4)^n$. Pairs in $D$ meeting twice have conflicting relative signs. One shared sum cancels and the other doubles, so the joint cost is $1/2$ per coordinate. Pairs meeting once or disjoint cost $9/16$, by conditioning on the common sign if present. Their counts are $5 dot 3 dot 16 H_5$ and $10 dot 16 H_6$. Here we choose a common label and a pairing of the others, or divide six labels into two unordered triples, then orient both tests.

At a fixed mark let $h$ count coordinates where the two signed terms agree. It has law $"Bin"(n,1/2)$. For $h≥1$, each further row can complete a triple in at most one orientation. The $r-2$ rows do so independently given the marked rows, with probability $p=2^(1-h)$ each. Thus for $r≥3$,
$
    bb(E)[(T_g-1)_+ thin | thin h]=(r-2)p-1+(1-p)^(r-2).
$
When $h=0$ both orientations always work. Putting $p=2$ in the formula then changes the answer by at most one. Expand the polynomial and use $bb(E)p^t=2^t b_t^n$. There are $2 H_2$ marks, giving the sum in @triple-expansion with the indicated sign after subtraction.

*Three tests without a common mark.* We show their one-coordinate joint probability is at most $1/2$. Distinct prescriptions on the same three labels already have this bound, since they exclude disjoint opposite pairs. It also holds for two tests meeting twice with conflicting signs. If the three supports meet pairwise in two places with compatible signs, they occupy four labels. Indeed, a fifth label would force the same pair in each test, hence a common mark. Orient at the common label. Compatibility makes the signs consistent, so after sign changes no tested triple may be monochromatic. Only the six balanced assignments and the two with the omitted triple monochromatic survive.

Otherwise take two tests meeting at most once. They have joint probability $9/16$. If the third uses at least two fresh labels its conditional chance is at most $3/4$. With one fresh label the bound is
$
   (1/2)(9/16)+(1/2)(3/8)=15/32.
$
Indeed cancellation on the two old labels together with success of the first two costs at most $3/8$, by keeping just the test that omits at least one of these labels.

With no fresh label and disjoint first supports, the third uses two labels of one and one of the other. Conditional on the first two successes, the selected pair has the relative sign needed for failure with probability at least $2/6$. The remaining sign is independently fair. This leaves at most $(9/16)(1-1/6)<1/2$.

If the first two meet once, fix their common sign. Each private pair admits three of its four assignments. At least one of the nine joint choices fails the third test. If it uses the common label, prescribe one sign from each private pair to force failure. Otherwise it uses one private pair in full. At least one of the two opposite assignments needed for failure is available on that pair, and either value is possible for the last sign. This gives at most $(9/16)(8/9)=1/2$.

On seven or more labels at least five occur only once. One test has two private labels, so the joint cost is at most $(3/4)(5/8)$, using the maximum for two different triples. For a shared mark the latter maximum is $(1+1/4)/2$ by conditioning on cancellation. Thus all three-test errors sum to $O(r^6 2^(-n)+r^9(15/32)^n)$. Together with @span-completion this proves @triple-expansion. #qed

*The first corrections.* Truncating the sum after $t=3$ costs at most $2 H_2 dot 16 binom(r-2,4)b_4^n$ for $r≥3$. Indeed Taylor’s remainder for $(1-p)^(r-2)$ has this bound after averaging and summing over marks, since $abs(1-p)≤1$ even at $p=2$. The terms with $t=2,3$ contribute $-48 H_4 (5/8)^n$ and $160 H_5 (9/16)^n$. The latter cancels the triple deduction for the fives in @beyond-triples. Combining the two theorems gives
$
  P &= 4 H_3 (3/4)^n +(16 H_5-48 H_4)(5/8)^n \
    &quad -(240 H_5+160 H_6)(9/16)^n + O(n^7 (35/64)^n).
$
The coefficient at $5/8$ is $16 H_4(r-19)/5$. At exactly nineteen rows the five-row contribution cancels the correction for overlapping triples. The next term is strictly negative.

#show: appendices
= Two earlier claims <claims>

*A row and a column.* In #cited("B")[#link("https://arxiv.org/pdf/1511.05283v5#page=12")[version 5, p. 12, after (34)]] we could not justify the product bound for the two orthogonality tests. For $mat(U,a;b^top,z)$ with $U$ invertible, the last row belongs to the span of the others exactly when $z=b^top U^(-1)a$. The last column gives the same condition. Separate atom bounds alone do not give a product.

*Folding a tail.* In #cited("B")[#link("https://arxiv.org/pdf/1511.05283v7#page=7")[version 7, (22)]] the probability for a fixed signed tail after folding coordinates is bounded above by the original atom. Display (21) there prints the index $n-q$ for the place of the fold. We read $q$, the last retained nonzero coordinate. With this reading the original atom is the *average* of those conditional atoms.

For a full-support example, sample $n-1$ i.i.d. sign columns of height $n$. By #cited("T")[Theorem A] and a union bound, with probability tending to one every row-deletion square is nonsingular. The unit normal $v$ then has full support. Its zero atom $p$ for a fresh sign column, set to zero on rank failure, has expectation bounded by the square singularity probability. By #cited("T") and Markov, with probability tending to one, $0<p≤0.55^n$ and $v$ has full support. Since $0.55^n<0.51^(n/2)$, this is the small-atom regime of #cited("B")[version 7, p. 5]. For $r=floor(0.7n)$ take tail signs relative to coordinate $r$ from one of the sampled columns. The folded test on the first $r$ signs succeeds on its prefix and the opposite prefix. Its probability is at least $2^(1-r)>p$. This contradicts the first inequality in (22) under our reading of (21). The same argument works for #cited("B")[#link("https://arxiv.org/pdf/1511.05283v6#page=7")[version 6, (22)]] with $r=floor(0.8n)$, since $2^(-0.8)>0.55$. The upper bound (11) remains consistent with both examples.

== An extra vertex can use just three rows <extra-objection>

Irmatov’s #cited("I")[#link("https://arxiv.org/pdf/2405.05082v1#page=7")[Theorem 2.4]] is false. The bound counts *any* extra sign vector in the span. The proof of #cited("I")[Theorem 1.2] needs to control extra vectors that *use every row*. We disprove the bound and the identification of the two events. The main theorem itself follows from @beyond-triples.

*The event in (2.18).* Write $E_n=lr({1}) times lr({±1})^n$. Draw $n$ rows $v_1,…,v_n$ independently and uniformly from $E_n$. Let $A_n$ be the event that the rows are linearly independent and their span contains a further point of $E_n$. Each sign line has exactly one representative here. Thus by #cited("I")[#link("https://arxiv.org/pdf/2405.05082v1#page=4")[(2.3)] and #link("https://arxiv.org/pdf/2405.05082v1#page=5")[(2.9)–(2.12)]] the left side of (2.18) is $pr(A_n)$. Its denominator $2^(n^2)$ counts all ordered samples, including repetitions.

#proposition(number: "A.1")[
  For every $n≥18$,
  $
    pr(A_n) ≥ (3/4)^n frac(1-2(2/3)^n,2) > frac(n^2,2^(n-1)).
  $
] <extra-counter>

#proof[
  The vector $v_1+v_2-v_3$ has first entry one. In each remaining position six of the eight sign triples work, giving probability $(3/4)^n$. Conditional on success the columns on these rows are independent uniform choices, up to sign, from
  $
    (1,1,1), quad (1,-1,1), quad (1,-1,-1).
  $
  The fixed first column already has the first type. The chance of missing either other type is at most $2(2/3)^n$. The three types span three dimensions.

  At rank $j$ the span contains at most $2^j$ sign vectors by projection onto pivot coordinates. By antipodality at most $2^(j-1)$ begin with one. The chance that the next row spoils independence is at most $2^(j-1-n)$. Summing for $3≤j<n$ costs less than $1/2$. On full rank the displayed combination cannot equal any sampled row, by uniqueness of coefficients. This gives the first inequality.

  The strict inequality reduces to $(3/2)^n>4n^2+2$. At $n=18$ the left side exceeds $1477$ and the right side is $1298$. The right side then grows by a factor less than $(19/18)^2<3/2$ at each step.
]

*The two events in (3.13).* The definition of $R_m (m,m+1)$ in #cited("I")[#link("https://arxiv.org/pdf/2405.05082v1#page=8")[§3]] requires a combination using *every* row with nonzero coefficient. Normalizing the first coordinate preserves the support. For $m≥3$ this event implies $A_m$. Every ordered tuple of normalized rows has probability $2^(-m^2)$. The reverse implication in #cited("I")[#link("https://arxiv.org/pdf/2405.05082v1#page=12")[(3.13)]] already fails for the independent rows
$
   mat(
      1,1,1,1,1;
      1,1,-1,-1,-1;
      1,1,1,1,-1;
      1,-1,1,-1,1
   ).
$
Columns one, two, three and five give a minor of absolute determinant eight. The first two rows minus the third give $(1,1,-1,-1,1)$. Yet if coefficients $a,b,c,d$ give a sign vector with $d≠0$, entries one and two must be distinct signs. Their average $a+b+c$ vanishes. Entries three and four likewise give $a-b+c=0$, forcing $b=0$.

Thus $R_4 (4,5)<pr(A_4)$. For large $m$ the probabilities even differ in exponential base (@all-rows). Changing equality to an upper bound in (3.13) would still use the false (2.18). This leaves the argument in #cited("I")[#link("https://arxiv.org/pdf/2405.05082v1#page=11")[Lemma 3.3]] without the estimate invoked in the last step of the proposed proof of Theorem 1.2. The witnesses in @extra-counter use only three rows. They already contribute to $P_3$, so they do not obstruct the small error in (1.7).

*Where the numerical estimate fails.* In #cited("I")[#link("https://arxiv.org/pdf/2405.05082v1#page=8")[(2.19)–(2.20)]] put $N=2^n$. Divide the sum on p. 7 for the generic extension by $binom(N,n)$. By (2.5)–(2.8) this is the average over ordered distinct rows of the weight $n! slash product_(j=1)^n q_j$ on independent tuples and zero otherwise. Here $q_j$ counts points of $E_n$ spanned by the last $j$ rows. Each $q_j≥j$ on independence. When the last three rows give our witness, $q_3≥4$ and the weight is at most $3/4$. Sampling without replacement only increases the probability of the joint event of this witness and independence, since that event requires distinct rows. Thus the deficit from $1-delta_(n,n)$, the fraction of independent tuples, is at least
$
    (3/4)^n (1-2(2/3)^n)/8.
$
The lower bound (2.20) would allow a deficit of only $O(n 2^(-n))$.

The bound used for (2.20) is cited there as (135). It appears as the first inequality of #cited("AIJI")[#link("https://arxiv.org/pdf/2004.03400v3#page=38")[(134)]], derived from (112) and (115). One can see a missing factor directly in the proof of Lemma 3 there. In the #link("https://arxiv.org/pdf/2004.03400v3#page=29")[first display on p. 29] put $k=4$, so $t=1$ and $q_1=1$. Write $L=N-1$. After cancelling common factors the step using the integral would require
$
  sum_(j=0)^L frac(j,L)(1-frac(j,L)) = frac(L^2-1,6L)
       ≤ 1/6 + frac(n^2,12 L^2).
$
The integral $1/6$ estimates the sum *multiplied* by the mesh $1/L$. The same issue occurs in #link("https://arxiv.org/pdf/2004.03400v3#page=30")[(105)]. These failures concern the proof. They do not disprove the singularity equivalent stated in #cited("AIJI")[Theorem 6].

== When every row is needed <all-rows>

We can recover the upper estimate needed from #cited("I")[Lemma 3.3] without (2.18). First take the endpoint. Write $R=R_(n-1)(n-1,n)$. We claim $R^(1/n)→1/2$.

A zero coordinate of the right normal leaves a singular square on deleting that column. Otherwise appending either sign of the combination gives corank one with both normals of full support, hence all cofactors nonzero. A fresh row has probability at least $2^(1-n)$ of such a completion. Thus
$
   R ≤ n pr(M_(n-1) " is singular") + 2^(n-1) Q_n^* .
$
By @gap and @two-inputs the upper base is at most $1/2$. Require the last two columns to agree, at cost $2^(1-n)$, and drop the last. With probability tending to one the remaining square is invertible even after replacing any one row by a common fresh sign row, by @gap and a union bound. The fresh row uses every basis row by Cramer’s rule. Copying its last entry back gives $R≥2^(1-n)(1-o(1))$.

We can now quantify the error in (3.13). Normalizing the initial sign in each of $m$ independent draws from $lr({±1})^(m+1)$ gives independent uniform rows of $E_m$. The normalization preserves the event of an extra point. Requiring full rank costs at most $O(m^2 2^(-m))$ by @gap. Applying @beyond-triples and @triple-expansion with $r=m$ and $n=m+1$ gives
$
    pr(A_m) ∼ 4 binom(m,3)(3/4)^(m+1), quad
    R_m (m,m+1)=(1/2+o(1))^m.
$
Thus the second equality of (3.13) equates probabilities with bases $1/2$ and $3/4$.

Now let $m≤p<n$ with $n-m=o(n)$. Use the notation of #cited("I")[§3] for the probability $R_m (p,n)$ that the $p$ rows are linearly independent and a combination with exactly $m$ nonzero coefficients is a sign vector. On the $m$ rows used, retain $m$ columns of full rank and one more column. The relation still holds on these columns with the original nonzero coefficients. Thus, as in #cited("I")[(3.1), (3.12)],
$
  R_m (p,n) ≤ binom(p,m) binom(n,m+1) R_m (m,m+1) ≤ (1/2+o(1))^n.
$
Indeed the two binomial factors are $exp(o(n))$. This is the upper bound needed in the large-support range. We have proved the matching lower rate only at the endpoint.

*The converse at the endpoint.* On the event defining $Q_n^*$ deleting the last row leaves a witness for $R$ with full-support right normal. Apply @long-relations to the retained rows with $zeta<1/4$. Off the exception the independent last row hits the span with probability at most $beta^n$. Thus $Q_n^*≤beta^n R+O(theta^n)$ for each $beta>1/2$ and some $theta<1/4$. Letting $beta$ decrease to $1/2$, the endpoint rate would suffice for $expBase(Q^*)≤1/4$.

= Finite rank counts through rank four <small-counts>

#let S = math.op("S")
For this count use both sides even on a proper rectangle. Write $N_d (m,n)$ for the number of rank-$d$ sign arrays and $W_j (l)=2^(l-j) S(l,j)$ for the number of signed partitions into $j$ blocks, zero for $l<j$. For $1≤d≤min(4,m,n)$ the arrays with a witness on at least one side contribute
$
  W_d (m) Q(d,n)+W_d (n) Q(d,m)-W_d (m) W_d (n) Q(d,d)
$
by the representative count of @connections. This gives all of $N_d$ through rank three. At rank four add
$
  921600 (W_5 (m) W_5 (n)+2W_5 (m) W_6 (n)+2W_6 (m) W_5 (n)).
$
The recursion $Q(d,l)=2^(d l)-sum_(i=1)^(d-1) N_i (d,l)$ closes the formulas since every sign array has positive rank. For the rectangular formulas, the earlier binary counts of Živković and #link("https://oeis.org/A401074")[Mala with Song’s expansion], and the six-type exclusion via Parnas and Shraibman, see #cited("RW")[§3, Propositions 3b–3c and historical note].

To prove completeness, call rows of the same type if they agree up to sign, and similarly for columns. Rank $d$ requires at least $d$ types per side, with equality exactly for a witness on that side. More than $d$ row types put at least $2(d+1)$ signs in the row span. For $d≤3$ this meets or exceeds the pivot bound $2^d$, so whenever possible the row span is a maximal sign section and gives a column witness by @probabilities.

For rank four suppose both type counts $a,b$ exceed four. Retain the least label in each class and record the signed partitions. Deleting copies preserves rank and all distinctions on the other side. Thus each reduced $a times b$ array gives $W_a (m) W_b (n)$ arrays, ordering classes by their least labels.

Keep four basis rows. All $b$ column types remain distinct. Each additional row is a linear form taking signs on more than half the four-cube, counting both orientations. As in @sixth this forces a signed sum of three inputs, failing on two antipodal pairs. Those two pairs determine the form up to reversal by the unique bit in which suitable representatives differ. Thus $b≤6$, and two additional rows exclude at least three pairs, giving $b≤5$ if $a≥6$. Transposition gives $a≤6$.

It remains to count $(a,b)=(5,5),(5,6)$ and the transpose of the latter. With five rows there is one four-term relation up to scaling, with $5 dot 8$ choices of omitted row and relative signs. Its hyperplane has six sign types. Choose $b$ distinct types in order and orient them. They span since dimension three allows only four types. Hence the four-term relation is unique and no rows agree up to sign. There are $40 dot 2^b 6!/(6-b)!$ choices, giving the claimed correction.

#verification[
#metadata(none)<verification>
#lean-intro The probability statements use real rank and the original product law.

*Checked in Lean.* The table says what the comparisons state.

#align(center)[
  #set text(size: 10.15pt)
  #let row(names, states) = (names.map(name => comparison("Expansion" + name, public: true)).join(linebreak()), states)
  #table(columns: (163pt,268pt), inset: (x: 6pt, y: 4.2pt), align: (left,left),
    table.header(tcell[Comparisons], tcell[Statements]),
    ..row(("Modular", "Smith"))[@modular-bound and, with an unspecified rate, @exponent.],
    ..row(("Square", "Singularity"))[@square-gap and the first formula of @gap, also for the law of @expansion with the two masses $p_±$.],
    ..row(("Projection", "Compress"))[@prescribed and @one-vector.],
    ..row(("Exclusions", "Prescribed"))[@two-sides.],
    ..row(("Steps",))[The net in @net, @prescribed for $abs(M-N)=O(1)$ and @long-relations for each prescribed space of bounded dimension, at all centers.],
    ..row(("Localization",))[@local, a version with slack and the rule for deleting and recovering one row in @bounded-set.],
    ..row(("Finite", "Endpoint"))[@expansion with its support bound, and the second formula of @gap with its table and the error after five terms.],
    ..row(("Span",))[@span-count and the limit after it.],
    ..row(("Explicit", "ExplicitWindow"))[The constants of @primes and @probabilities, @metric and the rational rank bound of @primes. The formulas for blocks, the crossings and the error rates in @windows.],
    ..row(("Converse", "TransferCorrection"))[@transfer, and for fair signs a second derivation of @correction when $d+j>2$, with a weaker error when $d+j=2$.],
    ..row(("TransferKnown",))[The last part of @transfer, with fewer hypotheses or with none.],
    ..row(("Cores", "FourCube", "Charts"))[@six-cores with the number $B_d (m)$ of all lifts, the parity criterion on four free inputs, and the normal forms on five and six.],
    ..row(("Lifts",))[The signed lifts of a core in @half.],
    ..row(("Directions", "Correction"))[The numbers and gains of the extra directions in @extra and @windows, and @correction.],
    ..row(("Leaders", "Marked"))[The supports and sizes of the three families in @leading-families, and the coefficients of $P_d$.],
    ..row(("Windows", "Bias", "Profile"))[@leading-families, @transition and the three limits. The averages over orientations. The limits with bias and the places where the leading family changes.],
    ..row(("Objections",))[The estimates in @claims for #cited("B")[version 7, (22)], both bounds in @extra-counter and the four-row example for #cited("I")[(3.13)].],
    ..row(("Known",))[Theorems 3 and 7 of #cited("X").],
  )
]

The equivalences in @transfer require no outside hypotheses. The alternative inverse-power estimates for fair signs in #comparison("ExpansionConverse", public: true) and #comparison("ExpansionTransferCorrection", public: true) assume `HSWCover` and `XieSpan`. The latter comparison gives these estimates and the limiting coefficients for all $d+j≥2$. For $d+j>2$ it also gives an exponential saving without either hypothesis. The proof of @expansion and its use in @correction and @leading-families require neither.

#comparison("ExpansionTransferKnown", public: true) has five statements on the last part of @transfer. The first, `xie_span`, deduces `XieSpan` for $n-1$ fair sign vectors from the exponential estimate in #comparison("ExpansionKnown", public: true). Two give the inverse-power errors for both rank formulas and for the six terms at corank two assuming only `HSWCover`. This is the part of #cited("HSW")[Lemma 5.3] used here. It remains unproved in this library. The last two deduce the same errors from @expansion and @gap without either hypothesis. The route in @converse that avoids @exponent uses both outside results.

*Separate comparisons.* In #cited("RS2"), #comparison("ExpansionTwoTerms") checks the first two terms for singularity and exact corank one, and the singularity estimates after excluding $D_2$ or $D_2 union D_4$. The error base is $(3/8)exp(-5 dot 10^(-12))$. The same companion checks the span probability and mean in #comparison("ExpansionExtraVertices") and #comparison("ExpansionVertexMean"). The leading and conditional laws of @connections and the counts in @small-counts have comparisons in #cited("RW"). These companion statements are counted separately.

*Scope of the checks.* In @extra-objection the statements `extra_lower` and `extra_exceeds` give the two bounds, and `strict_support` gives the four-row example. The analysis of #cited("I")[(2.20)] and the estimates in @all-rows are written arguments. Every numbered result through @leading-families has a Lean statement. The four terms and exclusions in @four-result, the error after triples in @beyond-triples and the overlap formula in @triple-expansion have written proofs only. So do @four-formula, the terms and the error below $1/4$ and the bound at a given size. This includes @quarter and the fair-sign estimate of @fair-quarter, which uses #cited("HSW")[Lemma 5.3] via @polynomial-atom. Another written result is the extension to #box[$2^(-a-b)<T<2^(1-a-b)$] in @deeper-list. For $T≥2^(1-a-b)$, #comparison("ExpansionAllShapes") of #cited("RR")[Theorem 2] already gives both probability formulas uniformly in the shape.

The proof of @square-gap in #comparison("ExpansionSquare", public: true) uses @exponent. The alternative proof by deleting two columns in @two-inputs is on paper only, as are the proofs of @small-gcd, @few-divisors, @smooth-test and @boost. The companion #cited("RS2") formalizes a count of eligible orders and estimates for replacing columns. Here @few-divisors counts all divisors on average, and @boost uses a larger gain and a mixture of paired coordinates and sets of fixed sizes, with domination by a product law.

The Lean library has versions of @aux-atom, @character-mean, @even-order and @polynomial-atom, but none is a statement of these comparisons. The particular rounding and box count in @fresh, the Fourier proof of the interval estimate in @scalar and the padding argument in @connections have no separate comparison statements.

Three remarks also belong here. Closure in @finite-sum preserves both masses, $2^(m-1)$ divides $abs(G_A)$ in @arithmetic, and normalization in @previous gives the model of #cited("VZ").

*Differences.* The statements use the allowed column space $V=H^perp$. Its codimension is the defect. Weights sum over superspaces of $V$ and a Boolean flag selects the grid. An upper base of at most $b$ is expressed as a bound $C^n$ for every $C>b$ and all large $n$, except in #comparison("ExpansionExclusions", public: true) and #comparison("ExpansionConverse", public: true), which state the limit superior. Most statements replace $rho_n→0$ and bounded $n delta_n^2$ by a uniform window $rho≤rho_0$, $n delta^2≤T$.

#comparison("ExpansionProjection", public: true) takes $M≤N$ and uses a coarser net than @net. #comparison("ExpansionSteps", public: true) states @net and allows $M>N$ as well. In @long-relations it chooses $s$ before $beta$ and the bounds on the dimensions, and gives exceptional probability at most $zeta^t$ eventually. #comparison("ExpansionProfile", public: true) and #comparison("ExpansionExplicitWindow", public: true) divide the rank probability by $c$ before subtracting the strict terms. Their remainder is $R_n/c$.

#comparison("ExpansionLocalization", public: true) proves @local by induction on $a+b$ using the alternative argument in @bounded-set. It also states the deterministic deletion and recovery step. In the version with slack it chooses $s$ and $0<c<R B$ for each $R>1$ and each sequence of laws as in @expansion, giving failure probability at most $c^t$ eventually. Here $s$ may depend on $R$.

#comparison("ExpansionExplicit", public: true) uses the same induction. For the unbordered estimate of @two-sides and for @local it chooses $s$ after fixing the base $C>B exp(-2z)$ of @probabilities. Its arithmetic proofs differ in three places. The rational rank bound works modulo one large prime in place of the integer argument. The rate in @exponent uses a small-atom estimate for the nested squares in place of that bound. The proof of @metric splits orders at 1024 and supports at $m slash 1024$, in place of 512 and $m slash 512$. The proof of #comparison("ExpansionObjections", public: true) uses @gap where the text cites #cited("T").

*Computed.* To reproduce the shares 87%, 15% and 22% in @intro, run #release-file("papers/finite-laws/causes.cpp")[`causes.cpp`] of Paper 2 with arguments #box[`signs 6 2000000 7 20`], #box[`signs 20 40000000 7 20`] and #box[`signs 24 60000000 7 20`], respectively. The last two arguments fix the seed and thread count. The samples contained 1,253,931, 194,575 and 18,034 singular matrices, respectively.

The program #release-file("papers/expansion/code/scripts/corank_two.py")[`corank_two.py`] reconstructs all six polynomial pairs in @gap using integer counts. It checks closure on the sign cube, counts the six-coordinate case by direct span membership and checks the subtraction identity in @sixth for $3≤n≤100$. Its optional evaluation of the finite sum omits the remainder. The program #release-file("papers/expansion/code/scripts/singularity_terms.py")[`singularity_terms.py`] lists the types of @term-sizes from the finite search in @quarter, prints the table and finds the ranges after it. With `--bound` it evaluates the bound at a given size for $25≤n≤1849$ in exact integers. The program #release-file("papers/expansion/code/scripts/transition_polynomial.py")[`transition_polynomial.py`] compares the partition recurrence of @windows with a count by marked block shapes. The two worked examples in @finite-sum, this recurrence and the example at $d=3$ have no separate Lean statements. Apart from the sampled shares, only the finite search in @quarter, the ranges and decimals in and after @term-sizes and the bound at a given size depend on a program.

Additional computational checks on 20 December 2026 tested the chosen-minor argument, the parity correction and the coefficient counts. For the two-plane calculation, direct reduced row echelon enumeration counts the same allowed-column spaces as an enumeration using the independent successful free strings. Intersections of the actual accepted sign sets recover the incidence corrections at the next defect. A separate direct span enumeration checks the rare-zero configurations at defects one and two. A ternary quotient calculation checks every active block shape through defect five. A second calculation gives the marked-block coefficients through defect twenty. On small arrays the two transfers can also be tested directly by constructing completions and comparing the resulting rank events. The checks use exact arithmetic for combinatorial counts. Floating-point checks of trigonometric inequalities are diagnostics only.

#lean-checks(statements: 139, "ExpansionModular", "ExpansionSmith", "ExpansionSquare", "ExpansionSingularity", "ExpansionProjection", "ExpansionCompress", "ExpansionExclusions", "ExpansionPrescribed", "ExpansionLocalization", "ExpansionFinite", "ExpansionEndpoint", "ExpansionSpan", "ExpansionExplicit", "ExpansionExplicitWindow", "ExpansionConverse", "ExpansionTransferCorrection", "ExpansionCores", "ExpansionFourCube", "ExpansionCharts", "ExpansionLifts", "ExpansionDirections", "ExpansionCorrection", "ExpansionLeaders", "ExpansionMarked", "ExpansionWindows", "ExpansionBias", "ExpansionProfile", "ExpansionObjections", "ExpansionKnown", "ExpansionSteps", "ExpansionTransferKnown")

*Earlier Lean work.* Xie’s #link("https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000020&version=1")[BooleanThreshold] formalization has a #link("https://github.com/XinyuanXie-hub/BooleanThreshold/blob/20954df4139daa40da1659eaf5bbc44ab65350a7/Challenge.lean#L27-L33")[statement] of #cited("X")[Theorem 7]. #comparison("ExpansionKnown", public: true) derives it from our results.

#note[*Constants.* Lean proves the exponential savings, also with the choices $gamma=2^(-1) exp(-2^(-44))$ and $theta=2^(-3) exp(-2^(-44))$ in @probabilities and the rate $c_kappa$ in @primes. They give no practical dimension threshold.]
]

#ai-disclosure(
  read: 13, of: 139,
  written: [The formula in @four-result, with its four terms, the twelve further terms and the error, has a written proof only. A companion checks the first two terms in Lean. The sharp error after triples and the full overlap sum in @extra-fair are written proofs. The bound on a moment of the divisor count in @few-divisors and the extension of the expansion to deeper cutoffs in @deeper-list also have written proofs only.],
  assumed: [The bound on $Q_n^*$ in @four-result, used for the limit $4/3$ and the remainder in @beyond-triples, uses Lemma 5.3 of the preprint of Hu, Song and Wu #cited("HSW"). Some of the alternative estimates in Lean assume it too, as Verification says.],
)

#references()

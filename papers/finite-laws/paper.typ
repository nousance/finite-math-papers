#import "../template/article.typ": *
#show: article.with(
  title: "Fixed corank of random matrices with finitely supported entries: the exponential rate conjectured by Jain, Sah and Sawhney",
  display-title: [Fixed corank of random matrices with finitely supported entries: the exponential rate conjectured by Jain, Sah and Sawhney],
  short: "Fixed corank with finitely supported entries",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  version: 3,
  keywords: ("discrete random matrices", "corank", "rank deficiency", "finite support"),
  msc: ("60B20", "15B52", "60C05"),
  number-equations: true,
  abstract: [
    #set math.equation(numbering: none)
    We prove Jain, Sah and Sawhney’s exponential bound (Conjecture 1.3) for i.i.d. real entries of finite support and extend it to complex entries. For a fixed law $mu$ on at least two values, the logarithm of the probability of losing at least $k$ ranks in a square of order $n$ is asymptotic to $n log M_k$ uniformly for $1≤k<n$, where $M_k=max{mu(0)^k,sum_x mu(x)^(k+1)}$. For fair bits and fixed $k≥2$, the single group and zeros suggested after the preprint conjecture account for a vanishing share. The journal version allows several groups. We count the leading patterns with exponentially small relative error through $k≤c_mu n$. When weights vary on a fixed alphabet with largest atom bounded away from one, ordinary proportional groups can miss almost all the mass near $k=n sqrt((log 2)/(2 log n))$. We determine the logistic transition for worst coverage, attained by biased bits on a square, and the effect of extra columns and rare letters. Allowing one row to enter several groups restores exponential precision through $k≤c n$ and gives efficient counting and sampling for rational weights. For the pattern formula at fixed loss, uniformly in the weights, Lean checks proper rectangles at $k≥1$ and unrestricted squares at $k≥2$. At $k=1$ on squares the Lean proof assumes a denominator estimate proved on paper.
  ],
)

= Introduction <intro>
#opening[
  Fill an $n times n$ matrix by independent coin tosses, writing 1 for heads and 0 for tails. How can it lose two dimensions of rank? Three equal rows suffice, as do two disjoint pairs of equal rows. With a fair coin either arrangement on prescribed rows has probability $4^(-n)$. The extra choice of a fourth row eventually favours the pairs. With heads probability $3 slash 4$, the triple costs $(7 slash 16)^n$ and the pairs $(25 slash 64)^n$. For large $n$ the triple wins even after counting placements. We determine the exponential rate of rank loss. For fixed loss we count the leading events even as the bias varies with the size, provided both bit probabilities stay bounded away from zero.
]

Let $X$ be an $n times n$ matrix of independent samples from a fixed law $mu$ with finite support $cal(A) subset.eq bb(C)$ of size at least two. Its corank is $n-"rank" X$ over $bb(C)$. Write $E_k$ for corank at least $k$. Logarithms are natural. For $d≥1$ put
$ p_0=mu(0), quad c_d=sum_(x in cal(A)) mu(x)^(d+1), quad M_d=max{p_0^d,c_d} $
and set $c_0=M_0=1$. Let $Gamma$ be the group of nonzero scalars preserving $mu$ under multiplication. Its order $h$ is finite since one nonzero letter and its image determine the scalar.

#theorem(main: true)[
  Fix an integer $k≥1$ and write $s=k+1$. Then
  #eq[$ log "Pr"(E_k)=n log M_k+o(n). $] <rate>
  If $mu$ is nonuniform on its support, there is $gamma=gamma(mu,k)>0$ such that
  #eq[$ "Pr"(E_k)=2 binom(n,k) p_0^(n k)+2 h^k binom(n,s)c_k^n+O(M_k^n exp(-gamma n)). $] <main>
  Both conclusions also hold for rank exactly $n-k$, with the same $gamma$ in @main.
] <first>

Each term in @main counts one kind of row pattern. The factor two includes columns as well.

#block(breakable: false)[
  #table(columns: (2.3fr, 1.05fr, 1.25fr), align: left,
    tcell[Row pattern], tcell[Placements], tcell[Per placement],
    [$k$ zero rows], [$binom(n,k)$], [$p_0^(n k)$],
    [$k+1$ proportional rows], [$h^k binom(n,s)$], [$c_k^n$],
  )
]

Anchor the proportional rows at the first chosen index. Each other row is a copy of the anchor multiplied by a chosen member of $Gamma$. Summing over the anchor letter gives $c_k$ in each column. If #box[$p_0^k≠c_k$], the smaller term in @main may lie below the error.

What survives when $k$ grows with $n$? The same $M_k$ still determines the logarithm.

#theorem(main: true)[
  #set math.equation(numbering: none)
  For every $0 < epsilon < 1$ there is $n_0=n_0 (mu,epsilon)$ such that for all $n≥n_0$ and #box[$1≤k≤n-1$]
  $ M_k^n≤"Pr"(E_k)≤M_k^((1-epsilon)n). $
  Given the elementary lower bound, the upper bound is equivalent to
  $ sup_(1≤k≤n-1) abs((log "Pr"(E_k))/(n log M_k)-1)→0 quad "as " n→infinity. $
  For rank exactly $n-k$ the same conclusions hold with lower bound $M_k^((1+epsilon)n)$.

  For an $m times n$ matrix of independent samples from $mu$, with $1≤k<m≤n$, the probability of rank at most $m-k$ lies between $M_k^n$ and $M_k^((1-epsilon)n)$ for all $n≥n_0$.
] <all>

One cutoff $n_0$ works for all $k$ and $m$. Since $|n log M_k|$ has order $n k$, a small relative error can exceed the additive $o(n)$ in @rate. We use @first for bounded $k$. For larger $k$ we reuse @special, the kernel construction in @normals and the smoothing argument in @graphs and @smoothproof. Both theorems are checked in Lean, as detailed in Verification.

#caveats[
  For varying weights @center-thm covers a small fraction of the width. Beyond it the dominant events for growing $k$ remain undetermined. No law admits an additive $o(n)$ in @rate uniformly in $k$ (@additive). Even at fixed $k$, equal weights can change the leading events. For fair bits and $k≥2$, separate pairs of equal rows are far more likely than the patterns in @main (@pairs).

  The asymptotic estimates give no practical starting size. In a simulation with $mu(1)=3/4$ and $mu(0)=1/4$, only 54% of the singular $20 times 20$ matrices had a zero row or column or two equal rows or columns. The leading terms in @main gave 55% of the observed singularity probability. At $n=25$ both figures were about 75%. See _Computed_ in Verification.
]

For fixed $k$ we can count the leading events uniformly over weights on a fixed finite alphabet with largest atom bounded away from one. The sum $B_k (m,n)$ in @patterns counts disjoint blocks of proportional rows and zero rows in an $m times n$ matrix. Each label carries its own probability. The leading term for rank at most or exactly $m-k$ is $B_k (m,n)$ for $k<m<n$ and $2 B_k (n,n)$ for $m=n$, counting columns too. The relative error is exponentially small on proper rectangles (@proper) and on squares (@whole), including at $k=1$. Lean checks @moving, @proper and the part of @whole for #box[$k≥2$]. At $k=1$ on squares the Lean proof assumes a denominator bound supplied by @whole-count. The two transitions in @splitting are checked in Lean for $m<n$ and proved on paper for $m=n$.

For $k≤frac(c n,log n)$ the same sums work by @growing-patterns, proved on paper. How far can $k$ grow while the law varies? For the first approximation to the transition put $Phi=2(k/n) log n-(n/k) log 2+log(4k/n)$. With any fixed negative margin @edge-thm gives the relative estimate. With any fixed positive margin and $k=o(n)$, @pair-loss gives a bit law for which the list captures a vanishing fraction of the probability. For each fixed law @fixed-fraction extends the range to $k≤c_mu n$ with an exponentially small relative error in $n$. A bias of order $(log k)/k$ in the bit example shows why the uniform saving weakens as $k$ grows.

*What replaces the failing patterns?* Take a row $x$ of ones. Two bit rows may now be equal or sum to $x$. Several different pairs can use this same row. Allowing a common input in this way, with the coefficients appropriate to the alphabet, restores an exponentially accurate count for $k≤c n$ uniformly in the weights (@center-thm). We give a polynomial-time algorithm for this larger sum in @center-draw.

*How much of the probability do the original patterns capture?* The worst fraction still tends to one at $Phi=0$. A little above zero it drops through a window of order $2^H/H$ ranks, where $H=n/k$. In @edge-profile we give the limiting curve and locate its centre to a vanishing fraction of this width. Ordinary patterns compete both by forming one large class and by distributing the loss across many small groups. The crossover of these two contributions determines the bias that makes the extra patterns most effective.

== The conjecture <conjecture>
For every $epsilon>0$, $max{(p_0+epsilon)^k,c_k+epsilon}>M_k$, so @rate gives, for all sufficiently large $n$,
$ "Pr"(E_k)≤(p_0+epsilon)^(k n)+(c_k+epsilon)^n, $
as asked for real entries in #cited("JSS")[Conjecture 1.3, p. 2, numbered 1.2 in preprint v1]. The one-point case is immediate.

The next paragraph in the journal asks which groups of rows or columns account for the probability to relative error $o(1)$. For a fixed finite real alphabet and largest atom bounded away from one, @coincidences shows that groups of equal rows up to sign and zero rows, or the analogous column patterns, suffice through $k≤frac(c n,log n)$. Requiring exact equality captures only a fraction asymptotic to $2^(-k)$ for fair signs.

== Previous work <previous>
For Bernoulli bits with #box[$0 < u="Pr"(1)≤1/2$], Jain, Sah and Sawhney #cited("JSS")[proof of Theorem 1.1, §2.2, pp. 3–4] give the upper bound $(1-u+epsilon)^(k n)$ for fixed $k$, $epsilon>0$ and sufficiently large $n$. Prescribing $k$ zero rows gives the matching rate from below. Their Remark 1.2 on p. 2 sketches a modification giving #box[$"Pr"(E_k)≤(p+o(1))^(k n)$] for any fixed, finitely supported real law, where $p=max_x mu(x)$. This matches $M_k$ for uniform weights or $p_0=p$. With at least two atoms, $p^(k+1)<c_k$, so the same bound at $k+1$ makes $"Pr"(E_(k+1))$ exponentially smaller than $M_k^n$.

At $k=1$, the next-tail bound and #cited("JSS2")[preprint v2, Theorems 1.2 and 1.4, Corollary 1.3] imply @first over the reals. For nonuniform weights Jain, Sah and Sawhney resolve the pair term even when zeros dominate. The sharper real base in @first concerns fixed $k≥2$ with nonuniform weights and $p_0<p$. The error in @main need not be uniform as the weights approach equality.

Tikhomirov #cited("T")[preprint v4, Theorem A] gives the fair-sign singularity rate. Irmatov stated a leading asymptotic for fair signs in #cited("Ir20")[Theorem 1], writing it as $n^2 2^(1-n)$ in #cited("AIJI")[#link("https://arxiv.org/pdf/2004.03400v1#page=1")[v1, abstract]]. Jain, Sah and Sawhney #cited("JSS2")[#link("https://arxiv.org/pdf/2010.06554v2#page=3")[preprint v2, p. 3]] report difficulties with the earlier argument. The later formula $(n-1)^2 2^(1-n)$ in #cited("AIJI")[#link("https://arxiv.org/pdf/2004.03400v3#page=36")[v3, Theorem 6, (126)]] gives the same leading equivalent. An equivalent alone gives no exponential saving relative to the pair sum $n(n-1)2^(1-n)$.

For fixed uniform real alphabets, Hu, Song and Wu #cited("HSW")[Theorem 1.1 and Corollary 1.2] obtain the singularity asymptotic with relative error $O(n^(-1+epsilon))$ for every $0<epsilon<1$. For fair signs, He and Cheng #cited("HC")[Theorem 1.1] and Gong #cited("G")[Theorem 1.1] bound the probability that the least singular value is at most $t/sqrt(n)$ by $t$ plus an error. At $t=0$ these give $exp(-c n)$ and $2^(-n+C n^(1-alpha))$ respectively, with $0<alpha<1$.

For any two complex letters the real results already give @first at $k=1$. After scaling, write the matrix as $B+t J$ with $B$ a bit matrix and $J$ all ones. Only nonreal $t$ needs consideration. Each minor is affine in $t$ with integer coefficients, so if it vanishes it also vanishes at $t=2$. The real upper bounds thus apply, including the next-tail bound. Both laws have $p_0=0$ and $h=1$, so equal rows or columns give matching lower bounds up to exponentially small overlaps. For equiprobable letters this comparison and $k+1$ prescribed equal rows give the rate at every fixed $k$.

For a fixed symmetric law of finite support on $bb(C)$ with $p_0≥1/2$, Bourgain, Vu and Wood #cited("BVW")[#link("https://arxiv.org/pdf/0905.0461v1#page=9")[preprint v1, Corollary 3.1]] already give the rate for $k=1$. Indeed $c_1≤p=p_0$. Requiring the first row to vanish and the minor obtained by deleting the first row and column to be nonsingular gives exact corank one with probability $p_0^n (1-o(1))$ by the same bound in size $n-1$.

Hunter, Kwan, Sauermann and Sawhney #cited("HKSS")[Theorem 1.1] bound the fair-sign probability by $exp(-c n k)$ for $1≤k≤n$ and propose the sharp rate for $k<n$ #cited("HKSS")[journal, p. 2]. Polavarapu #cited("Pol")[Theorem 1.1] gives this bound for independent real entries with atoms bounded away from one. On $m times n$ rectangles with $m≤n$ his Corollary 1.2 uses $m$ in the exponent. Appending $n-m$ independent rows with the same atom bound preserves a deficiency of at least $k$, so his square theorem gives $exp(-c n k)$ here too. Rudelson #cited("Rud")[preprint v2, Theorem 1.1] gives the square bound for i.i.d. nonconstant subgaussian entries and $k≤c sqrt(n)$. These bounds do not identify the sharp constant.

For Bernoulli bits and fixed $k$, Huang #cited("Hua")[Theorem 1.3 at $t=0$] shows that $"Pr"(E_k)$ is asymptotic to the probability of at least $k$ zero rows or at least $k$ zero columns when $(log n)/n≤"Pr"(1)≤c(k)<1/2$. For fixed bias in this range the next-tail bound gives the same equivalent for exact corank. For real entries $eta=delta xi+b$ as in #cited("Son")[(1.2)–(1.3)], take $delta tilde.op "Ber"(u)$ independent of $xi$, with $u=1-max_x "Pr"(eta=x)$. For fixed $xi$, Song #cited("Son")[Theorem 1.2] gives the singularity probability up to a factor $1+o(1)$ for $(C log n)/n≤u≤1/C$, with $C$ depending on $xi$. Both results allow a largest atom tending to one.

Song and Wang #cited("SW")[Theorem 1.1 and Remark 1.2] extend the Bernoulli rate in #cited("JSS")[§2.2] to $k=o(sqrt(log n))$ for fixed $0<"Pr"(1)≤1/2$. The constant in their cutoff $c sqrt(log n)$ depends on the bias and the desired precision. For fair signs and fair bits the companion paper _Beyond singularity_ #cited("RB")[§§1 and 10] proves @all, already in #link("https://raw.githubusercontent.com/nousance/finite-math-papers/83fee9609de563d31b524153c5dcd806ba80a210/docs/papers/corank.pdf#page=11")[version 1, (41)].

Now let $k→infinity$. For any two letters use zero in $B$ for a letter of largest mass $p$. Since $J$ has rank one, a loss of $k$ in $B+t J$ forces a loss of at least $k-1$ in $B$. By $p^(k+1)≤M_k≤p^k$ this shift leaves the logarithmic rate unchanged. Thus Song and Wang give the rate for arbitrary pairs when $k=o(sqrt(log n))$, and the companion paper gives it for equiprobable pairs without that restriction. The exact-rank lower bound follows from the span argument in @every.

Approximate duality gives another possible approach for large $k$. It finds large structured sets on which a pairing is constant when the pairing of two independent random vectors is far from uniform. Bhowmick, Dvir and Lovett #cited("BDL")[#link("https://www.cs.princeton.edu/~zdvir/papers/BDL12.pdf#page=20")[full version, Lemma 6.3]] proved a submatrix lemma assuming the polynomial Freiman–Ruzsa conjecture. For uniform measures on sets over a fixed odd prime field see the formulation in #cited("HMST")[Theorem 3.7]. The covering bound they need follows from the theorem of Gowers, Green, Manners and Tao #cited("GGMT")[Theorem 1.1] for abelian groups of bounded torsion, using Plünnecke’s inequality to pass from small difference sets to small sumsets. Blackthorn #cited("Bla")[Theorem 1.2] treats any finite abelian group and any distributions, with smaller losses for fixed modulus and bias.

Combined with the count in @large, these duality bounds give the upper bound in @all for $k$ proportional to $n$ and for $(k log n) slash n→infinity$, respectively. We give the deductions at the end of @large. Our proof of @all is independent of duality and covers in particular growing $k$ up to order $n slash log n$ for general finite laws.

Arratia and DeSalvo #cited("AD")[Conjecture 1 and Theorem 1] used integer null-vector patterns to lower-bound the singularity probability for fair signs and conjectured bounds on the probability left after excluding successive patterns. For higher corank we must count simultaneous relations and control intersections between systems.

*Versions.* #link("https://raw.githubusercontent.com/nousance/finite-math-papers/83fee9609de563d31b524153c5dcd806ba80a210/docs/papers/finite.pdf")[Version 1] of 16 December 2026 gives @first (Theorem 1, p. 1), @histo (Corollary 6, p. 12) and the case $k=2$ of @pairs (equation 38, p. 13). #link("https://github.com/nousance/finite-math-papers/blob/d0afd1ed3423b08c45dd70ff8ae4d9888d41d5a4/papers/finite-laws/paper.pdf")[Version 2] of 28 December 2026 gives @all, @moving, @proper and @whole. Its Theorems 24.1–24.3 include @growing-patterns, @fixed-fraction and the ordinary count for varying weights through a small multiple of $n/sqrt(log n)$. Its Proposition 24.4 uses complementary pairs with a common row of ones to show failure on squares for $3n/sqrt(log n)≤k=o(n)$. Here @edge-thm and @pair-loss locate the cutoff up to any fixed margin in $Phi$, @edge-profile resolves the transition and @center-thm counts the enlarged family through a small linear loss.

== Outline of the proof
*Fixed corank.* To prove @first we look for short relations, each supported on boundedly many rows or columns. If neither side supplies $k$ independent short relations, @mechanisms explains why losing $k$ dimensions is exponentially less likely than the best row pattern for unequal weights.

Reduction modulo a prime (@specialization) preserves letters and symmetries. Each short relation takes $O(log n)$ bits to specify. Let $d$ be the larger of the two counts of independent short relations. Prescribing them costs at most $M_d^n$ by @mass. At $d=k$ its strict gap for unequal weights identifies the possible leading patterns. For $d<k$, @denselemma gives a cost of nearly $n H$ in the negative logarithm per remaining dimension, where $H$ is the entropy of one entry.

To see how these bounds combine, go from the statement of @denselemma to @short and @residual. A shared pivot removes short relations on both sides, leaving independent entries with known translations. The proof in @noshort to @exceptional explains why both sides matter. A typical string of length $a$ has probability at most $exp(-(H-eta)a)$ for small fixed $eta>0$. Each row with a more probable string imposes an extra equation on the possible kernels, provided the rows have no short relation.

*Growing corank.* @every reduces @all to two bounds using the largest atom $p=max_x mu(x)$. An upper bound of $p^((1-epsilon slash 2)n k)$ suffices for the tail once $k≥2 slash epsilon$. For exact corank a further cutoff depends on $mu$. Hence only finitely many $k$ require @first. For $k$ proportional to $n$, @large counts matrices of a given rank modulo one large prime. For smaller $k$, @small to @sumsmall count lifts of $k$ independent kernel vectors at precision $q^J$ with $q^(J k)$ close to $p^(-n)$.

*Changing weights at fixed corank.* @histogram and @examples treat prescribed counts and the fair-bit obstruction. @varying and @varyproof allow the law to change. The rectangle proof in @patterns uses those uniform estimates and @noshort to @residual, independently of the growing-corank argument. On squares this proof leaves the case where every minor of order $n-k$ is nonzero. In @whole-squares we put two independent copies of a strip under the same matrix and use the estimate for a taller rectangle. At corank one we also test the difference of two fresh rows. A bound on the denominator needed to express a deleted row controls the number of possible scalar products in this test. @splitting shows how the leading events change near a uniform law.

= Why the two mechanisms suffice <mechanisms>

Fix short relations accounting for $d<k$ missing dimensions. We will bound their probability by $M_d^n$. For each of the other $k-d$ dimensions our upper bound gains a factor close to $exp(-n H)$ on the logarithmic scale, with $H=-sum_(x in cal(A)) mu(x) log mu(x)$.

Why is the combination more costly for unequal weights? If $Z=mu(xi)$ for $xi$ of law $mu$, then $c_d=bb(E)Z^d$ and $bb(E) log Z=-H$. For a nonuniform law $Z$ is nonconstant. The function
$ f(u)=log sum_(x in cal(A)) mu(x)^(u+1) $
has second derivative equal to the variance of $log mu(x)$ under weights proportional to $mu(x)^(u+1)$. Hence for a nonuniform law it is strictly convex on $[0,infinity)$, with $f(0)=0$ and $f'(0)=-H$. For $0≤d<k$ this gives the strict comparison
#eq[$ M_d exp(-(k-d)H)<M_k. $] <gap>
For the $c_d$ term use $f(k)>f(d)-(k-d)H$. For the $p_0^d$ term use $p_0≤M_k^(1/k)$ and $exp(-H)<c_k^(1/k)$. For a uniform law the weak inequality still holds.

At $k=1$, Jain, Sah and Sawhney #cited("JSS2")[preprint v2, p. 5] exploit the gap between $exp(-H)$ and $c_1$. They credit the idea, for Bernoulli entries, to Litvak and Tikhomirov #cited("LT"). Here we need @gap for every $d<k$.

= A specialization valid at every precision <specialization>

We need one prime for two purposes. Modulo $q$ we must recognize exactly which multipliers preserve the law. Modulo higher powers of $q$ we must still detect every rank loss of the original matrix. Compare Cassels’s field embedding #cited("Cas")[Theorem I], the finite-field specialization in #cited("VWW")[preprint v2, Theorem 1.1] and its use for random matrices in #cited("BVW")[preprint v1, Lemma 4.1].

#lemma[
  There is a prime $q>|cal(A)|+2$ and a unital ring homomorphism from $bb(Z)[cal(A)]$ to the $q$-adic integers $bb(Z)_q$ such that every nonzero letter, every nonzero difference of letters and every nonzero difference $x y-u v$ of two products of letters maps to a unit.
] <special>

#proof[ Let $C$ be this finite collection of nonzero elements. We include their inverses in the ring to be mapped. To see how to specialize the enlarged ring, take a finite transcendence basis $t$ of $bb(Q)(cal(A))$ over $bb(Q)$. The remaining extension of $bb(Q)(t)$ is finite and separable. It has a primitive element $b$. Indeed a linear combination of finitely many generators can be chosen to have distinct images under the different embeddings over $bb(Q)(t)$, by avoiding finitely many proper hyperplanes over an infinite field.

Let $F(t,Y)$ be the monic minimal polynomial of $b$ and write $d$ for its degree. In the trivial extension take $b=0$ and $F=Y$. Expand the letters and the prescribed inverses in $1,b,dots,b^(d-1)$. Choose a nonzero integer polynomial $D(t)$ clearing denominators in these expansions, the coefficients of $F$, and the inverse of its discriminant. Thus our ring lies in
$ bb(Z)[t,1/D(t)][Y] slash (F). $
This quotient embeds in the field by evaluation at $b$, since division by the monic polynomial leaves a remainder of degree less than $d$.

Choose an integral tuple $a$ with $D(a)≠0$ and multiply $F(a,Y)$ by a power of $D(a)$ to get a nonconstant integer polynomial $g$. Infinitely many primes divide its nonzero values. Otherwise let $P$ be the product of the finitely many such primes and choose $g(v)=z≠0$. The polynomial $g(v+z P T)/z$ has integer coefficients and is congruent to one modulo $P$. At a value of absolute size greater than one any prime divisor gives a contradiction.

Take such a prime $q$ large enough and avoiding $D(a)$. The root modulo $q$ of $F(a,Y)$ is simple by the discriminant condition. A root $y$ modulo $q^j$ lifts by adding $q^j u$, since this changes the polynomial by $q^j u F'(a,y)$ modulo $q^(j+1)$, with derivative in $Y$. A unique $u$ modulo $q$ works. The compatible roots give the desired map by evaluation.]

Every zero minor remains zero. Thus rank over $bb(Q)_q$ after specialization can only decrease. Distinct letters have distinct residues, with zero preserved and reflected. To check the multipliers, suppose a residue multiplier sends a nonzero letter $x$ to $y$ and another letter $u$ to $v$. Then $y u-x v=0$ already over $bb(C)$. Thus a multiplier preserving the reduced law acts by a member of $Gamma$, namely $y/x$. Conversely every member of $Gamma$ induces such an action. The condition on products rules out spurious symmetries, such as multiplication by two on $lr({1,2,4})$ modulo seven.

= Mass of a linear subspace <subspace>

Write $mu$ also for the reduced law on $bb(F)_q$, extended by zero outside its support. All statements below use the prime of @special. For related real small-ball estimates, with permutations and reflections in their equality cases, see #cited("JSS2")[preprint v2, Propositions 5.2 and 5.3].

#lemma[
  For every linear subspace $V$ of codimension $d≥1$ in $bb(F)_q^m$,
#eq[$ mu^(⊗ m)(V)≤M_d. $] <space>
For fixed $d$ and a nonuniform law there is a strict gap below $M_d$, independent of $m$, except possibly when $V$ specifies $d$ zero coordinates or $d+1$ coordinates proportional by members of $Gamma$.
] <mass>

#proof[ Solve for $d$ pivot coordinates as homogeneous linear forms $L_i$ of the free coordinates. Given independent free coordinates of law $mu$, each pivot has conditional success probability $mu(L_i)$. The mass of $V$ is the expectation of the product of these $d$ probabilities. We first bound the moments of each factor.

For any nonzero form $L$ and integer $j≥1$, expose all free variables except one with nonzero coefficient. The remaining map has the form $x arrow.r.bar a x+b$ with $a≠0$. Hölder gives
$ sum_x mu(x) mu(a x+b)^j
  ≤ (sum_x mu(x)^(j+1))^(1/(j+1))
    (sum_x mu(a x+b)^(j+1))^(j/(j+1))=c_j. $
Equality requires the affine permutation to preserve the law. For a fixed multiplier $a$, at most one translation can work. Two such translations would give a nonzero translation preserving the law, impossible for a nonempty proper support in a prime field.

If $L$ has at least two nonzero coefficients, the random translation has every atom at most $max_x mu(x) < 1$ by conditioning on one more variable. There are only finitely many affine maps. This gives a fixed strict loss in $bb(E)mu(L)^j$ for every such form. A single nonzero coefficient also gives a strict loss unless it belongs to the reduced multiplier group.

Suppose $t$ pivot forms vanish identically. Their contribution is $p_0^t$. Apply Hölder to the remaining $d-t$ factors with moment order $d-t$, treating an empty product as one. We obtain
$ mu^(⊗ m)(V) ≤ p_0^t c_(d-t) ≤ M_d. $
For the last inequality use $c_(d-t)≤c_d^((d-t)/d)$ by convexity. Here a zeroth power is one. For a nonuniform law and $0 < t < d$ the comparison is strict.

It remains to distinguish one block of copies from several. When $t=0$, avoiding the strict losses above forces each pivot to copy one free coordinate up to a law-preserving multiplier. If several free coordinates are used, with positive numbers $d_i$ of copies, their joint success probability is $product_i c_(d_i) < c_d$ by strict convexity. Finitely many partitions of $d$ occur, so this gap is uniform as well. A single group gives the claimed proportional coordinates and $t=d$ gives zero coordinates.]

= The estimate without short relations <noshort>

Next we bound the probability of a rank loss when neither side has a short relation. Eliminating short relations later will translate the entries by known amounts, so we allow arbitrary translations here.

We use $D_j=bb(Z) slash q^j bb(Z)$ for the finite residue rings. Identify the letters with their images in $bb(Z)_q$ from @special. For a vector over $bb(F)_q$ its weight is the number of nonzero coordinates.

#lemma[
  Fix $r≥1$ and $epsilon>0$. Let $n≤m≤2n$, and let $Y$ be $m times n$ with entries $u_(i j)+xi_(i j)$, where the $u_(i j)$ are arbitrary fixed $q$-adic integers and the $xi_(i j)$ are independent with law $mu$. There is a constant integer $W=W(mu,q,r,epsilon)$ such that for all sufficiently large $n$, uniformly in the translations, the following two conditions hold together with probability at most
#eq[$ exp(-r n(H-epsilon)). $] <dense>
+ The rank over $bb(Q)_q$ is at most $n-r$.
+ Neither the left nor the right kernel of $Y$ modulo $q$ contains a nonzero vector of weight at most $W$.
] <denselemma>

== A family of normals <normals>
Fix $0 < delta < 1/8$ and $0 < theta < 1$. For @noshort to @exceptional use
$ H_q=H/(log q), quad kappa=-log_q max_x mu(x), quad
  J=floor((1-delta)H_q n/r), quad G_t=D_t^r. $
Thus $0 < kappa≤H_q≤1$. Since $r$ is fixed, $log |G_J|=(1-delta)n H+O(1)$.

For any $Y$ over $bb(Z)_q$ with $n$ columns and rank at most $n-r$ over $bb(Q)_q$, $1≤r≤n$, there is an $n times r$ matrix $V$ over $bb(Z)_q$ with $Y V=0$ and $r$ distinguished pivot rows equal to the identity. To construct it, scale a nonzero kernel vector over $bb(Q)_q$ by a power of $q$ until it has integral entries and one unit entry. Normalize at that unit and delete its column. The remaining matrix has deficiency at least $r-1$ relative to its width. Iterate, extending later vectors by zeros at deleted coordinates. The pivot rows form a triangular matrix with diagonal ones. Multiply on the right by its inverse.

At any precision $t≥1$ write $V_t$ for reduction modulo $q^t$. If every nonzero right kernel vector modulo $q$ has weight greater than $W$, then so does $V_t z$ for every nonzero $z in G_t$. Indeed, multiply it by a power of $q$ until it has order $q$, possible since the pivot entries include $z$. Writing the result as $q^(t-1)y$ gives $Y y=0$ modulo $q$ with $y$ nonzero modulo $q$ and supported on a subset of the original support.

== Three blocks
Split the nonpivot positions into three blocks. We use the first to bound the probability of any one sum, the middle to suppress nonconstant Fourier coefficients and the last to make the bound uniform over targets. Their sizes are $a,b,b$. Put
$ b=floor(delta n/16), quad a=n-r-2b, quad j=floor(kappa b/4). $
A row is typical if its *untranslated* string in the first block has product probability at most $q^(-(1-delta/4) H_q a)$. This restriction will control the largest mass of a string in the smoothing argument.

The negative base-$q$ logarithm of this probability is a sum of bounded independent variables of mean $H_q$ each. For $Z=-log_q mu(xi)$, the logarithm of $bb(E)exp(t(H_q-Z))$ is $O(t^2)$ near zero. Applying Markov’s inequality to the exponential of the sum with a small fixed $t>0$ shows that a row fails typicality with probability at most $q^(-nu n)$ for some $nu>0$. This holds for any fixed layout. Fix an integer $R$ with $nu R>10(r+1)$. At least $R$ failures cost at most $binom(m,R) q^(-nu n R)$.

= Counting graphs by smoothing a random sum <graphs>

Fix a precision $1≤t≤J$. Put $G=G_t$ and $g=|G|=q^(t r)$. Call a possible matrix $V_t$ a graph. At the $r$ pivot positions retain the fixed identity rows. At each of the $n-r$ other positions choose a vector $v_i$ in $G$. There are $g^(n-r)$ graphs. To count graphs with particular properties we draw the $v_i$ independently and uniformly, which is Tikhomirov’s inversion of randomness #cited("T")[preprint v4, pp. 3–4]. We use $"Pr"_v$ for this auxiliary draw.

Write $e_t (w)=exp(2pi i w/q^t)$ and $phi_t (w)=bb(E)_(xi) e_t (xi w)$ for a single letter of law $mu$. The characters of $G$ are the functions $v arrow.r.bar e_t (v dot z)$, $z in G$.

For a constant $A>0$ call a graph quiet if
#eq[$ product_(i " middle") abs(phi_t (v_i dot z)) ≤ q^(-A) quad
       "for all " z in G∖{0}. $] <quiet>
For a fixed graph, let $pi_ell$ be the probability over $Y$ that row $ell$ is typical and annihilates the graph, meaning $sum_i Y_(ell i) v_i=0$ in $G$ with the pivots included. Put $pi_* = max_ell pi_ell$.

If each row hit zero with probability $1 slash g$, summing over graphs would give $g^(n-r)g^(-m)≤g^(-r)$. At $t=J$ the last bound gives nearly $r n H$ in the negative logarithm. The next lemma bounds the fraction of quiet graphs for which even one $pi_ell$ exceeds $(1+theta) slash g$.

#lemma[
  Given any fixed $B>0$, choose $A$ sufficiently large. Uniformly over precisions and layouts, for all sufficiently large $n$,
#eq[$ "Pr"_v ("quiet and " g pi_* > 1+theta) ≤ q^(-B n). $] <smooth>
] <smoothlemma>

== A mask estimate
Here and in @smoothproof allow any $J≥1$ and any finite abelian group $G$ of order $g$ killed by $q^J$. The letters act through $D_J$. This includes $G_t$ for $t≤J$ and the groups in @subgroups.

Call a string of untranslated letters on a block of length $d$ a mask. Give the masks a measure of mass at most one with every atom at most $M$. Draw the $v_i$ independently and uniformly in $G$. A mask hits a fixed target of density $p$ in $G$ if its sum $sum_i xi_i v_i$ belongs to the target. For an integer $j≥1$ and $u>0$ with $u≥2q^j M$, the probability over $v$ that the hitting masks have total mass at least $u$ is at most
#eq[$ (2p/u)^j. $] <mask>

Indeed, select $j$ hits successively, excluding the span modulo $q$ of the previous choices. Distinct letters have distinct residues, so the excluded masks have mass at most $q^(j-1)M≤u/2$. On the stated event the ordered linearly independent tuples of hits thus have product mass at least $(u/2)^j$. For each such fixed tuple choose $j$ pivot columns modulo $q$. Their determinant is a unit in $D_J$, so the resulting matrix acts bijectively on $G^j$. Conditional on the other vectors the $j$ sums are therefore uniform on $G^j$. The expected mass of independent tuples of hits is at most $p^j$, proving @mask.

In @exceptional the absence of a short left kernel vector will supply such a minor after some rows have been exposed.

= Smoothing in three blocks <smoothproof>

#block(breakable: false)[
Use any group $G$ as in @mask. Fix a product of mask measures on three disjoint blocks. The first has mass at most one. On the other two use independent letters of law $mu$. Draw the $v_i$ independently and uniformly in $G$. For fixed $v$ let $f_0,f_1,f_2$ be $g$ times the mass functions of the sums after one, two and three blocks. Each has mean at most one under uniform measure on $G$.
]

For @smoothlemma take $G=G_t$ and use $mu^(⊗ a)$ restricted to typical masks without renormalizing. The translations and the pivot letters only shift the target, since typicality uses only nonpivots. Conditioning on the pivot letters and then averaging gives
$ g pi_*≤ max_z f_2 (z). $

#block(breakable: false)[
#set math.equation(numbering: none)
*Three-block estimate.* Let $w_1,w_3$ bound the masses of individual masks in the first and last blocks. For $A,C>0$, $0<theta<1$ and an integer $j≥1$ suppose
$ q^C/g ≥ 2q^j w_1, quad (theta/2) q^(-C) ≥ 2q^j w_3. $
Call $v$ quiet if $product_(i " middle") abs(bb(E)_(xi_i) chi(xi_i v_i)) ≤ q^(-A)$ for each nontrivial character $chi$ of $G$. Then
$ "Pr"_v ("quiet and " max f_2 > 1+theta) ≤ g ((2q^(-C))^j+(16 theta^(-3) q^(2C-2A))^j). $
]

== The initial height
Apply @mask to a singleton with $u=q^C/g$ and sum over the $g$ targets. The first threshold gives
#eq[$ "Pr"_v (max f_0 > q^C) ≤ g(2q^(-C))^j. $] <initial>
Outside this event $max f_1≤max f_0≤q^C$ by convolution.

For @smoothlemma both thresholds hold for any fixed $C$ and large $n$. We have $w_1=q^(-(1-delta/4)H_q a)$ and $w_3=q^(-kappa b)$. For the first threshold use $log_q g≤(1-delta)H_q n$ and
$ (1-delta/4) H_q a-(1-delta)H_q n-j ≥ delta H_q n/2 $
by the choices of $a,b,j$ and $kappa≤H_q$. For the second use $kappa b-j≥3kappa b/4$.

== The middle frequencies
Take Fourier coefficients by averaging against conjugate characters. When $v$ is quiet, convolution with the middle law multiplies each nonconstant coefficient by a number of modulus at most $q^(-A)$. When $max f_0≤q^C$, orthogonality gives
$ bb(E)|f_1-bb(E)f_1|^2≤q^(-2A) bb(E) f_0^2≤q^(C-2A). $
Since $bb(E) f_1≤1$, the set $D={z:f_1 (z)>1+theta/2}$ has density at most $4 theta^(-2) q^(C-2A)$.

== The final independent masks
Fix the first two blocks of vectors satisfying quietness and $max f_0≤q^C$. These determine $D$. If $f_2 (z)>1+theta$, a mass greater than $(theta/2) q^(-C)$ of the final masks must give sums in $z-D$. Otherwise the average of $f_1$ would be at most $1+theta/2+q^C (theta/2) q^(-C)$.

The last vectors are still independent and uniform. By the second threshold we can apply @mask to $z-D$ with $u=(theta/2) q^(-C)$. Summing over $z$ gives a further failure probability at most
$ g (16 theta^(-3) q^(2C-2A))^j. $
Adding @initial proves the three-block estimate.

For @smoothlemma quietness is precisely @quiet. Take $alpha>0$ with $j≥alpha n$ for all large $n$. Choose $C$ and then $A$ so that $2q^(-C)$ and $16 theta^(-3) q^(2C-2A)$ are each at most $q^(-(B+2)/alpha)$. Since $g≤q^n$, the sum is at most $2q^(-(B+1)n)≤q^(-B n)$. #h(1fr)$square$

= Testing successive precisions <precisions>

A graph on which a row has unusually high success probability could outweigh many ordinary graphs. We count it at the first precision where this probability, multiplied by $g$, crosses $1+theta$. We must first ensure quietness at a fixed starting precision.

Take $B=20(r+R+1)$ in @smoothlemma. Fix two different letters and write $v$ for their difference, a unit in $bb(Z)_q$. Define $d_t (w)$ as the distance from $v w/q^t$ to the nearest integer, using a representative for the numerator modulo $q^t$. In the expansion of $1-abs(phi_t (w))^2$ retain the two ordered cross terms from these letters. The sine chord bound gives a constant $c>0$ with
#eq[$ abs(phi_t (w)) ≤ exp(-c d_t (w)^2), quad d_t (w mod q^t)≤ q d_(t+1) (w). $] <phase>

== Choosing the middle positions
Take a sufficiently large fixed integer $L$, chosen in @exceptional, and $J≥L$. Choose an integer $D$ with $c D q^(-2L)≥A log q$, then set $W=max(R,r+D)$. These choices are independent of $n$.

Consider a matrix meeting the conditions of @denselemma, and take its family of normals from @noshort. For each nonzero $z$ in $G_L$, choose $D$ distinct nonpivot positions with $v_i dot z≠0$ at precision $L$. There are enough by the weight bound in @noshort. The union of these choices has size at most $D q^(L r)$, a constant. Complete it deterministically to a middle block of size $b$, then fix the other blocks by index order. Each selected position has $d_L (v_i dot z)≥q^(-L)$, so @phase gives @quiet at precision $L$.

The selected positions and ordered pivots determine the layout. There are only polynomially many choices, so we can sum over them. For each fixed layout we use unconditional row probabilities. Set aside the event of at least $R$ atypical rows by @noshort. Its probability after summing over layouts is at most $q^(-5(r+1)n)$ for large $n$.

== The first upward crossing
Quietness at any precision implies quietness at each lower precision. To see this for one step, lift a nonzero parameter $z$ from $G_t$ to $q z$ in $G_(t+1)$. The characters agree on reduction, so the product in @quiet is unchanged.

Follow an annihilated family while its graphs remain quiet. At $t=0$ the trivial group gives $g pi_*≤1$. At each step $g$ grows by $q^r$ and $pi_*$ cannot increase, since the congruence gets stronger while typicality stays fixed. Thus at the first crossing above $1+theta$ we still have $g pi_*≤q^r (1+theta)$.

For each choice of $ell < R$ exceptional row positions and a fixed precision, the probability of such a crossing is bounded above by
#eq[$ g^(n-r) q^(-B n) (q^r (1+theta)/g)^(m-ell) ≤ q^((-B+R+2r+2)n). $] <cross>
Indeed @smoothlemma bounds the fraction of graphs at the crossing. For any one graph the $m-ell$ other rows must independently be typical and annihilate it. Ignoring the exceptional rows and using $n≤m≤2n$ and $g≤q^n$ gives the inequality.

= Failure of quietness and the exceptional rows <exceptional>

Assume there are fewer than $R$ atypical rows and no crossing in @precisions. Take the greatest precision $t$ at which the graph of the chosen family is quiet. Then $L≤t≤J$ and $g pi_*≤1+theta$.

== A failure at the next precision
If $t<J$, choose a violating parameter $w$ in $G_(t+1)$. It must have a unit coordinate. Otherwise it is of the form $q y$, contradicting quietness at precision $t$. Its reduction $z$ in $G_t$ also has a unit coordinate. By @phase and the violation of @quiet,
$ sum_(i " middle") d_t (v_i dot z)^2≤ q^2 A (log q)/c. $
We can test this inequality at precision $t$, where we still have $g pi_*≤1+theta$. There are at most $g$ choices of $z$.

For each such $z$, the dot product with a uniform $v_i$ is uniform on $D_t$. Multiplication by $v$ permutes this grid. For $T≥pi q^(2L)$ comparison to a Gaussian integral gives
$ bb(E) exp(-T d_t (v_i dot z)^2)
   ≤ q^(-t)+2 integral_0^infinity exp(-T x^2) dif x ≤ 2 q^(-L). $
Independence in the $b$ middle positions and Markov’s inequality give a fraction at most
$ g exp(T q^2 A (log q)/c) (2 q^(-L))^b $
of all graphs at this precision. Choose $L$ so that $delta (L-log_q 2)/16>B+2$, then take $T=pi q^(2L)$, both fixed before $n$ grows. This fraction is at most $q^(-B n)$ for large $n$. We can now repeat @cross using this fraction in place of the one in @smoothlemma. After summing over layouts, precisions and exceptional positions, both types of failure together cost at most $q^(-5(r+1)n)$ for large $n$.

== Recovering the cost of each exceptional row
It remains to count at $t=J$ with $g=q^(J r)$. Fix the layout and $ell < R$ candidate exceptional positions. Expose only these rows, writing them as $[U ∣ F]$ in pivot and nonpivot order. For a graph with nonpivot rows $Z$ the equations are
$ U+F Z=0 quad "over " D_J. $
If $a F=0$ modulo $q$ then $a U=0$ there too. A nonzero $a$ extended by zeros would give a left kernel vector of weight at most $ell≤W$. Thus we need only consider exposures with an $ell$-column minor of $F$ invertible modulo $q$ and hence over $D_J$.

Choose the other $n-r-ell$ rows of $Z$ freely. The minor determines the remaining $ell$ rows uniquely. For each solution with $g pi_*≤1+theta$, test the unexposed rows for typicality and annihilation. They are still independent since we have conditioned only on the exposed values. A union bound gives
$ g^(n-r-ell) ((1+theta)/g)^(m-ell) ≤ g^(-r) (1+theta)^(2n). $
The $ell$ missing factors of $1 slash g$ have thus been recovered in the graph count. After polynomially many choices, the logarithm of this last contribution is at most $-(1-delta)r n H+2n log(1+theta)+O(log n)$. The cases set aside are exponentially smaller. Choosing $delta,theta$ small enough proves @denselemma. #h(1fr)$square$

= Short relations on both sides <short>

To prove @first we seek $k$ independent short relations on one side. If we fall short, we remove short relations on both sides together so that @denselemma applies to the residual matrix.

Apply @special once to $cal(A)$. Rank at most $n-k$ implies the same upper bound over $bb(Q)_q$. Rank with a subscript $q$ refers to reduction modulo $q$. Fix $epsilon>0$ and take the maximum cutoff $W$ in @denselemma over the possible residual deficiencies $1,dots,k$.

== Finding small exceptional sets
Start with empty row and column sets $S,T$. Define
$ d_S=|S|-"rank"_q X[S,*], quad d_T=|T|-"rank"_q X[*,T]. $
These count independent left and right relations supported in $S$ and $T$, respectively. Stop when either count reaches or exceeds $k$. Otherwise look for a kernel vector of weight at most $W+|S|+|T|$ whose support extends beyond the current set on its side. Adjoin its support to $S$ for a left vector or to $T$ for a right vector. Stop when neither move is possible.

Each addition increases the corresponding dimension by at least one. There are at most $2k$ additions and $|S|+|T|≤(2^(2k)-1)W$. The growing weight threshold allows for the coordinates added when we lift a residual relation back to the original matrix.

Specifying the sets, up to $k$ independent relations supported on either one, and any further bounded number of indices costs $O(log n)$ bits. We count with these choices fixed in advance and sum. We never condition the unexposed entries on the outcome of this search.

If either count reaches $k$, fix $k$ independent relations on that side, say on rows. Each of the $n$ independent columns must solve the same codimension-$k$ system on those rows. By @mass this costs at most $M_k^n$. For a nonuniform law we gain an exponential factor unless the relations impose zero rows or proportional rows with multipliers in $Gamma$. These constraints on the residues lift exactly to the original letters by @special. The same argument applies to columns.

== Choosing an invertible block
Suppose the search stops below $k$ on both sides. We want one pivot block spanning the chosen rows and columns modulo $q$. Put
$ d=max{d_S,d_T} < k, quad r_S=|S|-d_S, quad r_T=|T|-d_T, $
$ u="rank"_q X[S,T], quad r=r_S+r_T-u. $
Choose a nonsingular $u$-square in $X[S,T]$ modulo $q$ and eliminate it. The remaining $S$-by-$T$ block is zero. The remaining rows from $S$ have rank $r_S-u$ and admit a pivot of that size using columns outside $T$. Similarly choose a pivot of size $r_T-u$ on the remaining columns from $T$ using rows outside $S$. These two extra pivots combine into a nonsingular block, since after ordering the rows and columns one of the off-diagonal blocks is zero. Empty pivots are allowed.

Together with the original pivot this gives an invertible $r$-square with row set $I$ and column set $J$. In particular $I$ contains a basis of $r_S$ rows from $S$ and $J$ contains a basis of $r_T$ columns from $T$, modulo $q$.

= The residual matrix and the dominant events <residual>

Expose rows $S union I$ and columns $T union J$. On the side attaining $d$, require the $d$ previously specified independent relations. By @mass this exposed event costs at most $M_d^n$, with $M_0=1$ if $d=0$. All pivot and spanning tests in @short needed for the elimination are determined by the exposed entries.

Write the full matrix after ordering the pivot first as $mat(A,B; C,F)$, where $A=X[I,J]$. The entries of $A^(-1)$ lie in $bb(Z)_q$ because $det A$ is a unit. In $F-C A^(-1) B$ keep only the rows outside $S union I$ and columns outside $T union J$. The resulting array $Y$ has dimensions
$ (n-r-d_S) times (n-r-d_T). $
Conditional on the exposed entries, $Y$ consists of independent letters plus known translations. On $E_k$ its rank over $bb(Q)_q$ is at most $n-k-r$, hence its deficiency relative to its shorter side is at least $k-d$.

Modulo $q$ the omitted rows of the full Schur complement vanish because the pivot rows span the rows in $S$. The omitted columns likewise vanish. We can now check the other hypothesis of @denselemma. A nonzero short left kernel vector of $Y$ extends by zeros to a left kernel vector $y$ on the full complement. The vector $(-y C A^(-1),y)$ belongs to the left kernel of the original reduction. It retains a position outside $S$ and adds at most $r≤|S|+|T|$ positions. Transposition gives the right kernel assertion. A nonzero residual vector of weight at most $W$ would therefore contradict the stopping rule.

Both dimensions are $n-O(1)$. Transpose if necessary to put the shorter one second, as in @denselemma. For each fixed choice we use these conditions as necessary events on the unexposed entries. The exposed probability bound and @dense, after summation over choices, give
$ exp(n(log M_d-(k-d)(H-epsilon))+O(log n)). $
For a nonuniform law apply @gap. Take $epsilon$ smaller than half the minimum of the finitely many positive gaps in the logarithms divided by $k$. Thus outside the stated mechanisms the entire probability is $O(M_k^n exp(-gamma n))$ for some $gamma>0$.

For a uniform law take $epsilon$ arbitrarily small to get the upper bound @rate. One zero block or one equality block realizes $M_k^n$, proving its lower bound.

== Intersections and exact rank
A specified zero block has probability $p_0^(n k)$. For a given anchor and multiplier pattern a proportional block has probability $c_k^n$. We check that overlaps cost exponentially less.

Different multiplier patterns on the same indices force all those entries to be zero. Overlapping proportional blocks on different indices determine at least $s+1$ rows from one by law-preserving multipliers, costing at most $c_(k+1)^n$. Overlapping zero blocks force at least $k+1$ zero rows. A zero row in a proportional block forces the entire block to vanish. Disjoint blocks on one side cost a product. For opposite sides, ignore their common rectangle to bound the joint cost by $M_k^(2(n-s))$.

There are only polynomially many choices, so inclusion-exclusion gives @main. Finally $M_(k+1) < M_k$, so subtracting the tail at $k+1$ preserves both conclusions. #h(1fr)$square$

= Conditioning on a prescribed histogram <histogram>

Prescribing the total count of each letter can change the leading coefficient even for counts nearest their means.

For comparison, let $n$ be even and draw the $n$ rows independently and uniformly from binary strings of length $n$ with exactly $n/2$ zeros. Nguyen #cited("Ngu")[#link("https://people.math.osu.edu/nguyen.1261/cikk/zerosum-matrix.pdf#page=2")[author’s copy, Theorem 1.3]] proved that the singularity probability is $O_C (n^(-C))$ for every $C>0$. Jain, Sah and Sawhney #cited("JSS3")[Theorem 1.5] bounded it by $(1/2+epsilon)^n$ for every fixed $epsilon>0$ and large $n$. Here the rows may have different counts. For one global shuffle of equally many positive and negative signs, Adamczak, Chafaï and Wolff #cited("ACW")[(2), Theorem 1.1] give $O(n^(-1 slash 2))$ for singularity by taking $z=0$ and the threshold down to zero.

#block(breakable: false)[
#corollary[
  Fix the law $mu$ and $k$ from @first. Prescribe the number of occurrences of each letter as $N_x=n^2 mu(x)+n z_x$, with integer counts, $sum_x z_x=0$ and $z$ in any bounded set. Take the uniform distribution over the matrices with these counts. Then @rate still holds. When $mu$ is nonuniform, put
$ norm(u)_mu^2=sum_x u_x^2/mu(x), quad
  R(a)=exp((norm(z)_mu^2-norm(z-a)_mu^2)/2), quad
  omega_x=mu(x)^s/c_k. $
The conditional probability of $E_k$ is asymptotic to
#eq[$ 2 binom(n,k)p_0^(n k) R(k("e"_0-mu))
   +2h^k binom(n,s)c_k^n R(s(omega-mu)). $] <hist>
Omit the first term if zero is absent. Otherwise $"e"_0$ is the unit mass on zero. These estimates are uniform for bounded $z$ and also hold for exact corank $k$.
] <histo>
]

#proof[ Conditioning on the histogram makes these arrays equally likely. By Bayes’ rule we need the ratio of two histogram probabilities, first given a pattern and then unconditionally.

Write $a_0=|cal(A)|$. For $N=n^2-O(n)$ draws with probability vector $mu$, the probability of integral counts $N mu+n y$ with bounded $y$ summing to zero is
$ (1+o(1)) (2 pi N)^(-(a_0 - 1)/2)
    (product_x mu(x))^(-1/2) exp(-norm(y)_mu^2/2). $
To verify the estimate, substitute Stirling’s formula in the multinomial mass. For frequencies $v=mu+n y/N$, the negative log exponential term is $N sum_x v_x log(v_x slash mu(x))$. Taylor expansion about $mu$ gives $n^2 norm(y)_mu^2/(2N)+O(1/n)$ uniformly on bounded sets. The factorial prefactor has the displayed form because each $mu(x)>0$ on the support.

A prescribed group of zero rows contributes exactly $k n "e"_0$ counts. A prescribed proportional group contributes $s n omega+o(n)$ counts in probability, since its independent anchors have law $omega$ and the multipliers preserve that law. In either case the remaining entries are independent.

For the residual histogram we therefore have $y=z-a+o(1)$ in probability, with $a=k("e"_0-mu)$ or $s(omega-mu)$. The shifts stay bounded even before taking limits. Divide the residual multinomial mass by the original one, then average. The resulting ratio is $R(a)+o(1)$ uniformly for bounded $z$.

The conditioning probability is only polynomially small, so all exponential savings in the proof of @first survive. This proves @hist. For the uniform law, one prescribed equality block still gives the logarithmic lower bound, and division by the histogram probability gives the upper bound. The same argument discards corank at least $k+1$.]

At a tie $p_0^k=c_k$, the equivalent in @hist need not resolve the zero term, which is smaller than the proportional term by a factor of order $n$. For $k=1$ and nonuniform real laws, the same conditioning argument already works with #cited("JSS2")[preprint v2, Corollary 1.3], since the error after counting zeros and pairs is exponentially small.

= Examples and limits of the statement <examples>

== Fixed unequal sign probabilities
For signs with $mu(+1)=p≠1/2$ and $0 < p < 1$, let $c=p^s+(1-p)^s$. There is one law-preserving multiplier. @first gives
$ "Pr"(E_k)=(2+o(1)) binom(n,s)c^n. $
For a prescribed count of positives differing from $n^2p$ by $O(1)$, the ratio to the product probability tends to
$ exp(-s^2 (p-p^s/c)^2/(2p(1-p))). $
For example, at $p=1/4$ and $k=1$ this factor is $exp(-0.24)$. The histogram constraint changes the multiplier while retaining the exponential base.

== Zero versus coincidence
For the alphabet $lr({0,1})$ with $mu(0)=a$ and $0<a<1$, the competing bases are $a^k$ and $a^(k+1)+(1-a)^(k+1)$. Zero rows win precisely at $a>1/2$. At $a=1/2$ the bases agree, and almost no matrix in $E_k$ has $k$ zero rows or $k$ zero columns.

On $lr({-1,0,1})$ with masses $((1-a)/2,a,(1-a)/2)$, the second base is instead $a^(k+1)+2^(-k)(1-a)^(k+1)$. The transition is at $a=1/3$ and a proportional block has $2^k$ allowed sign patterns after its anchor is fixed.

== What disjoint pairs rule out
#proposition[
  For fair bits and every fixed $k≥2$, the events proposed after Conjecture 1.2 in #cited("JSS")[preprint v1, p. 2] account for only $O_k (n^(1-k))$ of $"Pr"(E_k)$. This refutes the stronger suggestion of relative error $o(1)$.
] <pairs>

#proof[ Require equality within each of $k$ disjoint row pairs. Each matching forces $k$ independent relations. The union has probability
$ (1+o(1)) frac((n)_(2k),2^k k!) 2^(-k n), quad (n)_j=n(n-1) dots (n-j+1). $
One matching costs $2^(-k n)$. A different matching joins distinct blocks of the first, so pairwise intersections together cost $O_k (n^(4k) 2^(-(k+1)n))$.

For bits, equality up to sign is equality. We take the proposed $t$ zero rows and $k-t+1$ equal rows on disjoint sets of indices. For each $0≤t≤k$ this costs $2^(-k n)$ per choice of the $k+1$ indices and their roles, and likewise for columns. Divide the union bound by the display. Conjecture 1.2 itself asks only for an exponential bound.]

The journal version already allows several groups after #cited("JSS")[Conjecture 1.3, p. 2]. In particular it allows these disjoint pairs. We treat this version in @coincidences.

== Quantifiers
The cutoff and saving in @first may depend on the law and $k$. In @all one cutoff works for every $k$. Neither proof assumes independence of entries with prescribed counts or independence of pivots from the matrix. We next fix $k$ and vary the law.

// As in the version before the template, displays from here on have no number.
#set math.equation(numbering: none)
= Uniformity when the weights change <varying>

For Bernoulli bits with $"Pr"(1)$ in a compact subinterval of $(0,1/2)$, Jain, Sah and Sawhney #cited("JSS3")[Theorem 1.3 and the following remark] already give uniform exponential accuracy for the singularity probability. In that range the pair term is exponentially smaller than the zero term.

A multiplier may preserve only the limiting law. Its patterns can still contribute at leading order, so we keep each at its own probability.

Fix $k≥1$ integral and a finite alphabet $A subset.eq bb(C)$ with $|A|≥2$. The entries are i.i.d. with common law $mu$ anywhere on the closed simplex on $A$. Allow zero weights and extend $mu$ by zero off $A$. Let $U$ be the finite set of laws uniform on nonempty subsets of $A$, including point masses. Put
$
  cal(R) = {y/x : x,y in A without {0}}, quad
  D(g)=sum_(x in A) mu(x) product_(i=1)^k mu(g_i x) quad (g in cal(R)^k).
$
Among $k+1$ indices in increasing order, take the first as anchor. In one trial the probability that the other entries are $g_1,dots,g_k$ times the anchor is $D(g)$.

#theorem[
  On the entire simplex,
  $ sup_mu abs(n^(-1) log "Pr"_mu (E_k) - log M_k) → 0. $
  On any compact set $K$ disjoint from $U$ there is $gamma>0$ such that, for either the tail or exact corank $k$, the probability is
  $ 2 binom(n,k) p_0^(n k) + 2 binom(n,k+1) sum_(g in cal(R)^k) D(g)^n + O(M_k^n exp(-gamma n)). $
  The constant and cutoff depend only on $A,k,K$. The multiplier group can change.
] <moving>

_Proof._ Specialize the whole alphabet $A$ once by @special, including letters of weight zero. Fix $eta>0$ and first assume $max_x mu(x)≤1-eta$. We use the entropy estimate of @denselemma, retaining the typical masks even as the weights change. In @noshort we have $H_q≥kappa≥kappa_0=-log_q (1-eta)>0$. Choose $delta,theta$ as at the end of @exceptional using $H≤log |A|$. Both $j$ and $J$ grow at least linearly, uniformly in the law.

There is no uniform bound on the information in a rare letter. Instead, for $t≥0$ use
$
  log bb(E) exp(t(H_q-Z))=t H_q+log sum_(x in A) mu(x)^(1+frac(t,log q)).
$
The value and first derivative at zero vanish. On $[0,1]$ the second derivative is the variance of $Z$ under weights proportional to the summands. It has a common bound $C$. Indeed the sum is $bb(E)exp(-t Z)≥exp(-t H_q)≥exp(-1)$ by Jensen, $u (log u)^2$ is bounded on $(0,1]$ and zero terms vanish identically. Thus a mask of length $a$ fails typicality with probability at most $exp(a(C t^2/2-t delta kappa_0/4))$. Fixing $t>0$ small gives a common $nu>0$ in @noshort. In @precisions use the two heaviest letters, each of weight at least $frac(eta,abs(A))$. Their difference is a unit and the sine estimate has a common positive constant.

The rest of @graphs to @exceptional now works uniformly. The bounds raised to power $j$ in @smoothproof use the common lower slope. The grid and layout counts use only the preceding constants and $q,r$.

= Proof and a transition at a change of support <varyproof>

*The rate.* The weak bound in @mass holds even at a point mass. For largest atom at most $1-eta$, @short to @residual give the uniform upper bound $log M_k+k epsilon+O((log n)/n)$ on $n^(-1) log "Pr"(E_k)$. Elsewhere $M_k≥(1-eta)^(k+1)$, so probability at most one suffices as $eta$ tends to zero. The lower bound $M_k^n$ holds everywhere for $n≥k+1$.

*Leading patterns.* On $K$ the largest atom stays below one. The gaps in @mechanisms are continuous and positive there. Choose one $epsilon$ in @residual and one cutoff $W$ for all residual deficiencies. The systems in @short use at most $(2^(2k)-1) W$ positions. Up to relabelling only finitely many occur over the fixed residue field.

Set aside the codimension-$k$ systems giving $k$ zero coordinates or a proportional block from $cal(R)^k$. By @mass on the positive support every other codimension-$k$ system has mass strictly below $M_k$ throughout $K$. Indeed, each multiplier preserving that support is a ratio in $cal(R)$, and @special reflects its action. Compactness gives a uniform gap for this finite list. Together with @residual this proves the error bound outside the displayed events.

Distinct labels on one axis give distinct codimension-$k$ subspaces modulo $q$, since unequal ratios stay unequal. Their intersection costs at most $M_(k+1)^n$ by @mass. On opposite axes the cost is at most $M_k^(2(n-k-1))$ by ignoring the common rectangle. Both estimates absorb the polynomial number of choices uniformly, since both $M_(k+1)/M_k$ and $M_k$ are bounded away from one on $K$. The first assertion at $k+1$ allows subtraction of the next tail. #h(1fr)$square$

*How the formal proof handles zero weights.* There is an alternative to bounding the second derivative uniformly. The #release-file("FiniteMath/FiniteLaw/Moving/Entropy.lean")[entropy argument] fixes a positive tilt at a reference law and uses continuity of the power sum in a neighbourhood. For a test $E$ on at most $C$ coordinates the #release-file("FiniteMath/FiniteLaw/Moving/Terminal.lean#L24-L30")[probability comparison] is
$
  "Pr"_v (E) ≤ "Pr"_w (E) + (sum_i max(v_i,w_i))^C - 1.
$
Indeed the product weights of the coordinatewise maximum dominate those of $v$ on $E$ and of $w$ on its complement. This works even as a letter disappears. The #release-file("FiniteMath/FiniteLaw/Moving/Final.lean")[compactness step] then selects a common saving and cutoff.

== Two ways to break one symmetry <symmetry>

Give $0,1,-1,2$ respective masses $b,a+v,a-v,u$, with $0<b<1/3$ fixed and $a=(1-b-u)/2$. Suppose $n v^2 → t$ and $n u^(k+1) → w$ for finite $t,w$. Set $s=k+1$, $a_0=(1-b)/2$, $C=b^s+2a_0^s$. For either probability $P$ in @moving, using the current $c_k$ in the denominator,
$
  frac(P,2 binom(n,s)c_k^n) → 1 + sum_(j=1)^k binom(k,j)
    exp(-frac(w+4a_0^(s-2) j(s-j)t,C)).
$

Indeed the limit law is nonuniform and $C>b^k$. Only signs preserve it, so every other ratio pattern has a fixed loss by Hölder. For $j≥1$ negative signs a block cannot use the letter $2$. Its mass is $b^s+(a+v)^(s-j)(a-v)^j+(a-v)^(s-j)(a+v)^j$. Subtracting this from $c_k$ gives $u^s+4a^(s-2)j(s-j)v^2+O_k (v^4)$. Taking the $n$th power of the ratio proves the limit. A bias of order $n^(-1/2)$ and a new letter of mass $n^(-1/(k+1))$ can therefore affect the same leading coefficient.

= Every corank at once <every>

We return to a fixed law $mu$ and let $k$ vary with $n$. To prove @all we can replace the entropy estimate by one using just the largest atom
$ p=max_(x in cal(A)) mu(x), quad 0 < p < 1. $
One term of $c_d$ is $p^(d+1)$, and $c_d=sum_x mu(x) mu(x)^d≤p^d$. Hence for every $d≥1$
#eq[$ p^(d+1)≤M_d≤p^d. $] <powers>
Thus the ratio of $log M_k$ to $k log p$ lies between $1$ and $1+1 slash k$. This permits the simpler base $p^k$ for $k≥2 slash epsilon$. Only smaller $k$ require the sharper base from @first for the tail.

#block(breakable: false)[
#table(
  columns: (auto, 1fr, auto),
  align: (left, left, left),
  tcell[Corank], tcell[Source of the bound], tcell[Upper bound for large $n$],
  [$k<2 slash epsilon$], [@rate, for finitely many $k$], [$M_k^((1-epsilon)n)$],
  [$2 slash epsilon≤k≤rho_* n$], [Kernel lifts modulo $q^J$, @small to @sumsmall], [$p^((1-6delta)n k)$],
  [$rho_* n<k$], [Rank count modulo $q$, @large], [$p^(n k-2gamma n^2)$],
)
]

To make the ranges meet, first fix the fraction $rho_*>0$ in terms of $mu$ and $epsilon$, then choose $gamma$. The two bounds we need are as follows.

#proposition[
  For every $0 < gamma < 1$ there is $C_1=C_1(mu,gamma)$ such that for all $n≥1$ and $0≤k≤n$
  $ "Pr"(E_k)≤(n+1) C_1^n p^(n k-gamma n^2). $
] <largeprop>

#proposition[
  For every $0 < delta < 1 slash 8$ there are $rho_*=rho_* (mu,delta)>0$ and $n_1=n_1 (mu,delta)$ such that for all $n≥n_1$ and $1≤k≤rho_* n$
  $ "Pr"(E_k)≤p^((1-6delta)n k). $
] <smallprop>

We prove @largeprop in @large and @smallprop in @small to @sumsmall. We first show how they imply @all.

#corollary[
  For every $0 < epsilon < 1$ there is $n_2=n_2 (mu,epsilon)$ such that $"Pr"(E_k)≤p^((1-epsilon)n k)$ for all $n≥n_2$ and $1≤k≤n$.
] <basep>

#proof[ Take $delta=epsilon slash 8$ in @smallprop. This settles $k≤rho_* n$, and we may assume $rho_*≤1$. Then take $gamma=epsilon rho_* slash 2$ in @largeprop. For large $n$ we have $(n+1)C_1^n≤p^(-gamma n^2)$. For $k>rho_* n$ the exponent of $p$ is then at least $n k-2gamma n^2=n k-epsilon rho_* n^2≥(1-epsilon)n k$.]

== Proof of the theorem for every corank
*The tail.* For $k≤n-1$ the first $k$ rows vanish with probability $p_0^(n k)$ and the first $k+1$ agree with probability $c_k^n$. Either event forces $E_k$, giving the lower bound $M_k^n$. For $0 < epsilon < 1$ and $k≥2 slash epsilon$, apply @basep with $epsilon slash 2$ and use @powers to get
$ "Pr"(E_k)≤p^((1-epsilon/2)n k)≤p^((1-epsilon)n(k+1))≤M_k^((1-epsilon)n). $
Indeed $(1-epsilon slash 2)k≥(1-epsilon)(k+1)$ in this range. For each smaller $k$, @rate suffices since @powers gives $M_k<1$, hence $M_k<M_k^(1-epsilon)$. Take the largest of the finitely many cutoffs. Dividing by $n log M_k<0$ puts the ratio of logarithms in $[1-epsilon,1]$.

*Exact corank.* The upper bound follows from the tail. For the lower bound we apply Odlyzko’s projection argument #cited("O81")[Theorem 2 and Lemma 1, pp. 194–195], #cited("O")[author’s copy, proof of Proposition 2.2, p. 5] to an affine subspace under a product law. For product laws see also Nguyen and Wood #cited("NW")[preprint, Lemma 3.1].

#lemma[
  Let $nu$ be a probability law on a finite subset of a field $F$ with largest atom $p$. An affine subspace of $F^t$ of dimension $d$ has mass at most $p^(t-d)$ under $nu^(⊗ t)$.
] <affine>

#proof[ Some $d$ coordinates map the direction space bijectively onto $F^d$. On the affine subspace each of the other $t-d$ coordinates is a function of these. Given the first $d$ coordinates, the others take their prescribed values with probability at most $p^(t-d)$.]

Choose $k_1$ with $p^(k_1+1) slash (1-p)≤1 slash 2$. Take $k_1≤k≤n-1$ and $p^n≤1 slash 2$. We realize the more probable of the two row events and show that the other rows add full rank with probability bounded away from zero.

If $M_k=p_0^k$, let the first $k$ rows vanish, at cost $p_0^(n k)$. Expose the remaining $n-k$ independent rows in order. Dependence requires some new row to fall in the span of the preceding ones. The successive codimensions are at least $n,n-1,dots,k+1$. By @affine the probability of dependence is at most $sum_(i=k+1)^n p^i≤p^(k+1) slash (1-p)≤1 slash 2$. Otherwise the rank is exactly $n-k$.

If $M_k=c_k>p_0^k$, require the first $k+1$ rows to equal a common nonzero vector $y$. This costs $c_k^n-p_0^((k+1)n)≥c_k^n (1-p_0^n)≥c_k^n slash 2$. Starting with $y$, the same span test on the remaining $n-k-1$ rows gives rank $n-k$ with conditional probability at least $1 slash 2$.

In both cases $"Pr"("rank" X=n-k)≥M_k^n slash 4$. This is at least $M_k^((1+epsilon)n)$ once $p^(epsilon n)≤1 slash 4$, since $M_k≤p$. For each of the finitely many $k<k_1$, @first gives $log "Pr"("rank" X=n-k)=n log M_k+o(n)$, which suffices because $log M_k<0$.

*Rectangles.* Let $Y$ be $m times n$ with $1≤k<m≤n$. Among its $m$ rows of length $n$ there can be $k$ zero rows or $k+1$ equal rows, so $M_k^n$ is a lower bound. Append $n-m$ independent rows to $Y$. This raises the rank by at most $n-m$, so $"rank" Y≤m-k$ implies $E_k$ for the square matrix. The upper bound follows, with the same cutoff. #h(1fr)$square$

The letters may lie in any field of characteristic zero instead of $bb(C)$. The subfield that they generate embeds in $bb(C)$, and rank does not change under a field extension.

At $k=n$ the event is that $X=0$, with probability $p_0^(n^2)$. If $p_0 < p$, then $p_0^(n^2)<p^(n(n+1))≤M_n^n$ for all sufficiently large $n$. Thus the lower bound $"Pr"(E_n)≥M_n^n$ would fail. This is why @all stops at $k=n-1$, while @basep also holds at $k=n$.

== The error is relative <relative>
Could the additive $o(n)$ in @rate hold for all $k$? For $k=floor(n slash 2)$, the number of ways to place a single pattern already contributes order $n$ to the logarithm. The next proposition rules out that strengthening. We make no claim of optimality for the error in @all.

#proposition[
  For every law $mu$ as above and $k=floor(n slash 2)$,
  $ log "Pr"(E_k)≥n log M_k+n log 2-O(log n). $
  Thus for no such law does @rate hold with an error $o(n)$ that is uniform in $1≤k≤n-1$.
] <additive>

#proof[ Let $F_S$ be the event that the rows in a set $S$ of size $k+1$ agree. It has probability $c_k^n$. For a different set $S'$ of that size put $i=|S' without S|$. Since $k+1>n slash 2$ the sets meet and $1≤i≤k$. Their joint event requires $k+1+i$ equal rows and costs $c_(k+i)^n≤p^(i n)c_k^n$.

For fixed $S$ at most $((k+1)(n-k-1))^i≤(n^2 slash 4)^i$ choices of $S'$ replace $i$ rows. The intersection probabilities thus sum to at most $c_k^n sum_(i≥1) (n^2 p^n slash 4)^i=o(c_k^n)$. Bonferroni’s inequality gives $"Pr"(E_k)≥(1-o(1))binom(n,k+1)c_k^n$.

For $k$ zero rows the corresponding count is at most $(k(n-k))^i≤(n^2 slash 4)^i$ and the joint probability is $p_0^(n(k+i))$. Thus $"Pr"(E_k)≥(1-o(1))binom(n,k)p_0^(n k)$. Both binomial coefficients are at least $2^n slash (n+2)^2$. Take the larger bound and pass to logarithms.]

= Coranks proportional to the size <large>

For rank $t=n-R$ an invertible $t times t$ block forces the opposite $R times R$ corner. This gives only a factor $p^(R^2)$. To reach $p^(n R)$ up to the loss in @largeprop, we also need nearly $p^(t R)$. We obtain it by asking when all the forced entries belong to the alphabet. The count extends Sections 2 to 4 of _Beyond singularity_ from fair bits to all weights and alphabets.

== A large prime
We can choose the prime arbitrarily large. For any integer $Q≥1$ apply @special to $cal(A) union {1,2,dots,Q}$. The prime $q$ exceeds $Q$, and restricting the homomorphism to $bb(Z)[cal(A)]$ and reducing modulo $q$ keeps the letters distinct.

Since zero minors remain zero, it suffices to bound the probability of rank at most $n-k$ over $bb(F)_q$. Keep the names $cal(A),mu$ for the reduced alphabet and law. The atoms and $p$ are unchanged.

Put $N=|cal(A)|$ and $omega_x=mu(x) slash p$, taking $omega_x=0$ off $cal(A)$. Then $0 < omega_x≤1$ on $cal(A)$ and $sum_x omega_x=1 slash p≤N≤q$. Write $e_q (z)=exp(2pi i z slash q)$. The next two lemmas bound Fourier moments first for a letter and then for a string.

== One coordinate
#lemma[
  Let $0 < alpha < log q slash log(1 slash p)$. For every sufficiently large integer $l$, with $h=1-alpha slash (2l)$, every probability vector $u$ on $cal(A)$ satisfies
  #eq[$ frac(1,q) sum_(zeta^q=1) abs(sum_(x in cal(A)) omega_x^(1-h) u_x^h zeta^x)^(2l)≤1. $] <onecoord>
] <scalarlemma>

In this section $h$ denotes an exponent. In @first it counted symmetries.

#proof[ Write $p^(-alpha)=q^(1-g)$ with $0 < g < 1$. Put
$ beta=(1-cos(2pi/q))/(2N), quad c=10^(-6), quad r=(1+(q-1)exp(-beta c))/q < 1, quad s_0=(r^(-1/(2alpha))-1)^2/N>0. $
We take $l$ so large that $l≥2alpha$, that $p^(-alpha slash l)$, $N^(alpha slash (2l))$ and $l^(alpha slash l)$ are all at most $2$, and that $(q-1)exp(-beta s_0 l)≤q^g-1$. Then $h≥3 slash 4$.

Fix $u$ and put $b_x=omega_x^(1-h)u_x^h$, $v_x=b_x^(1 slash h)$. Thus $0≤v_x≤u_x$ and $sum_x v_x≤1$. Let $S(zeta)=sum_x b_x zeta^x=sum_x v_x^h zeta^x$. Choose $y$ with $v_y$ maximal, hence positive. We distinguish cases by the mass $s=sum_(x≠y)v_x$ away from this letter. We have $0≤s<1$ and $v_y≤1-s$.

_A uniform bound._ We have $|S(zeta)|≤S(1)$. Hölder gives $S(1)≤(sum_x omega_x)^(1-h)(sum_x u_x)^h=p^(-(1-h))$. Thus $S(1)^(2l)≤p^(-alpha)=q^(1-g)$ and $S(1)^2≤p^(-alpha slash l)≤2$.

_A bound for small $s$._ Write $h=(1-alpha slash l)+(alpha slash l) slash 2$. Hölder and $sum_x v_x≤1$ give $S(1)≤(sum_x sqrt(v_x))^(alpha slash l)$. By Cauchy–Schwarz $sum_x sqrt(v_x)≤1+sqrt(N s)$. Thus $S(1)^(2l)≤(1+sqrt(N s))^(2alpha)$.

_Decay away from $1$._ For $zeta≠1$,
$ |S(zeta)|^2=S(1)^2-sum_(x≠x')b_x b_(x')(1-"Re" zeta^(x-x'))≤S(1)^2-2(1-cos(2pi/q))b_y sum_(x≠y)b_x, $
because $zeta^(x-x')≠1$ for distinct letters. Here $b_y≥S(1) slash N$, since $b_y$ is the largest of $N$ terms with sum $S(1)$, and $sum_(x≠y)b_x≥s$, since $v_x^h≥v_x$. With $S(1)≤4$ we get $|S(zeta)|^2≤S(1)^2 (1-beta s)$. Hence the left side of @onecoord is at most
#eq[$ S(1)^(2l) (1+(q-1)exp(-beta s l))/q. $] <decay>

*Case $s≥s_0$.* The uniform bound puts @decay at most $q^(-g)(1+(q-1)exp(-beta s_0 l))≤1$.

*Case $c slash l≤s≤s_0$.* The small-$s$ bound puts @decay at most $(1+sqrt(N s_0))^(2alpha) r=1$.

*Case $0 < s≤c slash l$ and $v_y<1 slash 2$.* By the power mean inequality $sum_(x≠y)v_x^h≤N^(1-h)s^h≤2s^h$. So $S(1)≤2^(-3 slash 4)+2c^(3 slash 4)<1$, and every term of the average is at most one.

*Case $0 < s≤c slash l$ and $v_y≥1 slash 2$.* Write $S(zeta)=zeta^y (a+b psi(zeta))$ with $a=v_y^h$, $b=s^h$ and $psi(zeta)=sum_(x≠y)(v_x slash s)^h zeta^(x-y)$. As before $|psi|≤2$. The average of $psi$ over the $q$th roots of unity is zero, since $x-y≠0$ in $bb(F)_q$. Expand $(a+b psi)^l (a+b overline(psi))^l$. The two terms linear in $psi$ or $overline(psi)$ average to zero. With $z=2b slash a$ the left side of @onecoord is at most
$ a^(2l)((1+z)^(2l)-2l z)≤a^(2l)(exp(2l z)-2l z)≤a^(2l)(1+(2l z)^2) quad "if " 2l z≤1. $
We have $a≥1 slash 2$, so $z≤4s^h$. Also $l s^h=l^(1-h)(l s)^h≤sqrt(2) c^(3 slash 4)$, so $2l z≤8 sqrt(2) c^(3 slash 4)<1$. Since $2-2h=alpha slash l≤1 slash 2$ and $l s≤c$,
$ (2l z)^2≤64 l^2 s^(2h)=64 l^(alpha/l) (l s)(l s)^(1-alpha/l)≤128 c^(1/2) l s≤l s/2. $
Finally $a^(2l)≤(1-s)^(2l h)≤exp(-l s)$. The product is at most $exp(-l s)(1+l s slash 2)≤1$.

*Case $s=0$.* Then $|S(zeta)|=v_y^h≤1$.]

== Many coordinates
For $x in bb(F)_q^t$ put $w(x)=product_i omega_(x_i)$, so that $mu^(⊗ t)(x)=p^t w(x)$, and $w(D)=sum_(x in D)w(x)$ for a set $D$. At $t=0$ the space is one point of weight one.

#lemma[
  Let $alpha$ and $l$ be as in @scalarlemma. For every $t≥0$ and $D subset.eq bb(F)_q^t$,
  #eq[$ q^(-t) sum_(xi in bb(F)_q^t) abs(sum_(x in D) w(x) e_q (xi dot x))^(2l)≤w(D)^(2l-alpha). $] <tensor>
] <tensorlemma>

#proof[ For $f≥0$ on $bb(F)_q^t$ let $norm(f)$ be the $L^(2l)$ norm, for uniform $xi$, of $hat(f)(xi)=sum_x f(x)e_q (xi dot x)$. The claim is $norm(w 1_D)≤w(D)^h$. We use induction on $t$, and $t=0$ is clear. This passage from one coordinate to many is that of #cited("DGIM")[Lemma 18; see also Proposition 21 and Remark 22], here with weights.

For $t≥1$ split off the last coordinate. Let $D_a={x':(x',a) in D}$, $f_a=w 1_(D_a)$ and $W_a=w(D_a)$. At the frequency $(xi',tau)$ the transform of $w 1_D$ is $sum_a omega_a e_q (tau a) hat(f)_a (xi')$. Expand its $2l$th power into $l$ factors and $l$ conjugate factors and average over $tau$. Only the terms with $a_1+dots+a_l=a'_1+dots+a'_l$ in $bb(F)_q$ remain. Average over $xi'$, apply Hölder to the $2l$ functions in each term, and use the induction hypothesis $norm(f_a)≤W_a^h$ to obtain
$ norm(w 1_D)^(2l)≤sum_(a_1+dots+a_l=a'_1+dots+a'_l) product_(i=1)^l omega_(a_i)W_(a_i)^h omega_(a'_i)W_(a'_i)^h
  =frac(1,q) sum_(zeta^q=1) abs(sum_a omega_a W_a^h zeta^a)^(2l). $
Let $W=sum_a omega_a W_a=w(D)$. If $W=0$, all terms vanish. Otherwise $u_a=omega_a W_a slash W$ is a probability vector and $omega_a W_a^h=omega_a^(1-h)u_a^h W^h$. By @scalarlemma the right side is at most $W^(2l h)$.]

== Two large sets with many compatible pairs
#lemma[
  Let $0 < gamma < 1$ and $N slash q < eta≤1$. There is a constant $C_0≥1$, depending only on $mu,q,eta,gamma$, with the following property. Let $t≥0$, let $V$ be an invertible $t times t$ matrix over $bb(F)_q$, and let $X,Y subset.eq bb(F)_q^t$ have positive mass. If
  $ sum_(x in X) sum_(y in Y) mu^(⊗ t)(x) mu^(⊗ t)(y) 1[y V x in cal(A)] > eta mu^(⊗ t)(X) mu^(⊗ t)(Y), $
  then $mu^(⊗ t)(X) mu^(⊗ t)(Y)≤C_0 p^((1-gamma)t)$.
] <weighted>

#proof[ Take $alpha=log q slash ((1+gamma)log(1 slash p))$, a corresponding $l$ from @scalarlemma, $lambda=(eta-N slash q) slash N$ and $C_0=lambda^(-4l^2 slash alpha)$. Let $x$ and $y$ be independent with the law $mu^(⊗ t)$ conditioned on $X$ and on $Y$. Expand the indicator of $cal(A)$ in the characters $z arrow.r.bar e_q (c z)$. Its constant coefficient is $N slash q$, and every other coefficient has modulus at most $N slash q$. Since $"Pr"(y V x in cal(A))>eta$, some $c≠0$ satisfies
$ abs(bb(E) e_q (c y V x))>lambda. $
Put $phi_X (xi)=bb(E) e_q (xi dot x)$ and $phi_Y (xi)=bb(E) e_q (y dot xi)$. Let $Z$ be the sum of $l$ independent copies of $y$ minus the sum of $l$ further copies. Then $|phi_Y (xi)|^(2l)=bb(E) e_q (Z dot xi)$. Jensen’s inequality gives
$ lambda^(2l)<bb(E)_x |phi_Y (c V x)|^(2l)=bb(E)_Z phi_X (c Z V)≤bb(E)_Z |phi_X (c Z V)|. $
Apply Jensen again. The map $z arrow.r.bar c z V$ is injective, and by Fourier inversion each atom of $Z$ is at most $q^(-t) sum_xi |phi_Y (xi)|^(2l)$. Hence
$ lambda^(4l^2)<bb(E)_Z |phi_X (c Z V)|^(2l)≤q^(-t) sum_xi |phi_Y (xi)|^(2l) sum_xi |phi_X (xi)|^(2l). $
Now $phi_X (xi)=w(X)^(-1) sum_(x in X)w(x)e_q (xi dot x)$. By @tensorlemma $sum_xi |phi_X (xi)|^(2l)≤q^t w(X)^(-alpha)$, and likewise for $Y$. So $w(X)w(Y)<q^(t slash alpha) C_0=p^(-(1+gamma)t)C_0$. Multiply by $p^(2t)$.]

== Counting by an invertible block
Fix an invertible $t times t$ block $U$. A row $y in bb(F)_q^t$ below it and a column $x in bb(F)_q^t$ to its right are compatible if $y U^(-1) x in cal(A)$. For a set $X subset.eq bb(F)_q^t$ of available columns let $X_y$ consist of those compatible with $y$. With $gamma,eta,q,C_0$ as in @weighted put $K=C_0 p^((1-gamma)t)$. We claim that for every $X$ and $j≥1$,
#eq[$ sum_y mu^(⊗ t)(y) mu^(⊗ t)(X_y)^j≤(K+eta^j) mu^(⊗ t)(X)^(j-1), $] <onerow>
with $0^0=1$. The left side vanishes if $X$ has mass zero. Otherwise let $Y$ consist of rows of positive mass for which $mu^(⊗ t)(X_y)>eta mu^(⊗ t)(X)$. If $Y$ is nonempty, @weighted with $V=U^(-1)$ bounds its mass by $K slash mu^(⊗ t)(X)$. On $Y$ use $X_y subset.eq X$. Elsewhere at most a fraction $eta$ of the mass of $X$ remains.

#lemma[
  Let $0 < gamma < 1$, $eta=p^(1 slash gamma)$ and $q>N slash eta$, and let $C_0$ be the constant of @weighted. For $0≤t≤n$ and $R=n-t$, the matrix over $bb(F)_q$ has rank exactly $t$ with probability at most
  $ binom(n,t)^2 (C_0+1)^R p^(n R-gamma t n). $
] <ranklemma>

#proof[ Rank $t$ guarantees an invertible $t times t$ block $U$. Fix one of its $binom(n,t)^2$ possible positions and move it to the upper left. Write $y_1,dots,y_R$ for the rows below it and $x_1,dots,x_R$ for the columns to its right. The rank is $t$ precisely when the opposite corner has entries $y_i U^(-1) x_j$.

Given the other blocks, this costs at most $p^(R^2)$ and requires every pair to be compatible. Given $U$ and the rows $y_i$, the columns $x_j$ are independent. Thus the probability for this position is bounded by $p^(R^2)$ times the maximum over invertible $U$ of
$ sum_(y_1,dots,y_R) product_i mu^(⊗ t)(y_i) mu^(⊗ t)(X_(y_1 dots y_R))^R, $
where $X_(y_1 dots y_R)$ is the set of $x$ with $y_i U^(-1) x in cal(A)$ for all $i$. Sum over $y_R$ first, by @onerow with $j=R$, then over $y_(R-1)$ with $j=R-1$, and so on. The sum is at most $product_(j=1)^R (K+eta^j)$.

If $j≥gamma t$, then $eta^j≤p^t$ and $K+eta^j≤(C_0+1)p^((1-gamma)t)$. The other factors are at most $C_0+1$. At least $R-gamma t$ indices are of the first kind, so the product is at most $(C_0+1)^R$ times
$ p^((1-gamma)t max(R-gamma t,0))≤p^(t R-gamma t n). $
Indeed $(1-gamma)t(R-gamma t)≥t R-gamma t(R+t)$ and $R+t=n$, while $t R-gamma t n<0$ if $R<gamma t$. Finally $R^2+t R=n R$.]

#proof(of: [@largeprop])[ Take $eta=p^(1 slash gamma)$ and a prime $q>N slash eta$ as above. Sum @ranklemma over $0≤t≤n-k$. There $R≥k$ and $t≤n$, so each term is at most $4^n (C_0+1)^n p^(n k-gamma n^2)$. There are at most $n+1$ terms. Take $C_1=4(C_0+1)$.]

The prime has to grow as $gamma$ decreases. The loss $gamma n^2$ is harmless only if $k$ is at least a fixed fraction of $n$. For smaller $k$ we count kernels instead.

#note[*An alternative using approximate duality.* Suppose $y V x$ is constant on a product of subsets of $X,Y$. The two difference spans are orthogonal under this pairing, so their dimensions sum to at most $t$. By @affine the product of the subset masses is at most $p^t$.

For fixed $eta$ take $q$ sufficiently large. Split each conditional law in @weighted into polynomially many classes by letter counts. By averaging, some pair of classes has conditional product mass at least inverse polynomial in $t$ and bias at least $lambda/2$, with $lambda$ as in the proof there. Within each class the law is uniform. Since $lambda/2≥2/(3q^(3/2))$, #cited("HMST")[Theorem 3.7] applied to $V x$ and $y$ gives subsets with constant pairing retaining a fraction $exp(-o(t))$ of the product mass. Thus the original product mass is at most $p^t exp(o(t))$, giving @weighted for any fixed $gamma>0$ after increasing $C_0$.

Now let $(k log n) slash n→infinity$. Put $L=sqrt((n slash k) log n)$. By the positive relative density in #cited("VWW")[preprint v2, Theorem 1.1] and the prime number theorem, we can specialize at a prime $q$ with $L≤log q≤2L$ keeping the letters distinct. Then $n slash k=o(L)$ and $q=n^(o(1))$. With $eta=q^(-1 slash 2)$ we have $lambda≥eta/(2N)$. For $t≥1$, apply #cited("Bla")[Theorem 1.2] directly to the two conditional laws, identifying $y$ with the character $x arrow.r.bar e_q (c y V x)$ for the nonzero $c$ above. Take the bias parameter $log_2 (2N slash eta)≤t log_2 q$ for large $q$. This gives a product with constant pairing at a loss of $O(q^C sqrt(t) log q)=o(n)$ in the logarithm of each mass, uniformly in $t≤n$. Hence $K=p^t exp(o(n))$ suffices, trivially also for $t=0$.

For $R=n-t≥k$ all but $O(t slash log q)=o(k)$ factors in the product in @ranklemma have $eta^j≤p^t$. The others cost at most $exp(o(n))$ each. Thus the product is at most $p^(t R) exp(o(n R))$. Including $p^(R^2)$ and the $binom(n,t)^2$ choices and summing over $R≥k$ gives $p^((1-o(1))n k)$, enough by @powers.]

= Small coranks: lifting and smoothing <small>

For smaller $k$ we prove @smallprop by counting kernels. Use any prime $q$ from @special and identify the letters with their images in $bb(Z)_q$. As in @noshort, write $D_J=bb(Z) slash q^J bb(Z)$, $e_J (z)=exp(2pi i z slash q^J)$ and $phi_J (z)=bb(E) e_J (xi z)$ for a letter $xi$ of law $mu$. Set $kappa=log_q (1 slash p)$, so $p=q^(-kappa)$ and $0 < kappa≤1$ since $p≥1 slash |cal(A)|≥1 slash q$. Put
$ Q(n,k)="Pr"("rank"_(bb(Q)_q) X≤n-k). $
Then $"Pr"(E_k)≤Q(n,k)$ by the remark after @special.

The scale changes from the fixed-corank argument. There we took $q^(J r)$ close to $exp(n H)$ and handled atypical rows separately. Now we take $q^(J k)$ close to $p^(-n)$. Every string of length $a$ has mass at most $p^a$, so no exceptional rows arise. This gives the base $p^k$, sufficient by @powers. The argument extends Sections 5 to 9 of _Beyond singularity_ to weights and the prime $q$ in place of $2$.

We first exclude sparse vectors in the right kernel. At the end of @sumsmall we use each such vector to delete one column.

#proposition[
  For all $0 < delta≤1 slash 8$ and $0 < tau≤1 slash 2$ there are $rho>0$ and $n_0$, depending only on $mu,q,delta,tau$, such that for all $n≥n_0$ and $1≤k≤rho n$ the following two conditions hold together with probability at most $p^((1-4delta)n k)$.
  + The rank of $X$ over $bb(Q)_q$ is at most $n-k$.
  + No nonzero vector over $bb(F)_q$ of weight at most $tau n$ lies in the right kernel of $X$ modulo $q$.
] <nosparse>

== Choice of the constants <constants>
We choose fresh constants for this proof. The three blocks have lengths $a,m,m$, the precision is $J$, and $j$ counts the independent masks used for smoothing. For the given $delta,tau$ put
$ beta=delta/8, quad m=floor(beta n), quad a=n-k-2m, quad J=floor((1-delta)kappa n/k), quad j=floor(kappa m/2), $
For the Fourier estimates choose two different letters $x_1,x_2$, whose difference is a unit. Set $sigma=2mu(x_1)mu(x_2)≤1 slash 2$ and $sigma'=8sigma slash q^2$. Take
$ theta=min{delta/2, delta log(1/p)}, quad e_0=theta/2, quad L=ceil(13/beta)+1, quad
  b_L=(1-sigma(1-cos(2pi/q^L)))^(1/2)<1, $
$ T=ceil((4q^(2L) L log q)/sigma'), quad C=1+ceil(88/(kappa beta)), quad A=C+1+ceil(44/(kappa beta)+2log_q (1/e_0)), $
$ rho=min{delta/4, delta kappa, tau/2, ((1-delta)kappa)/(L+1), (tau beta)/(32L log_2 q), (kappa beta)/(8C), (tau beta log(1/b_L))/(32A log q), 1/(2A T)}. $
Here $rho$ determines how large $k$ may be. Only $m,a,J,j$ depend on $n,k$. For all large $n$ and all $1≤k≤rho n$ we use the following nine bounds.

+ $beta n slash 2≤m≤beta n$, $j≥kappa beta n slash 4≥1$, $a≥1$, $k≤tau n slash 2$ and $k≤delta n slash 4$.
+ $q^(L k) 2^(-tau m slash 8)≤1 slash 2$. Indeed $L k log_2 q≤tau beta n slash 32$, while $tau m slash 8≥tau beta n slash 16$.
+ $J≥L$, $q^(J k)≤p^(-(1-delta)n)$ and $J k≤n$.
+ $q^(C k) slash g≥2q^j p^a$ for $1≤g≤q^(J k)$. Indeed $q^(C k) slash g≥p^((1-delta)n)$ and $q^j p^a≤p^(n-k-5m slash 2)$, and $delta n-k-5m slash 2≥7delta n slash 16$.
+ $e_0 q^(-C k)≥2q^j p^m$. Indeed $q^j p^m≤q^(-kappa m slash 2)$, where $kappa m slash 2≥kappa beta n slash 4$, and $C k≤kappa beta n slash 8$.
+ $q^(n k)((2q^(-C k))^j+(2e_0^(-3) q^((2C-2A)k))^j)≤q^(-20n k)$. By the choice of $C$ and $A$ both $C-1$ and $2A-2C-1-3log_q (1 slash e_0)$ are at least $88 slash (kappa beta)$. So both powers are at most $q^(-22n k)$, by $2≤q$ and the bound on $j$ in (1).
+ $b_L^(tau m slash 8)≤q^(-A k)$, by $m≥beta n slash 2$ and the seventh term of $rho$.
+ $q^(2A k T)(2q^(-L))^m≤q^(-11n)$. Indeed $2A k T≤n$, and $(L-1)m≥(L-1)(beta n-1)≥12n$ for large $n$.
+ $(1+theta)^n≤p^(-delta n)$, $q^(k^2)≤p^(-delta n k)$, $8n^k (J+1)^k≤p^(-delta n k)$ and $4n^k q^(-17n k)≤p^(n k)$. The first uses $theta≤delta log(1 slash p)$, the second $k≤delta kappa n$, the third $J≤n$, and the last $q^(-1)≤p$.

Bounds (1)–(3) control the layout and precision, (4)–(6) the smoothing, (7)–(8) the characters on subgroups, and (9) the final count.

== Lifting the kernel
#lemma[
  Let $M$ be a matrix over $bb(Z)_q$ with $n$ columns and rank at most $n-k$ over $bb(Q)_q$, where $1≤k≤n$. There are distinct positions $i_1,dots,i_k$ and an $n times k$ matrix $V$ over $D_J$ with $M V=0$ whose row $i_l$ is the unit vector $"e"_l$ for each $l$. If no nonzero vector over $bb(F)_q$ of weight at most $tau n$ lies in the kernel of $M$ modulo $q$, then $V z$ has weight greater than $tau n$ for every nonzero $z in D_J^k$.
] <liftlemma>

#proof[ Apply the construction in @normals with $r=k$ and reduce at $t=J$. It uses only the rank bound to obtain the pivot rows. For the weight conclusion take $W=tau n$ there. Multiplication by a power of $q$ reduces any nonzero $V z$ to a vector of order $q$ without enlarging its support.]

== Two estimates for random choices
The first estimate lets us choose a middle block that meets many supports at once.

#lemma[
  Let $cal(H)$ be a family of at most $Z$ subsets of a set of $n'≥m$ elements, each with at least $tau n' slash 2$ elements. A uniformly random subset $B$ of $m$ elements satisfies $|B inter H|≥tau m slash 8$ for all $H in cal(H)$, except with probability at most $Z 2^(-tau m slash 8)$.
] <blocklemma>

#proof[ Fix $H$ and let $W=|B without H|$. Take $B$ as the first $m$ elements of a random ordering and expand $2^W$ over the sets of positions among these $m$ at which the ordering misses $H$. A given set of $i$ positions all miss $H$ with probability at most $(1-tau slash 2)^i$. So $bb(E)2^W≤(2-tau slash 2)^m$. By Markov’s inequality $|B inter H|<tau m slash 8$, that is $W>m-tau m slash 8$, has probability at most $2^(tau m slash 8)(1-tau slash 4)^m≤2^(tau m slash 8)2^(-tau m slash 4)$.]

We record @mask in the notation used here.

#lemma[
  Let $G$ be a finite abelian group with $q^J G=0$, on which $bb(Z)_q$ acts through $D_J$. Let $nu$ be a measure on $cal(A)^d$ of mass at most one with every atom at most $M$. Let $E subset.eq G$ have at most $lambda|G|$ elements, let $i≥1$ be an integer and let $u>0$ satisfy $u≥2q^i M$. For $v$ uniform in $G^d$, the strings $xi in cal(A)^d$ with $sum_l xi_l v_l in E$ have total mass at least $u$ with probability at most $(2lambda slash u)^i$.
] <masklemma>

#proof[ Take $j=i$ in @mask. The density of the target $E$ is at most $lambda$.]

== Smoothing with the full product law
#lemma[
  Let $n$ be large and $1≤k≤rho n$, with the constants of @constants. Let $G$ be a finite abelian group with $q^J G=0$ and $g=|G|≤q^(J k)$. Split $n-k$ positions into blocks $B_1,B_2,B_3$ of sizes $a,m,m$. Let $v$ be uniform in $G^(n-k)$, and for fixed $v$ and independent letters $xi_i$ of law $mu$ put
  $ f(z)=g "Pr"_xi (sum_i xi_i v_i=z) quad (z in G). $
  With probability at most $q^(-20n k)$ over $v$ we have both $max_z f(z)>1+theta$ and
  $ product_(i in B_2) abs(bb(E) chi(xi_i v_i))≤q^(-A k) quad "for all characters " chi≠1 " of " G. $
] <smoothgeneral>

#proof[ Apply @smoothproof with $C k,A k$ in place of $C,A$. The full product law on $B_1$ gives $f_2=f$ and we take $w_1=p^a$, $w_3=p^m$. The thresholds for the two uses of @masklemma are exactly (4) and (5) of @constants. The character condition is the one above. Since $e_0=theta/2$, the bound is
$ g ((2q^(-C k))^j+(2e_0^(-3) q^((2C-2A)k))^j)≤q^(-20n k) $
by $g≤q^(J k)≤q^n≤q^(n k)$ and (6) of @constants.]

= Small coranks: graphs over subgroups <subgroups>

Increasing the precision by one multiplies the size of the parameter group by $q^k$. With $k$ growing, we can control the first crossing as in @precisions by using smaller steps. Work in $U=D_J^k$ and enlarge the subgroup of parameters by a factor $q$ at a time.

Fix a layout, consisting of distinct ordered pivot positions $i_1,dots,i_k$ and a middle block $B$ of $m$ other positions in ${1,dots,n}$. Throughout this section $n$ is large and $1≤k≤rho n$, with the constants of @constants. In particular $J≥L$.

For a subgroup $P$ of $U$ let $G_P="Hom"(P,D_J)$. Decomposing $P$ into cyclic groups gives $|G_P|=|P|$, and the elements $z in P$ index the distinct characters $w arrow.r.bar e_J (w(z))$ of $G_P$. Also $q^J G_P=0$, so we can use @smoothgeneral.

- A graph over $P$ is a family $v=(v_1,dots,v_n)$ in $G_P^n$ for which $v_(i_l)$ is the $l$th coordinate map of $U$ restricted to $P$. There are $|P|^(n-k)$ graphs.
- A row $xi in cal(A)^n$ annihilates $v$ if $sum_i xi_i v_i=0$ in $G_P$. Let $psi(v)$ be the probability of this for a random row. The rows of $X$ are independent, so $X$ annihilates $v$ with probability $psi(v)^n$.
- A graph $v$ is quiet if $product_(i in B)|phi_J (v_i (z))|≤q^(-A k)$ for all nonzero $z in P$.

A matrix $V$ over $D_J$ with the pivot rows of @liftlemma gives the graph $z arrow.r.bar (V z)_i$ over every $P$. If $M V=0$, then $M$ annihilates all these graphs.

== The first crossing
Let $v$ be a uniformly random graph over $P$. Its values at the nonpivot positions are independent and uniform in $G_P$. The pivot part of a random row only shifts the target, so $|P|psi(v)≤max f$ in the notation of @smoothgeneral with $G=G_P$ and $B_2=B$. The condition on the characters there says that $v$ is quiet. Hence at most $|P|^(n-k) q^(-20n k)$ quiet graphs over $P$ have $|P|psi(v)>1+theta$.

Let $cal(C)$ be the event that $X$ annihilates a quiet graph $v$ over some subgroup $P$ with
$ 1+theta < |P|psi(v)≤q(1+theta). $
Every subgroup of $U$ is generated by $k$ elements, so there are at most $|U|^k=q^(J k^2)≤q^(n k)$ of them. By the union bound
#eq[$ "Pr"(cal(C))≤sum_P |P|^(n-k) q^(-20n k) ((q(1+theta))/(|P|))^n≤q^(n k) q^(-20n k) q^(2n)≤q^(-17n k). $] <crossall>

#lemma[
  Let $M$ be a matrix with entries in $cal(A)$ for which $cal(C)$ does not hold. Let $M V=0$ with $V$ as in @liftlemma, for the pivots of the layout. If the graph $v$ of $V$ over $P$ is quiet, then $|P|psi(v)≤1+theta$.
] <nocross>

#proof[ Take a chain of subgroups from $0$ to $P$ in which each has index $q$ in the next. The graphs of $V$ over all of them are annihilated by $M$, and they are quiet because $P$ contains these subgroups. Over the trivial group the quantity $|P|psi$ is $1$. At each step $|P|$ grows by the factor $q$, and $psi$ does not increase, because a row that annihilates a graph annihilates its restriction. If the quantity exceeded $1+theta$ at the end, then at its first value above $1+theta$ it would be at most $q(1+theta)$, and $cal(C)$ would hold.]

== Phases
#lemma[
  For $x in D_J$ let $norm(x)$ be the distance from $(x_1-x_2)x slash q^J$ to the nearest integer, and put $U_0 (x)=1-sigma' norm(x)^2$. Then $0 < U_0≤1$, and the following hold.
  + $|phi_J (z)|^2≤U_0 (q z)$ for all $z in D_J$.
  + If $z≠0$ and $q^L z=0$, then $|phi_J (z)|≤b_L$.
  + If $J≥L$, then $sum_y U_0 (x+y)^T≤2$ for every $x in D_J$, where $y$ runs over the $q^L$ elements of $D_J$ killed by $q^L$.
] <phaselemma>

#proof[ Expand $|phi_J (z)|^2$ over pairs of letters and keep the two ordered pairs from $x_1,x_2$. With $s$ denoting $(x_1-x_2)z slash q^J$ this gives
$ |phi_J (z)|^2≤1-sigma(1-cos 2pi s). $
If $norm(z)$ is the distance from $s$ to the nearest integer, then $1-cos 2pi s=2sin^2 (pi s)≥8norm(z)^2$. Also $norm(q z)≤q norm(z)$. This proves the first claim, and $0 < U_0$ since $sigma' slash 4≤1 slash 4$.

If $z≠0$ and $q^L z=0$, then $s$ is modulo one a nonzero multiple of $q^(-L)$, because $x_1-x_2$ is a unit. So $cos 2pi s≤cos(2pi slash q^L)$, which is the second claim.

In the third claim the numbers $(x_1-x_2)(x+y) slash q^J$ are modulo one $q^L$ equally spaced points. At most one is closer than $q^(-L) slash 2$ to an integer. For the others $U_0≤1-sigma' q^(-2L) slash 4≤exp(-sigma' q^(-2L) slash 4)$, so by the choice of $T$ the sum is at most $1+q^L q^(-L)$.]

== A maximal subgroup and its witnesses
A smaller $P$ gives a weaker bound on row probabilities in @nocross. For a maximal quiet subgroup, each direction in which it falls short of $U$ will restrict the possible graphs.

For $V$ as in @liftlemma let
$ F(V)={z in U without {0}: product_(i in B)|phi_J ((V z)_i)|>q^(-A k)}. $
The graph of $V$ over $P$ is quiet exactly when $P$ is disjoint from $F(V)$. For an abelian group $P$ write $P[q^L]$ for the group of its elements killed by $q^L$. Since $J≥L$, $U[q^L]$ has $q^(L k)$ elements.

#lemma[
  Suppose that $F(V)$ contains no element of $U[q^L]$. Let $P$ be maximal by inclusion among the subgroups of $U$ that contain $U[q^L]$ and are disjoint from $F(V)$.
  + $P$ is a direct sum of $k$ cyclic groups of orders $q^(r_1),dots,q^(r_k)$ with $L≤r_l≤J$.
  + Let $u_1,dots,u_k$ be generators of the summands in any such decomposition, and $I={l:r_l<J}$. For each $l in I$ there are an integer $c_l$ prime to $q$ and an element $z_l in c_l u_l+q P$ with
  $ product_(i in B)U_0 ((V z_l)_i)>q^(-2A k). $
] <witness>

#proof[ The elements of $P$ killed by $q$ are those of $U$, so $P$ has exactly $k$ cyclic factors. The number $product_l q^(min(r_l,L))$ of elements of $P$ killed by $q^L$ is $q^(L k)$, so $r_l≥L$. Clearly $r_l≤J$.

Let $l in I$. Since $q^(J-1)u_l=0$, every coordinate of $u_l$ is divisible by $q$, and $u_l=q y$ for some $y in U$. If $y$ were in $P$, then $u_l$ would lie in $q P=⨁_i ⟨q u_i⟩$, which is false. So $P+⟨y⟩$ is strictly larger than $P$. By maximality it contains an element $w=c_l y+z'$ of $F(V)$ with $z' in P$. Here $c_l$ is prime to $q$, because $q y in P$ and $w in.not P$. Put $z_l=q w=c_l u_l+q z'$. By the first part of @phaselemma
$ product_(i in B)U_0 ((V z_l)_i)≥product_(i in B)|phi_J ((V w)_i)|^2>q^(-2A k). $]

#lemma[
  Let $P$ be a subgroup of $U$ with a decomposition as in @witness, $L≤r_l≤J$ and $I={l:r_l<J}$. For each $l in I$ let $z_l in c_l u_l+q P$ with $c_l$ prime to $q$. At most $|P|^(n-k) q^(-11n|I|)$ graphs $v$ over $P$ satisfy
  $ product_(i in B)U_0 (v_i (z_l))>q^(-2A k) quad "for all " l in I. $
] <fewgraphs>

#proof[ Let $H$ be the group of homomorphisms from $P$ to $D_J [q^L]$. Since $r_l≥L$ for all $l$, the values of such a homomorphism at $u_1,dots,u_k$ are arbitrary elements of $D_J [q^L]$. Write $z_l=c_l u_l+q sum_i e_(l i) u_i$ with integers $e_(l i)$. The matrix with entries $c_l 1[l=i]+q e_(l i)$ for $l,i in I$ is diagonal with unit entries modulo $q$, hence invertible modulo $q^L$. So $h arrow.r.bar (h(z_l))_(l in I)$ maps $H$ onto $D_J [q^L]^I$, and the uniform law to the uniform law.

Let $w$ be uniform in $G_P$. It has the same law as $w'+h$ with $w'$ uniform in $G_P$ and $h$ uniform in $H$, independent. Given $w'$, the values $w(z_l)$, $l in I$, are independent and uniform on the shifted grids $w'(z_l)+D_J [q^L]$. By the third part of @phaselemma
$ bb(E) product_(l in I)U_0 (w(z_l))^T≤(2q^(-L))^(|I|). $
In a uniformly random graph the $v_i$ with $i in B$ are $m$ independent copies of $w$. The claim is immediate for empty $I$. Otherwise, if the graph satisfies the stated inequalities, the product of all $U_0 (v_i (z_l))^T$ exceeds $q^(-2A k T|I|)$. By Markov’s inequality and (8) of @constants this has probability at most $(q^(2A k T)(2q^(-L))^m)^(|I|)≤q^(-11n|I|)$.]

= Small coranks: summing and deleting columns <sumsmall>

== Proof of the bound without sparse kernel vectors
We prove @nosparse. For large $n$ and $1≤k≤rho n$, let $cal(E)$ be the set of matrices over $cal(A)$ satisfying both conditions there.

For each $M in cal(E)$ choose pivots and $V_M$ by @liftlemma. Every $V_M z$ with $z≠0$ has weight greater than $tau n$.

*Choosing one block per pivot list.* Fix an ordered list $pi$ of pivots. Write $cal(E)_pi$ for the matrices assigned to it. For $M in cal(E)_pi$ and nonzero $z in U[q^L]$, at least $tau n-k≥tau(n-k) slash 2$ nonpivot entries of $V_M z$ are nonzero by (1) of @constants. There are fewer than $q^(L k)$ such $z$. By @blocklemma and (2) of @constants, a random block of $m$ nonpivot positions contains at least $tau m slash 8$ nonzero entries for every such $z$ simultaneously with probability at least $1 slash 2$.

Average over $M in cal(E)_pi$ with the weights of $X$. Some fixed block $B_pi$ works for a set $cal(G)_pi subset.eq cal(E)_pi$ with $"Pr"(cal(G)_pi)≥"Pr"(cal(E)_pi) slash 2$. Summing over at most $n^k$ pivot lists gives
#eq[$ "Pr"(cal(E))≤2n^k max_pi "Pr"(cal(G)_pi). $] <layouts>

*One layout.* Fix $pi$ and $B_pi$ and use @subgroups for this layout. Let $M in cal(G)_pi$, and suppose that $cal(C)$ does not hold for $M$. Write $V=V_M$.

Take $z≠0$ in $U[q^L]$. Each nonzero $(V z)_i$ is killed by $q^L$, so $|phi_J ((V z)_i)|≤b_L$ by @phaselemma. There are at least $tau m slash 8$ such positions in $B_pi$. By (7) of @constants the product is at most $q^(-A k)$. Thus $U[q^L]$ avoids $F(V)$.

Choose a maximal $P$ as in @witness. For each possible subgroup fix its decomposition in advance, so $I=I(P)$ depends only on $P$. The graph $v$ of $V$ over $P$ is quiet and annihilated by $M$. Hence $|P|psi(v)≤1+theta$ by @nocross. Moreover @witness supplies $z_l$, $l in I$, satisfying the inequalities of @fewgraphs.

This covers $cal(G)_pi without cal(C)$ by annihilation events for all such subgroups, witness families and graphs with $|P|psi(v)≤1+theta$. For $b=|I(P)|$ there are at most $|P|^b$ families. For each family @fewgraphs bounds the graph count, and each eligible graph is annihilated with probability at most $((1+theta) slash |P|)^n$. Thus
$ "Pr"(cal(G)_pi without cal(C))≤sum_P |P|^b |P|^(n-k) q^(-11n b)((1+theta)/(|P|))^n
  =(1+theta)^n sum_P |P|^(b-k) q^(-11n b). $

*The sum over subgroups.* Write $|P|=q^(J k-D)$ with $D=sum_l (J-r_l)≤b J$. Then
$ |P|^(b-k)=q^(-(J k-D)(k-b))≤q^(-J k^2+J k b+D k)≤q^(-J k^2+2J k b)≤q^(-J k^2+2n b), $
since $J k≤n$.

For a given $b$ there are at most $(J+1)^k q^(n b)$ possible $P$. Indeed $U slash P$ is a sum of $k$ cyclic groups, possibly trivial, of orders dividing $q^J$. This gives at most $(J+1)^k$ quotient types. For each type, $P$ is the kernel of a surjection from $U$ to a group of that type of order $q^D$. The images of $k$ generators give at most $q^(D k)≤q^(b J k)≤q^(n b)$ choices. Therefore
$ "Pr"(cal(G)_pi without cal(C))≤(1+theta)^n (J+1)^k q^(-J k^2) sum_(b=0)^k q^((1+2-11)n b)≤2(1+theta)^n (J+1)^k q^(-J k^2). $

*Conclusion.* By @layouts and @crossall
$ "Pr"(cal(E))≤2n^k (q^(-17n k)+2(1+theta)^n (J+1)^k q^(-J k^2)). $
Since $J>(1-delta)kappa n slash k-1$, we have $q^(-J k^2)≤p^((1-delta)n k) q^(k^2)$. By (9) of @constants the first part is at most $p^(n k) slash 2$ and the second at most $p^((1-delta)n k-3delta n k) slash 2$. The sum is at most $p^((1-4delta)n k)$. #h(1fr)$square$

== Sparse kernel vectors
Let $0 < tau≤1 slash 2$. Let $N_tau (n)$ be the number of nonzero vectors in $bb(F)_q^n$ of weight at most $tau n$. With $"Ent"(tau)=-tau log tau-(1-tau)log(1-tau)$ we have
#eq[$ N_tau (n)≤q^(tau n) sum_(i≤tau n) binom(n,i)≤exp(n("Ent"(tau)+tau log q)). $] <sparsecount>
Let $"Dense"_tau (n,k)$ be the probability in @nosparse.

#lemma[
  For $n≥2$ and $1≤k≤n$,
  $ Q(n,k)≤"Dense"_tau (n,k)+N_tau (n) p^n Q(n-1,k-1). $
] <deletelemma>

#proof[ If $"rank" X≤n-k$ over $bb(Q)_q$ and the second condition of @nosparse fails, then $X y=0$ modulo $q$ for some nonzero $y$ of weight at most $tau n$. Fix $y$ and a position $i$ with $y_i≠0$. Given the other columns, the congruence determines every entry of column $i$ modulo $q$, hence exactly, since distinct letters have distinct residues. This has probability at most $p^n$. Let $X^-$ be $X$ without column $i$ and without the last row. Its rank is at most that of $X$, so $"rank" X^-≤(n-1)-(k-1)$. This event depends only on the other columns and has probability $Q(n-1,k-1)$. Sum over $y$.]

#proof(of: [@smallprop])[ Given $0 < delta < 1 slash 8$, choose $tau$ with $"Ent"(tau)+tau log q≤delta log(1 slash p)$. By @sparsecount $N_tau (n)p^n≤p^((1-delta)n)$ for every $n$. Let $rho$ and $n_0$ be as in @nosparse, and put $rho_*=min{rho,delta}$. Let $n≥2n_0$ and $1≤k≤rho_* n$. Iterating @deletelemma with $Q(n',0)=1$ gives
$ Q(n,k)≤sum_(i=0)^(k-1) p^((1-delta)sum_(l<i)(n-l)) "Dense"_tau (n-i,k-i)+p^((1-delta)sum_(l<k)(n-l)). $
For $i<k$ we have $n-i≥n slash 2≥n_0$ and $(k-i) slash (n-i)≤k slash n≤rho$, so @nosparse bounds $"Dense"_tau (n-i,k-i)$ by $p^((1-4delta)(n-i)(k-i))$. For $0≤i≤k$
$ sum_(l=0)^(i-1)(n-l)+(n-i)(k-i)=n k-i k+i(i+1)/2≥n k-k^2≥(1-delta)n k. $
Hence $Q(n,k)≤(k+1)p^((1-4delta)(1-delta)n k)$. For large $n$ we have $k+1≤2^k≤p^(-delta n k)$, and the bound is at most $p^((1-6delta)n k)$. Since $"Pr"(E_k)≤Q(n,k)$, this proves the proposition, and with it @all.]


= All weights on a proper rectangle <patterns>

Return to fixed $k$. Why can we count the leading events for uniform laws on an $m times n$ rectangle with $m<n$? Losing $k$ dimensions on the row side forces at least $k+n-m$ relations among the columns. Even one extra relation gives the strict saving that @gap can lose at equal weights.

In the coin example of @intro we need both triples and disjoint pairs near equality. For general $k$ we allow several blocks of proportional rows together with zero rows.

Fix $k≥1$ and a finite set $A subset.eq bb(C)$ of at least two letters. Allow zero weights as in @varying, put $cal(R)={y slash x:x,y in A without {0}}$ and extend $mu$ by zero. Assume $max_x mu(x)≤1-eta$ for fixed $eta>0$. For rows of length $n$ and $1≤j≤k$ put
$ D_j (g)=sum_(x in A) mu(x) product_(i=1)^j mu(g_i x),
  quad W_j=sum_(g in cal(R)^j) D_j (g)^n, quad Z=p_0^n. $
A zero row costs $Z$ and accounts for one missing dimension. A block of $j+1$ rows accounts for $j$. With the least index as anchor, prescribe the other rows as its multiples by $g_1,dots,g_j$ in increasing index order. The block costs $D_j (g)^n$, and $W_j$ sums over all choices of multipliers.

For nonnegative integers $z,l_1,dots,l_k$, choose $z$ zero rows and $l_j$ disjoint blocks of size $j+1$ for each $j$, all on distinct rows. They use $v=z+sum_j (j+1)l_j$ indices. Summing pattern probabilities for total loss $k$ gives
$ B_k (m,n)=sum_(z+sum_j j l_j=k)
   frac((m)_v,z! product_(j=1)^k [((j+1)!)^(l_j) l_j !])
     Z^z product_(j=1)^k W_j^(l_j), $
where $(m)_v$ counts ordered choices of $v$ distinct indices and vanishes for $v>m$. The denominator forgets the order of the zero rows, the order within each block and the order among equal-sized blocks. Thus $B_k$ is the expected number of labelled patterns.

#block(breakable: false)[
#theorem[
  Let $X$ be $m times n$ with independent entries of law $mu$. For some $gamma>0$ the following hold uniformly in the law.
  + If $k<m<n$, the probability of rank at most $m-k$ and the probability of rank exactly $m-k$ are each
    $ B_k (m,n)+O(M_k^n exp(-gamma n)). $
  + If $m=n$, let $F_k$ denote the event that some minor of order $n-k$ vanishes. For either rank condition the probability of its intersection with $F_k$ is
    $ 2B_k (n,n)+O(M_k^n exp(-gamma n)). $
  The saving $gamma$, implied constants and cutoff for $n$ depend only on $A,k,eta$.
] <proper>
]

Since $B_k (m,n)≥M_k^n$, the relative error is also exponentially small. At rank $n-k$ the square formula leaves out precisely the case where every $n-k$ rows and every $n-k$ columns are independent. For fixed nonuniform weights @first covers the whole square. We treat the remaining case uniformly in @whole-squares.

*Examples.* The first two sums show how one block can split into several.
$ B_1=m Z+binom(m,2)W_1, $
$ B_2=binom(m,2) Z^2 + 3 binom(m,3) Z W_1 + binom(m,3) W_2 + 3 binom(m,4) W_1^2. $
In $B_2$ the terms count two zero rows, a zero row and a pair, a triple, and two pairs. For fair bits the coefficient of $2^(-n k)$ in $B_k$ is the Stirling number $S(m+1,m+1-k)$ of the second kind. Add a dummy zero row and put the zero rows in its block. For fair signs the coefficient is $2^k S(m,m-k)$ since each copy has two orientations. Take $A$ equal to the support in both identities.

For $k=1$ and fair signs, Kahn, Komlós and Szemerédi #cited("KKS")[Corollary 4(a)] obtained the dependence asymptotic for $m≤n-C$. Xie #cited("X")[Theorem 7] proves the rectangle tail formula with exponential saving for every $m<n$. The fair-bit formula follows by a rectangular version of Williamson’s construction #cited("Z")[#link("https://arxiv.org/pdf/math/9909177v1#page=18")[preprint v1, Proposition 11]]. Normalize the first row and column of an $(m+1) times (n+1)$ fair-sign matrix to ones by sign changes. Conditional on the original border, the interior still consists of independent fair signs. Subtract the first row from the others and divide the interior by $-2$. This gives an $m times n$ fair-bit matrix of rank one less than the original.

For fair signs the finer expansions in #cited("RR")[Theorems 1 and 2] imply the leading formulas on proper rectangles and squares for every fixed $k$. Take the cutoff $2^(-k)$, where only signed copies remain. Those expansions also allow a sufficiently small probability of zero and, conditional on a nonzero letter, probability $1/2+delta$ of a positive sign with $n delta^2$ bounded. See also #cited("RE")[Theorem A] for fixed dimension difference, with $k≥2$ on squares, and #cited("RG")[Theorem 1] for an exponential saving even at $k=1$ on fair-sign squares. Our proof uses none of these estimates.

For the biased coin of @intro with $m>=4$, the ratio of the last term of $B_2$ to the triple term is
$ frac(3(m-3),4) (25 slash 28)^n. $
At $m=20$ it is greater than one for $n=21$, but less than $0.00002$ for $n=120$. These compare expected numbers of patterns. We give no error estimate for conditional probabilities at those two sizes.

== Keeping the difference of dimensions <keep-difference>

For fixed weights the extra factor below is already present before the inequality in #link("https://raw.githubusercontent.com/nousance/finite-math-papers/83fee9609de563d31b524153c5dcd806ba80a210/docs/papers/finite.pdf#page=9")[version 1, (27)]. We retain it uniformly as the weights vary.

#lemma[
  Fix positive integers $r,K$ and $epsilon>0$. In @denselemma take dimensions $M times N$ with #box[$0<=M-N<=K$]. The bound under its two conditions can be replaced by
  $ exp(-(M-N+r)N(H-epsilon)). $
  The constants and the cutoff are uniform for the laws above. On a neighborhood of the uniform laws in this set, the same bound needs only the short-vector exclusion in the right kernel.
] <extra-rows>
#proof[
  In @noshort to @exceptional take the width $N$ as the size parameter. Choose $delta,theta$ with $(r+K)delta log |A|+2 log(1+theta)<epsilon/2$. Use @varying to fix $nu$, then take $nu R>10(r+K+2)$ and #box[$B=20(r+K+R+2)$] in @smoothlemma. Increasing the fixed $L$ and the short-vector cutoff accordingly, the events discarded in @precisions and @exceptional cost at most $q^(-5(r+K+1)N)$ each after summation. At the last precision retain the full factor from @exceptional. For $ell<R$ exceptional rows this is
  $ g^(N-r-ell) ((1+theta)/g)^(M-ell)
      <= g^(-(M-N+r))(1+theta)^(2N). $
  Since $log g=(1-delta)N H+O_r (log q)$, the loss in the exponent is at most $epsilon N/2+O(1)$, leaving room for the polynomial number of choices.

  With these choices, if $-log max_x mu(x)>=(1-delta/4)H$ then every string of positive probability is typical. This holds on a neighborhood of every uniform law in the specified set, since $H$ there is positive. The only use of the left short-vector exclusion was for the $ell$ exceptional rows. When $ell=0$ it drops out.
]

== Excluding the other causes <proper-proof>

#proof(of: [@proper])[
  First take $m=n-j$ with $j=0,1$, now using $j$ for the difference of dimensions. One prime from @special works for every law on $A$ and preserves the row patterns and their distinctions.

  *Equality in the mass bound.* By the proof of @mass, equality in @space forces each nonzero pivot form to copy one free coordinate up to a multiplier preserving the positive support and its weights. Indeed a form with two inputs has a nonconstant translation after all but one input are exposed, and only one translation can preserve the law. This argument includes uniform laws, for which several blocks and zero coordinates can occur together.

  Each multiplier belongs to $cal(R)$, so @special recovers the original pattern. On any bounded number of positions, every codimension-$k$ space outside the list therefore has mass at most $M_k exp(-c)$ for a common $c>0$, by finiteness over $bb(F)_q$ and compactness of the laws. We keep all listed spaces, even those of small mass on a reduced support.

  *Short relations.* Run @short until $d_S≥k$ on rows or $d_T≥k+j$ on columns, or neither side can grow. There are at most $2k+1$ steps on boundedly many positions. Use a common $W$ in @extra-rows for deficiencies and dimension differences up to $k+1$.

  If $d_S≥k$, the preceding bound leaves only the listed patterns up to the asserted error. The same holds for columns of a square. On an $(n-1) times n$ rectangle, reaching $k+1$ on columns costs at most $M_(k+1)^(n-1)$ per choice. This saves exponentially since $M_(k+1)≤(1-eta) M_k$ and the $M_i$ in use are bounded away from zero.

  *Both counts below target.* Form the residual matrix as in @short and @residual. Impose both systems of equations on disjoint strips, omitting their intersection. This costs at most
  $ M_(d_S)^(n-O(1)) M_(d_T)^(n-O(1)). $
  The unexposed entries are still independent before the specified translations. The two residual dimensions exceed the residual rank bound by
  $ a=k-d_S, quad b=k+j-d_T. $
  Both are positive. The deficiency in @extra-rows is $min(a,b)$ and the dimension difference is $abs(a-b)$. Together they give $max(a,b)$ in the exponent. The stopping rule supplies both short-vector exclusions as in @residual. Before the arbitrarily small loss in @extra-rows the total base is at most
  $ M_(d_S) M_(d_T) exp(-max(a,b) H). $
  For $j=1$ the weak form of @gap gives $M_(d_T) exp(-b H)≤M_(k+1)$. For $j=0$ with $d_S+d_T>0$, apply it at $k$ to the smaller supported dimension. The factor from the larger dimension is at most $1-eta$. Both savings are uniform and absorb a sufficiently small $epsilon$ and the polynomial number of choices.

  *A square with no short vector.* Only $j=d_S=d_T=0$ remains. Outside the neighborhood in @extra-rows the compact set of laws avoids uniform weights. There @gap at $d=0$ gives a common strict saving with sufficiently small error in @denselemma.

  Inside the neighborhood we need $F_k$. At rank $n-k$, a vanishing minor of that order implies dependence of its full rows or its full columns, since the intersection of row and column bases is invertible. At lower rank dependence is automatic. Transpose if necessary and retain the corresponding $n-k$ columns. The resulting $n times (n-k)$ matrix has deficiency at least one. A short right kernel vector modulo $q$ would extend by zeros to one for the full matrix.

  Apply the one-sided estimate of @extra-rows with $r=1$ and $M-N=k$. The exponent now counts $k+1$ dimensions. This saves exponentially since $exp(-k H)≤M_k$ and $H≥-log(1-eta)>0$. The choice of columns costs only a polynomial factor. Choose this one-sided estimate first, then the estimate for the complementary compact set. Use the larger support cutoff in the search.

  *Shorter rectangles.* For $m<n-1$, append independent rows to reach $n-1$. A deficiency of at least $k$ persists. If the original table contains no listed pattern, every pattern in the extension must use a new row. Expose all but one such row of that pattern. Its entries are prescribed, giving conditional probability at most $(1-eta)^n$ for the pattern. After summing over polynomially many choices, at least half the completions still lack a pattern for large $n$. Thus twice the bound for $n-1$ rows suffices.

  *Intersections.* Each pattern defines a codimension-$k$ space for one trial. Its zero coordinates, proportionality classes of nonzero coordinate functions and ratios recover its label, even after reduction. Two distinct patterns on one side thus cost at most $M_(k+1)^n$ together. For opposite sides omit the common rectangle to get $M_k^(2(n-2k))$. Both bounds save exponentially, uniformly.

  Every pattern forces the rank condition. In a square, even one of its relations forces $F_k$ for large $n$. Inclusion-exclusion gives the two tails. Subtract the next tail using the uniform rate at $k+1$ in @moving, padding to a square if necessary.
]

*Fixed nonuniform laws.* The proper rectangle formula already follows by padding from #link("https://raw.githubusercontent.com/nousance/finite-math-papers/83fee9609de563d31b524153c5dcd806ba80a210/docs/papers/finite.pdf#page=11")[version 1, §11]. By @mass we need only the patterns of @main. Start with $n-1$ rows and no such row pattern. Two distinct column patterns together cost at most $M_(k+1)^(n-1)$ per choice. Outside this exponentially smaller event at most one column pattern is present, and it survives one more row with probability at most $M_k<1$. Each new row pattern prescribes the last row, costing at most $p^n$. Thus a positive fraction of completions still lack both kinds of pattern. Since the deficiency persists, the square estimate applies. Append rows as above for shorter rectangles and subtract the next tail for exact rank. For real laws at $k=1$ one can likewise start from #cited("JSS2")[preprint v2, Corollary 1.3].

*Fixed uniform real alphabets.* Estimates in the proof of Hu, Song and Wu also give the tail in @proper at $k=1$. Take $r=n-1$ rows and $a$ letters. Suppose the rank is below $r$ with no zero rows and no two equal or opposite rows. Some $r-1$ columns span all columns. Following #cited("X")[p. 16], for each choice fix a unit normal using only the chosen columns.

If the normal is compressible in the sense of #cited("HSW")[p. 38], adjoining one omitted column gives a square with a compressible left null vector. Its column span is unchanged, so it still has none of the elementary row relations above. Subtract their union from the bound in #cited("HSW")[Lemma 5.1 at $t=0$]. This leaves $O(a^(-r) exp(-c r))$, since intersections cost $O(r^4 a^(-2r))$ by #cited("HSW")[p. 43]. For an incompressible normal, #cited("HSW")[(5.2) and pp. 42–43, with $D=2$] bounds the conditional probability that a fresh column annihilates it by $O(r^2 a^(-r))$ outside an exceptional event of probability at most $a^(-2r)$. Both omitted columns must do so. They are independent given the chosen columns alone. Summing over $binom(n,2)$ choices preserves exponential saving. The row extension, minor argument and intersection estimates above give the tail formula. For exact rank subtract the next tail using #cited("JSS")[Remark 1.2, p. 2] at $k=2$, padding to a square.

== Sampling a table with a prescribed loss <sampling-patterns>

We use the event mixture of Owen, Maximov and Chertkov #cited("OMC")[§2, (4)–(5)]. For total variation convergence in the case of Gaussian exceedances see #cited("ABL")[Corollary 5.2]. Here we must also bound the rank losses missed by all the patterns.

Let $E$ be either rank event in @proper, intersected with $F_k$ for a square. The following experiment samples the law given $E$ up to total variation distance $O(exp(-gamma' n))$ for some $gamma'>0$ with the same uniformity.

+ Use rows in a proper rectangle. In a square choose rows or columns by a fair coin. On that side choose a labelled pattern from $B_k$, weighting each by its probability under the product law.
+ Give the zero rows their required entries. In each block of size $j+1$ draw the anchor independently at each position with probabilities
  $ frac(mu(x) product_(i=1)^j mu(g_i x), D_j (g)). $
  Fill the other lines by multiplication. A label of zero mass is never chosen.
+ Draw the remaining entries independently from $mu$. For a column pattern transpose the result.

Indeed the experiment gives each table its original probability multiplied by the number of patterns it satisfies and divided by the expected number. Replacing this multiplicity by the indicator of $E$ costs $O(M_k^n exp(-gamma n))$ in total mass. Use the missing-event and intersection estimates in @proper-proof, and for exact rank the next-tail bound there. Both normalizing constants are at least $(1-o(1))M_k^n$. This proves the assertion. The experiment can occasionally produce a lower rank than requested.

= Squares at all weights <whole-squares>

#block(breakable: false)[
#theorem(main: true)[
  Fix $k≥1$, a finite alphabet $A subset.eq bb(C)$ and $eta>0$. Let $X$ be $n times n$ with i.i.d. entries of law $mu$ on $A$ and $max_x mu(x)≤1-eta$. The probabilities of rank at most and exactly #box[$n-k$] are both
  $ 2 B_k (n,n) + O(M_k^n exp(-gamma n)). $
  The saving $gamma>0$, implied constants and cutoff depend only on $A,k,eta$.
] <whole>
]

Since $B_k (n,n)≥M_k^n$, the relative error is exponentially small. The sampler in @sampling-patterns applies to both unrestricted events with exponentially small error in total variation. Indeed removing $F_k$ from the conditioning adds at most the conditional probability of its complement, bounded by comparing @proper with @whole.

For a law uniform on $a$ letters with $h$ multiplicative symmetries, a block of loss $j$ has probability $a^(-n j)$ for each of its $h^j$ symmetry labels. Every other multiplier choice loses exponentially by Hölder. Only $k$ disjoint pairs use $2k$ indices, giving the equivalent
$ frac(2 h^k n^(2k),2^k k!) a^(-n k). $
For every fixed $k≥1$ the same equivalent holds under the histogram conditioning of @histo, uniformly for bounded $z$. Dividing by the histogram probability costs only a polynomial, preserving the exponential savings. Given $k$ disjoint row pairs with fixed symmetry labels, each entry there is uniform. The histogram of the $2k$ rows sums $n$ independent bounded vectors, one per column. Each count has variance $O_k (n)$, giving deviations $o(n)$ in probability. Transpose for column pairs. The histogram ratio in the proof of @histo tends to one for these patterns and stays bounded for the others.

At $k=1$ the estimate for the full i.i.d. pattern sum in @whole sharpens the polynomial relative error of Hu, Song and Wu #cited("HSW")[Corollary 1.2] on fixed uniform real alphabets. For fair signs their proof combined with Xie already gives every fixed inverse power of $n$ as relative error in the full leading polynomial. Here is the deduction.

#note[Expose the first $n-1$ columns. Exclude equal or opposite pairs of rows or columns. Their overlap costs $O(n^4 4^(-n))$. Dependence of the exposed columns now costs $O(2^(-n)exp(-c n))$ by #cited("X")[Theorem 7 and Lemma 12]. Otherwise singularity requires an extra sign vertex in their span, an event of probability $O_A (n^(-A))$ for each $A>0$ by #cited("X")[Theorem 3 and Remark 4]. For a compressible normal, #cited("HSW")[Lemma 5.1] on the transpose leaves only $O(2^(-n)exp(-c n))$ after subtracting the row pairs. For an incompressible normal, outside an exception of probability $2^(-2n)$, the conditional probability that the last column lies in its hyperplane is $O(n^2 2^(-n))$ by #cited("HSW")[(5.2) and the proof of Theorem 1.1, pp. 42–43, with $D=2$]. Multiply by the extra-vertex bound, which depends only on the exposed columns.]

The border construction in @patterns gives the same precision for fair bits. For both laws this suffices for the histogram equivalent at $k=1$, since conditioning costs only a polynomial factor.

In a separate paper Irmatov #cited("I")[v1, (1.1) and Theorem 1.2] claims an exponentially small probability of an extra sign vertex. This would give an exponential saving in the argument above. Xie #cited("X")[p. 3] points out difficulties with the proof. The intermediate bound #cited("I")[#link("https://arxiv.org/pdf/2405.05082v1#page=7")[v1, Theorem 2.4, (2.18)]], used in (3.13) there, fails as stated.

Draw $r$ independent uniform rows from $lr({1}) times lr({±1})^r$. By #cited("I")[v1, (2.3), (2.9)–(2.12)], (2.18) bounds the probability of linear independence with an extra sign vertex in the span by $r^2 slash 2^(r-1)$. Fix the prefixes $(1,1,1),(1,-1,-1),(1,1,-1)$ of the first three rows $u,v,w$ respectively, at cost $2^(-6)$. The determinant of the three prefixes is $4$, so the rows are independent. Then $u+v-w$ starts with $(1,-1,1)$ and is a sign vertex with probability $(3 slash 4)^(r-2)$, since six of eight triples work at each remaining coordinate. In the span of $j$ independent rows the slice with first coordinate one has dimension $j-1$. Projection onto some $j-1$ coordinates is injective there, so the slice contains at most $2^(j-1)$ sign vertices. Thus the chance of losing independence later is at most $sum_(j=3)^(r-1)2^(j-1-r)<1/2$. If independence persists, $u+v-w$ differs from every row up to sign. The resulting lower bound $2^(-7)(3 slash 4)^(r-2)$ exceeds the bound in (2.18) by a factor $(3 slash 2)^r/(144 r^2)$, which tends to infinity. This contradicts (2.18) alone. It is consistent with Theorem 1.2 of #cited("I") and with the singularity equivalent in #cited("AIJI")[Theorem 6].

The two strips of fresh tests for $k≥2$ occur for signs with rare zeros and small bias in #cited("RG")[§10, proof of Lemma 8] and #cited("RR")[§6, proof of Theorem 2]. At $k=1$ a bound on the mass of a hyperplane alone would count its $n-1$ defining rows. We adapt the denominator argument of #cited("RG")[Lemmas 17–18] and #cited("RE")[Theorem 3 and proof of Lemma 7]. In a number field we must control all embeddings at the same deleted position.

== Two tests on a taller rectangle <whole-finish>

Keep $A,X$ for the images under @special. Evaluation at integers puts the letters in a number field $K subset.eq bb(Q)_q$. Take ranks over $K$, using any complex embedding in @proper-proof. A nonzero kernel vector over $bb(F)_q$ is short if its weight is at most $W$.

For fixed $epsilon>0$ use @extra-rows near the uniform laws with a common $W$ for the finitely many dimension differences and deficiencies below.

*Two copies of a strip.* Draw an $m times N$ i.i.d. table $Y$. At rank $r$ let $f(Y)$ be the probability that appending $t$ fresh rows preserves rank and leaves no short right kernel vector. Set $f=0$ at other ranks. Then
$ bb(E)[f(Y)^2] ≤ exp(-(m+2t-r) N(H-epsilon)) $
for fixed integers $d,J≥1$, $N-r=d$, $0≤m+2t-N≤J$ and all sufficiently large $N$. Here $W$, the neighborhood of the uniform laws and the size cutoff may depend on $d,J,epsilon$ as well as the alphabet and $eta$. Indeed two independent passing strips lie in the same row span. Stacking both under $Y$ preserves the absence of short right kernel vectors, so the one-sided bound in @extra-rows applies.

*A collision after seeing the square.* Put $P=exp(-2n(H-epsilon))$. For $L≥1$, suppose $X$ has no short right kernel vector but has a nonzero right normal $x$ over $K$ taking at most $L$ scalar products on $A^n$. This costs at most $L P$. Indeed choose $x$ given $X$. Independent fresh rows $y,z$ satisfy $y dot x=z dot x$ with probability at least $1 slash L$ by Cauchy–Schwarz. Then appending $y-z$ preserves $x$ and creates no short right kernel vector. For fixed $z$, rank below $n$ and this exclusion together cost at most $P$ over $X,y$ by @extra-rows with one translated row. Average over $z$.

Only $k=1$ needs the next lemmas. Write $D=[K:bb(Q)]$ and $cal(O)$ for the ring of integers. For the denominator test alone, scale the letters into $cal(O)$ by a fixed positive integer. For an $m times (m+1)$ matrix $T$ of full row rank the additive cokernel has exponent
$ E_T=min{h in bb(Z)_(>0):h cal(O)^m subset.eq T cal(O)^(m+1)}. $

#lemma[
  For each embedding of $K$ in $bb(C)$, except with probability $exp(-Omega(n))$, every nonzero left normal of the first $n-1$ columns of $X$ has fewer than $n/(2D)$ coordinates smaller in modulus than $b/sqrt(n)$ times its Euclidean norm, for a fixed $b>0$. This holds uniformly over the stated laws.
] <whole-second>

#lemma[
  Fix a number field $K$, a finite alphabet $A subset.eq cal(O)$ and $kappa,eta>0$. Let $T$ be $m times (m+1)$ with i.i.d. entries of law $mu$ on $A$, allowing zero weights. If $max_x mu(x)≤1-eta$, then
  $ "Pr"("rank"_K T=m, E_T≥exp(kappa m))≤exp(-c m) $
  for all sufficiently large $m$. The constant $c>0$ and cutoff depend only on $K,A,kappa,eta$.
] <whole-count>

For fair signs Xie #cited("X")[Lemma 7 and (43)] bounds a denominator by the order $tau$ of the integral cokernel of an $N times (N+1)$ fair-bit matrix $B$. His border operations, transposed, reduce an $(N+1) times (N+2)$ fair-sign matrix $T$ to $"diag"(1,-2B)$ over $bb(Z)$. On full rank $E_T=2E_B≤2 tau$ by Smith normal form. His Proposition 2 bounds $tau$ at each exponential threshold with polynomially small failure probability.

For each prime $l$ take its least power reaching $exp(b N)$, $b>0$ fixed. By #cited("X")[(30), (32)], using Maples #cited("M")[Theorem 1.2], the probability that $tau$ is finite and divisible by this power is at most $2 exp(-b N)+C exp(-c N)$. Summing over $l≤exp(a N)$ still saves exponentially for $0<a<min(b,c)$. A product of $s$ such prime parts reaching $exp(s b N)$ requires one of these events. We need all primes together.

For balanced entries in $cal(O)$, Yan #cited("Yan")[Definition 1.2 and Theorem 1.3] gives local cokernel limits at finitely many fixed primes. Lvov #cited("Lvov")[Theorem 1.1] gives exponential convergence over a fixed finite local ring when no translate of a proper ideal or subring contains the support of the fixed law.

#proof(of: [@whole])[
  Apply @proper on $F_k$ in the original matrix. Outside $F_k$ no listed pattern occurs for $n-k≥2$. Specialization preserves patterns and can only lower rank. As in @proper-proof the specialized tail off the patterns already saves exponentially if an $(n-k)$-minor vanishes or either kernel has a short vector. Indeed with the enlarged cutoff a short vector forces a terminal case or $d_S+d_T>0$. Outside any neighborhood of uniform laws use @gap as there. Near each uniform law it remains to bound the event $E$ of rank $n-k$ with all such minors nonzero and neither kernel admitting a short vector.

  Put $H_*=-log(1-eta)≤H$. Recall $exp(-k H)≤M_k$ by the weak form of @gap.

  *At $k≥2$* take $1≤t<k$, $N=m=n-t$, $r=n-k$. Let $Y$ be the leading $N$-square. On $E$ it has rank $r$. The strip below it must pass the first test, since a short relation among the first $N$ columns would extend by zeros. So must the transposed strip on the right for $Y^top$. Ignore the corner. Conditional independence, transposition symmetry and Cauchy–Schwarz give
  $ "Pr"(E)≤bb(E)[f(Y) f(Y^top)] ≤ bb(E)[f(Y)^2] ≤ exp(-(k+t)(n-t)(H-epsilon)). $
  Already $t=1$ suffices for $epsilon<H_* slash (k+1)$. At $t=k-1$ the factor in the exponent is $2k-1$.

  *At $k=1$* delete a fixed row to obtain $Y$, necessarily of rank $n-1$ on $E$. For any event $R$ on $Y$,
  $ "Pr"(E inter R)≤bb(E)[1_R f(Y)] ≤ sqrt("Pr"(R) P), $
  by the first test with $m=r=n-1$, $N=n$ and $t=1$. The same holds for a deleted column by transposition.

  Fix $0<kappa<H_* slash (3D)$. For deletion of the last column take $R$ to be failure of @whole-second in any embedding. For each row deletion take $R$ to be full rank of the remaining integral table $T$ with $E_T≥exp(kappa(n-1))$. The two lemmas give a common $c'>0$ with $sqrt("Pr"(R))≤exp(-c' n)$ before we choose $epsilon$. Thus all these exceptions together on $E$ cost at most $(n+1) exp(-c' n) sqrt(P)$.

  Otherwise take a nonzero left normal $x$ of $X$ over $K$. By @whole-second the $D$ embeddings together exclude fewer than $n/2$ indices. Choose a remaining $i$. For every embedding $sigma$ and every $j$,
  $ abs(sigma(x_i))≥b norm(sigma(x))/sqrt(n), quad abs(sigma(x_j/x_i))≤sqrt(n)/b. $
  Delete the integral row $w$ at $i$. For each retained index $j$ take $u_j in cal(O)^n$ with $T u_j=E_T "e"_j$. Since $w$ has coefficients $-x_j/x_i$ in the retained rows, $w u_j=-E_T x_j/x_i$. Thus $E_T x/x_i$ is integral.

  Its scalar products on the integral alphabet cube have modulus at most $C n^(3/2) exp(kappa n)$ in every embedding. The fixed inverse embedding matrix of an integral basis gives the same bound up to a constant for each of the $D$ integer coordinates. Hence there are at most $L=exp(D kappa n+O(log n))$ values. Rescaling the letters or the normal preserves this number.

  Apply the collision test to $X^top$ even though the deletion used $X$. The cost is at most $L P≤ exp(-n H) exp(-(H_*-2epsilon-D kappa)n+O(log n))$. Now take $epsilon<min(c'/2,H_* slash 4)$ and fix the neighborhood and $W$ in @extra-rows. Both bounds save exponentially relative to $M_1^n$. Outside $F_k$ the two rank events agree.
]

== One deletion in all embeddings <whole-graphs>

#proof(of: [@whole-second])[
  Fix an embedding, transpose the first $n-1$ columns and center the entries to obtain $M$. Except with exponentially small probability $norm(M)_"op"≤C sqrt(n)$, by the bounded-variable tail bound on bilinear forms over two $1/4$-nets of size at most $9^(2n)$ each. Hence a unit normal satisfies $M x=z bold(1)$ with $|z|≤2C$. Put $alpha=1/(2D)$. We exclude such $x$ within distance $b$ of a vector on at most $(1-alpha)n$ coordinates.

  For fixed $x,z$ test $norm(M x-z bold(1))≤C' t sqrt(n)$ with $C'$ a sufficiently large multiple of $C+1$. For one row $U$ the difference of two independent copies of $U x$ has second moment bounded below and fourth moment bounded above, by independence and $sum |x_i|^2=1$. By Cauchy–Schwarz it exceeds some fixed radius in modulus with uniformly positive probability. Thus disks of half that radius have mass bounded away from one. For sufficiently small fixed $t=t_0$, the test costs $exp(-Omega(n))$ by the lower tail for the number of rows missing this disk around $z$.

  For smaller fixed $t$, omit the $l$ largest coordinates of $x$ and call the rest the tail. Suppose the real projections of the tail entries along every unit direction in a fixed $j$-dimensional real subspace of $bb(C)$ have Euclidean norm at least $a$, where $j=1,2$ and $0<a≤1$. For sufficiently large fixed $l$ the test costs at most
  $ (C_1 t/a)^(j(n-1)). $
  Indeed rotate the output to make the difference of the two heaviest letters real. Both masses and the separation are bounded below. On projection to this subspace, the tail sum has covariance at least $c a^2 I$ by the two cross terms for these letters. To bound the expectation of $g(y)=exp(-norm(y)^2/t^2)$, replace the projected tail summands one by one by centered independent Gaussians of matching covariance. At any shift, the change in expectation is at most
  $ C_2 t^(-3) sum_(i " in tail") abs(x_i)^3 ≤ C_2 t^(-3)/sqrt(l) $
  by Taylor expansion through second order and the third derivative bound $O(t^(-3))$, since each third absolute moment is $O(abs(x_i)^3)$. The resulting Gaussian has density at most $(C_3/a)^j$. Integrating $g$ therefore gives $bb(E) exp(-abs(U x-z)^2/t^2)≤(C_4 t/a)^j$ for large $l$, conditioning on omitted entries and using that projection can only shorten distances. Use Markov’s inequality on the product over rows. Compare the Fourier approach for real variables in #cited("FJZ")[preprint, Theorems 1.15 and 3.2 for positive radii].

  Use nets of mesh $O(t)$ with one representative from each class per ball it meets. Take $C'$ large enough that the operator norm bound transfers exact equality to the test. Covering $z$, the $l$ largest coordinates and a phase costs only $exp(o(n))$.

  + For tail norm at most $t_0$ this suffices with $t=t_0$.
  + Otherwise if the tail projects to norm at most $t_1$ on some line, rotate the perpendicular line to the real axis. This puts the tail within $t_1$ of real coordinates. Take $b≤t_1$. Covering the supports and real unit balls costs at most $2^n (C_5/t_1)^((1-alpha)n)$ by volume comparison. Use $t=t_1$, $j=1$, $a=t_0/sqrt(2)$ along a direction of maximal projected norm.
  + For the rest take $t=t_2<t_1$, $b≤t_2$. Complex balls cost $2^n (C_5/t_2)^(2(1-alpha)n)$. Use $j=2$, $a=t_1$.

  Choose $t_1$ and then $t_2$ small for exponential savings, then $l$ large. Discarding $alpha n$ or more coordinates below $b/sqrt(n)$ would give an excluded approximation.
]

== Modular relations over a number field <whole-moment>

For @whole-count fix a reference law $nu$ with $max_x nu(x)≤1-eta$. Call its support $B$ the common letters. Fix $0<b<min_(x in B) nu(x)$ and a nonzero difference $d$ of common letters. Through @whole-crossing we require only $mu(x)≥b$ on $B$. We choose an upper bound on $mu(A without B)$ last, in @whole-exceptions.

At a prime ideal $frak(p)$ above $l$, normalize the valuation so a uniformizer has value one, and write $f$ for the valuation of $l$, its ramification index. Over the local discrete valuation ring diagonalize $T$ by pivoting each time on an entry of least valuation. If $T$ has full row rank and $a$ is the largest diagonal valuation, the exponent of $l$ in $E_T$ is the maximum of $ceil(a/f)$ over these primes. Indeed membership in the column module is local by ideal factorization of the annihilator of each class. The row operation giving the last pivot gives a primitive left relation modulo $frak(p)^s$ for $1≤s≤a$, meaning one coefficient is a unit. Relations at distinct rational primes combine by the Chinese remainder theorem.

Call primes dividing the norm of $d$ or ramified in $K$ exceptional. This finite list stays fixed even when we choose a different common difference at each exceptional ideal. First take one prime ideal over each of several distinct nonexceptional primes $l$, raised to positive powers $s_l$. The product $R$ of the local quotients has additive exponent $Q=product_l l^(s_l)$. Later take a single exceptional prime ideal power. In either case $R$ is a quotient of $cal(O) slash Q cal(O)$, so $|R|≤Q^D$ and additive subgroups need at most $D$ generators. A row $v in R^m$ is primitive if primitive in each factor.

For an independent column $Y$ put $P(v)="Pr"(v Y=0 " in " R)$. We need the following two bounds on relations $v T=0$. They hold also for width $m$.

#block(breakable: false)[
#lemma[
  With probability at least $1-exp(-Omega(m))$ the following hold on full row rank simultaneously for all primitive relations at nonexceptional moduli. Write $H=⟨v_i⟩$ for the additive subgroup generated by the entries.
  + $P(v)≤max{frac(2,|H|),exp(-c_0 m)}$ for a constant $c_0>0$.
  + For $Q≤exp(c_0 m/(2D))$, every nontrivial character $chi$ of $H$ satisfies
    $ sum_i norm(chi(v_i))^2 ≥ sigma m $
    for some $sigma>0$. Here characters have values in $bb(R) slash bb(Z)$ and the norm is distance to zero. In this range, for every $a,z in R$,
    $ "Pr"_Y (a v Y=z)≤frac(1+m^(-2),|a H|). $
] <whole-fourier>
]

*Comparison with a sparse sum.* An additive subgroup in $R$ need not be an ideal. In $bb(Z)[i]$ modulo $3$, a sum of fair bits with coefficients all one stays in three of the nine residues. The comparison and random triangular array below extend #cited("RE")[§4, proof of Lemma 4] and apply also at a single exceptional prime.

#block(width: 100%, breakable: false)[
Put $J=⟨d v_i⟩$, $s(chi)=sum_i norm(chi(d v_i))^2$. Fourier inversion gives
$ P=P(v) ≤ |J|^(-1) sum_(chi in hat(J)) exp(-c s(chi)). $
]
Indeed the two common letters give $c=8 b^2$ as in @phase. Restriction of uniform characters to $J$ preserves uniformity since every character extends to a finite abelian overgroup, by adjoining one generator at a time and solving the resulting multiple equation in $bb(R) slash bb(Z)$.

Take independent $epsilon_i$ with masses $beta/4$ at each sign and otherwise zero. Write $L(v)="Pr"(sum_i epsilon_i v_i=0)$. Its Fourier factors $1-beta sin^2 (pi x)$ are positive and at least $exp(-2 beta pi^2 norm(x)^2)$ for small $beta$. Thus the largest atom is at zero and
$ |J|^(-1) sum_chi exp(-2 beta pi^2 s(chi))≤L(d v)≤C L(v), $
since multiplication by $d$ has kernel size at most $C=abs(N_(K slash bb(Q)) (d))$. Indeed its kernel and cokernel have the same size and the latter is a quotient of $cal(O) slash d cal(O)$.

For a sufficiently small fixed $beta$, either $L(v)≥4P$ or there is a subgroup $J_0≤J$ with
$ P |J_0|≤2, quad d v_i in J_0 " except at a bounded number of positions". $
To see this in the second case, take $S={chi:s(chi)≤R_0}$ with $R_0$ a large constant. Outside $S$ the first Fourier bound contributes at most $exp(-c R_0/2)4 C P≤P/2$ if $2 beta pi^2<c/2$. Thus $|S|≥frac(P |J|,2)$. Fix $k_0$ with $floor(k_0 slash 3)>16 C$. On the $k_0$-fold sumset $s≤k_0^2 R_0$ by the triangle inequality. Choose $beta$ so small that each auxiliary exponential there is at least $1/2$. Then $|k_0 S|≤8 C P |J|≤16 C |S|$. Hence $k_0 S$ is a subgroup. Indeed until stabilization each three additions increase the size by at least $|S|$. If $x in (j+2) S without (j+1) S$, then $x+S$ and $j S$ are disjoint subsets of $(j+3) S$, since $S$ is symmetric. Stabilization gives the subgroup generated by $S$. Take $J_0$ to be its annihilator in $J$. Each position outside $J_0$ contributes at least $1/(2 pi^2)$ to the mean of $s$ on the subgroup by character orthogonality, proving the claim.

*Large auxiliary mass.* At nonexceptional moduli $|H|=|J|≥Q$ by primitivity and invertibility of $d$. If the first bound of @whole-fourier fails, take a violation minimal under divisibility of moduli. We exclude $L(v)≥4P$ for such witnesses up to exponentially small probability.

Reveal the auxiliary sum in index order. Its successive zero probabilities $L_i$ decrease from $L_0=1$ to $L_m=L(v)$ by Fourier positivity. Mark $i$ free when $L_i<(1-beta/4)L_(i-1)$. Since $exp(-c_0 m)<L_m≤(1-beta/4)^r$, their number satisfies $r≤tau m$ with $tau=c_0/(-log(1-beta/4))$. The first nonzero coefficient is free. At each nonfree index
$ "Pr"(sum_(j<i) epsilon_j v_j=v_i)
   = frac(L_i-(1-beta/2)L_(i-1),beta/2)≥L_(i-1)/2≥2P. $
Fix the free set. Given $T$ choose one such witness when possible. Independently draw an $m times r$ integer matrix $Z$ with identity rows on the free set. At every other index use a fresh auxiliary combination of earlier rows. The chance of representing the witness as $v=g Z^top$ with $g$ its free entries is at least $(2P)^(m-r)$ by the preceding bound. Give a successful representation weight $(2P)^(r-m)$, and zero otherwise. Its expected weight bounds the witness probability from above.

To bound the expectation fix $Z$. Remove one prime ideal factor with its entire power, leaving a ring $R'$ of exponent $Q'$. A prime on a symbol denotes projection. By minimality,
$ P(v')≤frac(2,|J'|), quad Q'≤|J'|≤2 exp(c_0 m), $
since $P(v')≥P$ and $d$ is a unit. The empty product has one element.

Choose $r$ columns $I$ of $Z^top T$ minimizing the valuation at the removed prime of a nonzero determinant. Full rank and the identity rows ensure existence. Every other column belongs to their span modulo the removed power by Cramer’s rule. This power divides the determinant by the adjugate identity since $g$ is primitive. The sum of absolute values in each column of $Z$ is at most $2^m$ by induction. Thus the determinant norm is at most $exp(O(m^2))$ by Hadamard’s inequality in every embedding, leaving $O(m^2)$ candidate prime ideal powers once $I$ is exposed.

Union first over fixed $I,R',J'$. For each $Q'$ there are at most $(Q')^(log_2 D)$ rings (at most $D$ choices per prime) and $|R'|^D$ subgroups per ring, hence $exp(O(c_0 m)+O(1))$ pairs in all. At most $|J'|^r$ tuples $g'$ have $d g'_i in J'$ for all $i$. For each with $P(g' Z^top)≤2 slash |J'|$ the tests on $I$ cost at most $(2 slash |J'|)^r$, giving $2^r$ in total.

For each candidate removed power use only $I$ to choose an extension $tilde(g)$ of $g'$ killing the exposed columns of $Z^top T$ with least positive $P_* = P(tilde(g) Z^top)$. Skip impossible choices. Any witness with these data has weight at most $(2P_*)^(r-m)$ since $P≥P_*$. When such a witness exists and $I$ spans at the removed power, $tilde(g)$ kills the remaining columns by this span and the common projection $g'$ elsewhere. Keep only the tests on $m-r$ other columns. Conditional on the columns in $I$ these are independent, so the contribution is at most
$ (2P_*)^(r-m) P_*^(m-r)=2^(r-m). $
Thus for either width the total probability is at most
$ m^(O(1)) exp(O(c_0 m)) sum_(r≤tau m) binom(m,r) binom(m+1,r) 2^(2r-m). $
For $tau<1/2$ the sum is at most $exp(m(2 "Ent"(tau)+(2 tau-1) log 2)+O(1))$ by @sparsecount. The coefficient of $m$ tends to $-log 2$ as $c_0$ decreases to zero with $beta$ fixed. For a single prime ideal power, even exceptional, take $R'$ trivial. This excludes all primitive relations with $P>exp(-c_0 m)$ and $L(v)≥4P$, without minimality or any bound on the power.

*Small auxiliary mass.* Outside exponentially small probability, full rank excludes nonzero relations on bounded support at nonexceptional moduli. Pass to a nonzero component and divide out its common uniformizer power to obtain a primitive relation. Its modulus divides any nonzero maximal minor on the supported rows. One exists and has bounded norm. This leaves polynomially many choices and a unit position costs at most $1-b$ per column.

Thus if $L(v)<4P$ for the minimal witness, $J_0$ has exponent $Q$. Otherwise multiplying $v$ by that exponent gives a nonzero relation on bounded support, since $d$ is a unit. Hence $Q≤|J_0|≤2 exp(c_0 m)$.

We now treat two cases together. For a minimal violation with $L(v)<4P$ take the proper subgroup $J_0$ just found. For a relation satisfying the first bound with $Q≤exp(c_0 m/(2D))$ take $J_0=J$. In both cases $P |J_0|≤2$ and $Q≤2 exp(c_0 m)$, since in the latter case $|J|≤Q^D≤exp(c_0 m/2)$.

We record first a count valid for any $J_0$ obtained above, also at a single exceptional power with $Q≤exp(c_0 m)$. Outside exponentially small probability every character of $J_0$ of order greater than a large fixed integer $R_1$ satisfies
$ sum_(i:d v_i in J_0) norm(chi(d v_i))^2≥sigma_0 m $
for a small fixed $sigma_0>0$. Indeed for a fixed character of order $r>R_1$ and uniform $w in J_0$,
$ bb(E) exp(-norm(chi(w))^2/sigma_0)≤1/r+C' sqrt(sigma_0) $
by the grid estimate of @exceptional. Off the bounded exceptional set of indices, apply Markov’s inequality to the product of these exponentials on independent uniform elements of $J_0$. This gives at most
$ exp(m) (C |J_0| (1/R_1+C' sqrt(sigma_0)))^(m-O(1)) $
candidate strings, allowing the bounded kernel of multiplication by $d$. Multiply by $(frac(2,|J_0|))^m$ for their annihilation tests. Choose $R_1$ large, then $sigma_0>0$ small so that $2 exp(1) C(1/R_1+C' sqrt(sigma_0))<1/2$. This leaves a bound $O(2^(-m))$ before counting the ring, subgroups, character, exceptional positions and entries. These cost at most $m^(O(1)) exp(O(c_0 m))$ since $Q≤2 exp(c_0 m)$ and only boundedly many elements of $R$ specify the subgroups and exceptional entries.

#block(width: 100%, breakable: false)[
*Low orders.* Put $M=(R_1)!$. Among the positions with $d v_i in J_0$ keep those in classes modulo $M J_0$ occurring at least $xi m$ times. There are at most $M^D$ classes. Take $0<lambda=M^D xi<min(2 sigma_0,1/2)$. Let $J_1$ be generated by the retained $d v_i$. Each nontrivial character of $J_1$ has sum of squared distances at least $sigma_1 m$ there, with $sigma_1=min{sigma_0/2,xi/R_1^2}$. Extend it to $J_0$. Above order $R_1$ we lost at most $lambda m/4$ from the previous bound. At lower order the extension kills $M J_0$, so an entire retained class contributes distances at least $1/R_1$. Also $M J_0 subset.eq J_1$, since every character of $J_0$ trivial on $J_1$ has order at most $R_1$.
]

*Images of the subgroup.* For $a in R$ put $G=a J_1$. Set $delta=1-b^2$ if some $a d v_i$ lies outside $G$ and $delta=1$ otherwise. Fourier inversion on $R$ gives
$ sup_z "Pr"_Y (a v Y=z)≤frac(delta+M^D exp(-c sigma_1 m)+|G| exp(-c sigma_0 m/2),|G|). $
Indeed characters trivial on $G$ have fraction $frac(1,|G|)$. Among them the mean squared modulus at an outside position is at most $1-2b^2$ by orthogonality on the quotient. Each nontrivial restriction to $G$ pulls back to a character of the same order on $J_1$ under multiplication by $a$. At most $M^D$ restrictions have order at most $R_1$ since they kill $M G$. At higher orders the retained sum of squares is at least $sigma_0 m/2$. As $|G|≤2^D exp(D c_0 m)$, both error terms in the numerator are exponentially small for $D c_0<c sigma_0/4$, however small the fixed $xi>0$.

Return to nonexceptional primes. If $J_1≠J$, take $a=1$ to get $P≤frac(1-b^2/2,|J_1|)$ for large $m$.

For fixed groups count $d v_i$ since $d$ is a unit. Outside the bounded exceptions we allow $|J_1|$ choices each, enlarged to $|J_0|≤M^D |J_1|$ at up to $lambda m$ discarded positions. Choosing these positions costs at most $exp(m "Ent"(lambda))$ by @sparsecount. The $m$ column tests cancel the factor $|J_1|^m$. Including groups and exceptions gives the bound
$ m^(O(1)) exp(O(c_0 m)) (exp("Ent"(lambda)) M^(D lambda) (1-b^2/2))^m. $
First fix $beta$, then $R_1,sigma_0$ as above. Choose $c_0>0$ with $D c_0<c sigma_0/4$ small enough for the triangular and high-order counts and for this last count with base $1-b^2/4$. Indeed $tau→0$ and the constants in $O(c_0 m)$ are independent of $c_0,xi$. Now choose $xi>0$ so small that the actual base is below $1-b^2/4$. This excludes the minimal violation since there $J_0≠J$. In the other case $J_1=J=d H$ gives the character assertion with $sigma=sigma_1$. Since $d$ is a unit, $|a J|=|a H|$ for every $a$, proving the atom bound and @whole-fourier. #h(1fr)$square$

== Counting denominators <whole-crossing>

*Large primes.* For any fixed $t>0$, on full rank the probability that a rational prime $l>exp(t m)$ divides $E_T$ is $exp(-Omega(m))$. We recall the growing-square argument of #cited("RE")[§6, proof of Theorem 3]. Nguyen and Wood track primes using earlier minors for independent columns #cited("NW")[preprint, §6]. They grow principal squares for symmetric and Laplacian matrices in #cited("NWc")[§9.1, Proposition 9.2]. The leading squares from size $floor(m/2)$ to $m$ have full rank over $K$ outside exponentially small probability by @moving in any complex embedding of $K$. Require @whole-fourier on each and its transpose. At each step only $O(m log m)$ prime ideals can give positive corank on the old square, by its determinant norm. For each above such a large $l$, choose a nonzero left and right normal over the residue field. The independent new column and row escape the respective spans except with exponentially small probability by the first bound of @whole-fourier since $|H|≥l$. Each test uses only candidates fixed by the old square, with no conditioning on later ranks or relations.

Thus at positive corank the rank grows by two irrespective of the corner, and at zero corank the new corank is at most one. There are enough steps to bring every corank down to at most one. The last independent column repairs these by the same estimate.

*Reducing the precision.* With the constants of @whole-fourier fixed, take $0<t'≤t<kappa/2$ with $4D t<c_0$. We exclude primitive relations for
$ exp(t' m)≤Q≤exp(2t m) $
at nonexceptional moduli on full rank, up to exponentially small probability. Call a primitive row eligible if it satisfies the atom bound for all $a,z$ in @whole-fourier. All relations under consideration, including their reductions, are eligible outside the single exception there.

#block(width: 100%, breakable: false)[
Write $R_l$ for the local factor of precision $s=s_l$. The additive span $H_l$ of the coefficients there has exponent $l^s$ since one coefficient is a unit. By coprimality $H=product_l H_l$. Write $h=h_l=|H_l|$ and $r=r_l=dim_(bb(F)_l) (H_l slash l H_l)$. Reducing precision at each prime, we may assume
$ h≥l^((1-epsilon)r s), quad epsilon=1/(2D(D+1)). $
]
Indeed consider reduction to $j=ceil(epsilon s)$. If the dimension stays $r$, lift a basis modulo $l$ of the new group to $H_l$. Combinations with integer coefficients in $[0,l^(s-j+1))$ are distinct. Otherwise divide a relation by the common power of $l$, at most $l^(s-j)$. Since $l$ is a uniformizer, this gives a relation at precision $j$ contradicting independence modulo $l$. Hence $h≥l^(r(s-j+1))$. If the desired bound fails we can therefore lower $r$ by reducing to $j$. At most $D$ reductions suffice, so replace $t'$ by $epsilon^D t'$ and count only reduced data.

*Counting representations.* Fix the rings and the numbers $h_l,r_l$, leaving the subgroups unspecified. Write the projected row at each prime as
$ v_l=g_l W_l, quad W_l in (bb(Z) slash l^s bb(Z))^(r times m), $
with $g_l$ an ordered generating tuple of $H_l$. There are at least
$ c_D h^r (l^(r s)/h)^m $
distinct matrices $W_l$ for the same row. Indeed at least a fraction $c_D=product_(i=1)^D (1-2^(-i))$ of all $r$-tuples in $H_l$ form a basis modulo $l$, by successive choice. They generate by iteration since $l^s H_l=0$. Each entry of the row has $l^(r s)/h$ representations per tuple. The columns of $W_l$ span modulo $l$ because the entries generate, so a unit minor recovers $g_l$ from the row and matrix. This count works in any local quotient killed by $l^s$.

For each family $(W_l)_l$ bound the probability that some tuples give an eligible relation with the prescribed data. Count each successful family once. Even one relation supplies at least the product of the local counts. Summing over families and dividing by that product costs a factor
$ product_l c_D^(-1) h_l^(m-r_l). $

*Growth of the column spans.* Fix the matrices $W_l$. For each prime $l$ consider the columns $y_(l j)=W_l T[*,j]$ over $R_l$. For $l≤L=floor(log m)$ at most $D$ of them generate their span. Indeed a submodule of $R_l^r$ has at most $r$ generators by elementary divisors. Choose columns forming a basis of the submodule modulo its multiple by $l$. They generate the submodule by iteration since $l^s=0$ in $R_l$. Union over the selected positions at cost $exp(O(log^2 m))$. For each choice put their union first and fix the order before exposure.

Let $e_(l j)≥0$ be least such that $l^(e_(l j)) y_(l j)$ lies in the span of the earlier columns at $l$. Adjoining this column multiplies the span size by $|R_l slash l R_l|^(e_(l j))$, since the quotient is cyclic with annihilator $(l^(e_(l j)))$. For a successful family the full span lies in the kernel of a tuple with a unit coordinate, so has size at most $|R_l|^(r_l-1)$. Thus when the selected columns suffice,
$ sum_j e_(l j)≤(r_l-1)s_l, quad e_(l j)=0 " for " l≤L " and " j>D L. $

Test one prescribed array of increments. Using only columns before $j$, choose any tuples with the prescribed data giving an eligible row that kills these columns. If none exist, success is impossible. The prescribed increments require $l^(e_(l j)) g_l y_(l j)=0$ for every $l$, whichever tuples we chose. Given the past, these tests cost at most
$ frac(1+m^(-2),|a H|)≤(1+m^(-2)) product_l frac(l^(r_l e_(l j)),h_l), quad a=(l^(e_(l j)))_l. $
Indeed the joint test is $a v T[*,j]=0$ for the chosen eligible row. Each $H_l slash l^(e_(l j)) H_l$ has $r_l$ generators and is killed by $l^(e_(l j))$.

#block(width: 100%, breakable: false)[
Multiplying over the $m+1$ columns, use the bounds on $sum_j e_(l j)$ to obtain at most
$ (1+o(1)) |H|^(-m-1) product_l l^((r_l+2)(r_l-1)s_l) product_(l,j) l^(-2e_(l j)). $
]
Sum the last product over the possible arrays of increments. For each column the geometric series cost at most $product_l (1-l^(-2))^(-1)≤2$, and after $D L$ columns at most $1+1/L$, by telescoping over all integers above $L$. Thus the sum costs $exp(o(m))$.

Including the representation count gives at each prime, apart from $c_D^(-1)$, the factor
$ h^(-r-1) l^((r+2)(r-1)s)≤l^((-2+epsilon r(r+1))s)≤l^(-3s/2). $
Here $h^(-r-1)=h^(m-r) h^(-m-1)$. When all $r_l=1$, width $m$ would leave only $Q^(-1)$ before constants. The constants and choices of ideal, $r$ and $h$ cost at most $product_l (C_D (1+s_l))=exp(o(m))$, since $h$ is a power of $l$ and $log Q=O(m)$. Indeed for any $a>0$ the factors are at most $l^(a s_l)$ outside finitely many primes, with polynomial cost on the rest. Summing $exp(o(m)) Q^(-3/2)$ over the reduced interval saves exponentially.

*Combining the nonexceptional primes.* Suppose their part of $E_T$ is at least $exp(kappa m/2)$. Outside the large-prime event multiply the rational primes with multiplicity until their product first reaches $exp(t m)$. The product is at most $exp(2t m)$. Choosing a prime ideal attaining each required exponent supplies the primitive relation just excluded, with $t'=t$ before reduction.

== A fixed exceptional prime <whole-exceptions>

If the $z≥1$ exceptional primes contribute at least $exp(kappa m/2)$, some $u=v_l (E_T)$ satisfies $u log l≥kappa m/(2z)$. Treat each ideal over $l$ in turn on the event $u=ceil(a/f)$. Choose $d=x_1-x_0$ of least valuation among nonzero differences in $B$, so $a_x=(x-x_0)/d$ is locally integral for $x in B$. Fix $beta,R_1,sigma_0,c_0$ for this $d$ as in @whole-moment, then $0<t<kappa/(2z)$ with $D t<c_0/2$. Thus $a>f s$ for
$ s=floor(frac(t m,log l))≤u-1. $
It suffices to exclude primitive relations on full rank in $R=cal(O) slash frak(p)^(f s)$, of additive exponent $Q=l^s$.

*Finding spread coefficients.* Outside exponentially small probability every primitive relation has at least $alpha m$ coordinates nonzero modulo $frak(p)^(1+"val"(d))$. Indeed at this fixed precision a unit position costs at most $1-b$ per column. Sum over supports of size at most $alpha m$ and entries there, taking $alpha>0$ small.

Relations with $P≤exp(-c_0 m)$ cost at most $Q^(D m) exp(-c_0 m^2)$. For the rest the single-power triangular argument of @whole-moment excludes $L(v)≥4P$ on full rank, up to exponentially small probability. For $L(v)<4P$ we have $J_0$ with $P |J_0|≤2$ and the high-order character bound applies.

Choose $0<rho<alpha/2$ with $"Ent"(rho)<t$. Take $xi$ afresh with $0<M^D xi<min(rho,2 sigma_0)$, fixing $sigma_1$ as in @whole-moment. Remove the bounded exceptional set and the infrequent classes, a set $S$ of size at most $rho m$ for large $m$. Put
$ u_i=d v_i quad (i in.not S), quad H=sum_(x in B) a_x ⟨u_i:i in.not S⟩. $
Every nontrivial character of $H$ pulls back through some $a_x$ to a nontrivial character on the retained subgroup. Its sum of squared distances on $a_x u_i$ is at least $sigma_1 m$. If its order does not divide $M=(R_1)!$, some pullback has order above $R_1$, giving at least $sigma_0 m/2$ independently of $rho$.

*Freezing the rare letters.* Only now require $mu(A without B)<sigma_1/2$, keeping $b$ fixed. By the binomial bound, a column with more than $sigma_1 m$ rare letters costs exponentially little. For each fixed $S$ expose those rows and, elsewhere, the positions and values of rare letters.

#block(width: 100%, breakable: false)[
Write $T=C+d Y$ with $C$ the exposed entries and $x_0$ elsewhere. Then $Y$ vanishes at exposed positions. Elsewhere it has independent entries $a_x$ for $x$ drawn conditionally on $B$. For fixed coefficients satisfying the spread conditions, Fourier inversion on $H$ bounds every atom of $sum_(i in.not S) u_i Y_(i j)$ by
$ frac(1+M^D exp(-c sigma_1 m/2)+|H| exp(-c sigma_0 m/4),|H|) ≤ frac(1+o(1/m),|H|). $
]
Indeed the conditional masses of $x_0,x$ are at least $b$, so @phase still gives $c$. Masked positions cost at most $sigma_1 m/4$ in squared distances. At most $M^D$ characters have order dividing $M$, so any fixed $sigma_1>0$ suffices for these. For the others use $sigma_1≤sigma_0/2$ and $|H|≤exp(D t m)$. Only $sigma_0$ enters this restriction on $t$.

*Coding the tests.* In @whole-crossing we counted $v$ itself. Here $d$ may be a nonunit. To avoid counting lifts from $u_i$ to $v_i$, form the exposed matrix
$ F=[(d "e"_i)_(i in.not S) ∣ C]. $
Its columns span those of $T$ over $K$, so discard exposures with $"rank" F<m$. Choose an $m$-square $F_0$ in $F$ minimizing the valuation of a nonzero determinant. In Cramer’s rule each numerator has at least this valuation. Thus $F_0^(-1) F$ reduces in $R$ even when $F_0$ is singular there.

For $p in R^m$ put $(u,w)=p(F_0^(-1) F)$. Since $Y$ vanishes on $S$, $b_j=F_0^(-1) T[*,j]$ is locally integral and
$ p b_j=w_j+sum_(i in.not S) u_i Y_(i j). $
For a witness $p=v F_0$ recovers $(u,w)=v F$, so $u_i=d v_i$ for $i in.not S$, $w=v C$ and every test vanishes. Hence $w$ and therefore $p$ have entries in $H$.

Put $H'=⟨p_i⟩$, $h=|H'|$ and #box[$r=dim_(bb(F)_l) (H' slash l H')$]. Since $|S|<alpha m$, some retained $u_i$ has valuation at most $2 "val"(d)$. By reconstruction some entry of $p$ has at most this valuation, hence additive order at least $l^(s-floor(2 "val"(d) slash f))$. Thus $h≥exp(t m-O(1))$. For fixed $h,r$ write $p=g W$ directly in $R$. The representation count in @whole-crossing costs $c_D^(-1) h^(m-r)$ even when $p$ has no unit entry.

Fix $W$. The $R$-span $N$ of the columns $W b_j$ has at most $r$ generators by elementary divisors. Columns giving a basis of $N slash frak(p) N$ generate by iteration. Pad their positions to a set $I$ of size $r$ and sum over fixed $I$.

Expose the remaining common letters in $I$. From the exposures choose any $g$ killing $W b_j$ for $j in I$ such that $p=g W$ has the prescribed $h,r$, the reconstructed $u$ satisfies the spread conditions and $H' subset.eq H$. Skip impossible choices. Whenever a witness exists with $I$ spanning, this $g$ kills all the columns. Drop the spanning condition and test $p b_j=0$ on the $m+1-r$ other columns, whose remaining common letters are still independent.

#block(width: 100%, breakable: false)[
Since $h≤|H|$, the atom bound and representation count together give at most
$ c_D^(-1) h^(m-r) ((1+o(1/m))/h)^(m+1-r)=O(h^(-1))≤exp(-t m+O(1)). $
]
The choices of $I,h,r$ cost a polynomial since $r≤D$ and $h$ is a power of $l$. Summing over $S$ costs at most $exp(m "Ent"(rho))$, leaving an exponential saving since $"Ent"(rho)<t$. Intersect the neighborhoods of $nu$ for the finitely many exceptional ideals. Cover the compact set $max_x mu(x)≤1-eta$ by finitely many such neighborhoods. The smallest saving and largest cutoff give @whole-count uniformly for every deletion in @whole-finish. #h(1fr)$square$

== An estimate at every center

The proof of @whole used averages over retained rows. The smoothing argument also controls a fresh row conditionally on the retained rows. Here we resume the notation of @whole-finish before clearing denominators.

#lemma[
  Given $H_0,delta>0$, let $Y$ have $n-1$ independent rows of length $n$ with the specialized product law. There is a fixed $W$ such that except with probability at most $exp(-H_0 n)$, every $v in bb(Z)_q^n$ with $Y v=0$ and weight greater than $W$ modulo $q$ satisfies, for a fresh row $y$ and $p=max_x mu(x)$,
  $ sup_z "Pr"_y (y dot v=z) ≤ p^n exp(delta n). $
  The constants and threshold are uniform over the stated laws.
] <whole-fresh>

#proof[
  In @normals to @exceptional take $r=1$, $m=n-1$, all rows typical, $H_q=kappa=log_q (1 slash p)$ and slack $0<delta'<1/8$ with $delta' log |A|<delta$. Normalize a unit entry of $v$ to one. The largest atom modulo $q^t$ is nonincreasing in $t$ and bounded by $max f_2 slash g$ in @smoothproof with $w_1=p^a$. Use it for the crossing test with $theta=1/2$. Use the two heaviest letters as in @varying and the initial layout of @precisions. At the first crossing while quiet or the last quiet precision before failure without a crossing, the graph fraction is at most $q^(-B n)$ for arbitrary fixed $B$. Here the largest atom is at most $2q slash g$, so summing row costs gives at most $g^(n-1) q^(-B n) (2q slash g)^(n-1)$ per case. Take $B$ large to absorb the polynomial union. At final precision the atom is at most $2q p^((1-delta')n)$.
]

= When a cluster separates into pairs <splitting>

A small bias can bring a single block and disjoint pairs into balance. A rare new letter can make every partition of the rank loss contribute at leading order.

Fix $k≥2$ and let $m→infinity$ with $m≤n$. Write $P$ for either rank probability in @proper when $m<n$ and for *half* the corresponding unrestricted probability in @whole when $m=n$. In both cases $P=B_k (m,n)+O(M_k^n exp(-gamma n))$. Start with a set $B$ of $a≥2$ nonzero complex letters. Entries remain independent.

== Making two weights unequal <split-bias>

Suppose only the identity scales $B$ onto itself, as for $B={1,2}$. Give $x in B$ probability #box[$mu(x)=1 slash a+v_x$] with $sum v_x=0$.

For fixed real $t$ suppose
$ n a sum_x v_x^2 = (2 slash k) log m + t + o(1). $
Then
$ frac(a^(n k) P, m^(2k+2)) arrow.r
    frac(exp(k t),2^k k!) + frac(exp(binom(k+1,2)t),(k+1)!). $
The first term comes from disjoint pairs and the second from a block of $k+1$ equal rows. For #box[$B={1,2}$] and $k=2$ they agree at $t=log(3 slash 4)$. The rank event itself remains exponentially rare.

#proof[
  All multipliers other than the identity pattern have a fixed loss at the uniform law, by Hölder and the assumption on $B$. Since $n max_x abs(v_x)^3=o(1)$, expansion of the power sum gives, for $1<=j<=k$,
  $ W_j=(1+o(1)) a^(-n j) exp(binom(j+1,2)((2 slash k) log m+t)). $
  After removal of $a^(-n j)$ the power of $m$ supplied by this block and its labels is
  $ j+1+(2 slash k) binom(j+1,2) = j(2+2 slash k) - frac((j-1)(k-j),k). $
  Only $j=1$ and $j=k$ avoid a loss. To reach total deficiency $k$ we must therefore take either $k$ pairs or one full block. The factorials in @patterns give the displayed constants. The exponentially small remainder is negligible since $a^(n k) M_k^n$ grows at most polynomially here.
]

== Adding a rare letter <split-rare>

We now allow any symmetry group $G={g in bb(C)^times:g B=B}$. Give a new nonzero letter outside $B$ mass $u$ and give $x in B$ mass
$ (1-u)(1 slash a + v_x slash sqrt(n) + o(n^(-1 slash 2))), $
where $sum_x v_x=0$ and the $v_x$ are fixed. Suppose
$ m(1-u)^n arrow.r lambda in (0,infinity). $
Thus $lambda$ is the limiting mean number of rows that contain no new letter. #block(width: 100%, breakable: false)[
For $g_0=1$, #box[$g=(g_1,dots,g_j) in G^j$] put
$ C_j=sum_(g in G^j) exp(a sum_(0<=i<l<=j) sum_(x in B) v_(g_i x) v_(g_l x)). $
]

#proposition[
  With $[z^k]$ denoting the coefficient of $z^k$,
  $ a^(n k) P arrow.r [z^k] exp(sum_(j=1)^k frac(lambda^(j+1) C_j,(j+1)!) z^j). $
  In particular, for unbiased old letters $C_j=abs(G)^j$. For $k=2$ the limit is $lambda^4 C_1^2 slash 8+lambda^3 C_2 slash 6$.
] <rare-blocks>

#proof[
  The assumption gives $u=O((log m) slash n)$, hence $n u^2=o(1)$. Only multiplier patterns from $G^j$ avoid a fixed loss at the limiting law. Each such multiplier preserves $B$ and maps its exterior into the exterior. Thus the new anchor contributes at most $u^(j+1)$ to $D_j (g)$.

  In the contribution from $B$, divide by $(1-u)^(j+1)$ and expand the product of the conditional masses. The linear terms cancel exactly because the perturbations sum to zero, including their remainders. Hence
  $ frac(a^j D_j (g),(1-u)^(j+1))
     =1+frac(a,n) sum_(0<=i<l<=j) sum_(x in B) v_(g_i x)v_(g_l x)+o(1 slash n). $
  So $a^(n j) m^(j+1) W_j arrow.r lambda^(j+1) C_j$. Use $(m)_v tilde.op m^v$ for fixed $v$ in @patterns and expand the exponential to obtain the result. The errors in @proper and @whole remain negligible by the same expansion at the identity.
]

Each block of size $j+1$ contributes a factor $lambda^(j+1)$, so every partition of $k$ now has positive weight. For signs with a rare zero and fixed dimension difference, #cited("RE")[Theorem C] gives the corresponding partition sum, including the transition between a triple and two pairs. Here the added letter is nonzero and $B$ can have arbitrary multiplicative symmetries.


= Pattern counts for growing corank <growing>

Use the alphabet $A$, the laws and the sum $B_k$ of @patterns. Write $B_k^("eq")$ for the same sum using only the identity multiplier, so each $W_j$ becomes $c_j^n$. Fix a prime $q$ from @special for $A$. With $p=max_x mu(x)$, put
$ B={x:mu(x)≥p/2}, quad Delta=1-min_(x in B) frac(mu(x),p), quad tau=1-mu(B), quad omega_k=tau+Delta+(1-Delta)^k. $

#theorem(main: true)[
  There are $lambda,gamma>0$ depending only on $A,q,eta$ with the following properties. Uniformly for $1≤k<m≤n$, $k log n≤lambda n$, the probabilities of rank at most and exactly $m-k$ are each
  $ (1+bold(1)_(m=n)) B_k (m,n)+O(B_k^("eq")(m,n) exp(-gamma n omega_k)). $
  For both rank events the sampler of @sampling-patterns has total variation error $O(exp(-gamma n omega_k))$.

  If also $k log n≤lambda n omega_k$, one may replace $B_k^("eq")(m,n)$ in the error by $M_k^n$. For this last estimate at $k≥3$ one can take $gamma=eta/(2^17 |A|^5)$. The implied constants and size cutoff depend only on $A,q,eta$.
] <growing-patterns>

The relative saving is exponential in $n$ for every fixed law and uniformly for $k Delta≤C$ for each fixed $C$. In the latter case the exponent can depend on $C$, since $(1-Delta)^k≥exp(-2C)$. Always $omega_k≤2$ and $omega_k≥c log(k+1)/k$ for an absolute $c>0$. Indeed if $Delta<log(k+1)/(4k)$ then $(1-Delta)^k≥exp(-2k Delta)≥(k+1)^(-1/2)$. Thus the error on the scale $M_k^n$ holds through $k≤c' sqrt(n)$ for a sufficiently small $c'>0$. The bit example below shows why the scale matters.

For example, for uniform weights on $a$ letters there is a direct count at every $k$ in the theorem. Let $h$ be the order of the symmetry group, $b=bold(1)_(0 in "supp" mu)$ and $S$ the Stirling numbers of the second kind. Then up to a relative error exponentially small in $n$, the square probability is
$ 2 a^(-n k) sum_(z=0)^k binom(n,z)b^z h^(k-z) S(n-z,n-k). $
Indeed a nonsymmetry label loses at least a factor $(1-1/a)^n$ by testing its anchor, and there are $exp(O(k log n))$ labels in all. For the rest, choose the zero rows and partition the others, including singletons. When $k=o(sqrt(n))$ this gives
$ (1+O(k^2/n)) frac(2 h^k n^(2k),2^k k!) a^(-n k). $
For an upper bound encode the pattern by $k$ distinct edges among $h binom(n,2)+n$ possibilities, joining each copy to its anchor with a symmetry label or each zero row to a dummy vertex. Use the lower count $frac(h^k (n)_(2k),2^k k!)$ from disjoint pairs.

There are two issues in extending the range. The supports in @short may double at each step. Instead we delete pivots of all short relations at once. And the number of systems of $k$ short relations can exceed $exp(n)$. We charge for them according to how many pivot forms have two disjoint column bases. Near equality in the mass bound, even a factor $exp(O(k log n))$ can be too expensive. We then count the changes from a particular placement in $B_k^("eq")$.

== A gap for unlisted relations

For fair bits and $r=m-k≥2$, Melo and Winter #cited("MW")[preprint v2, Theorem 3.1] give the sharp real bound outside the patterns. The second largest cube intersection has $3 dot 2^(r-2)$ points, hence mass $(3/4)2^(-k)$. For all intersection sizes above $2^(r-1)$ when $r≥6$ see Groenland and Johnston #cited("GJ")[preprint v1, Theorem 9].

The same gap follows over $bb(F)_q$ from the pivots in @mass. Zeros and copies give a pattern. A form $a x$ with $a in.not {0,1}$ loses half the choices. For a form using at least two inputs, freeze all but two. At least one of the four pairs fails, since otherwise a nonzero translation preserves $lr({0,1})$ in $bb(F)_q$. The rows $x,dots,x,y,x-y$ with $k$ copies of $x$ attain the bound, allowing extra free rows.

Put $a_0=|A|$. We claim that every codimension-$k$ space over $bb(F)_q$ outside the row patterns has mass at most $M_k exp(-c omega_k)$ for $c=eta/(2^15 a_0^5)$. Solve for pivots as in @mass. If every nonzero form has one input, reanchor each class at its least index. A ratio outside the reduction of $cal(R)$ forces the anchor to vanish by @special, giving cost at most $M_(k+1)≤p M_k$. Otherwise this is a listed pattern.

Suppose some form has at least two inputs. Drop the zero forms, leaving $d$ nonzero forms $L_i$. It suffices to save $c omega_d$ as a fraction of $c_d$, since $p_0^(k-d)c_d≤M_k$ and $omega_d≥omega_k$.

Write $U=mu(xi)/p$ for $xi$ of law $mu$, $U_i=mu(L_i)/p$ under the independent free inputs and #box[$S_d=bb(E)U^d=c_d/p^d≤1$]. At every threshold $t$, each $U_i$ satisfies
$ "Pr"(U_i≥t)≤"Pr"(U≥t). $
Indeed conditioning on all but one input gives an affine permutation. The set $I_t={x:mu(x)≥p t}$ has maximum mass for its size.

#block(width: 100%, breakable: false)[
*Away from equal weights.* We first show that
$ L=S_d-bb(E) product_i U_i ≥ frac(tau+Delta (1-(1-Delta/2)^d),64a_0^2). $
]
If two input sets differ, choose an input used by $j$ forms with $0<j<d$. Average the corresponding $j$ factors $U_i$ over that input first. Hölder as in @mass gives at most $c_j/p^j$ conditionally and $c_(d-j)/p^(d-j)$ for the remaining product on averaging. By convexity $c_j c_(d-j)≤c_1 c_(d-1)$. Thus $L≥"Cov"(U,U^(d-1))$. Pair a value one with values below $1/2$ and with the value $1-Delta$ in the independent-copy formula for covariance. This gives at least
$ p tau/4+(p^2/2) Delta (1-(1-Delta)^(d-1)), $
enough since $p≥1/a_0$ and $(1-Delta)^(d-1)≤(1-Delta/2)^d$ for $d≥2$.

Otherwise every form uses at least two inputs. Condition on all but two, so $L_i=a x+b y+z$ with $a b≠0$. For $1-Delta/2<t≤1$ fix a heaviest target in $I_t$. As $y$ ranges over $B$ its preimages $x$ are distinct. Some preimage has mass at most $p(1-Delta)$, so at that $y$ the preimage of $I_t$ loses at least $p Delta/2$ against the best set of its size. This $y$ has mass at least $p/2$. Similarly for $3/4<t≤1$ include also the heaviest letter outside $B$ if $tau>0$. Some preimage is outside $B$, losing at least $p/4$ at a $y$ of mass at least $min(p/2,frac(tau,|A|))$. Integrate each threshold deficit against $d t^(d-1) dif t$ and take the larger bound. This gives the claimed loss for each $bb(E)U_i^d$ and hence for the product by the arithmetic-geometric mean inequality.

*Near equal weights.* If $|B|=1$ then $tau≥eta$. This or $Delta≥1/4$ already gives a constant loss. Otherwise let $E$ be the event that one specified form with two or more inputs falls outside $B$. Given the other inputs, some pair in $B^2$ must send the form outside $B$. Otherwise two distinct translates of $a B$ both equal $B$, impossible in the prime field. Thus $"Pr"(E)≥p^2/4$. On $E$ the product is at most $tau/p$. On its complement bound by the arithmetic mean of the $U_i^d$. For $1/2<t≤1-Delta$, $U$ passes the threshold with probability $1-tau$, while each $U_i$ passes off $E$ with probability at most $1-"Pr"(E)$. By integration and the other threshold bounds,
$ L ≥ ("Pr"(E)-tau)((1-Delta)^d-2^(-d))-tau/p
    ≥ frac((1-Delta)^d,12a_0^2)-(1+a_0)tau. $
Using $tau≤64 a_0^2 L$ gives $(1-Delta)^d≤12 a_0^2(1+64 a_0^2(1+a_0)) L≤2^11 a_0^5 L$. If $d Delta<1$, $(1-Delta)^d≥exp(-2)>1/8$ gives $L≥2c$. Otherwise $1-(1-Delta/2)^d≥1-exp(-1/2)>1/3$. Combining the bounds proves $L≥c omega_d$, as needed since $S_d≤1$.

== Several normals on a rectangle <many-normals>

We record the changes to @nosparse. For $k≤delta_* n$, with a sufficiently small constant $delta_*>0$, call a nonzero relation modulo $q$ short if its weight is at most $W=ceil(C_* k)$, where $C_*$ is a sufficiently large constant depending only on $A,q,eta$. For $n/2≤N≤n$, $1≤r≤k$ and $0≤u≤16r$, let $Y$ be an $(N+u) times N$ table of independent entries of law $mu$. Then
$ "Pr"("rank"_(bb(Q)_q) Y≤N-r, " no short right relation")≤p^((7/8)N(r+u)). $

Take $N,r$ for $n,k$ in @constants, with $delta=1/32$, $beta=delta/8$, $theta=eta/64$ and $tau=W/N$ there. Use the two heaviest letters, each of mass at least $frac(eta,|A|)$. Choose $C,A$ in @smoothgeneral sufficiently large to obtain $q^(-50N r)$ in place of $q^(-20N r)$. Indeed $j≥kappa beta N/4$, $kappa≥-log_q (1-eta)>0$, and the two mask thresholds hold for $r/N≤2delta_*$ sufficiently small by the linear slack in (4) and (5) of @constants. Choose $L$ with $(L-1)beta>41$ and $T$ as in @constants. Then
$ q^(2A r T)(2q^(-L))^m≤q^(-40N) $
since $m=floor(beta N)$ there and $T$ is bounded, taking $delta_*$ sufficiently small also for $J≥L$. Finally choose $C_*$ so large that
$ q^(L r)2^(-tau m/8)≤1/2, quad b_L^(tau m/8)≤q^(-A r). $
This works since $tau m≥beta C_* k/2$ and $b_L$ is bounded away from one. Decrease $delta_*$ again so $W≤N/2$ and $N+u≤2N$.

Thus @layouts costs $2N^r$ as before. In @crossall there are at most $q^(N r)$ subgroups. For each subgroup $P$, the cost of a crossing is at most
$ |P|^(N-r) q^(-50N r) (frac(q(1+theta),|P|))^(N+u)≤q^(-46N r). $
At a maximal quiet subgroup write $b=|I(P)|$ as in @sumsmall. By @witness and the proof of @fewgraphs, now with saving $q^(-40N b)$, the cost including the witnesses is at most
$ (1+theta)^(N+u)|P|^(b-r-u) q^(-40N b). $
Here $J r≤N$, $|P|=q^(J r-D)$ with $D≤J b$, so
$ |P|^(b-r-u)≤q^(-J r(r+u)+18N b). $
Summing over at most $(J+1)^r q^(N b)$ subgroups per $b$ and including the layouts gives the bound
$ 2 N^r (q^(-45N r)+2(J+1)^r (1+theta)^(2N) q^(-J r(r+u))). $
Since $J r≥(31/32)kappa N-r$, $r log n+r^2≤(2delta_*+o(1))N r$ and $-log p≥eta$, this proves the claim for small enough $delta_*$ depending only on $A,q,eta$.

== Counting systems of short relations <system-count>

For a system of $l≤k+1$ independent short relations on at most $n$ coordinates, solve for $l$ pivots. Let $L$ be the matrix of the pivot forms in the free variables and let $t$ be the largest number of its rows on which two disjoint sets of $t$ columns each give an invertible minor. We count systems by their spans. For each $t$ the count, including the choice of pivots, is at most
$ exp(O(k (t+1) log n)). $
The mass of the solution space on one trial is at most $p^l rho^t$, for some $rho<1$ depending only on $A,q,eta$.

Here are the details, adapting the two disjoint bases argument of #cited("RB"). In the $t$ chosen outputs freeze the inputs off the two bases. Let $nu$ be the law of the difference of two letters. The sum on the two bases has collision probability at most $(sum_x nu(x)^2)^t$. Indeed its collision probability is the inner product of two difference laws transformed by invertible matrices. Each has this squared norm. Apply Cauchy–Schwarz again against the law of the $t$ pivots and bound the other $l-t$ factors by $p$ each. This gives the claim with
$ rho=max_mu frac(sqrt(c_1 sum_x nu(x)^2),p)<1. $
In fact $sum_x nu(x)^2<c_1≤p$ by strict convexity of the squared norm on averaging distinct translates of $mu$. No nonzero translation preserves its support, and the family of laws is compact.

Write $I,J$ for the bases, and $V$ for the span of the $t$ chosen rows and the coordinate forms on $I union J$. Every other row lies in $V$ plus a multiple of a single coordinate. Indeed subtract combinations of the chosen rows matching it on $I$ and on $J$ separately. If both remainders have at least two nonzero entries off $I union J$, take distinct such positions to enlarge both bases, a contradiction.

Specify the pivots, chosen rows, bases and single positions at cost $O(k log n)$ bits. Outside the bases and single positions the rank of $L$ is at most $t$. The original short relations restricted to these remaining free positions span the row space there, since solving for pivots only performs invertible row operations. Specify at most $t$ such restricted relations in $O(t k log n)$ bits, then the chosen rows by their coefficients in this span and their entries on the omitted free positions. The other rows take at most $3t+1$ coefficients each by the preceding paragraph. This proves the count even if solving for pivots made the rows long.

== Deleting pivots and testing two strips <delete-strips>

We prove the square tail bound first, taking $3≤k≤frac(2lambda n,log n)$. Throughout we may decrease $lambda$ by constants depending only on $A,q,eta$. Let $d_S,d_T$ be the dimensions of the spans of all short left and right relations. We claim
$ "Pr"(E_k, d_S<k,d_T<k)≤M_k^n exp(-eta n/64). $

Fix both systems and their pivots, and delete the pivot rows and columns. Given the remaining entries, the relations determine all deleted entries modulo $q$, hence uniquely if possible. Indeed first recover the deleted columns on the remaining rows and then the deleted rows on all columns. The conditional cost is at most
$ p^(n(d_S+d_T)-d_S d_T). $
On the event in question the remaining table has rank at most $n-k$ over $bb(Q)_q$ and no short relation on either side. A short row relation there would extend by zeros to the deleted rows, since the deleted columns are spanned modulo $q$ by the rest. But a relation in the specified span vanishing on its pivots is zero. The other side is identical. We impose these necessary conditions on the remaining independent entries before the reconstruction.

Transpose if needed and put $a=k-d_S≤b=k-d_T$, so the dimensions are $n-k+a,n-k+b$. Reduce $b$ to $b'=min(b,3a)$ by keeping columns spanning modulo $q$ and filling out. This is possible since $b'≥a$, and preserves both exclusions. Put
$ r=max(1,floor(a/2)), quad N=n-k+r, quad s=a-r, quad t'=b'-r. $
Retain an $N$-square of the same $q$-adic rank as the reduced table by keeping a maximal nonsingular minor. These index choices cost $exp(O(k log n))$. The strips of $s$ rows and $t'$ columns must separately preserve rank. With the rows appended there is no short right relation, since it would extend by zeros to the reduced table. With the columns appended there is no short left relation.

For fixed indices let $f,g$ be the two conditional passing probabilities given the square, set to zero above rank $N-r$. Before testing, the strips are conditionally independent. Two independent passing row strips give a table with $N+2s$ rows of rank at most $N-r$ and no short right relation. Apply the rectangular bound, and likewise after transposition, using $2s,2t'≤16r$. Thus as in @whole-finish,
$ bb(E)(f g)≤sqrt(bb(E) f^2 bb(E) g^2)≤p^((7/8) N(a+b'-r)). $

Write $D=a+d_T$. The exponent including reconstruction, divided by $n$, is at least
$ d_S+d_T+(7/8)(a+b'-r)-O(k D/n) ≥ k+1+D/16-O(k D/n). $
Indeed for $b'=3a$ the excess before the error is at least $d_T+13a/8-1$. For $b'=b$ it is at least $5k/16-1$ for $k≥4$, and at least $3/8$ at $k=3$, with $D≤k$.

Write $t_S,t_T$ for the two maximal counts in the system bound. We have $t_T≤d_T$. When $t_S≤C D$ the choices cost $exp(O_C (k D log n))$, absorbed by the excess for small $lambda$. When $t_S>C D$ just impose the row system at cost $p^(n d_S) rho^(n t_S)$. Since $k+1-d_S=a+1≤2D$ and $p≥frac(1,|A|)$, choosing $C$ sufficiently large saves $exp(-Omega(n t_S))$ against $p^(n(k+1))$ before paying $exp(O(k t_S log n))$ for choices. This proves the claim since $M_k≥p^(k+1)$.

*Padding.* For $m<n$ the same conclusion holds with $d_S<k$ alone and saving $eta/128$. First take $m=n-1$. Having $d_T≥k+1$ costs $M_k^n exp(-eta n/2)$ at most. Indeed for bounded $t_T$ impose $k+1$ short relations at cost $M_(k+1)^(n-1)$ per system, where $M_(k+1)≤p M_k$. For larger $t_T$ use $(p^(k+1)rho^(t_T))^(n-1)$ and the system count, here computing $t_T$ just on the chosen $k+1$ relations. Otherwise at most one space of dimension $k$ can survive a new row, with probability at most $p$. Any short row relation involving a new row prescribes that row given the rest. This costs at most $exp(O(k log n)) p^n$ even summing over all short vectors. Thus at least a fraction $eta/2$ of completions keep both dimensions below $k$, and the square bound applies. For shorter rectangles append to $n-1$ rows first, using the same estimate for new short row relations.

== Spaces close to the maximum mass <almost-maximal>

When $d_S≥k$ choose $k$ independent short relations. We need a finer count of the unlisted spaces they can impose. The following description needs no support bound. As before let $S_i=c_i/p^i$, and write $F$ for the mass of a codimension-$k$ solution space over $bb(F)_q$.

For some fixed $epsilon,c'>0$, every unlisted space with $F>(1-epsilon)M_k$ has the following description.

+ There are $k-d$ zero coordinates. Choose a further $d+1$ positions. Of these, $r+1$ are nonzero multiples of one free coordinate $x$ and the other $e=d-r≥1$ have the form $a x+b y$ with $b≠0$. The remaining coordinates are free. Each form uses one of them as $y$, possibly the same one as another form. At least one of the $e$ coefficients $a$ is nonzero.
+ With $h$ exceptions the $r+1$ multiples have identical coefficients. We have
  $ F≤p_0^(k-d) c_d exp(-c' (omega_k+(e+h)/k)). $

To prove uniformity it suffices to work along arbitrary sequences with $F/M_k→1$. We will obtain the description eventually, with a common $c'$. The number $t$ in the system bound stays bounded since $p^k rho^t≥F$ and $M_k≥p^(k+1)$. A proportionality with ratio outside the reduction of $cal(R)$ forces an extra zero on the support and costs at most $p M_k$. Thus in any choice of free coordinates some form has at least two inputs. With $d$ the number of nonzero pivot forms, the gap already proved gives
$ F≤p_0^(k-d)c_d exp(-c omega_d)≤M_k exp(-c omega_d). $
Hence $tau,Delta→0$ and $d Delta→infinity$. In particular $|B|≥2$ eventually.

*Finding a large class.* Some proportionality class has size bounded below by a positive fraction of $d$. Otherwise pass to a subsequence with largest class $o(d)$. Use the space $V$ of dimension at most $3t$ in the system count. There are $o(d)$ nonzero forms in $V$. Group the others according to their single extra coordinate. Each group has size $j_i=o(d)$ uniformly, since its forms lie in a space of bounded dimension over a fixed field. Sum over the at most $q^(3t)$ assignments to a basis of $V$, substituting those values and dropping the assignment conditions. The groups now use independent inputs, one per group. By the affine moment bound of @mass each contributes at most $S_(j_i)$ after dividing each pivot cost by $p$. But
$ S_j≤1-(p/2)(1-(1-Delta)^j), quad sum_i min(j_i Delta,1)≥frac(sum_i j_i,max(1/Delta,max_i j_i))→infinity. $
Thus $F/p^k→0$, a contradiction.

Choose a member $x$ of a largest class as a free coordinate, extending it to a coordinate basis. The other $r$ members are pivots and $r Delta→infinity$. The $e=d-r$ remaining nonzero pivot forms all use inputs besides $x$. Necessarily $e≥1$, since otherwise the space is listed. Put $v(z)=mu(z)/p$, write $g_0=1,g_1,dots,g_r$ for the coefficients of the class and set
$ A_z=p product_(i=0)^r v(g_i z), quad R=frac(F,p_0^(k-d) p^d). $
We have $sum_z A_z≤S_r$. Given $x=z$, the remaining $e$ factors after normalization contribute at most $S_e$ by @mass. Thus $R≤S_r S_e$, while $S_d-R=o(1)$. The covariance identity in the gap proof gives
$ S_d-S_r S_e≥(p^2/2)(1-(1-Delta)^r)(1-(1-Delta)^e). $
Consequently $e Delta→0$ and $e=o(r)$. No remaining form can use two inputs besides $x$. Given $x$ and the other inputs, some pair in $B^2$ sends such a form outside $B$, losing a constant from its normalized expectation. This would give $R≤(1-gamma_0)S_r$ for fixed $gamma_0>0$, whereas
$ 0≤S_r-S_d≤e/(r+1)=o(e Delta) $
by $u^r (1-u^e)≤e/(r+1)$ on $[0,1]$.

*The exceptional multiples.* Since the space is unlisted, some remaining form is $a x+b y$ with $a b≠0$. At most one value $x=z_*$ makes $a x+b B=B$. At any other value its normalized expectation is at most $1-gamma_0$ after decreasing $gamma_0$, since a letter in $B$ goes outside $B$. Thus this value $z_*$ must exist eventually. With $Z=sum_(z≠z_*) A_z$ we have
$ R≤S_r-gamma_0 Z, quad R≤A_(z_*)+Z $
by these conditional bounds. Hence $Z=o(1)$ and $A_(z_*)=p-o(1)$, since $S_d≥p$ and $A_(z_*)≤p$. In particular $S_d=p+o(1)$. The value $z_*$ cannot be zero. Otherwise $v(0)^d→1$ since $d/r→1$, giving $F/M_k≤S_d/v(0)^d≤1-eta+o(1)$.

There is now a unique heaviest letter $y_*$ and every other weight is at most $p(1-1/d)$ eventually, since $S_d-p→0$. Put
$ H=sum_(i=0)^r (1-v(g_i z_*)). $
We have $H=o(1)$ since $A_(z_*)≤p exp(-H)$. Thus $H≥h/d$ for the number $h$ of positions with $g_i z_*≠y_*$. All other coefficients coincide.

Finally $S_d-R≥gamma_2 (e Delta+tau)$ for a fixed $gamma_2>0$ by the covariance bound, also pairing a heaviest letter with letters outside $B$. And
$ S_d-R≥gamma_0 Z-o(e Delta), quad S_d-R≥S_d-p+p H/2-Z. $
Combining gives a fixed positive multiple of $e Delta+tau+H+S_d-p$. Since $Delta≥1/d$ eventually and $S_d-p≥(p/2)(1-Delta)^k$, this proves the description.

== Summing over placements

For $d_S≥k$ the system count and the bound $p^k rho^t$ dispose of all sufficiently large $t$ at cost $M_k^n exp(-Omega(n))$. For bounded $t$ the count is $exp(O(k log n))$. For small enough $lambda$ the same saving thus holds outside the listed spaces and the preceding description, by the fixed gap $epsilon$.

For each choice of the $k-d$ zeros and the further $d+1$ positions in that description there are at most $n^(1+h+2e) q^(1+h+2e)$ spaces at fixed $e,h$. Choose the anchor, the $e$ extra positions, their other inputs and coefficients, and the common coefficient and its $h$ exceptions. Since $e≥1$ and $n/k≥(log n)/lambda$, summing the $n$th powers of the mass bounds over $e,h$ costs at most
$ (p_0^(k-d) c_d)^n exp(-c' n omega_k) $
per placement. Indeed after decreasing $lambda$ the remaining sum is at most $sum_(e≥1,h≥0) exp(-c' n (e+h)/(2k))≤1$ for large $n$. Each placement has one identity label regardless of the choice of anchor. These placements are counted in $B_k^("eq")(m,n)$. This proves the required bound outside the patterns. For the stronger absolute estimate under $k log n≤lambda n omega_k$, use the original gap $c omega_k$ for all bounded $t$ instead. Taking $lambda$ small absorbs the count with at least half this gap left. The cases of large $t$ can be made to save $exp(-n)$, leaving the stated explicit exponent after the preceding bounds.

A listed space gives the original pattern by @special. On squares also apply the argument to columns. There are $exp(O(k log n))$ patterns. The intersection estimates of @proper-proof still save exponentially against $M_k^n$ for small $lambda$, since $k=o(n)$. So does the next square tail, after padding if necessary, by the same estimates at $k+1$ and $M_(k+1)≤p M_k$. Here one may first prove the square bounds for twice the final $lambda$, and for the next tail simply bound each pattern by $M_(k+1)^n$. These estimates prove both formulas and give the sampling assertion by @sampling-patterns since $B_k≥B_k^("eq")≥M_k^n$. Use @proper and @whole at $k=1,2$.

For clarity, let $N$ count all listed witnesses on the allowed sides and $E$ be either desired event. Then
$ bb(E) |N-bold(1)_E|=bb(E) (N-1)_+ + "Pr"(E,N=0)+"Pr"(E^c,N>0). $
The last term vanishes for the tail and is bounded by the next tail for exact rank. The total variation error is at most this display divided by $bb(E) N$, by adding and subtracting $bold(1)_E/(bb(E) N)$ in the two densities. We will also use this argument in the larger ranges below. #h(1fr)$square$

== Why the uniform saving weakens

Let $k→infinity$ in the range of @growing-patterns and take bits with $p=mu(1)=1/2+u$, where $u→0$ and $k u→infinity$. Then $tau=0$, $1-Delta=(1-p)/p$ and $omega_k→0$. Prescribe the first $k+2$ rows as $x,dots,x,y,x-y$ with $k$ copies of $x$. The one-column probability is
$ 2 p^(k+1)(1-p)+(1-p)^(k+2) ≥ M_k frac(1-Delta,1+(1-Delta)^(k+1)) ≥ M_k exp(-2 omega_k). $
These are $k$ independent constraints outside the pattern list. For $k≥3$ the resulting $binom(n,k) binom(n-k,2)$ spaces are distinct. Indeed the $k$ copies identify the only nonsingleton proportionality class and the other two coordinates are identified by their sum being $x$. Distinct spaces together, or one with a listed row pattern, cost at most $M_(k+1)^n$ by @mass. For a column pattern omit the common rectangle as in @proper-proof. All overlaps and the next tail together cost $M_k^n exp(-Omega(n))$. Consequently for either square rank event the excess over $2 B_k$ is at least
$ (1-o(1)) binom(n,k) binom(n-k,2) M_k^n exp(-2n omega_k). $

Here $B_k=(1+o(1))binom(n,k+1)M_k^n$. Indeed $M_k=c_k$ eventually and $S_j=p+(1-p)(1-Delta)^j$. If a block has loss $k-i>k/2$ with $i≥1$, each placement costs at most $(p^k S_(k-i) S_i)^n$ since $(1-Delta)^j≤S_j$ and $S_a S_b≤S_(a+b)$. The covariance bound above saves $exp(-Omega(n min(i Delta,1)))$ against $M_k^n$, absorbing the extra $exp(O(i log n))$ choices relative to $binom(n,k+1)$ since $frac(n Delta,log n)→infinity$ and $lambda$ is small. If every block has loss at most $k/2$, split the losses, including single zeros, into two parts each at least $k/4$. The same bound saves exponentially in $n$.

The relative excess is thus at least $exp(-O(n omega_k))$. Taking $u=(log k)/(4k)$ gives $(1-Delta)^k≤exp(-4k u)=1/k$, attaining the uniform order. Moreover when $k/sqrt(n)→infinity$ in this range, $k log(n/k)$ dominates $n (log k)/k$. In this example the excess then exceeds $M_k^n$, ruling out the absolute estimate on that scale.

*Sharpness in the longer range below.* For $u=(log k)/(4k)$ the lower bound on the relative excess extends throughout @edge-thm. Here $frac(n Delta, log n)→infinity$. To check the single block estimate when $k log n$ may exceed $n$, count $H$ blocks with loss at least $1/Delta$, letting $r$ be the total remaining loss including zeros. There are $exp(O((H+1)k log(exp(1)n/k)+r log n))$ choices by selecting each large block as a set. The product of the $S_j$ and normalized zero factors is at most $exp(-c(H+r Delta))$ for a fixed $c>0$. When $H+r Delta$ is sufficiently large this absorbs the count and the factor $S_k^(-n)$ after taking $n$th powers. Otherwise the count is $exp(o(n))$ and the previous splitting argument applies, using the relative count for $i Delta<1$.

For the excess bound, the number of placements of the unlisted system is $exp(o(n))$. When intersecting it with any listed row pattern, it suffices to test a single independent additional equation, with at most $n^2$ choices. The opposite orientation bound is unchanged. The intersection and next-tail estimates proved with @edge-thm cost $B_k^("eq")(n,n)exp(-Omega(n))$, which suffices by the single block estimate.

== Fixed laws up to a fraction of the size

Keep the alphabet and prime fixed as in @growing-patterns. Here a law is uniform if all its positive weights agree, even if some letters have weight zero. At fixed weights we can count the patterns through a positive fraction of the width. Write $P_k=M_k^n$ for nonuniform weights and $P_k=(m-k)^k M_k^n$ for uniform weights. In both cases $B_k^("eq")(m,n)≥P_k$. At uniform weights assign each of the last $k$ rows to one of the first $m-k$ as an exact copy.

#theorem[
  For every fixed law there are $c_*,gamma_*>0$ such that for $1≤k<m≤n$ and $k≤c_* n$ each rank probability in @growing-patterns is
  $ (1+bold(1)_(m=n)) B_k (m,n)+O(P_k exp(-gamma_* n)). $
  The same sampler has total variation error $O(exp(-gamma_* n))$.
] <fixed-fraction>

In particular the Stirling count for uniform weights extends to this range. For fair signs this overlaps the range of the proportional rank estimate in #cited("RB"), since every fixed multiple of $frac(n,log n)$ is eventually below $c_* n$.

#proof[
  It suffices to treat $k≥3$. Take $k≤2c_* n$ for the tail bound and choose $c_*$ sufficiently small. The estimate in @many-normals with $W=ceil(C_* k)$ holds as above. Put $U=k log(exp(1)n/k)$, so $U/n$ can be made uniformly small.

  *More careful counting.* For a system of $l≤k+1$ short relations on $m'$ positions put $f=max(1,m'-l)$ at uniform weights and $f=1$ otherwise. The systems split into classes $0≤v≤l$ with
  $ "count"≤f^l exp(O((v+1)U)), quad "mass per trial"≤p^l exp(-c v) $
  for fixed $c>0$. Indeed take pivots and bases as sets in increasing order. Each choice of $O(k)$ indices as a set, and each restricted short relation, takes $O(U)$ bits by @sparsecount. The $t$ chosen forms and the other coefficients thus cost $O((t+1)U)$ bits in the system count. At uniform weights the single extra position of each remaining form has at most $f+1$ choices, including omission. This proves the bounds with $v=t$.

  At nonuniform weights count the $j$ distinct extra positions used for forms outside $V$. Choosing them costs $O(U)$ bits, with at most $(j+1)^l$ assignments. As in @almost-maximal, summing over values on $V$ gives mass at most $p^l q^(3t) (c_1/p)^j$, since $S_i≤c_1/p<1$ for $i≥1$. Combined with $p^l rho^t$ this gives the claim for $v=t+j≤l$, by using the former bound when $j$ is larger than a sufficiently large multiple of $t$.

  *Applying the bounds.* For $k$ independent short relations the classes above a fixed large $v$ cost $P_k exp(-Omega(n))$ in total. At bounded $v$, unlisted spaces cost the same by the gap since $inf_k omega_k>0$. Thus no further description of spaces near the maximum is needed.

  In the square calculation with $d_S,d_T<k$, choosing the deleted and retained sets costs $exp(O(U))$. Keep the whole factor $D/32$ of excess after allowing $O(k D/n)$ for reconstruction and the change of size, by taking $c_*$ small. Use $v_S,v_T$ in place of $t_S,t_T$, with $v_T≤d_T≤D$. For $v_S≤C D$ this excess absorbs $exp(O_C (D U))$. At uniform weights we also pay at most
  $ frac(n^(d_S+d_T),(n-k)^k)≤exp(O(U)+D log n) $
  after comparison with $P_k$. When $v_S>C D$ use the row system alone as before, with the same allowance. This proves an exponentially small error on the scale $P_k$.

  In padding, a new short row relation has at most $exp(O(U))$ choices. If $m≤W$, rank loss already gives $k$ independent short row relations by reduction. Otherwise $m-k≥k$, so at uniform weights even $n^(k+1)/(m-k)^k≤exp(O(U))$. Thus the square bound and the bound for $k+1$ column relations on $n-1$ rows both transfer. For the latter, bounded $v$ costs $M_(k+1)^(n-1)$ per system and larger $v$ gives the same exponential saving by the class bounds.

  *Intersections.* The expected number of listed patterns is at most $P_k exp(O(U))$ by the same class bounds. To compare with their union, patterns of large $v$ can again be charged their whole probability. For each other pattern, a different one on the same side supplies at least one independent additional equation from its zero or proportionality constraints modulo $q$. There are at most $q n^2$ possible extra equations, each giving joint cost at most $M_(k+1)^n$. By $M_(k+1)≤p M_k$ the saving absorbs the cost $exp(O(U))$ at bounded $v$ after division by $P_k$, for small $c_*$. On opposite sides, even $exp(O(k log n))$ choices fit by $M_k^(2(n-2k))≤M_k^n p^(k(n-4k))$.

  Finally the same tail estimate at $k+1$ costs $P_k exp(-Omega(n))$ since the extra factor at uniform weights is at most $n$ apart from $p^n$. For $m=k+1$ the next tail just requires the all-zero table. This proves both formulas and the sampling estimate.
]

== The uniform cutoff for varying weights <edge-range>

For $1≤k<n$ put
$ H=n/k, quad Phi_n (k)=frac(2 log n,H)-H log 2+log(4/H). $
This last quantity increases with $k$. Below zero, with any fixed margin, the same formula counts both rank events. Above zero, again with any fixed margin and $k=o(n)$, a varying bit law can defeat it.

#theorem[
  Fix $A,q,eta$ as in @growing-patterns and $epsilon>0$. Uniformly for $1≤k<m≤n$ with $Phi_n (k)≤-epsilon$, both probabilities in @growing-patterns equal
  $ (1+bold(1)_(m=n)) B_k (m,n)+O(B_k^("eq")(m,n) exp(-gamma n omega_k)). $
  The sampler there has total variation error $O(exp(-gamma n omega_k))$. The constant $gamma>0$ and the cutoffs may depend on $A,q,eta,epsilon$.
] <edge-thm>

In particular the estimate holds through $k=n sqrt((log 2)/(2 log n))$. More precisely, writing $L_0=log n$ and $b_0=log 2$, the real zero $k_0$ satisfies
$ k_0/n=sqrt(b_0/(2L_0)) + frac(log(2L_0/b_0)-4b_0,8L_0) + o(1/L_0). $
Indeed at the first term the derivative of $Phi_n$ with respect to $k/n$ is $4L_0+O(sqrt(L_0))$, and it is $(4+o(1))L_0$ throughout a relative $o(1)$ neighbourhood. Taylor expansion gives the display. For $Phi_n (k)→0$, @edge-profile gives the sharp worst coverage. Its proof reuses the comparison below up to the step where the fixed margin is spent.

*Proof strategy.* First retain the probability of each ordinary equality block while counting systems of equations. The only systems still needing attention outside the proposed list have one large class. Once its common value is known, a group of two other rows may have two choices, equality or a reflection. The issue is whether this extra choice pays for prescribing the common value. We express the entire ordinary count as a moment. A lower moment controls the groups left over after the large class has been specified. Only near a two-letter law can the two costs balance. There we compare the two choices directly.

It suffices to consider $k→infinity$ by @growing-patterns. We have $H≥c sqrt(log n)$ and $U=k log(exp(1)n/k)=o(n)$ as in @fixed-fraction. All constants are uniform over the varying law. We use systems of up to $k+1$ independent short relations, with $W=ceil(C_* k)$ for a sufficiently large fixed $C_*$. The constants in the mass bounds below are independent of $C_*$. It affects the constants in the counts only.

=== Retaining the weights of blocks

For a system on $m'≤n$ positions of loss $1≤l≤min(k+1,m')$, use $L,t,I,J,V$ from @system-count. Denote its mass per trial by $F$. We use the placement sum even when $m'>N$. We claim the following bound, including $l=m'$ when we set $B_(m')^("eq")(m',N)=p_0^(m' N)$.
$ sum_"systems" F^N ≤ exp(O(U)) B_l^("eq")(m',N), quad N in {n-1,n}. $
As before count each span once with any admissible choice of pivots. We will also obtain a saving $exp(-Omega(n))$ in place of $exp(O(U))$ except for listed spaces and one family described below.

When $t=0$ match every block to the same block with identity labels, losing at most $q^l$ choices. If a ratio is outside the reduction of $cal(R)$, one whole block must vanish on the alphabet. Replace that block of loss $j$ by $j$ zeros, saving a factor $p^N$ at cost at most $n 2^(k+1)$ further choices. This covers the unlisted spaces with $t=0$.

Now take $t≥1$. For each pivot form outside $V$ write it as a member of $V$ plus a nonzero multiple of a free coordinate, and group these forms by that coordinate. Write $j_i$ for the group sizes, using zero for unused inputs. As before $S_j=c_j/p^j$. For a sufficiently small fixed $epsilon_0>0$ call a group heavy if $S_(j_i)≤1-epsilon_0$ and let $H$ be their number. Put $v=t+H≤l$.

We choose a set $C$ of $O(v)$ free inputs including $I union J$ and the heavy inputs. Call the groups off $C$ regular. Let $r$ be their total size and $e=l-r$. The other $e$ pivot forms, including the chosen $t$, will be called exceptional in this proof. We claim that for a suitable $C$,
$ F≤p^e exp(-c v) product_("regular " i) c_(j_i) $
for a fixed $c>0$. To see this for $H$ larger than a sufficiently large multiple of $t$, just take the indicated inputs for $C$. Sum over the at most $q^(3t)$ assignments on a basis of $V$, as in @almost-maximal. The heavy factors $(1-epsilon_0)^H$ absorb this cost.

*Many independent sets.* In the other case let $M$ consist of a basis of $V$ as rows. Consider its columns off $C$, spanning a space of dimension $d≤3t$. For any small $delta>0$ and large integer $b$ we may enlarge $C$ by $O_(b,delta)(t)$ positions so that these columns contain $b$ disjoint independent sets of size at least $(1-delta)d$ each, for the new $d$. Indeed take successive maximal independent sets. If some set falls short, add the preceding sets to $C$ and restart. The dimension falls by a factor of at most $1-delta$ at a cost of at most $b d$ positions each time.

*Replacing the remaining inputs.* Conditional on inputs in $C$, sum over the possible values $z$ of the contribution to $M$ from the other inputs. For fixed $z$ all exceptional forms are determined. Each regular group uses its own input through affine maps. Write $f_i (x)$ for the product of its $j_i$ pivot masses at input $x$, divided by $p^(j_i)$. By @mass, $bb(E) f_i≤S_(j_i)$. Also for any nontrivial additive character $chi$ on $bb(F)_q$,
$ abs(bb(E) f_i (x) chi(x)) ≤ (1-gamma_0) S_(j_i) $
for a common $gamma_0>0$. Indeed if $bb(E) f_i≤1-eta/2$ use $epsilon_0<eta/4$. Otherwise the input law weighted by $f_i$ and normalized has maximum atom at most $(1-eta)/(1-eta/2)$, giving a uniform gap on the fixed prime field.

Thus by Fourier inversion the expectation of $product_i f_i$ on the event of this particular $z$, including its probability, is at most
$ q^(-d) product_i S_(j_i) sum_chi (1-gamma_0)^(w(chi)), $
where $chi$ ranges over the characters of the span and $w(chi)$ counts the columns off $C$ where it is nontrivial. By Hölder on the $b$ independent sets the sum is at most
$ q^(delta d) (1+(q-1)(1-gamma_0)^b)^d ≤ exp(delta' t) $
for any prescribed $delta'>0$ by choosing $delta$ small and $b$ large. Indeed on any one independent set a uniform character has independent uniform values.

Summing over $z$ gives
$ F≤exp(delta' t) F_0 product_("regular " i) c_(j_i), $
where $F_0$ is the mass of just the exceptional equations, with inputs off $C$ replaced by independent uniform residues. Since $I,J subset.eq C$, the collision bound still gives $F_0≤p^e rho^t$. For $delta'≤-frac(1,2) log rho$ this proves the claim, as $H=O(t)$. If $d=0$ the bound holds without $exp(delta't)$ by direct conditioning. If $d>0$, some chosen pivot form uses a uniform input. In this case $F_0≤(|A| slash q) M_e$. Indeed integrate all $j≥1$ forms using that input first, at cost at most
$ q^(-1)sum_x mu(x)^j≤(|A| slash q)c_j $
by positive correlation of $mu$ and $mu^j$ under the uniform law on $A$. Use @mass on the rest, with the same affine moment bound for every uniform input.

*Counting against a placement.* Match the regular groups with their input as anchor to identity blocks and use $e$ zeros or one further block on the exceptional pivots and a member of $C$, according to $M_e$. This placement has mass $M_e product_("regular " i) c_(j_i)$ on one trial. Given the placement, the number of systems for fixed $v$ is at most $exp(O((v+1)U))$. Indeed use the count in @fixed-fraction. The choices of $C$ and of which positions are exceptional cost $O(U)$ bits. The regular anchors have at most $product_i (j_i+1)≤2^(k+1)$ choices. The remaining single positions lie in $C$, with at most $(1+|C|)^l$ choices.

Since $M_e≥p^(e+1)$, the mass bound disposes of all large $v$ with a saving $exp(-Omega(n v))$ even after counting. Fix the cutoff for $v$ first, using $delta'≤-frac(1,2) log rho$ in the collision estimate. For smaller $v$ decrease $delta'$ further so $exp(delta't)frac(|A|,q)≤1-c$ for some $c>0$. Thus $d>0$ gives a fixed gap. In the case of many heavy inputs above, take the multiple defining that case large enough to give a fixed gap even after division by $p$. For $d=0$ use $F_0≤M_e$. This proves the claimed sum bound, leaving only this last case at bounded $v$ for a finer estimate.

=== Matrices with too few short relations

In the square case let $d_S,d_T,a,b$ be as in @delete-strips, so $1≤a≤b≤k$. We show that this case costs $B_k^("eq")(n,n) exp(-Omega(n))$. Let $t$ refer to the row system.

If $t>C_1 a$ for a sufficiently large fixed $C_1$, just impose the row system. In the preceding comparison extend the exceptional block to loss $e+a$, using fresh indices. Use a single block here even when $M_e$ was attained by zeros. Its mass is at least $p^(e+a+1)$. Specifying the fresh indices costs $O(U)$ bits, so $exp(-c v n)$ absorbs all losses for large enough $C_1$.

Otherwise choose a sufficiently large constant $J_0$ depending on $C_1,q,eta$. If $b≤J_0 a$, use @delete-strips directly with $b'=min(b,3a)$. The gain in its exponent is of order $(a+d_T)n≥k n/J_0$. Even the cost of specifying all short vectors by supports and values is $exp(O(k U))=exp(o(k n))$.

For $b>J_0 a$ keep $b'=J_0 a$ instead, taking $J_0$ integral. We need the estimate in @many-normals for $u≤6 J_0 r$ and fixed translations of the entries. In its proof replace the numbers $50,40$ in the savings by $100(J_0+1)$ and choose the constants accordingly. In summing over subgroups replace $18$ by $2+6J_0$. Fixed translations only change the targets, so use the maximum row probability at a crossing, which is nonincreasing along the subgroup chain as in @precisions. The same argument gives the bound with exponent $7/8$. Now fix $C_*$ so this holds with short cutoff $W-k$.

*Exposing the single inputs.* After deleting pivots, expose the surviving rows corresponding to all the single extra positions of the row system, at most $k$ rows. When reconstructing deleted entries, retain the normalized pivot costs for the grouped forms on the $n-d_T$ surviving columns. For each column bound their product by its maximum over the $q^(3t)$ or fewer assignments on $V$. It now depends only on the exposed rows. Its expectation is at most $q^(3t) product_i S_(j_i)$ by summing over assignments and using @mass. Here we include all groups, even heavy ones. The total reconstruction bound averaged over these rows is therefore at most
$ p^(n(d_S+d_T)-d_S d_T) q^(3t n) exp(O(k d_T)) (product_i S_(j_i))^n, $
since $S_j≥p$. We still need a uniform rank bound on the remaining entries.

The exposed rows are linearly independent modulo $q$ on the required event, by the absence of short relations after deletion. Choose matching pivot columns and expose them. Eliminate the exposed rows as in @residual, giving independent entries with fixed translations before testing. Rank and both dimensions decrease by the number of pivots. A short relation on the complement of weight at most $W-k$ would lift by adding at most $k$ positions. Thus trimming and the two strips apply, decreasing $N$ by at most $k$, with $2s,2t'≤6J_0 r$. As before we sum over the choices of indices, costing $exp(O(U))$. The strip bound is uniform given these exposed entries, so it multiplies the preceding average reconstruction bound.

The exponent of $p$ from reconstruction and the strips together, divided by $n$, is at least
$ d_S+d_T+(7/8)(a+J_0 a-r)-O_(J_0) (k(a+d_T)/n) ≥ k+1+d_T/2+J_0 a/2 $
for $J_0≥8$ and large $n$. As $t≤C_1 a$, this absorbs $q^(3t n)$ for sufficiently large $J_0$. Match all the groups to identity blocks, using one more block to reach loss $k$, possible since $k=o(n)$. This placement costs at least $p^(k+1) product_i S_(j_i)$ per trial. With all single inputs assigned, the row system takes $O((t+1)U)$ bits given the placement. The column system takes $O(d_T U)$ bits directly. This proves the desired saving.

*Rectangles.* For $n-1$ rows bound $d_T≥k+1$ by the sum bound for systems with $l=k+1$ on columns. We have
$ B_(k+1)^("eq")(n,n-1)≤exp(O(k)) n^2 p^n B_k^("eq")(n,n). $
If there are $z≥1$ zeros remove one, using $p_0^(z(n-1))≤p_0^((z-1)n) p^(n-z)$. Otherwise remove a copy using $c_i≤p c_(i-1)$. There are at most $n^2$ inverse choices. On the remaining blocks the extra trial costs at most a factor $exp(O(k))$ by $c_i≥p^(i+1)$. For $m>W$ the ratio of placement counts from $m$ to $n$ rows costs $exp(O(U))$ by $m≥3k$ and at most $2k$ used positions. If $m≤W$, rank loss already gives $k$ independent short row relations. Thus the padding proof applies since the total number of possible new short relations is $exp(O(U))$.

=== The remaining spaces

Take $l=k$ and $t≥1$. At bounded $v$, only $d=0$ in the replacement argument can remain, with $F$ arbitrarily close to $M_e product_("regular " i) c_(j_i)$. We describe this case along sequences with ratio tending to one, as in @almost-maximal. Once more this gives a uniform description whenever the ratio exceeds $1-epsilon$ for sufficiently small fixed $epsilon>0$.

The exceptional forms use only inputs in $C$. Their system is unlisted since it includes $t≥1$ forms admitting two disjoint bases. Indeed a listed space has only zeros and single-input forms in every coordinate parametrization. Apply @almost-maximal to that system, changing the coordinate basis only among $C$ and the exceptional pivots. The other free inputs are unchanged. There are $z$ zero pivots and a large class of $R+1$ multiples of $x$. We have $Delta,tau→0$, $R Delta→infinity$, $S_R-p→0$ and all other nonzero exceptional forms depend on $x$ and just one other free input. Their number times $Delta$ tends to zero. There is a unique heaviest letter. Write $1-delta_2$ for the second largest probability divided by $p$. Then $R delta_2→infinity$ by $S_R-p→0$.

Given success of the exceptional system, $x=z_*$ with probability tending to one at the nonzero value found there. Given this value, the other free inputs of that system have law within $o(1)$ in total variation of their original product law. Indeed the product of the remaining normalized pivot factors lies in $[0,1]$ and has mean tending to one there, by $A_(z_*)=p-o(1)$ and the vanishing contribution of other values.

Thus every regular pivot also uses just $x$ besides its single input, possibly with coefficient zero on $x$. Otherwise its shift at $x=z_*$ involves another free input of the exceptional system. Each value has conditional probability at most $p+o(1)$, whereas at most one shift sends the heavy alphabet $B$ onto itself for the given multiplier. With probability bounded away from zero some letter of $B$ is sent outside, so the normalized group moment is at most $1-p/4$ there. This gives a fixed gap against $S_(j_i)≥1-epsilon_0$ for small $epsilon_0$, a contradiction.

*The resulting form of the system.* Put $K=k-z$, $r=K-R≥1$ and $L=m-k-1≥1$. Apart from the zeros and the large class, there are $L$ free inputs $y_i$, each with $j_i$ pivots of the form $a x+b y_i$, $b≠0$. Now $sum_i j_i=r$ and all groups are light, including those from the exceptional forms since their total size times $Delta$ tends to zero. Some form has $a≠0$. Put $sigma=S_R-p$. For fixed $c>0$, decreasing it as needed,
$ F≤p_0^z p^K S_R exp(-c(sigma+h delta_2)) product_i S_(j_i), $
where $h$ of the $R+1$ coefficients fail to send $z_*$ to the heaviest letter. Indeed at any other $x$ the group with the mixed form used to find $z_*$ loses a fixed fraction by lightness. Use $A_(z_*)≤p exp(-h delta_2)$, $h delta_2=o(1)$ and $A_(z_*)+Z≤S_R$ from @almost-maximal. For some fixed $gamma_1>0$ the sum $A_(z_*)+(1-gamma_1)Z$ is at most $(1-gamma_1)S_R+gamma_1 A_(z_*)$.

This ends the argument along sequences. By choosing the fixed threshold $epsilon$ small enough we may impose this description and bound with $R delta_2≥1$, $R Delta$ as large as needed and $S_R-p≤eta/4$. All spaces failing the threshold have already been bounded using the count against a placement.

For a fixed placement of the zeros, large class and groups, the choices of free representatives and coefficients cost at most $n^(O(1)) C^r binom(R+1,h) q^h$ for a fixed $C$. Here the common coefficient, the large anchor and $z_*$ take only polynomially many choices. The sum over $h$ after the mass saving costs at most $exp(O(R exp(-c n delta_2)))=exp(o(n sigma))$, since $sigma≥(p/2) exp(-2 R delta_2)$ and $n/R→infinity$. We retain a saving $exp(-c n sigma)$ with smaller $c$.

=== The ordinary count as a moment <ordinary-moment>

Fix $z,R$ and return to $H=n/k$. The large class uses $R$ units of loss and the other groups share $r=K-R$ units, where $K=k-z$. We compare with identity patterns having the same $z$ but *any* distribution of the $K$ units. We omit zero weights before dividing. Put $f=m-k=L+1$, the number of groups including singletons. We need $f≥2$ since a mixed form uses a second input.

*One class or many.* Use as unit the weight with all $K$ losses on one class whose entries take the heaviest value. Write $V$ for the entire identity count at this $z$ in these units. Thus
$ Z_*=binom(m,z) p_0^(n z) binom(m-z,K+1) p^(n(K+1)), quad
 V=frac(B_(k,z)^("eq"),Z_*)≥(S_K/p)^n≥1. $
Here $B_(k,z)^("eq")$ denotes the part of $B_k^("eq")(m,n)$ with $z$ zero rows.

To recover the factorials in @patterns, take independent copies of
$ T=U_0 product_(i=1)^n frac(mu(X_i),p), $
where $X_i$ are independent with law $mu$ and $U_0$ is independent uniform on $[0,1]$. Write $T_s$ for the sum of $s$ copies. With $S_0=1$, the multinomial theorem gives
$ frac(bb(E) T_s^l,l!) =
  sum_(j_1+dots+j_s=l) product_(i=1)^s w_(j_i),
  quad w_j=frac(S_j^n,(j+1)!). $
Indeed $bb(E) T^j=S_j^n/(j+1)$. Ordering the $f$ groups and dividing by $f!$ gives the first identity below. Distinguishing one class of loss $K-l$ and ordering the other $L$ groups gives the second, for $0≤l<K$.
$ V &= frac(K+1,f p^n) bb(E) T_f^K, \
  V(l) &= (S_(K-l)/p)^n binom(K+1,l) bb(E) T_L^l. $
The common factorial before ordering and after division by $Z_*$ is $(K+1)!L!$. We have $V(l)≤f V$, and $V(l)≤V$ when $l<K/2$ since then the distinguished class is unique.

Put $P=(bb(E) T_f^K)^(1/K)$, $a=n/K$, $d=p^a$. These identities compare a large class with all ways of splitting it, without choosing a particular split. In fact
$ V=frac(K+1,f)(P/d)^K, quad bb(E) T_L^r≤P^r $
by the power mean inequality. If $P>d$, dividing by $V$ more than pays the excess of $P^r$ over $d^r$, apart from a polynomial factor.

Let $N$ be the total of the unlisted system weights under consideration at $z,R$, divided by $Z_*$. The placement bound gives
$ N ≤ n^(O(1)) C^r exp(-c n sigma) V(r). $
We seek $N/V≤exp(-Omega(n omega_k))$. This suffices since there are polynomially many $z,R$ and $n omega_k$ dominates $log n$.

*Large gaps in the law.* First suppose $n Delta≥C_0 log n$ with $C_0$ sufficiently large. Each occupied group is light, so $j Delta=O(1)$ and
$ product_i S_(j_i)≤exp(-c'(r Delta+tau)) $
by pairing with a letter of weight $p(1-Delta)$ and using $S_j≤1-tau/2$ for $j≥1$. Compare to $V(0)$ by merging all the other pivots into the large class. Reversing this costs $exp(O(r log n))$ choices. Since $S_R/S_K≤exp(O(r/R))$ and we required $R Delta$ sufficiently large, this gives the desired bound, using $sigma≥(p/2)(1-Delta)^k$.

=== Where the two counts could compete <edge-balance>

For the rest of the proof $n Delta<C_0 log n$. Put
$ b=n/R, quad Y=-R log(1-delta_2), quad G=n sigma/p, quad Q=K d. $
Here $G$ bounds the logarithmic gain from allowing all values on the large class instead of prescribing the heaviest one. We will see that $Q$ controls how many pairs can compete with it. We have
$ 1≤Y=O((log n)/b), quad b≥a≥H, quad
 G≥n(1-delta_2)^(R+1)≥n exp(-Y)/2. $
In particular $G≥n exp(-O(sqrt(log n)))$, $Delta=o(sigma)$ and $n omega_k=O(G+n tau)$. We prove a saving exponential in $G+n tau$.

*Very few remaining pivots.* We may assume $r≥c_1(G+n tau)$ with a small fixed $c_1>0$. If $n tau≤C_1 G$ for fixed $C_1$, the comparison with $V(r)$ suffices for smaller $r$. Otherwise use $V(0)$. By lightness,
$ n log S_j ≤ -c_2(b Y j+n tau) quad (j≥1) $
for occupied sizes. Use $S_j≤p+(1-p) exp(-j Y/R)$ with $j Y/R=O(1)$ and separately $S_j≤1-tau/2$. With $l$ occupied groups the log ratio against $V(0)$ is at most
$ G+O(r+log n)+l log n+r log(K l/r) - c_2(b Y r+l n tau). $
Indeed choose the occupied slots in at most $n^l$ ways, the positive sizes in at most $2^r$ ways, and use $(K+1)_r l^r/r!$ for the remaining factorials. Now
$ r log(K/r)-c_2 b Y r ≤ K exp(-1-c_2 b Y)=o(G). $
Also $r log l≤r l$. Take $C_1$ large and then $c_1$ small to obtain the saving.

*Consequences of a failure.* If no uniform saving holds, take a sequence with $N/V≥exp(-o(G+n tau))$, hence $N/V≥exp(-o(r))$. Since $(S_R/p)^n≤exp(G)$ and $V≥1$, the moment comparison gives
$ frac(N,V) ≤ exp(O(r)) binom(K+1,r) d^r. $
In particular $r=O(Q)$. Thus $r/K≤exp(-Omega(H))$, $b-a=o(1)$ and $n r Delta^2=o(1)$. For $1≤j≤r$, Taylor expansion of the bound using the second letter now gives
$ S_j^n ≤ exp(-j ((1-p)b Y-o(1))). $
In the moment formula this implies $bb(E) T_L^r ≤ L^r exp(-r ((1-p)b Y-o(1)))$, by dropping $1/(j+1)$ for each group. Using $V≥1$ in the original comparison and $r≥c_1 G$ gives
$ (1-p)b Y ≤ log L + log(K/r)+O(1) ≤ log n+Y-log H+O(1). $

Since $p≤1/(2-delta_2)$, combining this bound with $G=O(Q)$ yields
$ a log(1/p)+log a-O(1) ≤ Y ≤ frac(2 log n,b)+O(1). $
Here $Y/b=O(1)$. The hypothesis $Phi_n (k)≤-epsilon$ gives $frac(2 log n,H)≤H b_0+log H+O(1)$, where $b_0=log 2$. Therefore
$ a=H+O(1), quad Y=H b_0+log H+O(1), quad
 2 log n=H^2 b_0+H log H+O(H). $
Indeed $a delta_2=o(1)$ and $log(1/p)≥b_0-O(delta_2)$. The same inequalities force $p→1/2$. The set $B$ now contains just two letters since $Delta→0$. Moreover $G,r,Q$ are within constant factors of one another by these bounds and $G≥n exp(-Y)/2$.

*The two costs.* Put $alpha=b Y/2$. We have $tau=O(Q/n)$ and $p=1/2+O(tau+Delta)$. The preceding bound on $(1-p)b Y$ gives
$ alpha=log n+O(H), quad alpha≤log n+H b_0+O(1), quad
 S_j^n≤ exp(-j (alpha-o(1))) quad (1≤j≤r). $
Since all further letters have normalized weight below $1/2$,
$ G=(1+o(1))n exp(-Y), quad n log(S_(K-l)/p)=G+o(G) quad (0≤l≤C Q) $
for each fixed $C$, using $Q delta_2=o(1)$. In particular $log V≥G+o(G)$. On the other hand $P≤(1+o(1))d$. Indeed retaining $P$ in the comparison for $N$ gives
$ (K-r)log(P/d)≤O(r)+log(binom(K+1,r)d^r)≤O(Q) $
and $Q=o(K)$.

Now $Y=2alpha/a+o(1)$ since $b-a=o(1)$ and $alpha=O(H^2)$. Put $g(t)=log t+t b_0-frac(2 log n,t)$, an increasing function. Since $a≥H$ and $alpha≤log n+H b_0+O(1)$,
$ log(G/Q) &=g(a)-frac(2(alpha-log n),a)+o(1) \
  &≥g(H)-2 b_0-o(1)=-Phi_n (k)-o(1)≥epsilon-o(1). $ This is the strict comparison we need. It remains to show why the extra choices of labels can gain at most $Q+o(Q)$ against the ordinary count.

=== Equality and reflection <edge-mixed>

Write $B={u,v}$, with $u$ the heaviest letter. In the large class choose a coordinate taking $u$ when $x=z_*$. Such a coordinate exists since we may require $h delta_2≤1/2$ and $R delta_2≥1$. It is a nonzero multiple of $x$, so $u≠0$. Use this coordinate as $x$ and thus $u$ as $z_*$. There are at most $n$ choices.

*Counting the labels.* At this value of $x$ every map on the other inputs sends $B$ onto itself. Otherwise its group loses a fixed fraction since some letter of $B$ is sent outside and the group is light. For the exceptional forms use the same argument before including the regular groups, since $A_(z_*)=p-o(1)$ and $Z=o(1)$ in @almost-maximal. Thus the fixed near-maximum threshold can be chosen to exclude all such failures.

Use the least label of each group as its input $y$. This composes the other affine permutations with the inverse of one of them. Since $u≠0$, their values at $x=u$ determine both coefficients. Each output is either
$ y quad "or" quad frac(u+v,u) x-y. $
If $u+v=0$ there is no mixed form, which is impossible here. Thus the second choice is a reflection involving $x$. Call a group mixed when both choices occur, counting the input itself. The number $s$ of mixed groups is positive. A pure group has one labelling and a mixed group of loss $j$ has at most $2^j$. These statements hold in the reduced field, including when $v=0$.

At every other value of $x$ a mixed group loses a fixed fraction of $S_j$ since the reflection no longer preserves $B$. The inputs are independent given $x$. Thus after taking out the zero, pivot and group factors, the one-trial bound for the large class is at most
$ (1-theta) A_u + theta S_R ≤ p exp(-c h delta_2+theta sigma/p),
  quad theta=(1-c')^s $
for some fixed $c,c'>0$. Here $A_u≤p exp(-h delta_2)$ and $1-exp(-t)≥t/2$ on $[0,1]$. Summing the choices of the $h$ exceptional coefficients costs $exp(o(G))$ after this saving, as before.

This recount replaces the factor $C^r$ in @ordinary-moment. Only the exceptional central coefficients cost more than a polynomial apart from the explicit $2^j$ choices on mixed groups.

*Few mixed groups.* For $s≤H$ retain the original factor $exp(-c n sigma)$ against the identity placement. Choose the $s$ slots in at most $n^s$ ways. If their total loss is $t$, remove these losses and compare the unmarked slots with $V(r-t)≤V$, padding the vacated slots by singletons. The large class changes from loss $R$ to $R+t$, costing $exp(o(G))$ by @edge-balance. The ratio of falling factorials is at most $(K+1)^t$. Thus the marked slots, summed over their sizes, cost at most
$ (sum_(j=1)^r (2(K+1))^j w_j)^s
  ≤ exp(2s(K+1)exp(-alpha+o(1)))=exp(o(G)). $
Indeed $K exp(-alpha)≤exp(O(H))$, while $G≥n exp(-O(H))$. The choices of slots and the sums over $s,t$ also cost $exp(o(G))$. The saving remains exponential in $G$.

*Many mixed groups.* For $s>H$ we have $theta=o(1)$. The large class now costs at most $p^n exp(o(G))$ after summing its labels. Allow two choices per remaining pivot. The contribution to $N$ is at most
$ exp(o(G)) binom(K+1,r) 2^r bb(E) T_L^r ≤ exp(2Q+o(Q)), $
since $P≤(1+o(1))d$ and $(1+2P)^(K+1)≤exp(2Q+o(Q))$. Thus $G≤2Q+o(Q)$ on the supposed sequence of failure. In the formula for $log(G/Q)$ this forces
$ frac(2(alpha-log n),a)≥2 b_0+epsilon-log 2-o(1), $
so $K exp(-alpha)→0$.

*Charging for pairs on both sides of the comparison.* Put
$ Lambda=K L S_1^n/2≤K P≤(1+o(1))Q, $
using $bb(E) T_f=f S_1^n/2$. For $1≤j≤r$ we have
$ (S_j/S_1)^n≤exp(-(j-1)(alpha-o(1))). $
Indeed in the second-letter bound replace $p$ by $p/S_1≤1/(1+(1-delta_2)^2)$ and $j$ by $j-1$. Therefore the contribution of the systems with many mixed groups is at most
$ exp(o(G)) (1+sum_(j=1)^r (2(K+1))^j w_j)^L ≤ exp(2 Lambda+o(Q)). $
Only the first term matters since the successive upper bounds after it decrease by a factor $O(K exp(-alpha))$.

In the ordinary count take one large class and $l=floor(Lambda)$ equal pairs. This time $l=o(K)$ and $l=o(L)$ since $K S_1^n=o(1)$. Hence
$ V≥(S_(K-l)/p)^n frac((K+1)_l (L)_l,l!) w_1^l
   =exp(G+Lambda+o(Q)) $
by Stirling's formula, also valid for bounded $l$. Consequently failure requires $G≤Lambda+o(Q)≤Q+o(Q)$, contradicting $log(G/Q)≥epsilon-o(1)$. This proves the required saving.

*Conclusion.* The bound outside the patterns is now proved. For intersections on one side add one extra independent equation as in @fixed-fraction and use the sum bound on systems with $l=k+1$. For each first witness we only need the existence of a second. Given the augmented span, the first span has at most $q^(k+1)$ choices and recovers its label. This suffices since $(N-1)_+≤N bold(1)_(N≥2)$ for the witness count. Removing a copy or a zero gives $B_(k+1)^("eq")(m,n)≤n^2 p^n B_k^("eq")(m,n)$ including the all-zero endpoint. The opposite orientation estimate in @fixed-fraction still applies. For the next tail use the sum bound and the case with too few short relations. Both estimates hold for $k+1$ since they used only $k=o(n)$ with $k→infinity$. The endpoint $m=k+1$ requires all zeros. The sampling proof is unchanged. #h(1fr)$square$

== When complementary pairs matter <pair-failure>

A block of ones changes the cost of adding a dependency. Two bit rows may now sum to the block. If there are many such pairs, omitting this second choice can miss nearly all of the rank event.

#proposition[
  Fix $epsilon>0$ and take $k=o(n)$ with $Phi_n (k)≥epsilon$. Put
  $ H=n/k, quad D=(H-1) log 2+epsilon/3, quad
    alpha=log n+D, quad v=exp(-2alpha/n). $
  Take the bit law $p=mu(1)=1/(1+v)$. For either square rank event $E$ in @growing-patterns,
  $ frac(2 B_k (n,n),"Pr"(E))≤exp(-(1-exp(-2epsilon/3)+o(1)) Lambda)→0, $
  where $Lambda=frac(k n,2) (c_1/p)^n tilde.op frac(k,2) exp(-D)$. Thus even the conditional probability of the listed patterns tends to zero.
] <pair-loss>

#proof[
  Here $H→infinity$ and $H=O(sqrt(log n))$. Put $S_j=c_j/p^j=p(1+v^(j+1))$. For $1≤j≤n/(log n)^3$,
  $ n log S_j=-alpha j+O(alpha^2 j^2/n)=-alpha j+o(j) $
  uniformly by Taylor expansion. Thus $Lambda$ has the stated equivalent, $Lambda→infinity$ and $Lambda=o(k)$. Use the baseline
  $ Z_*=binom(n,k+1)p^(n(k+1)), quad G=n v^(k+1). $
  Now $log(G/Lambda)=-Phi_n (k)+epsilon/3+o(1)≤-2epsilon/3+o(1)$. We show that the log gain over $Z_*$ is at most $G+Lambda+o(Lambda)$ for the list and at least $2 Lambda+o(Lambda)$ when we also allow complementary pairs.

  *No large block.* After removing $p^(n k)$, the total weight with all losses at most $k/2$ and any zeros is bounded for $x>0$ by
  $ x^(-k) exp(F(x)), quad F(x)=n x v^n+sum_(1≤j≤k/2) frac(n^(j+1) x^j S_j^n,(j+1)!). $
  Here we used $(n)_b≤n^b$ in @patterns. At $x=2 exp(D)/H$ we have $F(x)=k+o(k)$. Indeed the zero term is negligible and the terms through $n/(log n)^3$ are $n (x exp(-D+o(1)))^j/((j+1)!)$, so the first gives the equivalent. Up to $M frac(n,log n)$ from there, for any fixed $M>1$, use $n log S_j≤-c_M j log n$ from $1-S_j=(1-p)(1-v^j)$. This dominates $log n+j(log(exp(1)n/j)+log x)$. Finally take $M$ large so that above this range $log S_j≤-(3/4) log 2$. Here $j log x≤(n/2) log 2+o(n)$ and $j log(exp(1)n/j)=o(n)$. The same upper bounds apply at smaller $x$.

  Since $log binom(n,k+1)=k(log H+1)+o(k)$ and $n log p=-n log 2+o(k)$, the log ratio to $Z_*$ is at most
  $ -k log x+k-k(log H+1)+n log 2+o(k)=-epsilon k/3+o(k). $

  *One large block.* For loss $k-i>k/2$, its weight after removing $p^(n(k-i))$ is at most
  $ p^n exp(G+beta i), quad beta=2alpha exp(-alpha/H)=o(1). $
  Indeed $n log(1+v^(k-i+1))≤n v^(k-i+1)$ and the derivative of this upper bound in $i$ is at most $beta$. The ratio of $binom(n,k-i+1)$ to $binom(n,k+1)$ is at most $((k+1)/(n-k))^i$. Summing the remaining blocks over all $i$ thus gives a ratio to $Z_*$ at most $exp(G+F(x))$ at $x=frac(k+1,n-k)exp(beta)$. Here $F(x)=(1+o(1))Lambda$ by its first nonzero block term and the same three ranges as before.

  *A larger contribution.* Take $l=floor(2 Lambda)$, prescribe $k-l+1$ rows of ones and $l$ disjoint pairs on the other rows, each equal or complementary. For each pair the probability is
  $ c_1^n+(2p(1-p))^n=(2+o(1))c_1^n $
  since $n(p-1/2)^2=o(1)$. Given the types, one representative per pair and all unused rows have independent entries with largest atom at most $3/4$ eventually. Together with the vector of ones they are linearly independent outside conditional probability $O((3/4)^k)$ by successive projection. Then the rank is exactly $n-k$. Identify and remove the rows of ones, then pass to the quotient by their line. All remaining images are nonzero and the pairs are the only nonsingleton proportionality classes. Thus these successful placements are disjoint.

  Counting gives
  $ frac("Pr"(E),Z_*)≥(1-o(1)) frac(binom(n,k-l+1),binom(n,k+1)) frac((n-k+l-1)_(2l),2^l l!) ((2+o(1)) S_1^n)^l
     =frac((2 Lambda)^l,l!) exp(o(l)). $
  Indeed $l=o(k)$ and $k=o(n)$. The logarithm is at least $(2+o(1))Lambda$ by Stirling's formula. Together with $G/Lambda≤exp(-2epsilon/3+o(1))$ and the upper bound on the list this proves the proposition.
]

== Coincident groups with and without sign changes <coincidences>

The paragraph after #cited("JSS")[Conjecture 1.3, p. 2] allows several groups of coincident rows and zero rows, or the same for columns. It leaves sign changes unspecified. How much of the probability does each interpretation capture?

On a square let $L_k$ mean that there are at most $n-k$ distinct nonzero rows, or at most $n-k$ distinct nonzero columns. Let $S_k$ count rows or columns up to sign in the same test. Each zero contributes one to the loss and a group of $j+1$ nonzero lines contributes $j$. Dropping zeros or shortening groups gives witnesses of loss exactly $k$ whenever the loss is at least $k$.

#corollary[
  In the range of @growing-patterns let $E$ denote either rank at most $n-k$ or rank exactly $n-k$. For real letters,
  $ "Pr"(S_k ∣ E)=1-O(exp(-c n/k)), quad "Pr"(L_k ∣ E)≥2^(-k)(1-O(exp(-c n/k))). $
  For fair signs the second bound is sharp. For complex letters the lower bound holds with $2$ replaced by the largest order $d$ of a subgroup $H$ of $bb(C)^times$ with $x H subset.eq A$ for some $x≠0$. The constant $c>0$ and implied constants depend only on $A,q,eta$.
] <coincidence-bound>

Hölder shows that a label with $D_j (g)=c_j$ uses only symmetries of the law. We need a conclusion for labels _near_ equality when both the law and the block size vary. They preserve a common set of letters, even though their weights can differ.

#lemma[
  Fix $j≥1$, put $s=j+1$ and $a=|A|$, and take $t>0$ with $a^3 t^2<c_j-p_0^s$. There is a nonempty set $U subset.eq A without {0}$ such that every label $g$ with $s(c_j-D_j (g))≤t^2$ satisfies $g_i U=U$ for every $i$. Here all nonzero multipliers are allowed.
] <near-multipliers>

#proof[
  Put $f(x)=mu(x)^(s slash 2)$, $g_0=1$ and take $r=g_i$, $1≤i≤j$. Then
  $ sum_x (f(x)-f(r x))^2 ≤ s(c_j-D_j (g)). $
  Indeed, in the arithmetic-geometric mean inequality on the $s$ numbers $mu(g_i x)^s$, first replace the anchor term and the term for $r$ by two copies of their geometric mean. The product stays fixed and the sum drops by the displayed square. Sum over the union of the supports. Each powered term sums to $c_j$ since its multiplier is nonzero.

  Thus each such multiplier changes $f$ by at most $t$ at every point. As $sum_(x≠0) f(x)^2=c_j-p_0^s>a^3 t^2$, some nonzero letter has $f(x)>a t$. At least one of the $a$ intervals $(l t,(l+1)t]$ for $0≤l<a$ contains no value of $f$ on the nonzero letters. Take $U$ to consist of those above this interval. No such multiplier can move a member of $U$ across the gap. Hence $r U subset.eq U$, with equality by injectivity.
]

*Sharper uniform error.* Let $a=|A without {0}|≥2$, $ell_0 (t)=t$ and $ell_(i+1)(t)=max{1,log ell_i (t)}$. In both bounds of @coincidence-bound, including the complex lower bound, we may replace $n/k$ by
$ frac(n ell_(a-1)(k+1),k). $
For each $a≥2$ this order is best possible in general for $S_k$ and for the lower bound on $L_k$ with factor $d^(-k)$. Positive letters already suffice, with $d=1$.

#proof(of: [@coincidence-bound and the sharper error])[
  With $B=B_k (n,n)$ we have
  $ "Pr"(L_k ∣ E)=frac(B_k^("eq")(n,n),B) (1+O(exp(-gamma n omega_k))). $
  Indeed the identity patterns cover $L_k$, even if a whole block vanishes. The intersection and next-tail bounds in @growing survive since $B≥B_k^("eq")(n,n)≥M_k^n$. Both orientations cancel in the ratio. The same applies to $S_k$ with multipliers restricted to signs. A sign outside $cal(R)$ can occur only on a zero block. If $a=1$ identity labels suffice. Suppose $a≥2$, and write $l(s)=ell_(a-1)(s)$.

  *A single block.* Fix $s=j+1$. Discard placements with $c_j<(1-eta/2) M_j$ at any block. Their contribution is $M_k^n exp(-Omega(n))$ since $M_j≤M_k^(j slash k)$ and there are $exp(O(k log n))$ patterns. Put
  $ F(x)=mu(x)^s/c_j, quad D=frac(D_j (g),c_j), quad R=|cal(R)|. $
  Then $sum_(x≠0) F(x)≥eta/2$. Normalize the $s$ multipliers, including the anchor, by dividing by a most frequent one. This reindexes the sum defining $D$, extending $mu$ by zero and summing over the union of the supports of the factors. It preserves the group generated since the old anchor supplies the inverse of the divisor. The normalized multipliers lie in the fixed finite set $cal(R)/cal(R)$. Dividing by the new value at the original anchor recovers the original tuple. There are $b≥s/R$ copies of the identity after normalization.

  *A common group.* All normalized multipliers occurring in labels with $s(1-D)≤L=epsilon l(s)$ generate a group of order at most $d$ for sufficiently small fixed $epsilon>0$. For bounded $s$ reduce $epsilon$ and apply @near-multipliers. For large $s$ and any such multiplier $r$, the arithmetic-geometric mean inequality on the $b$ identities and one occurrence of $r≠1$ gives, at $u=F(x), v=F(r x)$,
  $ b u+v-(b+1)(u^b v)^(1/(b+1))≤s(1-D)≤L. $
  Thus if $w(x)=1+L/F(x)≤s/(2R)$ then
  $ v≥u (1-w(x)/(b+1))^(b+1)≥u exp(-2w(x)), quad w(r x)≤exp(3w(x)). $
  Starting at a heaviest nonzero letter for $F$, we have $w≤l(s)/6$ for small $epsilon$ and large $s$. After $i$ moves by any of these multipliers, $1≤i≤a-1$, induction gives $w≤ell_(a-1-i)(s)^(1/2)$, so even the next move stays in the support. A shortest exit path would use at most $a$ moves. Each multiplier therefore permutes the finite reachable set, proving the claim.

  *Counting other labels.* The near labels just counted contribute at most $d^j c_j^n$. To sum the rest, let $G$ be generated by all normalized multipliers $r$ with
  $ sum_x (sqrt(F(x))-sqrt(F(r x)))^2≤eta/(4a^3). $
  The empty interval argument of @near-multipliers gives $|G|≤d$. If $h$ normalized positions are outside $G$, pair $min(h,b)≥h/R$ of them with distinct identities. Applying the geometric mean replacement on each pair gives $s(1-D)≥eta h/(4R a^3)$. There are at most $d^j exp(O((h+1) log n))$ labels for each $h$, allowing the normalizing multiplier. The remaining labels also have $s(1-D)>epsilon l(s)$. Using half of each saving and $n/s≥(log n)/(2lambda)$ gives
  $ W_j≤d^j c_j^n (1+O(exp(-c n l(s)/s))) $
  for some fixed $c>0$ by decreasing $lambda$.

  *Keeping the signs.* For real letters compare the sum of all labels with the sum over signs, denoted $W_j^("sgn")$. We must keep the weights of individual sign labels since $2^j$ need not be negligible against the error. For bounded $s$ use @near-multipliers. For large $s$ discard $D≤1-frac(1,log s)$ at cost at most $R^s c_j^n exp(-frac(n,log s))$, negligible for small $lambda$. Consider a remaining normalized label with $h≥1$ positions outside the signs. Of the $m=s-h$ signs let a fraction $alpha$ be positive. Put
  $ H(x)=F(x)^alpha F(-x)^(1-alpha), quad U=sum_x H(x), quad Q=m U+h-s D. $
  Replace the signs by $m$ copies of $H$ in the geometric mean for $D$. Thus $Q≥0$, $m≥b$, $alpha≥1/R$ and $1-U≤frac(R,log s)$.

  We claim $Q≥c'(h+l(s))$ for a fixed $c'>0$. First $H-F→0$ uniformly. Indeed, the sum of the nonnegative differences $alpha F(x)+(1-alpha) F(-x)-H(x)$ tends to zero. Along a subsequence with limiting $alpha<1$ use equality in the geometric mean at any limit of $F$. For limiting $alpha=1$ use the differences directly. For any normalized $r$ outside the signs, $sum_x (sqrt(H(x))-sqrt(F(r x)))^2$ is therefore bounded away from zero. Otherwise by finiteness of the multipliers and compactness a limiting $F$ with positive mass away from zero would be invariant under $r$, impossible for $|r|≠1$. Pair $min(h,m)$ such factors with distinct copies of $H$ to obtain $Q≥c'' h$.

  Suppose $Q<L=epsilon l(s)$ with $epsilon$ sufficiently small. Take one such $r$. The geometric mean inequality above holds with $b,u,v$ replaced by $m,H(x),F(r x)$ and right side $Q<L$. Whenever $H(x)≥F(x)/(2R)$ it gives
  $ w(r x)≤exp(C w(x)) quad "if " w(x)≤s/C, quad w(x)=1+L/F(x), $
  for a fixed $C$. Start as before with $w≤l(s)/(2C)$. With positive signs only, $H=F$ and we can move $a$ times, impossible since $|r|≠1$. Otherwise
  $ H(x)≥F(x)/R-frac(R,log s). $
  At the starting letter $F(x)≥eta/(2a)$. After $i$ moves with $1≤i≤a-2$, the induction gives $w≤ell_(a-1-i)(s)^(1/2)≤sqrt(log s)$. Thus $F(x) log s→infinity$ through step $a-2$, so the required lower bound on $H(x)$ holds and $a-1$ moves are possible. But $U→1$ and $F(0)≤1-eta/2$ require a nonzero opposite pair in the support. There are at most $a-1$ distinct nonzero absolute values, a contradiction. This proves the claim.

  Hence $s(U-D)=Q-h(1-U)≥(c'/2)(h+l(s))$. By convexity in $alpha$, rounding $s alpha$ up or down gives a sign assignment of length $s$ with normalized weight at least $U$ before raising to power $n$. This changes at most $h+1$ positions of the normalized label before reanchoring. A minus sign is available whenever needed since then an opposite pair occurs. Each resulting sign label has at most $exp(O(h log n))$ preimages at fixed $h$, allowing global reversal and undoing the normalization. Thus
  $ W_j≤W_j^("sgn") (1+O(exp(-c n l(s)/s))). $

  Multiply these estimates over the blocks and sum over placements. The function $l(s)/s$ is nonincreasing by multiplying successive ratios, and $l(k+1)/k=O(omega_k)$. A factor $k$ in the errors is absorbed for small $lambda$. This proves both bounds. For a uniform law on a nonzero orbit of size $d≥2$ each placement without zeros has exactly $d^k$ symmetry labels of the same weight. Any other label loses at least a factor $(1-1/d)^n$ by testing the anchor. Thus the literal fraction is $d^(-k)(1+O(exp(-c n)))$, including fair signs.
]

*Sharpness.* Let $k→infinity$ in the range of @growing-patterns and set $s=k+1$. On $A={2^i:i in bb(Z), 0≤i<a}$ take $mu(2^i)$ proportional to $exp(-t_i/s)$ with $t_0=0$ and $t_i=ell_(a-i)(s)$ for $1≤i<a$. Here $d=1$, $M_k=c_k$ and any fixed $0<eta<1-1/a$ works eventually. Prescribe $k$ equal rows and one further row twice their value. The one-column probability $D=sum_(i=0)^(a-2) mu(2^i)^k mu(2^(i+1))$ satisfies
$ 1-D/c_k ≤ exp(-t_(a-1))+sum_(i=0)^(a-2) exp(-t_i) frac(t_(i+1)-t_i,s) ≤ frac(a-1+t_1,s). $
Indeed after cancelling the normalization the denominator is $sum_i exp(-t_i)≥1$. For large $s$, $exp(t_(a-1))=s$ and $exp(t_i)=t_(i+1)$ for $1≤i<a-1$.

Given these rows, expose the others in turn. A fresh row lies in a span of codimension $r$ with probability at most $p^r$ by solving for $r$ coordinates. Thus except with probability at most $sum_(r=k+1)^(n-1) p^r=o(1)$ the rank is exactly $n-k$ and only the prescribed $k$ rows coincide. The chance of any two columns agreeing on the fresh rows is at most $binom(n,2)c_1^(n-s)=o(1)$. When the fresh rows together with the anchor are linearly independent, the proportional class identifies the prescribed positions. Thus for either $E$ the probability of $E$ without $L_k$ is at least $(1-o(1))binom(n,k+1)D^n$. By @coincidence-bound with $d=1$, $B_k=(1+o(1))B_k^("eq")$. Here $B_k^("eq")=(1+o(1))binom(n,k+1)c_k^n$ by the same splitting argument as for the bits above, since $k Delta→infinity$, $frac(n Delta,log n)→infinity$ and the same covariance bound applies. Since all letters are positive this gives
$ 1-"Pr"(S_k ∣ E)=1-"Pr"(L_k ∣ E) ≥ exp(-O(frac(n ell_(a-1)(s),s))). $

*Fixed weights.* In this paragraph we also allow $k≤c_* n$ as in @fixed-fraction after decreasing $c_*$ depending on $mu$. The ratio formula still holds by that theorem and the same intersection estimates. For fixed $mu$ we can replace $n/k$ by $n$ in @coincidence-bound, with constants depending also on $mu$. In the lower bound we can use $h_T^(-k)$ for both real and complex letters, where $h_T$ is the order of the group preserving $T={x≠0:mu(x)=p}$. Put $h_T=1$ if $T$ is empty. In that case $p_0=p$ and $c_j≤p^(j-1)c_1$ with $c_1<p$, so every block has a fixed gap below $M_j$.

Otherwise put $rho=max_(mu(y)<p) mu(y)/p<1$, including zero weights. If a label uses a multiplier outside this group, so does its normalization above. Such a multiplier sends some $x in T$ outside $T$. Here $u≥p$ and $v≤u rho^s$. Since $b+1≤s$, the left side of the geometric mean estimate is at least $p(b-(b+1)rho)$ for large $s$, a positive constant times $s$. For bounded $s$ the fixed gap follows by finiteness and equality in Hölder. To sum a fixed gap against $c_j$, compare within each placement with its identity label, paying $|cal(R)|^k=exp(O(k))$. When $T$ is empty instead replace one offending block of loss $j$ by $j$ zero rows, freeing the anchor. Given the new placement, the possible choices of rows to undo this replacement cost at most $n 2^k$. Both costs are absorbed for small $c_*$ and $omega_k$ is bounded below for fixed weights.

*Fixed law and fixed loss.* For fixed $mu$ and $k$ the literal fraction tends to one if $p_0^k>c_k$, and to $h^(-k)$ otherwise. Indeed for nonuniform weights @main counts zeros and a single block with $h^k$ symmetry labels. By the intersection bound only the identity label contributes to literal equality on this block, up to exponentially small overlaps. Even at a tie the block wins by one power of $n$. For uniform weights the $k$ disjoint pairs lead as in @whole-squares, with the same label ratio. In particular fair bits give a limit of one.

*When the loss grows.* The symmetry group alone can then mislead even at fixed weights. Give $1,-1,2$ masses $p,p,delta p$, where $0<delta<1$ and $p=1/(2+delta)$. The symmetry group is trivial. Yet with $s=k+1$ throughout the range of @growing-patterns,
$ "Pr"(L_k ∣ E)=frac(1+O(exp(-c n)),1+(2^k-1)(2/(2+delta^s))^n), $
where $c>0$ may depend on $delta$. Indeed $M_k=c_k=p^s (2+delta^s)$. By log convexity, merging blocks of losses $i,j≥1$ gives $c_i c_j/c_(i+j)≤c_1^2/c_2<1$. For $l≥2$ blocks this saves $exp(-Omega((l-1)n))$. Relative to $binom(n,k+1)$ the count of labels is at most $n^(l-1) l^(k+l) |cal(R)|^k=exp(o((l-1)n))$, by choosing the extra indices and assigning blocks. In a single block any multiplier other than a sign permits at most one anchor letter, costing at most $p^(s n)$ and saving exponentially against $c_k^n$ even after $|cal(R)|^k$ choices. Each nonidentity sign label excludes just the letter 2 and costs $(2p^s)^n$. Counting these labels gives the display. For $k=floor(b log n)$ with fixed $b>0$, choose $delta$ so small that $b log(1/delta)>1$. Then $n delta^s→0$ and the fraction is asymptotic to $2^(-k)$.

== One shared input beyond the cutoff <centered>

In @pair-loss several pairs use the same row of ones. We now allow a common row to enter many relations without prescribing its value. With this change the pattern sum works through a small *linear* loss, uniformly over the weights. We first describe the spaces over the original field. In particular, their definition uses no prime.

*Two finite sets.* Use the ratios $cal(R)$ of @patterns. Form $cal(D)$ by solving
$ t_i=a x_i+b y_i quad (i=1,2), quad x_1 y_2≠x_2 y_1, $
on all pairs of triples $(x_i,y_i,t_i) in A^3$. Keep the distinct pairs $(a,b)$ with $a b≠0$. These are fixed tables for the alphabet, including its letters of mass zero.

*The enlarged list.* Include the ordinary patterns in @patterns. For each further space choose zero coordinates, one central class and at least one other group, with $m-k$ groups counting the central class. The least label in each group is free.
- Write $x$ for the central free coordinate. Its class consists of nonzero multiples of $x$ using $cal(R)$.
- In each other group write $y$ for its free coordinate. Every other coordinate there is $b y$ with $b in cal(R)$ or $a x+b y$ with $(a,b) in cal(D)$. Call the group mixed if the latter occurs.
- Require a mixed group. If there is just one, require the least label in its union with the central class to be central.

Each description gives a space $V$ of codimension $k$ on $m$ coordinates. Put
$ C_k (m,n)=sum_V F(V)^n, quad F(V)="Pr"((X_1,dots,X_m) in V) $
for independent letters of law $mu$. On the two letters $0,1$ a mixed group can contain $x-y$, which on $x=1$ is the complement of $y$.

#theorem(main: true)[
  For fixed $A$ and $eta>0$ there are $c,gamma>0$ such that uniformly for $p≤1-eta$, $1≤k<m≤n$ and $k≤c n$, the probabilities of rank exactly and at most $m-k$ are each
  $ (1+bold(1)_(m=n)) C_k (m,n) + O(B_k^("eq")(m,n) exp(-gamma n)). $
  Choosing a space with weight $F(V)^n$ and drawing independent columns conditioned to lie in it, with a fair choice of orientation on squares, gives total variation error $O(exp(-gamma n))$ for either event. Given the fixed alphabet tables, rational weights allow exact evaluation of $C_k$ and exact sampling of this mixture in polynomial bit cost, in expectation for sampling.
] <center-thm>

The error is measured against the identity terms alone even when the new terms dominate. Here is a check at the smallest size permitting a mixed group. For fair bits and three rows, at loss one we have
$ C_1 (3,n)=6 dot 2^(-n)+3 (3/8)^n. $
The ordinary choices are three zero rows taken one at a time and three equal pairs. The further equations each say that one row is the sum of the other two. Each accepts three of eight triples. At $n=3$ the sum exceeds one even before we count columns. It is the expected number of witnesses. The approximation to a probability is asymptotic.

=== Recognizing a space

Restrict the coordinate functions to $V$. Delete zeros and identify proportional nonzero functions as one point, retaining their labels. Regard three distinct points as collinear if their functions span a plane. In a presentation with central point $x$, the different groups off $x$ give independent directions modulo $x$. Each collinear triple therefore lies in the plane of $x$ and one mixed group. Indeed in a dependence on three distinct points every coefficient is nonzero, so a group off $x$ cannot occur just once. Conversely every mixed group together with $x$ gives such a line.

With two or more such lines their intersection determines the central point. With one line any of its points can serve as the centre, and the least-label rule selects one. This assertion concerns the geometry before testing the coefficient tables. We test only the canonical coefficients. Below we show that a missing coefficient forces a further relation on the inputs. All points outside that line are independent modulo its plane. In either case the other groups are recovered by direction modulo the centre, and their least labels together with the central representative form a basis. The coefficients are now unique. With no such line an ordinary pattern is recovered by proportionality alone. Thus the sum counts each space once. This argument works over the residue field as well.

=== Proof of the probability and sampling estimates

*An auxiliary prime.* Run the proof of @special with the additional requirement that all nonzero minors through order three on $A union {0}$ map to units. This is a finite requirement depending only on $A$. Use this prime throughout the present proof. In particular every set of letter triples has the same rank before and after reduction, by testing minors. In particular nonzero letters stay nonzero. The distinction matters already on ${1,2,3}$, where the six products remain distinct modulo $11$, but the rows $(1,2,1),(2,1,3),(3,1,1)$ have determinant $11$.

Every member of $cal(D)$ reduces to the solution on the same two triples. A third letter triple satisfies that equation exactly when the three-row determinant vanishes. Hence membership is preserved in both directions. Distinct pairs remain distinct since two sets of defining triples for the same residue equation together have rank two and thus give the same complex solution. The same claims for scalar multiples follow from @special. Nonzero coefficients stay nonzero by the two-row minors. By the preceding recognition argument distinct listed spaces remain distinct and have unchanged one-trial masses.

Call a residue system *centred* if it has the displayed form allowing all nonzero field coefficients in place of the ratios and all pairs with $a b≠0$ in place of $cal(D)$, or uses only zeros and proportional classes. Take its canonical description by the same rule. If a scalar coefficient is missing from $cal(R)$ the input of that scalar must vanish on every satisfying letter vector. For a missing mixed pair take all letter triples satisfying its pivot equation. Their input pairs cannot span two dimensions, or the two corresponding triples would supply an entry of $cal(D)$. Thus in either case a further equation on at most two free coordinates holds for every such vector. If the input span is zero one can impose either input zero. The extra equation is independent of the system since its inputs are free.

*Why a fixed fraction is allowed.* Use $3≤k≤2 c n$, $U=k log(exp(1)n/k)$ and $W=ceil(C_* k)$ as in @edge-range. We recall precisely the two estimates needed from the first part of that proof, before @ordinary-moment.
+ The sum of the $N$th powers of the one-trial masses of the spans of $l$ independent short equations on $m'$ positions is at most $exp(O(U)) B_l^("eq")(m',N)$ for $l≤min(k+1,m')$ and $N=n-1,n$. Here we take the mass of the solution space and count each equation span once. At $l=k$, the sum over systems which are not centred has factor $exp(-Omega(n))$ in place of $exp(O(U))$.
+ The rank tail with fewer than $k$ independent short equations on the row side, and on both sides for squares, costs at most $B_k^("eq")(m,n) exp(-Omega(n))$.

For the first estimate stop at the common input $x$ in the description of the remaining spaces. The classes with large $v$ save $exp(-Omega(n v))$ before paying $exp(O((v+1)U))$. For bounded $v$ the gap outside the description is fixed. Indeed a sequence with ratio tending to one gives the stated form eventually by @almost-maximal and the argument for the regular inputs. That argument uses only the one-trial law. Thus $U/n$ sufficiently small absorbs the counting costs. There is no need here to sum the exceptional coefficients using $n/R→infinity$.

For the second estimate choose the constants $C_1,J_0,C_*$ of the strip argument in that order. The enlarged height in @many-normals only requires a sufficiently small fixed upper bound on $k/n$. In particular $N≥n/2$, $W≤N/2$, the cutoff $W-k$ is sufficient by increasing $C_*$, and the rounding cost $r(r+u) log q$ with $u≤6 J_0 r$ is a small fraction of $N r$. For $t>C_1 a$ the loss from extending the exceptional placement is at most $|A|^(a+1)$ per trial and is absorbed by $exp(-Omega(v))$. For $b≤J_0 a$ the gain $Omega(n k/J_0)$ in the exponent pays $O(k U)$. In the other case the error $O_(J_0)(k(a+d_T)/n)$ in the exponent divided by $n$ fits with room to spare. After paying $q^(3t n)$ the gain $Omega(n(a+d_T))$ pays $O((t+1+d_T)U)$ since $t≤C_1 a$. There is room for the extra block as $2k+1≤n$. Finally in padding, the ratios of placement counts and the choices of new short equations cost $exp(O(U))$ against fixed exponential savings. All these absorptions hold at once on decreasing $c$ since $U/n≤2c log(exp(1)/(2c))$. For bounded $k$ we can also use the missed-event bound in @growing-patterns.

*From spans to probabilities.* A centred system outside the tables entails one extra short equation as just proved. Charge it to one extension of its equation span of dimension $k+1$. Such a span contains fewer than $q^(k+1)$ subspaces of dimension $k$ by counting hyperplanes. This multiplicity is $exp(O(k))$, absorbed in $exp(O(U))$. Hence the first estimate bounds the omitted mass on that side by
$ q^(k+1) exp(O(U)) B_(k+1)^("eq")(m,n)
 ≤ q^(k+1) exp(O(U)) n^2 p^n B_k^("eq")(m,n). $
Here we removed one copy or zero, including when the next loss gives the all-zero table. The same estimate bounds excess incidences on one side. For every listed space with a second witness, adjoin one independent equation from that witness. This counts each first space at most once per extension even when many second witnesses are available. It also suffices to bound the next tail, using the two estimates at the next loss where needed. We keep $k≤c n$ for the conclusion.

On squares each pattern uses at most $2k+1$ positions in its equations. Indeed there are $k$ pivots, at most $k$ other group representatives and one centre. Testing on the two rectangles outside the common positions costs at most $M_k^(2(n-2k-1))$ per pair by @mass. The $exp(O(k log n))$ pairs still give an exponentially small contribution against $M_k^n$ for small $c$. For $k=1,2$ the ordinary list already misses exponentially little by @growing-patterns, and the same intersection and next-tail arguments apply.

Every listed space imposes $k$ independent complex equations, so its matrices belong to the tail. The two estimates and the incidence bounds now give both equivalent probabilities with the stated error. The density of the sampler relative to the original law is the number of witnesses divided by its expectation. The absolute discrepancy identity at the end of the proof of @growing-patterns gives the claimed sampling error since $C_k≥B_k^("eq")$.

=== Evaluating the enlarged sum <center-draw>

Sum over the central row first. Once its histogram is fixed, different groups can be counted separately. This avoids enumerating the strings of length $n$ or the spaces.

For a histogram $h$ of length $n$ on $A$ put
$ N(h)=frac(n!,product_x h_x !), quad
 W(h)=product_x mu(x)^(h_x), quad
 L(h)=sum_(b in cal(R)) product_x mu(b x)^(h_x). $
Use $0^0=1$. Given the central row of type $h$, let $J$ be a joint histogram for it and another free row. Write $g$ for the second marginal. Let
$ N(J∣h)=frac(product_x h_x !,product_(x,y) J_(x y) !),
 quad D(J)=sum_((a,b) in cal(D)) product_(x,y) mu(a x+b y)^(J_(x y)). $
In this display $x,y$ range over the letters independently. The first factor counts the possible second rows for this particular central row.

On fixed label sets of size $s≥1$ the weights for a central class, a pure group and a mixed group respectively are
$ C_h (s)&=W(h) L(h)^(s-1), \
  P(s)&=sum_g N(g) W(g) L(g)^(s-1), \
  M_h (s)&=sum_(J∣h) N(J∣h) W(g)
    lr(( (L(g)+D(J))^(s-1)-L(g)^(s-1) )). $
In the last sum the first marginal is $h$. The least label fixes each free row. Every other label chooses its coefficients independently given the free rows. The difference requires at least one mixed choice.

Use $C_h,P,M_h$ also for their exponential generating functions in $t$, truncated at size $m$. Put $I_h (t)=integral_0^t C_h' (v) M_h (v) dif v$. Then with $u$ marking the number of free rows,
$ C_k (m,n)=m! [t^m u^(m-k)] exp(t p_0^n+u P)
  lr((1+sum_h N(h) lr((u^2 I_h+u C_h sum_(j≥2) frac((u M_h)^j,j!))))). $
The three terms correspond to no mixed group, just one, and at least two. In $I_h$ a central class of size $c$ and a mixed group of size $s$ split their labels in $binom(c+s-1,c-1)$ ways, since the least label must be central. Differentiation and integration supply exactly this factor. The exponential for the other groups forgets their order.

For fixed $A$ there are at most $(n+1)^(|A|^2)$ joint histograms. The truncated products and coefficient extractions thus require only polynomially many operations. For masses with common denominator $B$ one can use integer weights and divide by $B^(m n)$ at the end. Use labelled counts in the products, choosing the group of the least remaining label first for an unordered family. Each description and its array use $O_A (m n+m log m)$ bits. Each individual array weight is at most $B^(m n)$, so the sums also have polynomial bit size.

For sampling, expand the difference in $M_h$ by the number of mixed choices, from one through $s-1$. Follow each sum backwards in proportion to its nonnegative summands. Choose subsets uniformly under the least-label rules, shuffle the central string uniformly within its type, then shuffle the other free rows within each central-letter class according to $J$ for mixed groups. Use independent shuffles of type $g$ in pure groups. Finally draw coefficients with their product weights in $L$ or $D$. This draws each pair of a space and a satisfying array with weight proportional to the array probability. Uniform integers by rejection from random bits give the expected polynomial cost. #h(1fr)$square$

= The fraction captured at the transition <edge-window>

Condition on the rank loss. How often can every pattern in @patterns fail? At a fixed negative margin @edge-thm gives a vanishing probability. A fixed positive margin allows failure with probability tending to one (@pair-loss). Here we resolve the intervening ranks. The answer also measures the effects of changing the rectangle or adding a rare letter.

Use the alphabet, atom bound $p≤1-eta$ and two rank events of @center-thm. An ordinary witness means a pattern in $B_k$, including either orientation on squares. Write $P$ for the probability of the rank event and $R$ for the probability of at least one ordinary witness given that event. Put $tau$ equal to the total mass outside the two heaviest letters. Throughout this section
$ H=n/k, quad b=log 2, quad d=2^(-H), quad Phi=Phi_n (k)=frac(2 log n,H)-H b+log(4/H)→0. $
Thus $H tilde.op sqrt(frac(2 log n,b))$. We allow real $k$ to specify a centre and take integer $k$ in probability statements. The ratio $H$ counts columns per lost rank.

#theorem(main: true)[
  There is a centre $k_*$ depending only on $n$, specified in @edge-formula. With $H_*=n/k_*$ and $w_*=2^(H_*)/(2 b H_*)$ it satisfies
  $ Phi_n (k_*)=frac(2 b+1/6,H_*)+frac(16,9 H_*^2)+O(H_*^(-3)). $
  If $(k-k_*)/w_*→x$ in the extended real line, then uniformly over $k<m≤n$ and the allowed weights,
  $ R ≥ frac(1,1+exp x)-o(1). $
  For each $eta<1/2$ a suitable sequence of bit laws biased towards 1 attains the bound on squares.

  More precisely, let $x$ be finite and suppose
  $ Y=frac((n-m)d,H^2)→y, quad Z=k^2 d tau→z, quad 0≤y,z≤infinity. $
  Then
  $ R ≥ frac(1,1+exp(x-frac(13 y,6)-frac(8 z,3)))-o(1). $
  For finite $y,z$ prescribe the masses on all letters except the two heaviest, $a_1,a_2$ in decreasing order. Optimizing their split attains this bound if
  $ eta<1/2, quad a_1≠0, quad a_1+a_2≠0. $
  If any of these three conditions fails then $R→1$ for every feasible split. An example attaining the bound uses $lr({0,1,3})$ with mass $tau$ on 3 and 1 heaviest.

  Both assertions hold also for $frac((1+bold(1)_(m=n)) B_k (m,n),P)$ and for one minus the total variation error of the ordinary sampler in @sampling-patterns.
] <edge-profile>

The window contains a diverging number of ranks. Shifting from $k_*$ to $k_*+w_* log 3$ changes the worst coverage from one half to one quarter, allowing rounding. At the old centre $Phi=0$ the coverage still tends to one. The expansion for $Phi_n (k_*)$ locates the shift, but truncating it does not locate individual ranks in the window.

*Three contributions.* A large class of equal rows can take different common values in different columns. Prescribing the value one costs probability, but lets each remaining pair choose between equality and complementation. Either type of large class must also compete with ordinary patterns in which the loss is divided among many small classes. The best bias for the complementary pairs is just strong enough to suppress this last contribution.

== Computing the centre <edge-formula>

To compute $k_*$ take $f=n-k$. For the proof we allow $f=m-k$, the number of free inputs, whenever $s=k/f→0$. We shall show that only such rectangles can compete. A group with $j$ extra rows has factorial divisor $(j+1)!$. Its generating function and its mean at argument $v$ are
$ W(v)=sum_(j≥0) frac(v^j,(j+1)!)=frac(exp(v)-1,v), quad M(v)=frac(v W'(v),W(v)). $
For $a>0$ small let $v=v(a)$ solve $M(v)=a$. Define
$ C(a)=log(frac(2a,v))-1+frac(log W(v),a)
  =a/6-a^2/18+O(a^3). $
Indeed $log W(v)=v/2+v^2/24+O(v^4)$ and $v=2a-frac(2a^2,3)+frac(4a^3,9)+O(a^4)$. These functions extend continuously to zero.

Let $alpha$ measure bias, with $alpha=log f+(H-1)b+o(1)$. We will take $alpha=-n log(c_1/p)$, the cost per pair after the heaviest atom is divided out. Put
$ alpha_* &= log f+(H-1)b+C(s), \
  t &= frac(f exp(-alpha),2), quad B=frac(2 alpha,H), quad q=H exp(-B). $
Thus $t tilde.op q tilde.op d$, since $|log(f/n)|=O(log H)$ and $Phi→0$. For $0≤u≤20d$ set
$ A(u)=-u-(1-u)log(1-u), quad
  J_1(u)=H log(1+exp(-B(1-u))), quad J_2(u)=0. $
For $i=1,2$ put
#eq[$ P_i (alpha)=max_(0≤u≤20d) lr({A(u)+J_i (u)+u[1+log(frac(i t,u))+C(s u)]}). $] <edge-max>

Here $k u$ measures the loss outside the large class. The term $A$ charges for taking those positions out of the class. Ordinary groups gain $J_1$ by allowing the class to vary. Complementary pairs instead gain the factor two in $i t$. The comparison uses the following log weights divided by $k$, after removing the common factor $Z_0=binom(m,k+1)p^(n(k+1))$.

#table(
  columns: (1.7fr, 1fr, 1.8fr),
  align: left,
  tcell[Contribution], tcell[Log weight per loss], tcell[What fixes the scale],
  [Dispersed ordinary groups], [$alpha_*-alpha$], [All $f$ groups share the loss],
  [Ordinary large class], [$P_1(alpha)$], [Its common row can vary],
  [Prescribed large class], [$P_2(alpha)$], [The other groups can mix],
)

The table gives the comparison for bits. We give the errors and the changes for additional letters below. Solve near $alpha_*$ for $hat(alpha)$ and put
#eq[$ alpha_*-hat(alpha)=P_1(hat(alpha)), quad
   D_f=k(P_2(hat(alpha))-P_1(hat(alpha))). $] <edge-odds>
Use the unique zero of $D_(n-k)$ in $|Phi|≤H^(-1/2)$ for $k_*$. These equations involve just scalar functions, even though the number of possible row partitions grows rapidly.

== Two slopes and three estimates <edge-slopes>

Write $F_i=A+J_i$. The last term inside @edge-max is
$ u log(frac(2i s t,v))+frac(log W(v),s), quad v=v(s u). $
Its partial derivative in $v$ vanishes at this choice. Its derivative in $u$ is therefore $log(frac(2i s t,v))$, strictly decreasing. Since $F''_i=-1+O(d+H^2d)$ on this interval, the maximum is unique, at
$ v(s u_i)=2i s t exp(F'_i (u_i)), quad u_i tilde.op i t. $
Indeed the derivative starts positive and is negative at $20d$. Replacing 20 by any larger fixed constant leaves the maximum unchanged. In particular $P_i=O(d)$ and
$ P'_2=-u_2, quad P'_1=-u_1+partial_alpha J_1(u_1), quad
  partial_alpha J_1(u_1) tilde.op -frac(2d,H). $
Thus @edge-odds has a unique solution $hat(alpha)=alpha_*+O(d)$. The log advantage of the third row in the table over the first increases with slope $1+o(1)$ per loss. Its advantage over the second decreases with slope $-d(1+o(1))$. This difference of scales lets us estimate the dispersed contribution less precisely.

By @center-thm and its incidence proof,
$ frac((1+bold(1)_(m=n))B_k,P)
   =frac(1+O(exp(-c n)),1+E), quad E=frac(C_k-B_k,B_k). $
The same estimate holds for $R$. Intersections and the next tail cost $O(B_k exp(-c n))$. For sampling, absence of any witness gives a lower bound $1-R$ on total variation. On arrays in the event with exactly one ordinary witness, conditioning either law gives the same distribution, since the sampler weights by the number of witnesses. The sampler puts all but $O(exp(-c n))$ there, using $j≤2(j-1)$ for $j≥2$ in the incidence bound. Thus its error is $1-R+O(exp(-c n))$.

We shall prove
#eq[$ E≤exp(D_(n-k)+o(1))+o(1) $] <edge-excess>
and attain the exponential term with bits. The final additive error allows us to work on any sequence where $E$ stays bounded below by a positive constant. All constants in this section can depend on the fixed alphabet and $eta$. We use repeatedly that $d (log n)^j→0$ and $k d^j→infinity$ for every fixed positive $j$.

== Which laws can compete? <edge-survive>

First work in the notation of @edge-range. Each extra space in $C_k$ reduces injectively, with unchanged mass, to an unlisted span of $k$ equations of support at most three. This follows from the minors and the recognition of mixed groups in @center-thm. Choose one presentation per span.

Apply the fixed savings up to _The remaining spaces_ in @edge-range. In the last case of bounded $v$ there, we need the sequential conclusions about near equality. Given a comparison placement, the number of systems at bounded $v$ is $exp(O(U))$ for $U=k log(exp(1)n/k)=o(n)$. Discard mass ratios per trial below $1-sqrt(U/n)$, at total cost $exp(O(U)-sqrt(n U)) B_k$. We may then use the near-equality conclusions uniformly by taking any sequence of surviving systems. In particular there is a large central class with $R_0+1$ positions, writing $R_0$ for the old $R$. Let $j_0$ be the number of zeros, $K=k-j_0$ and $r=K-R_0$.

*The two preliminary comparisons.* The large-gap case in @ordinary-moment costs $o(B_k)$ since $n omega_k≥c H log(k+1)$. At each fixed $j_0,R_0$ keep only contributions at least $n^(-4)B_k$. Their ratio to the identity sum with the same zeros is at least $n^(-4)$, enough for @edge-balance since $G≥n exp(-O(H))$. Keep only systems with more than $(log n)^2$ mixed groups. Indeed the few-group estimate in @edge-mixed works to this cutoff, since
$ O((log n)^3+(log n)^2 exp(O(H)))=o(G). $
Repeat the $n^(-4)$ test. Together these tests discard $O(n^(-2)) B_k$.

Let $delta=-log(1-delta_2)$, $alpha_0=frac(n delta,2)$, $a=n/K$. The first use of the margin in @edge-balance needs only $frac(2 log n,H)≤H b+log H+O(1)$. The second now gives
$ log(G/Q)=g(a)-frac(2(alpha_0-log n),a)+o(1)≥-o(1), $
with $g(a)=log a+a b-frac(2 log n,a)$. The first many-group comparison in @edge-mixed gives $G≤2Q+o(Q)$. As $g(a)≥g(H)=2b-o(1)$, we have $frac(2(alpha_0-log n),a)≥b-o(1)$ and $K exp(-alpha_0)→0$. We may therefore charge for pairs in both counts, obtaining
$ G≤Lambda+o(Q)≤(1+o(1))Q, quad Lambda=frac(K(f-1) S_1^n,2), quad Q=K p^a. $
Here $S_j=c_j/p^j$. Hence all three quantities are equivalent. Since $g'≥b$ and $alpha_0≤log n+b H+O(1)$, we obtain
$ a=H+o(1), quad alpha_0=log n+b H+o(H), quad Q tilde.op k d, quad r=O(k d). $
For the last two statements use $r=O(Q)$, $tau=O(Q/n)$ and $p=1/2+O(tau+delta)$ from @edge-balance. The two heavy letters now have masses $p,p exp(-delta)$, so the two definitions of $tau$ agree.

*Effective bias.* Return to our new notation and use
$ alpha=-n log S_1=alpha_0+n tau+O(n tau^2+n delta^2). $
Since $Lambda tilde.op k d$, we have $alpha=log(f-1)+(H-1)b+o(1)$ and $n tau=o(H)$. In particular $k tau=o(1)$ and $exp(-n delta)=o(n^(-2))$.

To see that $k/f→0$, condition on the uniform factors $U_i$ in @ordinary-moment. By Jensen's inequality and the bound there on the $K$th norm of $T_f$ in the competing case,
$ 1≤norm(frac(1,f) sum_(i=1)^f 2 U_i)_K
   ≤frac(2 norm(T_f)_K,f S_1^n)≤(1+o(1))(f-1)/f. $
The norm on the left decreases with sample size by conditioning after deleting one random term. If $f=O(K)$, increase the size to $c floor(K/2)$ for some fixed integer $c$. Take $floor(K/2)$ independent blocks of size $c$. The arithmetic mean dominates the geometric mean of the block averages. Taking the moment of order $2 floor(K/2)$ gives a norm at least $sqrt(1+1/(3c))$, a contradiction. This proves the claimed range of $s$ and $alpha$.

== Counting the three contributions <edge-three>

By @edge-mixed the heaviest letter $a_1$ is unique and nonzero, and $a_1+a_2≠0$ since a mixed group occurs. We can preserve these finitely many nonzero sums when choosing the auxiliary prime. Also $p=(1-tau)/(1+exp(-delta))>1/2$ eventually since $n tau=o(H)$ and $n delta tilde.op 2 log n$. This proves necessity of all three conditions in @edge-profile.

Use units of $Z_0$ throughout this comparison. Write $N$ for the retained extra weight, so
$ E=N/(B_k/Z_0)+o(1). $
In the ordinary sum first take just identity groups and no zeros. Define
$ w(j)=n log S_j+alpha j, quad U(v)=sum_(0≤j≤k/2) exp(w(j)) frac(v^j,(j+1)!). $
Here and below $j$ counts the extra rows in a group. Ordering the $f$ groups, then distinguishing a group using more than half the loss if one exists, gives the exact contributions
$ L_0 &= frac((k+1)! exp(-k alpha),f p^n) [v^k] U(v)^f, \
  L_1 &= sum_(0≤r<k/2) (k+1)_r exp(-r alpha) (S_(k-r)/p)^n [v^r] U(v)^(f-1). $
Indeed division by $Z_0$ leaves the common factorial $(k+1)!(f-1)!$. Divide by $f!$ in the first case and by $(f-1)!(k-r+1)!$ in the second, apart from the slot factorials in $U$. In particular $B_k/Z_0≥L_0+L_1$.

*Why the third count has twice the argument.* Choose a fixed $c_0≥20$ large enough that the retained terms have $r≤c_0 k d$. We claim
#eq[$ N≤(1+o(1)) sum_(0≤r≤c_0 k d) (k+1)_r exp(-r alpha) [v^r] U(2v)^(f-1). $] <edge-twice>

At the central input singled out in @edge-mixed every central entry is one of $a_1,a_2$, by near equality. The number $h$ of exceptions to $a_1$ satisfies $h delta=o(1)$ while $R_0 delta→infinity$. Use the least position assigned $a_1$ as input $x$, so that the assignment determines the central coefficients. Each remaining group, with its least position as input $y$, uses only the maps
$ y, quad ((a_1+a_2)/a_1)x-y. $
Changing the input within this group simply interchanges the labels if it uses the reflection. Its normalized one-trial weight at $x=a_1$ is at most $S_j$ by Hölder, and at least $(1-tau) exp(-(j+1)delta)=1-o(1)$ by the two heavy letters. Here normalization divides by $p^j$ and $j delta≤c_0 k d delta=o(1)$.

For every other $x$, each mixed group loses a fixed fraction. The reflection can preserve the heavy pair only at $x=a_1$ over the odd field. Since there are more than $(log n)^2$ mixed groups, and the central assignment has mass $p^(R_0+1)exp(-h delta)$, keeping just $x=a_1$ changes the weight by a relative $o(1)$ even after $n$ trials. Summing exceptions costs at most $(1+exp(-n delta))^(R_0+1)=1+o(1)$.

Order the $f-1$ remaining groups, including singletons. After division by $Z_0$ the factorial and zero-row factors outside the slots are
$ frac((k+1)_(r+j_0),j_0 !) (p_0/p)^(n j_0). $
Since $p_0/p≤exp(-delta)$, summing over $j_0$ costs at most $exp((k+1)exp(-n delta))=1+o(1)$ times $(k+1)_r$. Each slot allows at most $2^j$ labels. This proves @edge-twice, since a recorded description specifies just one space. In particular the choices of central representative and of $j_0,R_0$ leave no polynomial factor.

== Estimating the two large classes <edge-large>

We prove, with $Z=k^2 d tau$ as in @edge-profile,
#eq[$ log L_1 &≥k P_1+(2+o(1))Z-o(1), \
  log N &≤k P_2+o(Z)+o(1). $] <edge-two-bounds>
When $Z$ is bounded, the first bound is an equality up to $o(1)$. The second is attained to the same log precision as a lower bound on $(C_k-B_k)/Z_0$ for any ordered pair satisfying the conditions of @edge-profile, provided $alpha=log f+(H-1)b+o(1)$ and $Z$ is bounded. This last assertion requires no initial assumption that $E$ is large.

*The common row.* On $r≤c_0 k d$, with $u=r/k$,
$ n log(S_(k-r)/p)=k J_1(u)+(2+o(1))Z+o(1). $
Indeed the two largest terms give $n log(1+exp(-delta(k-r+1)))$ with negligible error from the other letters. In $n log(1+exp(v))$ the argument has shifted from $-frac(2 alpha(k-r),n)$ by
$ 2(k-r)tau+O(delta+k(log n)^2/n^2)=o(1). $
The derivative throughout this interval is asymptotic to $k d$, giving the formula.

*The cost per slot.* Jensen gives $w(j)≥0$ since $S_j$ is the $j$th moment of $mu(X)/p$ for $X$ of law $mu$. We chose $alpha$ to make $w(1)=w(0)=0$. For $j≥1$ the two heaviest letters give
$ S_j=(1-tau) exp(-j delta/2)
  frac(cosh((j+1)delta/2),cosh(delta/2))+O(tau(c tau)^j). $
Thus $w(j)≤c(j^2(log n)^2/n+j n tau)$ and $w(2)=n tau+O((log n)^2/n)$. In particular for $v=O(s d)$ the series truncated at $c_0 k d$, denoted by $U_0$, satisfies
$ f log(frac(U_0(v),W(v)))
  ≤ O(f v^2 ((log n)^2/n+n tau) exp(O(n tau)))=o(1)+o(Z). $
Use $exp(w)-1≤w exp(w)$ starting at $j=2$, with $k d(log n)^2/n=o(1)$ and $v exp(O(n tau))=o(1)$. In the last equality $f v^2 n tau=O(H s d Z)$ and $n tau=o(H)$.

*A tangent bound with no logarithmic loss.* For $r≤c_0 k d$, Stirling's formula gives
$ log((k+1)_r/k^r)=k A(u)+O(d+1/k). $
After taking out the common-row correction, our upper sums for $i=1,2$ are bounded by $exp(o(1))$ times
$ sum_(r≤c_0 k d) exp(k F_i (r/k))(k exp(-alpha))^r [v^r] U_0(i v)^(f-1). $
Replace $F_i$ by its tangent at $u_i$. The coefficient sum can now be bounded by evaluating the series at $v_i=v(s u_i)$, since
$ i k exp(-alpha) exp(F'_i (u_i))=v_i. $
Its logarithm including the tangent's intercept is at most
$ k(F_i (u_i)-u_i F'_i (u_i))+f log W(v_i)+o(1)+o(Z)
  =k P_i+o(1)+o(Z). $

For the matching lower bound use $W$ instead, taking $f-1$ independent slots with probabilities $v_i^j/((j+1)! W(v_i))$. The sum $r$ has mean $k u_i-s u_i$ and variance $(f-1)v_i M'(v_i)=O(k d)$. Thus $r≤20 k d$ with probability tending to one. Replacing the tangent by the true exponent on that interval costs at most $O(bb(E)(r-k u_i)^2/k)=o(1)$ in relative weight, by bounded curvature and $1-exp(-w)≤w$ for $w≥0$. Using $f-1$ slots instead of $f$ contributes $1/W(v_i)=1+O(s d)$. This proves the lower bound for $L_1$.

For the lower bound with $i=2$, prescribe the common row to be $a_1$ throughout. The reflection is available in @center-thm by the two triples $(a_1,a_1,a_2)$ and $(a_1,a_2,a_1)$ with input determinant $a_1(a_2-a_1)≠0$. Choose the $j$ labels independently and fairly. The number of two-row slots using reflection has binomial law with mean of order $k d$. With probability tending to one at least two occur, so recognition in @center-thm gives distinct extra spaces. Leave singletons unrestricted. For $j≥1$ and $h$ reflected labels the normalized one-trial mass is at least
$ (1-tau) exp(-j delta/2)
  frac(cosh((j+1-2h)delta/2),cosh(delta/2)). $
Its log after $n$ trials is at least $-j alpha-O(j (log n)^2/n)$ since $j≥1$. Over $r≤20 k d$ the error is $o(1)$. This gives the lower bound claimed for the extra sum.

== The dispersed count and the effect of rare letters <edge-spread>

For all the competing laws,
$ log L_0 ≥ k(alpha_*-alpha)-O(log n). $
To see this, replace $U$ by $W$ truncated at $k/2$. Take $f$ independent slots as in the tangent argument, now at $v_0=v(s)$. Their sum hits $k$ with probability $(1+o(1))/sqrt(2 pi k)$. Indeed each has mean $s$, variance $s+O(s^2)$ and third absolute centred moment $O(s)$. The masses at 0 and 1 bound the characteristic modulus by $exp(-c s theta^2)$ for $|theta|≤pi$. Fourier inversion at $theta=w/sqrt(k)$ gives the Gaussian integral by Taylor expansion and dominated convergence. Truncation costs $o(1/sqrt(k))$ by the factorial tail. Use Stirling and $n log p=-n b+O(log n)$.

For bounded $Z$ one has the more precise formulas
$ log L_0 &= k(alpha_*-alpha)+L+o(1), \
  L &= log((k+1)/f)-n log(2p)+f log(frac(U(v_0),W(v_0))). $
In particular if $Y$ is also bounded, then $d L=frac(2 Z,3)+o(1)$. We give the details since the correction from slots of size three changes the limiting probability.

For $0<v≤3s$ we have
#eq[$ U(v)-W(v)=frac(v^2,6)(exp(w(2))-1)+O(v^3(n tau+(log n)^2/n)+n^(-10)). $] <edge-triple>
The same bound on the remainder holds after applying $v dif/(dif v)$ up to three times. Through $j≤n/(log n)^3$, use the preceding bound on $w(j)$, now $o(j)$ since $n tau=O(H/(k d))$. Sum using $exp(w)-1≤w exp(w)$ and the factorials. For larger $j$ use convexity of log moments, extending the moments to positive real orders. Since $w(0)=0$,
$ w(j)/j≤w(k/2)/(k/2)=alpha-2H b+o(1). $
Indeed $H exp(-k delta/2)=o(1)$ and $H log(2p)=o(1)$. Even with the moment factors, each term has log divided by $j$ at most $alpha-2H b+1-log j+o(1)≤-H b+O(log log n)$. The remaining $W$ tail is negligible as well.

Use the slot law proportional to the terms of $U(v_0)$. By @edge-triple the total mean changes by
$ O(f s^2 (n tau+(log n)^2/n)+n^(-9))=o(sqrt(k)), $
and total variance stays asymptotic to $k$. The third moment and two-atom bounds still apply. Using the same hit probability in $L_0$ and retaining the factors in Stirling gives the formula for $L$. At bounded $Y$ we have $s tilde.op 1/H$. As $v_0 tilde.op 2 s$ and $w(2)=n tau+O((log n)^2/n)$, the only term surviving in $d L$ is
$ d f v_0^2 n tau/6=(2/3+o(1))H s Z. $

*Finishing the estimate for $L_1$.* For bounded $Z$ we still owe the upper bound above $r=c_0 k d$. For $r<k/2$ the common-row log gain is at most $(1+o(1))k d+epsilon_n r$ with $epsilon_n=o(1)$, since the derivative of $n exp(-delta(k-r))$ is at most $n delta exp(-k delta/2)=o(1)$. Insert $exp(r-c_0 k d)$ above the cutoff. Bounding $(k+1)_r$ by $(k+1)^r$ evaluates the remaining series at $(k+1) exp(-alpha+1+epsilon_n)$. By @edge-triple its log after taking $f-1$ powers is $(exp(1)+o(1))k d$. This proves the upper tail negligible.

*All ordinary labels.* For the same bounded $Z$ and the allowed ordered pair, we have
$ B_k/Z_0=(1+o(1))(L_0+L_1). $
Indeed fix a group of size $l=j+1≥2$ with a nonidentity label. In units of $p^l$ its one-trial mass from assignments using a rare letter is $O(tau)$, since one anchor determines all letters. For $a_2≠0$ there is at most one assignment on the heavy pair. A nonidentity multiplier preserving both letters as a set would force $a_2=-a_1$. If an assignment exists it uses $h≥1$ copies of $a_2$, has normalized mass $exp(-h delta)$ and determines the labels. For $a_2=0$ the only such assignment is all zero, with $h=l$.

Since $n tau exp((k+1)delta)=O(H^2/(k d^2))=o(1)$, adding the rare-letter terms to a positive heavy contribution changes its $n$th power by a factor $1+o(1)$. Write $J=|cal(R)|$. Relative to the identity weight the sum over nonidentity labels is at most
$ (1+o(1))((1+exp(-n delta))^l-1)+J^j (c tau)^n $
when $a_2≠0$, and at most $(1+o(1)) J^j exp(-l n delta)$ otherwise. Including all groups costs a factor $1+o(1)$ since $sum l≤n$. Finally move $j_0$ zero positions to the first ordered identity group. The factorial ratio is at most $(k+1)^(j_0)/j_0 !$ and $S_j/S_(j+j_0)≤S_1^(-j_0)$ by log convexity. Summing costs at most $exp((k+1)exp(-n delta+alpha))=1+o(1)$, since $p_0/p≤exp(-delta)$. This proves the assertion.

== Optimizing the bias and the rectangle <edge-optimization>

We now combine the estimates. Recall that $N$ counts only the retained extra weight. From @edge-two-bounds and the lower bound on $L_0$,
$ log frac(N,B_k/Z_0)
  ≤ k P_2-L_*+o(1)+o(Z), $
where
$ L_*=max lr({k P_1+2Z, k(alpha_*-alpha)-O(log n)}). $
At $alpha≥hat(alpha)$ the first comparison and the slopes in @edge-slopes give at most $D_f-2Z+o(1)+o(Z)$. For $alpha<hat(alpha)$ put $X=k(hat(alpha)-alpha)$. For large $n$ the slopes satisfy $P'_2-P'_1≥-2d$ and $1+P'_2≥1/2$. Thus after subtracting $D_f$ we have the two upper bounds, up to $o(1)+o(Z)$,
$ 2d X-2Z, quad -X/2+O(log n). $
Average with weights $1$ and $4d$ to cancel $X$. Restoring the discarded weight gives
#eq[$ E≤exp(D_f-(2+o(1)) Z+o(1))+o(1). $] <edge-bias>

*Why the square is worst.* Let $h=log f$ vary up to $log(n-k)$. This keeps $s=o(1)$ and $|log(f/n)|=O(log H)$. At fixed $alpha$, the product $s t$ is constant. Differentiating at the maxima, using the vanishing derivatives in $u$ and $v$, gives
$ partial_h P_i=frac(log W(v(s u_i)),s)=u_i+O(s d^2), quad
  partial_h alpha_*=frac(log W(v(s)),s)=1-s/6+O(s^2). $
Consequently $hat(alpha)'=1-s/6+O(s^2+d)$ by @edge-odds, with prime now denoting differentiation in $h$. Hence
$ frac(1,k) frac(dif D_f,dif h)
  &= (u_2-u_1)(1-hat(alpha)')-hat(alpha)' partial_alpha J_1(u_1)+O(s d^2) \
  &= (1+o(1))d(s/6+2/H)>0. $
This proves @edge-excess. For bounded $Y$ the interval in $h$ has length $(1+o(1))(n-m)/n$. Since $s tilde.op 1/H$ throughout it, integration gives
#eq[$ D_f=D_(n-k)-frac(13 Y,6)+o(1). $] <edge-rectangle>
For $Y→infinity$ the decrement diverges by comparison with each fixed large value of $Y$ and monotonicity.

*Where the bias must lie.* Suppose $D_(n-k)$ is bounded. For competition @edge-bias and @edge-rectangle require bounded $Y,Z$. At the localized bias the comparison now reads
#eq[$ E=frac(exp(k P_2),
  exp(k P_1+2 Z)+exp(k(alpha_*-alpha)+L))+o(1). $] <edge-comparison>
Indeed the lower bound from prescribed slots holds without localization once the heavy pair is eligible and $alpha=log f+(H-1)b+o(1)$. The matching upper bound on retained terms applies whenever $E$ stays positive in the limit, and $E$ is bounded by @edge-bias. Along subsequences with $E→0$ the lower bound already forces the quotient to vanish.

Put $a=k d(alpha-hat(alpha))$ and suppose $E$ is bounded away from zero. The two log comparisons in @edge-comparison, by the mean value theorem starting at $hat(alpha)$, are
$ D_f-(1+o(1))a-2 Z, quad D_f+(1+o(1))a/d-L. $
Both are bounded below. Indeed the derivatives used here are $P'_2-P'_1 tilde.op -d$ and $1+P'_2 tilde.op 1$ throughout the interval. The first comparison bounds $a$ above. Multiplying the second by $d$ gives $a≥frac(2 Z,3)-o(1)$ since $d L=frac(2 Z,3)+o(1)$. Thus $a$ is bounded and the log ratio against just the large class is
$ D_f-a-2 Z+o(1)≤D_f-frac(8 Z,3)+o(1). $
This explains the two costs of rare letters. Besides increasing the gain from a varying common row, they favour three-row slots among the dispersed patterns.

Conversely fix any $epsilon>0$ and choose $a=frac(2 Z,3)+epsilon$. With all rare masses fixed this choice is possible. At $delta=0$ we have $alpha=O(n tau)=o(1)$, and $frac(dif alpha,dif delta) tilde.op n/2$ through $delta=frac(4 log n,n)$ by the two heavy terms in $S_1$. The split is admissible for $eta<1/2$. At this choice the dispersed term divided by the ordinary large-class term tends to zero, with log $(-epsilon+o(1))/d$. Let $epsilon$ decrease to zero to obtain sharpness.

For the unrestricted comparison throughout $Phi→0$, use bits with 1 heaviest and $alpha=hat(alpha)+(log n)^6/k$ on the square. Here $L=O((log n)^2)$ by @edge-triple. The dispersed term is negligible, whereas $k(P_2-P_1)=D_(n-k)+o(1)$. Thus $E≥exp(D_(n-k)+o(1))$ by the prescribed lower sum, also when $D_(n-k)$ diverges.

== From log odds to a number of ranks <edge-ranks>

It remains to evaluate $D_(n-k)$. Set $s=1/(H-1)$ and
$ T=frac(2 b,H)-frac(2,H) log(1-1/H)+(1-2/H) C(s). $
We claim
#eq[$ F(H,Phi):=frac(D_(n-k),k d)
   =exp(-C(s))(1-exp(T-Phi))+O(H d), $] <edge-smooth>
with the same error after one derivative in either variable, treating them as independent.

To justify the derivatives put $z=alpha-log f-(H-1)b$, $u=d v$ and
$ Q=q/d=exp(-Phi+(2 b-2 log(1-1/H)-2 z)/H). $
Divide the objective in @edge-max by $d$. It becomes
$ frac(A(d v),d)+v[1+log(i/v)-z+C(s d v)]
    +bold(1)_(i=1) frac(log(1+d Q exp(lambda v)/H),d/H), $
where $lambda=d B=lambda_0+2 d z/H$ and
$ lambda_0=d(H b+log(H/4)+Phi+2 b(1-1/H)+frac(2 log(1-1/H),H)). $
Treat $1/H,Phi,d,lambda_0$ as independent parameters near zero. The singularities are removable by the power series at zero. At zero parameters and $z=0$ the stationary points $v=i$ have second derivative $-1/i$. Solve first for them, then solve $z=C(s)-d(P_1/d)$ by the implicit function theorem. All three solutions are smooth. Setting just $d=lambda_0=0$ gives $z=C(s)$ and stationary points $i exp(-z)$. The difference of the two maximum values is the main term in @edge-smooth. Restoring $d,lambda_0$ costs $O(H d)$ also after differentiation, by smoothness and the same bounds on their derivatives.

Now $partial_Phi F→1$, $partial_H F→0$, and at fixed $n$ the derivative of $Phi$ in $H$ tends to $-2 b$. As $F=o(1)$,
$ frac(dif D_(n-k),dif k)=d[(1+b H) F-H(partial_H F+partial_Phi F frac(dif Phi,dif H))] tilde.op 2 b H d. $
The signs are opposite at $Phi=±H^(-1/2)$ by @edge-smooth, giving a unique zero there. At that zero $Phi=T+O(H d)$. Substituting $C(s)=1/(6H)+1/(9 H^2)+O(H^(-3))$ gives the stated expansion.

The value error in @edge-smooth can grow after multiplication by $k d$. To evaluate the odds we use the derivative from the exact zero in @edge-odds. For bounded $(k-k_*)/w_*$ we have $|H-H_*|=O(1/(k_* d_*))=o(1)$ with $d_*=2^(-H_*)$. Thus $D_(n-k)=(k-k_*)/w_*+o(1)$ by the mean value theorem, and rounding costs $o(1)$. Divergent offsets give the corresponding infinite limits by monotonicity through the window and @edge-smooth outside it. Substitution in @edge-excess, @edge-rectangle and @edge-comparison proves @edge-profile. #h(1fr)$square$

#verification[
  #lean-intro

  *Checked in Lean.* Six statements in #comparison("FiniteLaw", public: true) give the inequality in #cited("JSS")[Conjecture 1.3, numbered 1.2 in preprint v1] for real entries, the fixed-$k$ tail rate and, for laws with at least two atoms, the exact-corank rate and an exponentially small relative gap between the probabilities. The relative gap also covers $k=0$. Four in #comparison("Multiplicative", public: true) cover @denselemma, the strict gap in @mass, the bound outside the dominant events and @main. The last, `multiplicative_asymptotics`, gives one saving for both probabilities at nonuniform weights.

  For @moving, #comparison("MovingRate", public: true) gives the tail rate on the closed simplex. On compact sets avoiding laws uniform on their support, #comparison("MovingPatterns", public: true) gives the pattern sum in @moving with error at most $M_k^n exp(-gamma n)$ for both probabilities. #comparison("LawSupport", public: true) proves the limit in @symmetry at a change of support.

  #comparison("LawHistogram", public: true) covers @histo including @hist, and #comparison("LawPairs", public: true) covers @pairs. The eighteen statements of #comparison("LawExamples", public: true) give the factor for unequal signs in @examples and compare zero with coincidence, including rates, leading terms and typical events.

  #comparison("LawLemmas", public: true) states @special, the bound @space in @mass and the common invariant set in @near-multipliers. The twelve statements of #comparison("LawSmoothing") cover @smoothlemma, @gap, @phase and @cross, @mask for $G=G_t$, @initial for typical masks on $G_t$, the remarks after @special on rank and multipliers, and the strict gap in @mass in terms of $Gamma$. In @cross, `crossing` bounds all quiet graphs in the indicated band, including later visits. Reducing a witness preserves quietness and the row equations. The first visit above the threshold lies in the band, so `first_crossing` gives the two bounds with the first visit required.

  In #comparison("LawEveryCorank"), `every_corank` gives all three pairs of bounds in @all with one cutoff. Three more statements cover the lower bound for $1≤k<m≤n$ without a cutoff, the supremum form for the tail and exact corank, and the equivalence. Five in #comparison("LawEverySteps") give @powers, @largeprop, @smallprop, @basep and @affine. Two in #comparison("LawEveryError") give the two parts of @additive.

  Of the steps in @large to @sumsmall, the four statements of #comparison("LawScalar") give @scalarlemma with the constants of its proof. The five of #comparison("LawConstants") give the nine bounds of @constants and @phaselemma, @witness and @fewgraphs with the constants chosen there. One statement of #comparison("LawCounts") gives both inequalities in @sparsecount. Its other statement is the local multinomial estimate in the proof of @histo.

  The three statements of #comparison("LawProper") give @extra-rows, @proper and the bound $B_k (m,n)≥M_k^n$ after it. The seven of #comparison("LawBlocks") give the interpretation of $B_k$ as an expected number of labels and the examples in @patterns. The single statement of #comparison("LawSampling") gives the exponentially small total variation bound in @sampling-patterns. On squares `LawProper` and `LawSampling` both require $F_k$, the vanishing of some minor of order $n-k$.

  *Unrestricted squares.* For fixed $k≥2$ the two statements of #comparison("LawSquare", public: true) give both probabilities in @whole and the sampling bound for each, over any field containing $QQ$. Together these ten comparisons contain 43 statements.

  For $k=1$, #comparison("LawOne") gives a common deletion for all embeddings with ratios bounded by $n^6$ and an estimate on normals taking few values. Its other two statements give the probabilities and sampling bounds assuming `DenominatorEstimate`. This hypothesis concerns integral rectangular tables in a number field with all maximal minors nonzero, near a law uniform on its support. If that support has at least two letters, @whole-count applies locally with $eta=1 slash 4$ and requires only full row rank.

  The nine statements of #comparison("LawSplitting") cover the two transitions in @splitting when $m<n$ for all sufficiently large sizes. They give the limit in @split-bias with the origin of its two terms, and @rare-blocks with its two special cases.

  The three statements of #comparison("LawIntro") concern the introduction. They give the inequality in @conjecture for complex entries. They also show that the error in @main is not uniform near uniform weights (@previous), for the letters zero and one and every $k≥2$.

  *Proved only on paper.* The enlarged pattern theorem @center-thm, the algorithm in @center-draw and the transition law @edge-profile have written proofs. The denominator estimate at $k=1$, the full strength of the auxiliary estimates in @whole-squares, the histogram equivalent at uniform weights for #box[$k≥1$], the limits in @splitting with $P$ equal to half the unrestricted square probability, the growing ranges in @growing-patterns, @fixed-fraction and @edge-thm, and the counterexample in @pair-loss, the probabilities in @coincidence-bound and their refinements below it have written proofs only.

  *Steps without separate statements.* In @large to @sumsmall these are @tensorlemma, @weighted, @ranklemma, @nosparse, @liftlemma, @blocklemma, @masklemma, @smoothgeneral, @nocross and @deletelemma. `Review/LawEveryProof` proves versions of each, as does the Lean proof of @main for the unlisted steps of @first.

  *Differences.* The first three `FiniteLaw` statements allow any finite real support, even a singleton. The rest and those for @main, @moving, @histo, @all, @largeprop, @smallprop, @basep, @proper, @sampling-patterns and the rectangle limits in @splitting use distinct letters in any field containing $bb(Q)$, including $bb(C)$. For these fields `FiniteLaw` expresses the rate as an $n$th-root limit, equivalent to @rate since $M_k>0$.

  The separate lower bound and equivalence in `LawEveryCorank` hold over any field, as do @powers, @affine and @additive. For the equivalence in @all Lean allows any $P(n,k)≥M_k^((1+epsilon)n)$ for every $epsilon$ with one cutoff for all $k$. Both probabilities qualify. Lean adds $C_1>0$ in @largeprop, achieved by increasing it.

  `Multiplicative` uses all multipliers in $bb(F)_q$ preserving the reduced law for the exceptions in @mass. The text uses $Gamma$. In @near-multipliers Lean allows nonnegative weights on any finite alphabet, without normalization, and includes $j=0$ with just the anchor. In @special Lean reaches a number field by a maximal ideal in place of a transcendence basis. In @mass it uses arithmetic and geometric means in place of Hölder. See @varyproof for zero weights in @moving. In the Lean proof of @histo falling factorials replace the local multinomial estimate.

  In @all the Lean proof uses Minkowski for @tensorlemma, where the text uses Hölder, and a weight enumerator for sparse vectors. Its constants differ in @constants and @scalarlemma. It combines the three cases $s≤c slash l$ in the latter. In the first part of @phaselemma it bounds $|phi_J (z)|$ in place of its square, replacing $U_0$ by a different function and changing the numbers in @witness and @fewgraphs. Thus it does not use @sparsecount or the paper’s own constants. Lean checks these separately in `LawCounts`, `LawConstants` and `LawScalar`.

  *Computed.* To reproduce the introductory simulation run #release-file("papers/finite-laws/causes.cpp")[`causes.cpp`] with arguments #box[`bits 0.75 20 8000000 7 20`] and #box[`bits 0.75 25 20000000 7 20`]. For rational letters and probabilities, #release-file("papers/finite-laws/patterns.py")[`patterns.py`] computes the expected label counts in @proper and @whole and implements @sampling-patterns. Tests compare the sum with direct enumeration on small tables. No proof uses these computations.

  #lean-checks(statements: 104, "FiniteLaw", "Multiplicative", "MovingRate", "MovingPatterns", "LawSupport", "LawHistogram", "LawPairs", "LawExamples", "LawLemmas", "LawSmoothing", "LawEveryCorank", "LawEverySteps", "LawEveryError", "LawProper", "LawSampling", "LawSquare", "LawOne", "LawSplitting", "LawBlocks", "LawIntro", "LawCounts", "LawConstants", "LawScalar")
]

#ai-disclosure(
  read: 50, of: 104,
  written: [The counts for growing $k$ in @growing-patterns, @fixed-fraction, @edge-thm, @center-thm and @edge-profile have written proofs only. So have the counterexample in @pair-loss, the conditional probabilities in @coincidence-bound and the equivalent at uniform weights in terms of histograms.],
  assumed: [For squares at $k=1$ the Lean versions of @whole and its sampling bound assume the denominator estimate, which is proved only on paper.],
)

#references()

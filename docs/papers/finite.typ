#import "style.typ": *
#let author-name = "David Remahl"
#show: manuscript.with(byline: author-name, short: "Fixed corank of random matrices with finitely supported entries")
#set text(size: 11.6pt)
#set par(leading: 0.62em)
#let topics = ("discrete random matrices", "corank", "rank deficiency", "finite support")
#set document(title: "Fixed corank of random matrices with finitely supported entries: the exponential rate conjectured by Jain, Sah and Sawhney", keywords: topics)
#titleblock(byline: author-name, [
  #text(size: 21pt, hyphenate: false)[Fixed corank of random matrices] #linebreak()
  #text(size: 21pt, hyphenate: false)[with finitely supported entries:] #linebreak()
  #text(size: 16.3pt, hyphenate: false)[the exponential rate conjectured by Jain, Sah and Sawhney]
], [
  #set par(leading: .52em)
  #set math.equation(numbering: none)
  For an $n times n$ matrix $X_n$ with i.i.d. entries from a fixed finitely supported law $mu$ on $bb(C)$ and each fixed integer #box[$k≥1$], we prove
  $ lim_(n arrow.r infinity) "Pr"("rank"_bb(C) X_n ≤ n-k)^(1 slash n) = max lr({mu(0)^k, sum_x mu(x)^(k+1)}). $
  For real laws this proves Conjecture 1.2 of Jain, Sah and Sawhney [1, p. 2]. Lean verifies the inequality and rates, including exact rank $n-k$ for laws with at least two atoms (§14). We separately derive leading multiplicities for nonuniform laws and estimates for global counts within $O(n)$ of their means.
])
#block(above: 3pt, below: 0pt)[
  #label[Keywords]#h(7pt)#text(size: 9.2pt, fill: aside, sans(topics.join(" · ")))
]

= Statement
Let $X$ be an $n times n$ matrix of independent samples from a fixed law $mu$ with finite support $cal(A) subset.eq bb(C)$ of size at least two. Put $E_k=lr({"rank"_bb(C) X≤n-k})$. Logarithms are natural unless indicated. Write
$ p_0=mu(0), quad c_d=sum_(x in cal(A)) mu(x)^(d+1), quad M_d=max{p_0^d,c_d} $
for $d≥1$, with $c_0=M_0=1$. Let $Gamma$ consist of the nonzero scalars preserving the law under multiplication. Put $h=|Gamma|$, finite because the image of one nonzero letter determines a scalar.

#block(inset: (x: 12pt, y: 9pt), fill: rgb("#eff6f3"), width: 100%)[
  *Theorem 1.* Fix an integer $k≥1$ and write $s=k+1$. Then
  $ ln "Pr"(E_k)=n ln M_k+o(n). $ <rate>
  If $mu$ is nonuniform on its support, there is $gamma>0$ such that
  $ "Pr"(E_k)=2 binom(n,k) p_0^(n k)+2 h^k binom(n,s)c_k^n+O(M_k^n exp(-gamma n)). $ <main>
  Both conclusions also hold for rank exactly $n-k$.
]

In @main the first term counts choices of $k$ zero rows or columns. The second counts $s$ rows or columns agreeing up to multipliers in $Gamma$. Anchoring the first index leaves $h^k$ patterns. A term with smaller base can lie below the error. At a tie both polynomial orders are resolved.

== The conjecture
For every $epsilon>0$ the larger of $(p_0+epsilon)^k$ and $c_k+epsilon$ is strictly above $M_k$. Thus @rate implies, for all sufficiently large $n$,
$ "Pr"(E_k)≤(p_0+epsilon)^(k n)+(c_k+epsilon)^n, $
as asked in [1, Conjecture 1.2]. Here $c_k$ is the probability of $k+1$ coincident draws. For a point mass the rank is zero or one. At fixed $k≥1$ the tail is eventually one and the exact probability eventually zero. The limiting tail root is therefore one, as claimed.

#pagebreak()
= Why the two mechanisms suffice

Write $H=-sum_(x in cal(A)) mu(x) ln mu(x)$. If $Z=mu(xi)$ for $xi$ of law $mu$, then $c_d=bb(E)Z^d$ and $bb(E) ln Z=-H$. For a nonuniform law $Z$ is nonconstant. The function
$ f(u)=ln sum_(x in cal(A)) mu(x)^(u+1) $
has second derivative equal to the variance of $ln mu(x)$ under weights proportional to $mu(x)^(u+1)$. Hence for a nonuniform law it is strictly convex on $[0,infinity)$, with $f(0)=0$ and $f'(0)=-H$. For $0≤d<k$ this gives the strict comparison
$ M_d exp(-(k-d)H)<M_k. $ <gap>
For the $c_d$ term use $f(k)>f(d)-(k-d)H$. For the $p_0^d$ term use $p_0≤M_k^(1/k)$ and $exp(-H)<c_k^(1/k)$. For a uniform law the weak inequality still holds.

At $k=1$, Jain, Sah and Sawhney [2, pp. 5, 31] exploit $exp(-H)<c_1$ and credit Litvak and Tikhomirov [12] for the Bernoulli case. Here we need @gap for every $d<k$.

== Strategy
We first choose a prime that separates the symbols and detects their multiplicative symmetries. A codimension-$d$ subspace over the residue field has product mass at most $M_d$. With a nonuniform law, a fixed positive gap separates the extremizing mechanisms from the rest.

With a fixed support cutoff, short relations in either kernel cost $O(ln n)$ bits to specify. If they supply $k$ missing dimensions on one side, apply the subspace estimate independently at each position. Otherwise remove the detected relations with a common pivot. Given the exposed rows and columns, the remaining letters are independent with known translations. On $E_k$ at least $k-d$ dimensions are still missing, where $d$ is the larger detected dimension.

Without short relations each remaining defect costs nearly $n H$ in the negative logarithm. We restrict a segment of length $a$ to strings of probability at most $exp(-(H-eta)a)$ for small $eta>0$. An exceptional row might be much more probable. We recover its cost by solving an additional equation on the candidate kernel maps. A short relation on the other side would obstruct this step. This explains why we remove both kinds of short relations.

== Comparison with the maximum atom
For a finite real law put $m=max_x mu(x)$. The remark immediately before [1, Conjecture 1.2] sketches a proof modification giving $limsup_(n arrow.r infinity) "Pr"(E_k)^(1 slash n)≤m^k$. Since $c_k≤m^k$, this matches the lower bound for uniform weights or $p_0=m$. For at least two atoms, $m^(k+1)<c_k$. Applying the stated estimate at $k+1$ and using $"Pr"(E_k)≥c_k^n$ already gives exponential decay of $"Pr"(E_(k+1)) slash "Pr"(E_k)$.

The singularity rate for $k=1$ follows from [2, Theorem 1.4]. Thus the sharper real base beyond these comparisons concerns nonuniform weights with $p_0<m$ and fixed $k≥2$. For bits with probability $3/4$ of one, $M_2=7/16$ while $m^2=9/16$. Section 14 compares the finer estimates. The proof here also applies to complex alphabets.

#pagebreak()
= A specialization valid at every precision

Cassels [7, Theorem I] embeds $bb(Q)(cal(A))$ into $bb(Q)_q$ for infinitely many primes $q$, with any prescribed finite set of nonzero elements mapped to units. Prescribe the elements listed below and restrict to the ring generated by the letters. This gives Lemma 2. We include a direct ring proof.

Vu, Wood and Wood [8, Theorem 1.1] can keep the same elements nonzero in the residue field. See also [9] for applications to random matrices. A residue map alone need not lift through all precisions. For example, sending $sqrt(q)$ to zero modulo $q$ on $bb(Z)[sqrt(q)]$ works, but the square of any lift of zero vanishes modulo $q^2$ and cannot equal $q$ there.

*Lemma 2.* There is a prime $q>|cal(A)|+2$ and a unital ring homomorphism from $bb(Z)[cal(A)]$ to the $q$-adic integers $bb(Z)_q$ such that every nonzero letter, every nonzero difference of letters and every nonzero difference $x y-u v$ of two products of letters maps to a unit.

*Proof.* Let $C$ be this finite collection of nonzero elements. We include their inverses in the ring to be mapped. Take a finite transcendence basis $t$ of $bb(Q)(cal(A))$ over $bb(Q)$. The remaining extension of $bb(Q)(t)$ is finite and separable. It has a primitive element $b$. Indeed a linear combination of finitely many generators can be chosen to have distinct images under the different embeddings over $bb(Q)(t)$, by avoiding finitely many proper hyperplanes over an infinite field.

Let $F(t,Y)$ be the monic minimal polynomial of $b$ and write $d$ for its degree. In the trivial extension take $b=0$ and $F=Y$. Expand the letters and the prescribed inverses in $1,b,dots,b^(d-1)$. Choose a nonzero integer polynomial $U(t)$ clearing denominators in these expansions, the coefficients of $F$, and the inverse of its discriminant. Thus our ring lies in
$ bb(Z)[t,1/U(t)][Y] slash (F). $
This quotient embeds in the field by evaluation at $b$, since division by the monic polynomial leaves a remainder of degree less than $d$.

Choose an integral tuple $a$ with $U(a)≠0$ and multiply $F(a,Y)$ by a power of $U(a)$ to get a nonconstant integer polynomial $g$. Infinitely many primes divide its nonzero values. Otherwise let $P$ be the product of the finitely many such primes and choose $g(v)=z≠0$. The polynomial $g(v+z P T)/z$ has integer coefficients and is congruent to one modulo $P$. At a value of absolute size greater than one any prime divisor gives a contradiction.

Take such a prime $q$ large enough and avoiding $U(a)$. The root modulo $q$ of $F(a,Y)$ is simple by the discriminant condition. A root $y$ modulo $q^j$ lifts by adding $q^j u$, since this changes the polynomial by $q^j u F'(a,y)$ modulo $q^(j+1)$, with derivative in $Y$. A unique $u$ modulo $q$ works. The compatible roots give the desired map by evaluation. $□$

Every zero minor remains zero. Thus rank over $bb(Q)_q$ after specialization can only decrease. Distinct letters have distinct residues, with zero preserved and reflected. If a residue multiplier sends a nonzero letter $x$ to $y$ and another letter $u$ to $v$, then $y u-x v=0$ already over $bb(C)$. Thus a multiplier preserving the reduced law acts by a member of $Gamma$, namely $y/x$. Conversely every member of $Gamma$ induces such an action. The condition on products rules out spurious symmetries, such as multiplication by two on $lr({1,2,4})$ modulo seven.

#pagebreak()
= Mass of a linear subspace

Write $mu$ also for the reduced law on $bb(F)_q$, extended by zero outside its support. All statements below use the prime of Lemma 2. For related real small-ball estimates and the use of permutations and reflections in their equality cases, see [2, Propositions 5.2–5.3]. Here we estimate exact mass in any fixed codimension.

*Lemma 3.* For every linear subspace $V$ of codimension $d≥1$ in $bb(F)_q^m$,
$ mu^(⊗ m)(V)≤M_d. $ <space>
For fixed $d$ and a nonuniform law there is a strict gap below $M_d$, independent of $m$, except possibly when $V$ specifies $d$ zero coordinates or $d+1$ coordinates proportional by members of $Gamma$.

*Proof.* Solve for $d$ pivot coordinates as homogeneous linear forms $L_i$ of the free coordinates. Given independent free coordinates of law $mu$, each pivot has conditional success probability $mu(L_i)$. The desired mass is the expectation of their product.

For any nonzero form $L$ and integer $j≥1$, expose all free variables except one with nonzero coefficient. The remaining map has the form $x arrow.r.bar a x+b$ with $a≠0$. Hölder gives
$ sum_x mu(x) mu(a x+b)^j
  ≤ (sum_x mu(x)^(j+1))^(1/(j+1))
    (sum_x mu(a x+b)^(j+1))^(j/(j+1))=c_j. $
Equality requires the affine permutation to preserve the law. For a fixed multiplier $a$, at most one translation can work. Two such translations would give a nonzero translation preserving the law, impossible for a nonempty proper support in a prime field.

Let $Delta_j>0$ be the least positive loss from $c_j$ among the finitely many affine permutations failing to preserve the law. If $L$ has at least two nonzero coefficients, conditioning on all but one other variable bounds every atom of the random translation by $max_x mu(x)<1$. Thus $bb(E)mu(L)^j$ loses at least $(1-max_x mu(x))Delta_j$. A single nonzero coefficient loses at least $Delta_j$ unless it belongs to the reduced multiplier group.

Suppose $t$ pivot forms vanish identically. These are precisely the coordinate projections vanishing on $V$, since each free coordinate ranges over the field. Their contribution is $p_0^t$. Apply Hölder to the remaining $d-t$ factors with moment order $d-t$, treating the empty product as one. We obtain
$ mu^(⊗ m)(V) ≤ p_0^t c_(d-t) ≤ M_d. $
For the last inequality use $c_(d-t)≤c_d^((d-t)/d)$ by convexity. A zeroth power is one. If $t=d$, dimension forces $V$ to be the entire coordinate space specified by the $d$ zeros.

For the strict gap assume henceforth that the law is *nonuniform*. For $0<t<d$ strict convexity gives $p_0^t c_(d-t)<M_d$, immediate also if $p_0=0$. For $t=0$, any loss $eta_0>0$ in one $d$th moment gives an upper bound $c_d^((d-1)/d)(c_d-eta_0)^(1/d)<c_d$.

It remains to consider $t=0$ with no moment loss. Then each pivot copies a free coordinate up to a law-preserving multiplier. If several free coordinates supply positive numbers $d_i$ of copies, independence gives mass $product_i c_(d_i)<c_d$ since $f(d_i)<(d_i/d)f(d)$. There are finitely many partitions of $d$, giving a uniform gap. A single source gives the stated proportional group. For uniform weights on $a$ letters, $c_j=a^(-j)$ and every split gives equality. $□$

#pagebreak()
= The estimate without short relations

We use $D_j=bb(Z) slash q^j bb(Z)$ for the finite residue rings. Identify the letters with their images in $bb(Z)_q$ from Lemma 2. For a vector over $bb(F)_q$ its weight is the number of nonzero coordinates.

*Lemma 4.* Fix $r≥1$ and $epsilon>0$. Let $n≤m≤2n$, and let $Y$ be $m times n$ with entries $u_(i j)+xi_(i j)$, where the $u_(i j)$ are arbitrary fixed $q$-adic integers and the $xi_(i j)$ are independent with law $mu$. There is a constant integer $W=W(mu,q,r,epsilon)$ such that for all sufficiently large $n$, uniformly in the translations, the following two conditions hold together with probability at most
$ exp(-r n(H-epsilon)). $ <dense>
+ The rank over $bb(Q)_q$ is at most $n-r$.
+ Neither the left nor the right kernel of $Y$ modulo $q$ contains a nonzero vector of weight at most $W$.

== A family of normals
Fix $0 < delta < 1/8$ and $0 < theta < 1$ so that $delta H+2 ln(1+theta)/r<epsilon$. For §§5–9 use
$ H_q=H/(ln q), quad kappa=-log_q max_x mu(x), quad
  J=floor((1-delta)H_q n/r), quad G_t=D_t^r. $
Thus $0 < kappa≤H_q≤1$. The rank condition gives an $n times r$ matrix $V$ over $bb(Z)_q$ with $Y V=0$ and $r$ distinguished pivot rows equal to the identity. To construct it, scale a nonzero kernel vector over $bb(Q)_q$ by a power of $q$ until it has integral entries and one unit entry. Normalize at that unit and delete its column. The remaining matrix has deficiency at least $r-1$ relative to its width. Iterate, extending later vectors by zeros at deleted coordinates. Eliminate the later pivot entries in the earlier vectors.

At each precision $1≤t≤J$ write $V_t$ for reduction modulo $q^t$. For every $z≠0$ in $G_t$, the vector $V_t z$ has more than $W$ nonzero coordinates. Indeed, multiply it by a power of $q$ until it has order $q$, possible since the pivot entries include $z$. Identifying multiples of $q^(t-1)$ with residues modulo $q$ gives a nonzero right kernel vector on a subset of the support.

== Three blocks
Order the nonpivot coordinates in blocks of sizes $a,b,b$, with
$ b=floor(delta n/16), quad a=n-r-2b, quad j=floor(kappa b/4). $
A row is typical if its *untranslated* string in the first block has product probability at most $q^(-(1-delta/4) H_q a)$. The negative base-$q$ logarithm of this probability is a sum of bounded independent variables of mean $H_q$ each. For $Z=-log_q mu(xi)$, the logarithm of $bb(E)exp(t(H_q-Z))$ is $O(t^2)$ near zero. Applying Markov’s inequality to the exponential of the sum with a small fixed $t>0$ shows that a row fails typicality with probability at most $q^(-nu n)$ for some $nu>0$. This holds for any fixed layout. Fix an integer $R$ with $nu R>10(r+1)$. At least $R$ failures cost at most $binom(m,R) q^(-nu n R)$.

#pagebreak()
= Counting graphs by smoothing a random sum

Fix a precision $1≤t≤J$. Put $G=G_t$ and $g=|G|=q^(t r)$. Call a candidate matrix $V_t$ a graph. Retain the identity rows at the pivots and choose a vector $v_i$ in $G$ at each of the other $n-r$ positions. There are $g^(n-r)$ graphs.

We use Tikhomirov’s inversion of randomness [3, pp. 3–4]. Draw the free vectors independently and uniformly to count graphs with large row probabilities. For each fixed graph we then test the rows under the original law of $Y$. We make no distributional assumption on a graph selected from the kernel.

Write $e_t (w)=exp(2pi i w/q^t)$ and $phi_t (w)=bb(E)_(xi) e_t (xi w)$ for a single letter of law $mu$. The characters of $G$ are the functions $v arrow.r.bar e_t (v dot z)$, $z in G$.

For a constant $A>0$ call a graph quiet if
$ product_(i " middle") abs(phi_t (v_i dot z)) ≤ q^(-A) quad
       "for all " z in G∖{0}. $ <quiet>
For a fixed graph let $pi_ell$ be the original probability that row $ell$ is typical and annihilates the graph. Annihilation means $sum_i Y_(ell i) v_i=0$ in $G$, including the pivots. Put $pi_* = max_ell pi_ell$.

*Lemma 5.* Given any fixed $B>0$, choose $A$ sufficiently large. Uniformly over precisions and layouts, for all sufficiently large $n$,
$ "Pr"_v ("quiet and " g pi_* > 1+theta) ≤ q^(-B n). $ <smooth>

== A mask estimate
For a block of length $d$ call its untranslated string of letters a mask. Give the masks a fixed measure of mass at most one with every atom at most $M$. Fix a target of density $p$ in $G$ independently of this block’s random vectors. Take $u>0$ with $u≥2q^j M$. The probability over the vectors that masks of total mass at least $u$ give sums $sum_i xi_i v_i$ in the target is at most
$ (2p/u)^j. $ <mask>

Indeed, any $j$-dimensional subspace modulo $q$ contains at most $q^j$ masks since distinct letters have distinct residues. Select $j$ masks successively, excluding the span of previous choices. On the stated event the mass of ordered linearly independent tuples of hits is at least $(u/2)^j$. For each fixed independent tuple the $j$ sums are uniform on $G^j$. Some square coefficient minor has determinant prime to $q$ and acts invertibly on $G^j$. The expected mass of the successful independent tuples is therefore at most $p^j$, proving @mask.

The same invertibility will be used to count graphs after some rows have been exposed. There it will be the absence of a short left kernel vector that supplies independence.

#pagebreak()
= Proof of the smoothing estimate

Use the product measure of untranslated masks, restricted to typicality in the first block, without renormalizing. Let $f_0,f_1,f_2$ be $g$ times the mass functions on $G$ of the sums from respectively the first block, the first two blocks and all three. Each function has mean at most one under uniform measure on $G$.

For a fixed graph the translations of any row simply shift the target. Conditioning on its pivot letters also only shifts the target, since typicality refers to nonpivot positions. Averaging those letters gives
$ g pi_*≤ max_z f_2 (z). $

== The initial height
Choose a large constant $C$. By @mask with $u=q^C/g$, $p=1/g$ and $M=q^(-(1-delta/4)H_q a)$,
$ "Pr"_v (max f_0 > q^C) ≤ g(2q^(-C))^j. $ <initial>
For $u>1$ the event is empty. Otherwise the mass threshold holds because $log_q g≤(1-delta)H_q n$ and
$ (1-delta/4) H_q a-(1-delta)H_q n-j ≥ delta H_q n/2 $
for large $n$. Indeed $j≤H_q b/4$ gives a lower bound $H_q(3delta n/4-r-9b/4)≥H_q(39delta n/64-r)$ for the left side. The surplus is at least $H_q(7delta n/64-r)$. The factor $g$ counts the possible targets. Outside this failure $max f_1≤q^C$ by convolution.

== The middle frequencies
Use the Fourier transform given by averaging a function against the conjugate character. Convolution with the middle distribution multiplies each nonconstant Fourier coefficient by a number of modulus at most $q^(-A)$ on quiet graphs. Orthogonality of the characters and the initial height bound give
$ bb(E)|f_1-bb(E)f_1|^2≤q^(-2A) bb(E) f_0^2≤q^(C-2A). $
Thus $cal(B)={z:f_1 (z)>1+theta/2}$ has density at most $4 theta^(-2) q^(C-2A)$.

== The final independent masks
If $f_2 (z)>1+theta$, the final masks whose sums lie in $z-cal(B)$ have total mass greater than $u=(theta/2)q^(-C)$. Otherwise the average of $f_1$ would be at most $1+theta/2+q^C u$. Condition only on the vectors in the first two blocks. The initial height test and $cal(B)$ are then fixed. Each final mask has mass at most $q^(-kappa b)$ and $2q^(j-kappa b)≤2q^(-3kappa b/4)≤u$ eventually. Applying @mask and summing over target points gives a second failure bound
$ g (16 theta^(-3) q^(2C-2A))^j. $
Put $lambda=kappa delta/128$, so $j≥lambda n$ eventually. Choose $C$ with $C-log_q 2≥(B+2)/lambda$, then $A$ with $2A-2C-log_q (16theta^(-3))≥(B+2)/lambda$. Since $g≤q^n$, each failure costs at most $q^(-(B+1)n)$, proving @smooth. $□$

#pagebreak()
= Testing successive precisions

Take $B=20(r+R+1)$ in Lemma 5. Fix two different letters and write $v$ for their difference, a unit in $bb(Z)_q$. Define $d_t (w)$ as the distance from $v w/q^t$ to the nearest integer, using a representative for the numerator modulo $q^t$. In the expansion of $1-abs(phi_t (w))^2$ retain the two ordered cross terms from these letters. The sine chord bound gives a constant $c>0$ with
$ abs(phi_t (w)) ≤ exp(-c d_t (w)^2), quad d_t (w mod q^t)≤ q d_(t+1) (w). $ <phase>

== Choosing the middle positions
Choose the constants before fixing the dimension cutoff. With $mu,q,r,epsilon$ fixed, §5 chooses $delta,theta$, then $nu,R$. This fixes $B$, hence $C,A$ in §7. Next choose an integer $L$ with $delta (L-log_q 2)/16>B+2$. Put $T=pi q^(2L)$, choose an integer $K$ with $c K q^(-2L)≥A ln q$, and set $W=max(R,r+K)$. Take $n$ sufficiently large that $J≥L$.

Consider a matrix meeting the conditions of Lemma 4, and take its family of normals from §5. For each nonzero $z$ in $G_L$, choose $K$ distinct nonpivot positions with $v_i dot z≠0$ at precision $L$. There are enough by the weight bound in §5. The union of these choices has size at most $K q^(L r)$, a constant. Complete it deterministically to a middle block of size $b$, then fix the other blocks by index order. Each selected position has $d_L (v_i dot z)≥q^(-L)$, so @phase gives @quiet at precision $L$.

Only the ordered pivots and the union of designated positions need be specified. Thus there are at most $n^r sum_(i=0)^(K(q^(L r)-1)) binom(n,i)$ layouts, polynomially many. Use unconditional row probabilities for each fixed layout. By §5, at least $R$ atypical rows cost at most $q^(-5(r+1)n)$ after the union over layouts, for large $n$.

== The first upward crossing
Quietness at any precision implies quietness at each lower precision. To see this for one step, lift a nonzero parameter $z$ from $G_t$ to $q z$ in $G_(t+1)$. The characters agree on reduction, so the product in @quiet is unchanged.

Follow the reductions of one annihilated family while quietness persists. At the trivial precision $t=0$ we have $g pi_*≤1$. This quantity can increase by at most a factor $q^r$ per step, since strengthening the congruence can only decrease each row probability and typicality is unchanged. At its first crossing above $1+theta$ it is therefore at most $q^r (1+theta)$.

Fix a precision and $ell<R$ candidate exceptional row positions. The probability of a crossing there with all remaining rows typical is at most
$ g^(n-r) q^(-B n) (q^r (1+theta)/g)^(m-ell) ≤ q^((-B+R+2r+2)n). $ <cross>
Lemma 5 counts all quiet graphs in the crossing range. For each one, the remaining rows must independently be typical and annihilate it. The bound uses $n≤m≤2n$ and $g≤q^n$. We ignore the exceptional rows and sum over candidates without conditioning on the chosen family or crossing time.

#pagebreak()
= Failure of quietness and the exceptional rows

Assume there are fewer than $R$ atypical rows and no crossing in §8. Take the greatest precision $t$ at which the graph of the chosen family is quiet. Then $L≤t≤J$ and $g pi_*≤1+theta$.

== A failure at the next precision
If $t<J$, choose a violating parameter $w$ in $G_(t+1)$. It must have a unit coordinate. Otherwise it is of the form $q y$, contradicting quietness at precision $t$. Its reduction $z$ in $G_t$ also has a unit coordinate. By @phase and the violation of @quiet,
$ sum_(i " middle") d_t (v_i dot z)^2≤ q^2 A (ln q)/c. $
This test uses only the graph at precision $t$, with at most $g$ choices for $z$.

For each such $z$, the dot product with a uniform $v_i$ is uniform on $D_t$. Multiplication by $v$ permutes this grid. For $T≥pi q^(2L)$ comparison to a Gaussian integral gives
$ bb(E) exp(-T d_t (v_i dot z)^2)
   ≤ q^(-t)+2 integral_0^infinity exp(-T x^2) dif x ≤ 2 q^(-L). $
Independence in the $b$ middle positions and Markov’s inequality give a fraction at most
$ g exp(T q^2 A (ln q)/c) (2 q^(-L))^b $
of all graphs at this precision. With $L,T$ fixed in §8, the base-$q$ logarithm of this fraction is at most $[1-delta (L-log_q 2)/16] n+O(1)≤-B n$ eventually. Count the graphs passing this test with $g pi_*≤1+theta$ as in @cross. Summing over layouts, precisions and exceptional positions, both types of failure together cost at most $q^(-5(r+1)n)$ for large $n$.

== Recovering the cost of each exceptional row
Now $t=J$ and $g=q^(J r)$. Fix $ell<R$ candidate exceptional positions and expose only those rows. Their nonpivot restrictions must be independent modulo $q$. Otherwise some nontrivial combination vanishes at the nonpivots. Annihilation and the identity pivot rows of the graph force it to vanish at the pivots as well, giving a left kernel vector of weight at most $ell≤W$.

The $ell$ equations have a unit minor. With pivot contributions fixed, they leave exactly $g^(n-r-ell)$ solutions for the free graph vectors. Keep every solution whose original row probabilities satisfy $g pi_*≤1+theta$. This list is fixed given the exposed rows. For each graph the remaining rows are independent under their original laws. Requiring them to be typical and annihilate some listed graph costs at most
$ g^(n-r-ell) ((1+theta)/g)^(m-ell) ≤ g^(-r) (1+theta)^(2n). $
After polynomial choices, the logarithm of this contribution is at most $-(1-delta)r n H+2n ln(1+theta)+O(ln n)$. The cases set aside are exponentially smaller. The choice of $delta,theta$ in §5 proves Lemma 4. $□$

#pagebreak()
= Short relations on both sides

We return to the square matrix of Theorem 1. Apply Lemma 2 once to its alphabet. Rank at most $n-k$ implies the same upper bound over $bb(Q)_q$. Rank with a subscript $q$ refers to reduction modulo $q$. Fix $epsilon>0$ and take the maximum cutoff $W$ in Lemma 4 over the possible residual deficiencies $1,dots,k$.

== Finding small exceptional sets
Start with empty row and column sets $S,T$. Define
$ d_S=|S|-"rank"_q X[S,*], quad d_T=|T|-"rank"_q X[*,T]. $
These are the dimensions of the left and right kernels supported inside $S$ and $T$, respectively. Stop if either reaches or exceeds $k$. Otherwise, if a left kernel vector with a nonzero coordinate outside $S$ has weight at most $W+|S|+|T|$, adjoin its support to $S$. Do the same on the right with $T$. Stop when neither move is possible.

Each addition increases the corresponding dimension because the new relation uses a new coordinate. There are at most $2k$ additions and $|S|+|T|≤(2^(2k)-1)W$. Enumerate the supports, up to $k$ independent relations on each, the ranks and the pivot indices below. Since $q,k,W$ are fixed, specifying them costs $O(ln n)$ bits. We sum over these choices without conditioning on the outcome of the search.

If a supported dimension reaches $k$, choose $k$ independent relations there. Their solution space has codimension $k$. Suppose for instance these relations are on rows. Each column on the chosen positions must belong to that same space, separately in all $n$ columns. Lemma 3 bounds the probability by $M_k^n$. For a nonuniform law we save an exponential factor unless these relations impose zero rows or proportional rows with multipliers in $Gamma$. The residue conditions lift exactly to those original letter constraints by Lemma 2. The column case is identical.

== Choosing an invertible block
In the remaining case put
$ d=max{d_S,d_T} < k, quad r_S=|S|-d_S, quad r_T=|T|-d_T, $
$ u="rank"_q X[S,T], quad r=r_S+r_T-u. $
Choose a nonsingular $u$-square in $X[S,T]$ modulo $q$ and eliminate it. The remaining $S$-by-$T$ block is zero. The remaining rows from $S$ have rank $r_S-u$ and admit a pivot of that size using columns outside $T$. Similarly choose a pivot of size $r_T-u$ on the remaining columns from $T$ using rows outside $S$. These two extra pivots combine into a nonsingular block, since after ordering the rows and columns one of the off-diagonal blocks is zero. Empty pivots are allowed.

Together with the original pivot this gives an invertible $r$-square with row set $I_1$ and column set $I_2$. The $u+(r_S-u)$ rows of $I_1$ in $S$ form a basis of the rows in $S$ modulo $q$. Likewise the $u+(r_T-u)$ columns of $I_2$ in $T$ span the columns in $T$. Consequently $|S union I_1|=r+d_S$ and $|T union I_2|=r+d_T$.

#pagebreak()
= The residual matrix and the dominant events

For fixed choices expose rows $S union I_1$ and columns $T union I_2$. These strips determine the pivot and spanning tests. Require the $d$ specified independent relations on one side attaining $d$. By Lemma 3 this costs at most $M_d^n$, interpreted as one at $d=0$. We charge only one side since the strips share a corner.

Write the full matrix after ordering the pivot first as $mat(A,B; C,F)$, where $A=X[I_1,I_2]$. The entries of $A^(-1)$ lie in $bb(Z)_q$ because $det A$ is a unit. In $F-C A^(-1) B$ keep only the rows outside $S union I_1$ and columns outside $T union I_2$. The resulting array $Y$ has dimensions
$ (n-r-d_S) times (n-r-d_T). $
The retained entries of $F$ are independent of the strips. Given the strips, the correction $-C A^(-1) B$ is fixed, so the entries of $Y$ are independent letters plus known translations. On $E_k$ its rank over $bb(Q)_q$ is at most $n-k-r$. Its deficiency relative to its shorter side is therefore at least $k-d$.

Modulo $q$ the omitted rows of the full Schur complement vanish because the pivot rows span the rows in $S$. Likewise the omitted columns vanish. Thus a nonzero short left kernel vector of $Y$ extends by zeros to a left kernel vector $y$ on the full complement. The vector $(-y C A^(-1),y)$ belongs to the left kernel of the original reduction. It retains a position outside $S$ and adds at most $r≤|S|+|T|$ positions. Transposition gives the right kernel assertion. A nonzero residual vector of weight at most $W$ would therefore contradict the stopping rule.

Thus on $E_k$ a stop with $d<k$ implies both conditions of Lemma 4. Condition only on the strips. After transposing if necessary, apply @dense uniformly in the translations with shorter side $n-r-d=n-O(1)$. Multiplying by the exposed event bound and summing over choices at fixed $d$ gives
$ exp(n(ln M_d-(k-d)(H-epsilon))+O(ln n)). $
For a nonuniform law choose $epsilon$ in §10 with $2k epsilon<min_(0≤d<k)(ln M_k-ln M_d+(k-d)H)$, possible by @gap. Outside the two mechanisms the total probability is then $O(M_k^n exp(-gamma n))$ for some $gamma>0$. For uniform weights take $epsilon$ arbitrarily small for the upper bound in @rate. One zero block or one equality block realizes $M_k^n$, proving the lower bound.

== Intersections and exact rank
A specified zero block has probability $p_0^(n k)$ and a fixed proportional pattern has probability $c_k^n$. Two distinct intersecting proportional sets have union size $v≥s+1$, including a common row. Consistent ratios determine the other $v-1$ rows from it, costing $c_(v-1)^n≤c_(k+1)^n$. Conflicting ratios, including distinct patterns on the same set, force the whole union to vanish.

Overlapping zero blocks force at least $k+1$ zero rows. A zero row in a proportional block forces the entire block to vanish. Disjoint blocks on one side cost a product. For opposite sides, ignoring the common rectangle gives an upper bound $M_k^(2(n-s))$. All pairwise intersections are exponentially smaller after polynomially many choices, proving @main by inclusion-exclusion. Finally $M_(k+1)<M_k$, so subtracting the tail at $k+1$ preserves both conclusions. $□$

#pagebreak()
= Conditioning on a prescribed histogram

*Corollary 6.* Fix the law $mu$ and $k$ from Theorem 1. Prescribe the total count of each letter in the entire array as $N_x=n^2 mu(x)+n z_x$, with integer counts, $sum_x z_x=0$ and $z$ in any bounded set. Take the uniform distribution over matrices with these global counts. Then @rate still holds. Put
$ norm(u)_mu^2=sum_x u_x^2/mu(x), quad
  R(a)=exp((norm(z)_mu^2-norm(z-a)_mu^2)/2), quad
  omega_x=mu(x)^s/c_k. $
For nonuniform $mu$ the conditional probability of $E_k$ is asymptotic to
$ 2 binom(n,k)p_0^(n k) R(k("e"_0-mu))
   +2h^k binom(n,s)c_k^n R(s(omega-mu)). $ <hist>
Omit the first term if zero is absent. Otherwise $"e"_0$ is the unit mass on zero. These estimates are uniform for bounded $z$ and also hold for exact corank $k$.

At a tie each term estimates its own family to relative error $o(1)$. The zero term is smaller by a factor of order $1/n$. A correction of that size in the proportional term is compatible with @hist, so this equivalent for the sum leaves the coefficient of $n^k M_k^n$ undetermined.

*Proof.* All arrays with the given histogram have the same probability under the product law. Write $a_0=|cal(A)|$. For $N=n^2-O(n)$ draws with probability vector $mu$, the probability of integral counts $N mu+n y$ with bounded $y$ summing to zero is
$ (1+o(1)) (2 pi N)^(-(a_0 - 1)/2)
    (product_x mu(x))^(-1/2) exp(-norm(y)_mu^2/2). $
To verify the estimate, substitute Stirling’s formula in the multinomial mass. For frequencies $v=mu+n y/N$, the negative log exponential term is $N sum_x v_x ln(v_x slash mu(x))$. Taylor expansion about $mu$ gives $n^2 norm(y)_mu^2/(2N)+O(1/n)$ uniformly on bounded sets. The factorial prefactor has the displayed form because each $mu(x)>0$ on the support.

Fix a positive-probability row pattern occupying $b$ rows. Under the product law given this pattern, let $C$ be the vector of counts in the block. For zero rows $b=k$ and $C=k n "e"_0$. For a proportional group $b=s$. Its columns are independent, each determined by one anchor of law $omega$ and the fixed multipliers, which preserve $omega$. Thus $C/n$ converges in probability to $s omega$.

The remaining entries are independent samples. By Bayes’ formula the ratio of the conditional pattern probability to its product probability is the mean, given the pattern, of the residual multinomial mass divided by the original histogram mass. The residual displacement is $y=z-C/n+b mu$, so $y-(z-a)$ tends to zero in probability with $a=k("e"_0-mu)$ or $s(omega-mu)$.

Since $C/n$ lies in a fixed compact simplex, all displacements stay bounded. The original mass times $n^(a_0-1)$ stays bounded away from zero. Hence the ratios are uniformly bounded. Uniform continuity of the Gaussian factor on this compact range gives mean ratio $R(a)+o(1)$ uniformly for bounded $z$. Transpose for column patterns.

Conditioning costs only a polynomial factor, so the exponential savings of Theorem 1 survive. This proves @hist and discards corank at least $k+1$. For uniform weights, $omega=mu$ and $R(0)=1$. One equality block gives the lower rate and division by the histogram probability gives the upper rate. $□$

#pagebreak()
= Examples and limits of the statement

== Fixed unequal sign probabilities
For signs with $mu(+1)=p≠1/2$ and $0 < p < 1$, let $c=p^s+(1-p)^s$. There is one law-preserving multiplier. Theorem 1 gives
$ "Pr"(E_k)=(2+o(1)) binom(n,s)c^n. $
For a prescribed count of positives differing from $n^2p$ by $O(1)$, the ratio to the product probability tends to
$ exp(-s^2 (p-p^s/c)^2/(2p(1-p))). $
For example, at $p=1/4$ and $k=1$ this factor is $exp(-0.24)$. For $k=1$ one can also start from [2, Corollary 1.3]. The pair intersections are exponentially smaller by §11, so the same conditioning argument applies to the leading equal pairs.

== Zero versus coincidence
For the alphabet $lr({0,1})$ with $mu(0)=a$, the competing bases are $a^k$ and $a^(k+1)+(1-a)^(k+1)$. Zero rows win precisely at $a>1/2$. On $lr({-1,0,1})$ with masses $((1-a)/2,a,(1-a)/2)$, the second base is instead $a^(k+1)+2^(-k)(1-a)^(k+1)$. The transition is at $a=1/3$ and a proportional block has $2^k$ allowed sign patterns after its anchor is fixed.

== Why the uniform case is separate
The paragraph after Conjecture 1.2 in [1, arXiv v1, p. 2] suggests relative precision from $t$ zero rows and a single group of $k-t+1$ other rows equal up to sign, or the analogous columns. For uniform laws, disjoint groups can contribute on the same exponential scale. For fair bits at $k=2$, two disjoint equal row pairs have union probability at least
$ (1-o(1)) 3 binom(n,4) 2^(-2n). $
Two distinct matchings impose at least three independent equalities per column, making the polynomial number of intersections negligible. A triple, one pair and a zero row, or two zero rows, together with the column versions, cost only $O(n^3 2^(-2n))$. The numbered conjecture asks only for the exponential bound. Theorem 1 does not determine general uniform-law multiplicities.

== Mixed zero rows and columns
Suppose $p_0>0$. For $0<j<k$, specifying $j$ zero rows and $k-j$ zero columns costs $p_0^(n k-j(k-j))$. This guarantees at least $d=max(j,k-j)$ missing dimensions. To reach $k$, an untouched square of side $n-d$ must itself lose at least $k-d$ dimensions. By @rate this independent requirement costs an extra exponential factor.

== Quantifiers
The cutoff and exponential saving may depend on the fixed law and $k$. A small change in weights can destroy an exact symmetry while leaving the probability of a nearly symmetric pattern comparable to that of an exact one. The error in @main need not be uniform across such changes.

#pagebreak()
= Related results and formal scope

== Singularity and fixed laws
For a nonuniform real law, Jain, Sah and Sawhney [2, Theorem 1.2 and Corollary 1.3] give the singularity probability as $2n p_0^n$ plus $n(n-1)(c_1^n+b^n)$ with exponentially small relative error on the pair contribution itself, even when zeros dominate. Here $b=sum_x mu(x)mu(-x)$. By Cauchy–Schwarz $b=c_1$ precisely under sign symmetry. Since a real multiplier preserving the law has finite order, it is $1$ or $-1$. This yields @main at $k=1$. For uniform real laws Hu, Song and Wu [4] give a multiplicative equivalent. Tikhomirov [3] had obtained the fair-sign exponential rate.

For bits with fixed probability $0<p≤1/2$ of one, [1] gives the fixed-$k$ rate with base $(1-p)^k$. Song and Wang [11] bound the tail by $(1-p+epsilon)^(n k)$ through $k≤c(p,epsilon)sqrt(ln n)$. Prescribing $k$ zero columns gives the lower bound $(1-p)^(n k)$. Since the cutoff coefficient depends on $epsilon$, these bounds give the sharp logarithmic rate for $k=o(sqrt(ln n))$. Huang [10, Theorem 1.3 at $t=0$, $beta=k$] gives relative equivalence to the union of the zero events for $(ln n)/n≤p≤c_k^*<1/2$. For fixed $p$ in that range @main gives exponential relative accuracy.

== Growing corank
Hunter, Kwan, Sauermann and Sawhney [5] bound the fair-sign tail by $exp(-c n k)$ for all $1≤k≤n$. Polavarapu [6] gives such a bound for independent real entries with a common atom cap below one, with $c$ depending on that cap.

The companion paper [13] treats the sharp logarithmic rate for fair signs uniformly in $1≤k<n$. Both arguments count kernel maps by smoothing in three blocks and testing a first crossing. Here typical strings, successive precisions and removal of short relations on both sides handle a fixed law and fixed deficiency. The sign proof tests several deficient directions of a maximal subgroup simultaneously. Each proof is self-contained relative to the other.

== Lean verification
The #link("https://github.com/nousance/finite-math-papers/releases/tag/corank-v1")[companion archive] (version 1) pins Lean and Mathlib 4.37.0. In `Review/FiniteLaw/`, `Challenge.lean` states the six results, `Solution.lean` proves them and `comparator.json` selects them for comparison. For a real random variable with finite essential range, `conjecture_1_2` proves [1, Conjecture 1.2]. Two further results give the root and logarithmic limits. For weighted alphabets over characteristic-zero fields, the remaining three give the tail root and, with at least two atoms, exponential relative separation of successive tails and the exact-rank root.

Comparator checked the statements and axioms locally. Lean, NanoDa and con-ron replayed the proofs with sandboxing disabled. The solution module also passed a fresh replay.

The six statements exclude the stronger Shannon entropy bound in Lemma 4, the extremizer classification, multiplicities and prescribed-count estimates. We prove these separately here.

*Earlier Lean work.* As of 16 December 2026, #link("https://leanprover.github.io/lean-eval-leaderboard/problems/annals_random_bernoulli_matrices/")[Lean Eval] lists nine accepted submissions for Tikhomirov’s singularity theorem [3]. For fair signs, #link("https://github.com/google-deepmind/formal-papers-2025/blob/6ef2753ce1aa0af97ab518e696ca3cd9f6a75421/arxiv/2510.12933/Papers/arxiv_2510_12933/MainTheorem.lean#L193-L199")[Google DeepMind] formalized the bound in [5, Theorem 1.1] with an unspecified constant, and Xie’s #link("https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000020&version=1")[BooleanThreshold] treats #link("https://github.com/XinyuanXie-hub/BooleanThreshold/blob/20954df4139daa40da1659eaf5bbc44ab65350a7/Challenge.lean#L27-L33")[rectangular dependence] for $m<n$ and $k=1$. The present comparison covers every fixed finitely supported real law and each fixed positive $k$.

*Contributions.* David Remahl directed the research. Astra 6.3 was the primary model for mathematical development, Lean formalization and drafting. Claude Fable 5.2 reviewed earlier drafts of both papers.

#pagebreak()
= References

#block(inset: (left: 3pt))[
  #set par(justify: false, spacing: 1.1em)
  [1] V. Jain, A. Sah and M. Sawhney. #link("https://arxiv.org/pdf/2103.02467v1#page=2")[Rank deficiency of random matrices]. _Electronic Communications in Probability_ 27 (2022), no. 14. We refer to arXiv:2103.02467v1, p. 2, for Conjecture 1.2, the preceding remark and the following paragraph.

  [2] V. Jain, A. Sah and M. Sawhney. #link("https://arxiv.org/pdf/2010.06554v2#page=2")[Singularity of discrete random matrices]. arXiv:2010.06554v2, Theorems 1.2 and 1.4, Corollary 1.3 and Propositions 5.2–5.3.

  [3] K. Tikhomirov. #link("https://doi.org/10.4007/annals.2020.191.2.6")[Singularity of random Bernoulli matrices]. _Annals of Mathematics_ 191 (2020), 593–634. See #link("https://arxiv.org/pdf/1812.09016v4#page=3")[arXiv:1812.09016v4, pp. 3–4] for inversion of randomness.

  [4] X. Hu, Z. Song and X. Wu. #link("https://arxiv.org/pdf/2609.39463v2#page=2")[Sharp singularity asymptotics for discrete random matrices]. arXiv:2609.39463v2, 16 October 2026, Theorem 1.1 and Corollary 1.2.

  [5] Z. Hunter, M. Kwan, L. Sauermann and M. Sawhney. #link("https://research-explorer.ista.ac.at/download/22147/22151/2026_IMRN_Hunter.pdf#page=2")[On random matrices with large corank]. _International Mathematics Research Notices_ (2026), rnag126. See also #link("https://arxiv.org/pdf/2510.12933v1#page=1")[arXiv:2510.12933v1], Theorem 1.1.

  [6] A. R. Polavarapu. #link("https://arxiv.org/pdf/2606.25204v3#page=2")[Exponential Rank Bounds for Random Matrices]. arXiv:2606.25204v3, 8 September 2026, Theorem 1.1.

  [7] J. W. S. Cassels. #link("https://doi.org/10.1017/S000497270002503X")[An embedding theorem for fields]. _Bulletin of the Australian Mathematical Society_ 14 (1976), 193–198, Theorem I.

  [8] V. H. Vu, M. M. Wood and P. M. Wood. #link("https://arxiv.org/pdf/0711.4407v2#page=2")[Mapping incidences]. _Journal of the London Mathematical Society_ 84 (2011), 433–445, Theorem 1.1.

  [9] J. Bourgain, V. H. Vu and P. M. Wood. #link("https://arxiv.org/pdf/0905.0461#page=3")[On the singularity probability of discrete random matrices]. _Journal of Functional Analysis_ 258 (2010), 559–603.

  [10] H. Huang. #link("https://arxiv.org/pdf/2009.13726v3#page=4")[Rank of Sparse Bernoulli Matrices]. arXiv:2009.13726v3, Theorem 1.3.

  [11] Z. Song and H. Wang. #link("https://arxiv.org/pdf/2607.00495v2#page=3")[Rank deficiency of Bernoulli random matrices for growing corank]. arXiv:2607.00495v2, Theorem 1.1 and Remark 1.2.

  [12] A. E. Litvak and K. Tikhomirov. #link("https://arxiv.org/pdf/2004.03131v1")[Singularity of sparse Bernoulli matrices]. arXiv:2004.03131v1. See [2, p. 5] for the Bernoulli entropy comparison.

  [13] D. Remahl. _Beyond singularity: the uniform exponential rate for corank tails of random sign matrices._ Companion manuscript.
]

#import "../template/article.typ": *
#show: article.with(
  title: "Beyond singularity: the uniform exponential rate for corank tails of random sign matrices",
  display-title: [Beyond singularity: the uniform exponential rate for corank tails of random sign matrices],
  short: "Beyond singularity",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  version: 3,
  keywords: ("random sign matrices", "corank", "rank deficiency", "large deviations"),
  msc: ("60B20", "15B52", "60C05"),
  number-equations: true,
  abstract: [
    For independent fair signs we determine the probabilities of rank $r$ and rank at most $r$, uniformly in $1<=r<m<=n$ at size $m times n$. Put $C(m,n)=S(m,r)2^(-(n-1)(m-r))$, where $S(m,r)$ counts partitions of the rows into $r$ classes of copies up to sign. Both probabilities are asymptotic to $C(m,n)+C(n,m)$ for $r>=3$ and to $C(m,n)$ for $r=1,2$. As the rectangle widens, the largest relative error moves from rank near $sqrt(m slash log 2)$ to rank four. We determine the maximizing rank exactly for all sufficiently large $m$. If $k=m-r$ tends to infinity with $k=o(n)$, we compute separate expansions with relative error $2^(-h n+o(n))$ in polynomial time for every fixed positive integer $h$. The terms count sections of the sign cube. For $m<=2r$, near $k=2 log_3 m+3 log_3 log m$ the sum over sections above half the maximum size changes from an underestimate to an overestimate. We prove directly the uniform exponential rate proposed for squares by Hunter, Kwan, Sauermann and Sawhney. Lean verifies the rate with relative error $O(1 slash log n)$ in the exponent. The uniform equivalent and the expansions have written proofs only.
  ],
)

= Introduction <intro>
#opening[
  Fill an $n times n$ table with signs by tossing a fair coin for each entry. How likely is a rank loss of at least $k$? If the first $k+1$ rows agree, they contribute only one dimension. This requires $n k$ matches to the first row, with probability $2^(-n k)$. We prove that even counting all other causes of rank loss, the leading exponent stays $n k$ as $k$ varies from $1$ to $n-1$. For even $n$, for example, $2^(n^2 slash 2+o(n^2))$ of the $2^(n^2)$ tables have rank at most $n slash 2$. To this accuracy one can choose half the rows freely and copy the first into all the others. But many different partitions into classes of copies can give the same rank. Counting them leads to the probability itself in @every-rank.
]

For an $n times n$ matrix $S_n$ of independent uniform signs in $lr({-1,1})$, put #box[$p(n,k)="Pr"("rank"_bb(R) S_n≤n-k)$]. Since $S_n$ has positive rank, $p(n,n)=0$.

#theorem(main: true)[
  For every $epsilon>0$ there is $n_0$ such that, for all $n≥n_0$ and all #box[$1≤k<n$],
  $ 2^(-n k) ≤ p(n,k) ≤ 2^(-(1-epsilon)n k). $
  Given the lower bound, which is elementary, the upper bound is equivalent to $sup_(1≤k < n) abs((-log_2 p(n,k))/(n k)-1) arrow.r 0$ as $n arrow.r infinity$.
] <main>

*Which tables account for the probability?* Write $S(x,r)$ for the number of partitions of $x$ labels into $r$ nonempty classes and put $C(x,y)=S(x,r) 2^(-(y-1)(x-r))$. A partition of $x$ rows into $r$ classes requires $x-r$ copies up to sign, each of probability $2^(1-y)$ at length $y$.

#theorem(main: true)[
  Take an $m times n$ matrix of independent fair signs. As $n->infinity$, uniformly for $1<=r<m<=n$, the probabilities of rank $r$ and of rank at most $r$ are both
  #block(width: 100%)[
    #set math.equation(numbering: none)
    $ (1+o(1)) cases(C(m,n)+C(n,m) &quad r>=3, C(m,n) &quad r<=2). $
  ]
] <every-rank>

On squares the leading term doubles at rank three and above. For instance, at deficiency one this gives $2 binom(n,2) 2^(1-n)=2n(n-1) 2^(-n)$. At ranks one and two the row and column descriptions coincide at exact rank.

*How to read the proof of @every-rank.* The #link(<rank-assembly>)[assembly of the estimates] is short. For $k=m-r<=c n$ use @few-count. At larger deficiencies split at $r=2 log_2 n$. Use @proportional-count above the split, including equality, and @second-count and the fixed-rank bounds below it. The more precise expansion at small deficiency is independent of this last split and is unnecessary for @every-rank.

The estimates give more information in overlapping ranges.

- For $k<=c n$ with $c>0$ small, @few-count gives exponentially small relative error using just rows on proper rectangles and both sides on squares.
- For $r>=2 log_2 n$, @proportional-count counts two further contributions in each orientation at every deficiency.
- For $n-m>=2^15 n slash log_2 n$, @wide-count gives an error exponential in $n-m$ at every deficiency by a different argument.

Where is the approximation least accurate? For a square or a slightly longer rectangle the answer is near rank $sqrt(m slash log 2)$. At a limiting aspect ratio of about $1.159$ the answer jumps to rank four. The same switch governs the best possible sampling error using copy arrays. In @worst-error we give its exact integer rule for both the point and the tail.

*Beyond copies.* Each partition prescribes a space of possible columns. Its $2^r$ sign columns are the most any $r$-plane can hold. Keeping every plane with more than $2^(r-1)$ sign columns gives relative error $2^(-n+o(n))$ when $k=o(n)$ (@relative-count). Lowering that cutoff can count the same matrix many times. In @orders we subtract smaller spans and reach relative error $2^(-h n+o(n))$ for any fixed positive integer $h$ when $k=o(n)$ and $n-r>h$. The calculation takes polynomial time for each $h$. Even the sign of the error before subtraction can change as the deficiency grows (@change-sign).

*Explicit error.* For an $m times n$ matrix let $p$ be the probability of rank #box[$m-k$] or of rank at most #box[$m-k$]. For independent fair signs with $1<=k<m<=n$ and independent fair bits with $1<=k<=m<=n$, @explicit gives
#block[
  #set math.equation(numbering: none)
  $ 0<=1+frac(log_2 p,n k)<=min lr({frac(1540 k+1025 sqrt(n)+1,n),frac(6350,log_2 n)}) quad (n>=2). $
] <minimum>
The first term is smaller for $k=o(n slash log n)$. The second gives @main uniformly in $k$. Lean proves the logarithmic order with different constants (@log-rate).
#caveats[
  A $7 times 7$ sign matrix is singular with probability $0.580$, while $2^(-7)<0.008$. The relative error in the exponent is at most $1 slash 2$ for $n>=2^23$ and $k<=n slash 2^14$, or for all $k$ once $log_2 n>=12 thin 700$. In @every-rank we give no size from which $o(1)$ is small. At order nine the exact probability of rank six is $3.1$ times the formula. At rank four and order $n$ the factor is $1.97$ for $n=20$, $1.30$ for $n=40$ and $1.006$ for $n=100$.
]

== Previous work <previous>

In 2010 Tran Vinh Linh and Van Vu #cited("LV")[§5, p. 341, after (5.1)] proposed #box[$-log_2 p(n,k)=(1+o(1))n k$] for each fixed $k≥1$. Vu #cited("V")[§4, p. 183, after (2)] repeated this formulation (see also the #link("https://arxiv.org/pdf/2005.02797v1#page=5")[2020 preprint, p. 5], and #link("https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2014.4/ICM2014.4.pdf#page=508")[ICM Seoul 2014, vol. IV, p. 494]). Hunter, Kwan, Sauermann and Sawhney #cited("HKSS")[p. 2, and 2025 preprint, p. 1] proposed the same rate uniformly for $1≤k<n$. One cutoff in $n$ must work simultaneously for all $k$. Logarithms are natural, and $log_2$ is binary.

*Small deficiencies.* Song and Wang #cited("SW")[p. 2, (1.3)] cite Vu #cited("V") for the fair-bit version of his fixed-$k$ conjecture for signs. For independent bits of fixed parameter #box[$0<p≤1/2$], Jain, Sah and Sawhney #cited("JSS")[§2.2, pp. 3–4] give the sharp logarithmic rate for fixed $k$. For the upper bound in their proof, count a matrix as exceptional if it has even one $(n-k) times n$ row submatrix with only compressible unit null vectors. The union bound in the proof of Proposition 2.2 (p. 7) covers this event.

Song and Wang #cited("SW")[Theorem 1.1 and Remark 1.2, pp. 3–4] prove the upper bound $(1-p+epsilon)^(n k)$ for each $epsilon>0$, all sufficiently large $n$ and #box[$1≤k≤c(p,epsilon)sqrt(log n)$]. Prescribing $k$ zero columns gives the lower bound $(1-p)^(n k)$. As $c$ depends on $epsilon$, this gives the sharp rate for #box[$k=o(sqrt(log n))$]. For fair bits and signs, @border, padding and the elementary lower bound in @rectangles transfer this rate to both rectangular rank events.

*Uniform bounds.* For fair signs #cited("HKSS")[Theorem 1.1] gives $p(n,k)≤exp(-c n k)$ for all $1≤k≤n$ with an unspecified absolute $c>0$. Polavarapu #cited("Pol")[Theorem 1.1] allows independent real entries with different laws and maximum atom bounded by $b<1$, with $c=c(b)>0$. For $m times n$ matrices with $m<=n$, his Corollary 1.2 bounds the probability of rank at most $m-k$ by $exp(-c m k)$. Padding by independent rows as in @rectangles gives $exp(-c n k)$ from his square theorem. For i.i.d. nonconstant subgaussian entries, Rudelson #cited("Rud")[preprint, Theorem 1.1, p. 2] proves $"Pr"("rank" A≤n-k)≤exp(-c' k n)$ for $k≤c sqrt(n)$, with unspecified constants. @main gives the conjectured coefficient $log 2$ for signs throughout $1≤k<n$.

*Large deficiencies.* For $k$ proportional to $n$, @completions gives the sharp rate via the approximate duality estimate of Bhowmick, Dvir and Lovett as stated in #cited("HMST")[Theorem 3.7, p. 14]. With Blackthorn’s preprint #cited("Bla")[Theorem 1.2, p. 2] the same count has exponent error $O(n^2 slash log n)$, sufficient for $k log n slash n→infinity$. In @route we obtain this error directly from our moment estimate. The case $k=floor(sqrt(n))$ lies between this range and Song and Wang’s. None of our proofs uses approximate duality.

*Deficiency one.* For signs, Tikhomirov #cited("T") proved the $k=1$ exponent. Irmatov #cited("Ir20")[abstract] stated the asymptotic $p(n,1)=(2+o(1)) n^2 2^(-n)$. Jain, Sah and Sawhney #cited("JSS2")[preprint v2, p. 3] report unresolved issues in that argument. Hu, Song and Wu #cited("HSW")[Corollary 1.2, p. 2] prove this asymptotic. Gong #cited("G")[Theorem 1.1, p. 3] obtains an additive error $2^(-n+C n^(1-alpha))$ in a least singular value bound, for absolute $C>0$ and $0<alpha<1$.

For $2≤m<n$, Xie #cited("X")[Theorem 7, p. 5] gives the dependence probability $m(m-1)2^(-n)+O(2^(-n)exp(-c n))$ with absolute $c>0$. Kahn, Komlós and Szemerédi #cited("KKS")[Corollary 4(a), p. 238] obtained the leading term for $m≤n-C$ with an absolute constant $C$ and, as Xie recalls, conjectured the extension to $m=n-1$. Both the square equivalent and Xie’s estimate hold for exact rank $m-1$, possibly with smaller $c$. Indeed, by @border and padding, #cited("JSS")[§2.2] at $k=2$ bounds the subtracted tail by $2^(-(2+o(1))n)$.

For fixed $k$, the companion note #cited("RW")[Proposition 1] applies the rectangular expansion #cited("RR")[Theorem 2] at cutoff $2^(-k)$. For both rank events this gives the leading term $C(m,n)$ on every proper rectangle and twice that term on squares. We give a self-contained argument for this step in @few-proof and allow $k$ to grow up to a small fraction of $n$.

Arratia and DeSalvo #cited("AD")[Theorem 1] count a union of short relations, giving a lower bound for singularity with several exponential terms. At fixed deficiency and fixed difference of dimensions, #cited("RE")[Theorem A] sums the sections above half for $n-r>=2$, and #cited("RG")[Theorem 2 and Corollary 13] uses subtraction and computes the correction at half. Our estimates in @orders allow both deficiencies to grow. At square deficiency one @square-endpoint proves the error bound we need. The sharper result in #cited("RG")[Theorem 15] gives the leading coefficient there.

*Versions.* #link("https://github.com/nousance/finite-math-papers/tree/83fee9609de563d31b524153c5dcd806ba80a210")[Version 1] of 16 December 2026 gave @main as Theorem 1 and @rect as (41). The corner count and the reduction modulo a prime used in @route appear there in (4) and §11, respectively. Version 2 adds the explicit error bounds in @explicit and @fast, the uniform equivalent in @every-rank, the counts and span moments in @wide, the low-rank analysis in @small-rank and @bridge and the sampling law in @biased-block. As released on 28 December 2026 it used approximate duality theorems for @every-rank. This revision proves @every-rank without them and adds @worst-error, the small-deficiency part of @proportional-count and the relative expansions in @relative to @change.

== Reduction to bits <border>
Write $P(n,k)$ for the analogous tail for independent fair bits. Williamson’s border construction, as described by Ziegler #cited("Z")[#link("https://arxiv.org/pdf/math/9909177v1#page=18")[preprint, Proposition 11, p. 18]], gives $p(n+1,k)=P(n,k)$. Change row and column signs in a square of order $n+1$ to make the first row and column positive. Given the original border, these fixed sign changes preserve independent fair signs inside. Subtract the first row from all others. The lower right block is $-2$ times a fair binary square of rank one less.

== Outline of the proof
We seek $n k$ bits in $-log_2 p(n,k)$. For $m<=n$ and $r=m-k$, projection #cited("O81")[Theorem 2 and Lemma 1, pp. 194–195] bounds the rank tail by $binom(m,k) 2^(-(n-r)k)$. Choose $r$ spanning rows, padding a basis if necessary. Each remaining row lies in their span with probability at most $2^(r-n)$. This already gives the sharp rate for $r=o(n)$ since $binom(m,k)<=m^k$. On squares the saving before counting choices is just $k^2$ bits.

At rank $t$ fix a real pivot of order $t$. Each step in @completions sums over one row and one column meeting outside the pivot. While at least about $4t slash log_2 n$ columns remain outside the pivot, it costs at most $t+O(n slash log n)$ bits. The key estimate uses the same Fourier moment twice, once on either side of the pivot. Stop with $j$ rows and columns still to fill outside the pivot of a square of order $N$. The removed pairs cost about $(N-t-j)t$ bits. A rank estimate saving $(t+j)j$ bits on the remaining square leaves $(t+j)t$ bits to specify it. Together these costs give $N t$.

The remaining square still has real rank $t$. In @lifting we count its kernel equations modulo a power of two. A loss of precision increases the number of subgroups to count but frees more positions for the moment estimate of @smoothing. Short relations allow us to delete several columns at once. The exponent error at order $n$ and deficiency $k$ is $O(k^2+k sqrt(n))$. At the stopping point this is $O(n k slash log n)$ as required in @explicit.

For the probability itself, the main division is by deficiency. At small deficiency @few-proof uses the same smoothing estimate at the prime three. After removing the short relations, we use two independent strips and a second moment to pay for any further loss of rank. On a square at deficiency one, where the strips are empty, we leave out two columns. A common divisor bound limits how many normal directions can pass both tests. To reach the finer error in @orders, we use the strips again. A separate test on a system of rows with fewer rows than columns turns the modular constraints that remain into real equations on boundedly many variables.

Scanning the rows at successive rank increases in @wide connects exceptions to high moments of the number of sign types in a random span. At smaller widths, when both orientations give large systems of forms, @proportional-proof compares two moments of the same set at a typical pivot. The low-rank count in @small-rank is independent of the uniform rate. At intermediate ranks @bridge counts the possible lines of a complete table while leaving part of the table to be read from the labelled matrix. The table after @proportional-count gives the ranges. For biased signs @biased-block shows how a vanishing bias can concentrate all the deficiency in one class of identical rows.

= The number of compatible completions <completions>
Fix $t$ independent rows and $t$ independent columns at rank $t$ and order $N$. Their intersection $U$ is invertible. We aim to reduce the cost at fixed positions from $t^2+2t(N-t)$ to about $N t$ bits.

Write $E=lr({0,1})$ or $lr({-1,1})$. A row $y$ and a column $x$ in $E^t$ are compatible if $y U^(-1)x in E$ over the reals. The Schur complement forces these values throughout the corner.

Fix an odd prime $q$. Write $B_t={0,1}^t subset.eq bb(F)_q^t$. For invertible $V$ over this field call a pair compatible modulo $q$ if $y V x in {0,1}$.

#lemma[
  Given $2/q < eta < 1$ and $gamma>0$, there is a constant $C_0≥1$ depending only on $q,eta,gamma$ with the following property. If $X,Y subset.eq B_t$ are nonempty and more than an $eta$ fraction of their pairs are compatible, then
$ |X| |Y| ≤ K_t := C_0 2^((1+gamma)t). $
] <incidence>
This holds also on either alphabet $E^t$ with compatibility $y V x in E+a_y$ for arbitrary $a_y in bb(F)_q$. We need the translates to keep an arbitrary real pivot.

== Counting the remaining corner
For a nonempty set $X$ of available columns write $X_y$ for the subset compatible with $y$. Suppose at most $K slash abs(X)$ rows have $abs(X_y)>lambda abs(X)$, for every $X$. Then for each $j>=1$,
$ sum_(y in E^t) abs(X_y)^j
   <= K abs(X)^(j-1)+2^t lambda^j abs(X)^j
   <= (K+2^(2t) lambda^j) abs(X)^(j-1). $
For empty $X$ the sum is zero, including at $j=1$.

At fixed positions let $C_R (U)$ count completions to rank $t$ and order $t+R$. Start with all columns available. After $R$ rows the number of choices of columns is the final set size to the power $R$. Summing over rows in reverse order gives, for $0<=j<=R$,
$ C_R (U)<=C_j (U) product_(l=j+1)^R (K+2^(2t) lambda^l). $
Indeed the remaining weight $abs(X)^j$ counts exactly the choices of columns to complete the *same* pivot to order $t+j$. We can therefore sum this last count over the pivots and estimate it by a rank probability at the smaller order.

#block(breakable: false)[
For the modular test of @incidence one can take $K=K_t$, $lambda=eta$ by applying the lemma to $X$ and all rows passing the threshold. The proof in @restriction and @moments will give $log_2 C_0<=2^12 q^4$ when
$ Q>=10, quad eta=2^(-Q), quad gamma=1 slash Q, quad q>4 dot 2^Q. $
]
= A restriction estimate on the cube <restriction>
For @incidence we need a Fourier moment of order independent of $t$. Fix $0<alpha<log_2 q$ and write $e_q (z)=exp(2pi i z/q)$. For all sufficiently large integers $l$, all $t$ and all $X subset.eq B_t$,
#eq[$ q^(-t) sum_(xi in bb(F)_q^t) abs(sum_(x in X) e_q (xi dot x))^(2l)
  ≤ |X|^(2l-alpha). $] <restrict>

If $q>=2^10$ and $2^alpha<=q slash 2$, we may take $l=16q^2$.

== One coordinate
Set $h=1-alpha/(2l)$. For uniform $zeta$ on the $q$th roots of unity we claim that for all $s in [0,1]$,
#eq[$ bb(E)_zeta abs((1-s)^h + zeta s^h)^(2l) ≤ 1. $] <scalar>
Here $bb(E)$ denotes expectation. By symmetry take $s≤1/2$. Write $A=(1-s)^h$, $B=s^h$ and take $l≥alpha$.

*Near zero.* Take $c=1 slash 256$. For $0<s<=c slash l$ set $v=l B slash A$. We have
$ v^2 slash (l s)<=4l s^(1-alpha slash l)<=4c (l slash c)^(alpha slash l)<=8c, $
since $alpha log_2(l slash c)<=l$ eventually and at $l=16q^2$ by $(log_2 q)(12+2 log_2 q)<=16q^2$. In the expansion after factoring out $A^(2l)$, the linear terms average to zero. Since $v<=1$, the absolute sum in degrees two and above is at most
$ exp(2v)-1-2v<=2 exp(2)v^2<=l s. $
Now $A^(2l)<=exp(-l s)$ proves @scalar, including equality at zero.

*Other values.* Set $r=2 sqrt(s(1-s))$. Hölder interpolation between powers one and one half gives
$ (A+B)^(2l)<=(sqrt(1-s)+sqrt(s))^(2alpha)=(1+r)^alpha. $
Since raising to $h$ brings the ratio closer to one, $4A B slash (A+B)^2>=r^2$. The remaining factor in @scalar, after dividing by $(A+B)^(2l)$, is therefore at most
$ M=frac(1,q) sum_(j=0)^(q-1)(1-r^2 sin^2(pi j slash q))^l. $
For $r<=1 slash (4 log_2 q)$ use $(1-x)^l<=(1+l x)^(-1)<=1-l x slash (1+l r^2)$ for $0<=x<=r^2$. The mean squared sine is $1 slash 2$, so
$ M<=exp(-l r^2 slash (2(1+l r^2)))<=exp(-alpha r), $
since $2alpha r<=1 slash 2$ and $l r>=sqrt(2c l)>=4alpha$ eventually. At $l=16q^2$ the square root exceeds $q slash 3>=4 log_2 q$ in the explicit range.

For larger $r$ bound the terms with $1<=j<=q slash 2$ by $exp(-4l r^2 j^2 slash q^2)$ and use symmetry. Comparing the decreasing sum with its integral from zero gives
$ M<=1 slash q+frac(sqrt(pi),2r sqrt(l)). $
For fixed $q,alpha$ the right side tends uniformly to $1 slash q$ in this range of $r$, and $(1+r)^alpha<=2^alpha<q$. For the explicit choice $l=16q^2$ we bound the two contributions separately. The hypothesis $2^alpha<=q slash 2$ gives $(1+r)^alpha slash q<=1 slash 2$. For the integral term use $r>=1 slash q$ and convexity to get $(1+r)^alpha<=(1+r)^(log_2 q)<=1+(q-1)r<=2q r$. Hence
$ (1+r)^alpha M<=1 slash 2+frac(2q r sqrt(pi),2r sqrt(l))=1 slash 2+sqrt(pi) slash 4<1$.

== More coordinates
We use the tensorization of #cited("DGIM")[Lemma 18, see also Proposition 21 and Remark 22], credited there to Chang et al., with @scalar as the cyclic estimate. Split $X$ into $X_0,X_1$ by the final bit. Expand the $2l$th power and average over the last frequency. The surviving monomials have equal exponents modulo $q$ on the second sum and its conjugate.

By Hölder in the remaining frequencies and induction, each absolute value is at most the corresponding monomial with inputs $|X_0|^h,|X_1|^h$. The binomial coefficients are nonnegative, so we obtain at most $bb(E)_zeta abs(|X_0|^h+zeta |X_1|^h)^(2l)$. For nonempty $X$, apply @scalar with $s=|X_1| slash |X|$ to get $|X|^(2l-alpha)$. Empty sets and dimension zero are immediate. This proves @restrict.

= Two applications of the same moment estimate <moments>
Take $alpha=(log_2 q)/(1+gamma)$ and choose $l$ as in @restriction. For a nonempty $D subset.eq E^t$ put
$ phi_D (xi)=bb(E)_(x∈D) e_q (xi dot x). $
Equation @restrict reads
$ sum_xi |phi_D (xi)|^(2l) ≤ q^t |D|^(-alpha). $
Apply this to $Y$ to bound the largest atom of a random sum, then to $X$ to sum over frequencies.

The bound for the sign alphabet follows by the affine change from bits, which permutes frequencies and multiplies by phases.

== From a binary incidence to a biased character
Choose $x,y$ independently and uniformly from $X,Y$. If $pr(y V x in E+a_y)>eta$, expand the indicator of $E$ at $y V x-a_y$. Its constant coefficient is $2 slash q$ and the sum of absolute values of all coefficients is at most two. Some $c in bb(F)_q$ with $c!=0$ satisfies
$ abs(bb(E)_(x,y) e_q (c (y V x-a_y))) >= lambda := (eta-2 slash q) slash 2>0. $

Let $Z$ be a sum of $l$ independent copies of $y$ minus a sum of $l$ further independent copies. Jensen in $x$ and expansion of the conditional moment give
$ lambda^(2l) <= bb(E)_x abs(bb(E)_y e_q (c (y V x-a_y)))^(2l)
  <= bb(E)_Z abs(phi_X (c Z V)), $
since the translates supply only phases. By Fourier inversion and the moment bound on $Y$, for every $z$,
$ "Pr"(Z=z) ≤ q^(-t) sum_xi |phi_Y (xi)|^(2l) ≤ |Y|^(-alpha). $

== Why the two sides multiply
Since $Z arrow.r.bar c Z V$ is a bijection, each frequency has mass at most $|Y|^(-alpha)$. Jensen again and the moment bound on $X$ give
$ lambda^(4l^2) ≤ bb(E)_Z |phi_X (c Z V)|^(2l)
  ≤ |Y|^(-alpha) sum_xi |phi_X (xi)|^(2l)
  ≤ q^t (|X| |Y|)^(-alpha). $
Taking the $alpha$th root and using $q^(1/alpha)=2^(1+gamma)$ proves @incidence with $C_0=lambda^(-frac(4l^2,alpha))$. In the explicit range $2^alpha slash q=q^(-1 slash (Q+1))<=1 slash 2$ and $lambda>=eta slash 4$. Hence $l=16q^2$ gives the asserted $log_2 C_0<=2^12 q^4$.

== Keeping a prescribed pivot
Take $u=log_2 n>=6350$, $Q=floor((u-10 log_2 u) slash 4)$ and any real invertible pivot $U$ of order $1<=t<=n$ on either alphabet. The summation in @completions costs at most
$ t+7n slash u quad "bits per step for" quad j>=s=ceil(t slash (Q-1)). $
In @pivot-differences we split the columns into at most $2^(2t slash u)$ classes with an invertible modular test on differences. For $eta=2^(-Q)$, weighting @incidence by class size gives $K=2^(2t slash u) K_t slash eta$, $lambda=2 eta$ in @completions.

The estimate for one step is independent of the total number $R$ of steps. Thus whenever $log_2 t>=6350$ we can take $n=t$ for any $R$, giving
$ C_R (U)<=2^(R t+7(R+t)t slash log_2 t). $
Indeed fewer than $5t slash log_2 t$ steps have $j<s$, and each costs at most $2t$ bits. For @main we stop before these steps.

== Why change the modulus?
Specifying $k$ kernel equations modulo $2^J$ with an identity at $k$ fixed pivots costs $J k(n-k)$ bits. At uniform mass all $n$ rows satisfy them with probability $2^(-J k n)$. This saves $J k^2$ bits, so we want $J k$ just below $n$.

= Lifting a kernel <lifting>
For a fair bit square of order $N>=2$ we will prove the bound
$ P(N,k)<=2^(-(N-E) k), quad E=1540 k+1025 sqrt(N) quad (1<=k<=N). $
We may assume $E<N$, so $N>=2^20$. Put
$ v=log_2 N, quad B=1536 k+1024 sqrt(N), quad
  J=floor((N-B) slash k)>=4. $
Write $D_j=bb(Z) slash 2^j bb(Z)$ and $U=D_J^k$. Order the nonpivot positions by their original labels and reserve the last $m=floor(B slash 2)$ for an independent sum. The other $h=N-k-m$ nonpivot positions form the prefix.

== A full family of normals
Real and rational ranks agree by the minor criterion. A binary square $M$ of rank at most $N-k$ has, after ordering columns, a homomorphism $V:U arrow.r D_J^N$ satisfying
$ V(z)_i=z_i quad (1≤i≤k),quad M V(z)=0 quad (z in U). $
Clear denominators in a nonzero rational kernel vector and divide out the common power of two. Normalize an odd entry to one modulo $2^J$ and delete that column. The rank cannot increase, so the deficiency relative to the number of columns is still at least $k-1$. Repeat on the resulting rectangular matrix, reinserting zeroes at deleted positions. Subtract suitable multiples of the later vectors from each earlier one to obtain the identity on the pivot positions. Linear combinations of these vectors give $V$.

For an independent fair bit at position $i$, the absolute value of its character average is
$ b(V(z)_i), quad b(w)=abs((1+e(w)) slash 2), quad e(w)=exp(2pi i w slash 2^J). $
For now consider parameters of order dividing $2^L$, with $L=4$. We need their total contribution
$ S_L (V)=sum_(z in U without {0}, 2^L z=0) product_(i=1)^N b(V(z)_i) $
to be at most $1 slash N$. Otherwise a list of independent binary kernel vectors will let us delete several columns cheaply in @summing.

== Describing many short relations <short-lists>
For general $1<=L<=J$ set $C=L 4^(L-1)$ and choose $32C<=w_0<=N slash 2$. Suppose
$ S_L (V)>4^L 2^(-3 w_0 slash 4^L). $
Then the binary kernel has an independent list of $d$ words, $1<=d<=k$, from a collection specified without knowing the square or its lift. We bound the binary logarithm of its size. Write $h_2(x)=-x log_2 x-(1-x)log_2(1-x)$.

A nonzero binary kernel vector of weight at most $w_0$ gives $d=1$ and costs at most $N h_2(w_0 slash N)$ bits by the binomial bound $sum_(i<=x N) binom(N,i)<=2^(N h_2(x))$ for $0<x<=1 slash 2$, obtained by weighting with $x^i (1-x)^(N-i)$. Otherwise every nonzero vector of the lift has weight above $w_0$. Repeated doubling gives a vector of order two with no larger support, hence a binary relation.

A nonzero entry killed by $2^L$ has $b<=cos(pi slash 2^L)$, costing at least $7 slash 4^L$ bits in the product since $-log_2 cos(x)>=x^2 slash (2 log 2)$ for $0<=x<pi slash 2$, by integration. At $b=0$ the product vanishes. Thus some weight $w>w_0$ occurs more than $2^(w slash 4^(L-1))$ times. Otherwise summing $2^(-3w slash 4^L)$ bounds $S_L$ by the displayed threshold, using $1-2^(-3 slash 4^L)>=4^(-L)$ by concavity.

*One binary digit.* Divide the vectors by $2^(J-L)$ and expose their $L$ digits across all positions from the least significant up. Since we have more than $2^(L t)$ vectors for $t=w slash C$, some fixed string of earlier digits admits more than $2^t$ distinct words at the next digit. Each word has weight at most $w$. Pairwise differences lie in the $k$-dimensional binary space obtained by reducing the basis of the lift modulo two. Indeed the parameters are the pivot coordinates, so their differences too are divisible by the common power of two preceding this digit. Dividing and reducing proves the assertion. In particular $t<=k$.

*One set of positions for the whole list.* Draw a uniform word among these choices. Let $I$ consist of the positions with probability of one greater than $lambda=(t slash (3k))^2$. Thus $abs(I)<=w slash lambda$. The restrictions off $I$ lie in an affine space of dimension at most $k$, so at most $k$ coordinates determine a restriction. By subadditivity the entropy in bits off $I$ is at most
$ k h_2(lambda)<=2k sqrt(lambda)=2t slash 3 $
since $h_2(x)<=x log_2(e slash x)<=2 sqrt(x)$. The negative binary logarithm of the largest mass is at most the entropy. Some value off $I$ therefore occurs on at least $2^(t slash 3)$ words. Subtract a fixed one from the others and choose $d=ceil(t slash 3)$ independent differences. Here $t>32$, so $d>=11$.

Specify $I,w$ once, then the restrictions of the $d+1$ words to $I$. Each costs at most
$ w log_2(e slash lambda)=C t log_2(9e (k slash t)^2)<=14 C k slash 3 $
bits, by the binomial bound if $abs(I)>=2w$ and by recording all bits otherwise. For the last inequality, $log_2(9e x^2) slash x$ decreases for $x>=1$ and $log_2(9e)<14 slash 3$. Since $abs(I)<=9C k^2 slash t<9C^2 k^2 slash w_0$, we can record either the indicator of $I$ or its positions, padding by repetition to the integer part of that bound. The set is nonempty since the differences are independent. Including $w$, the total cost is at most
$ v+min(N,9C^2 k^2 v slash w_0)+14 C k(d+1) slash 3, quad d>=w_0 slash (3C), quad v=log_2 N. $

*The cost at order $N$.* Take $L=4$, $C=256$, $w_0=B slash v$. Since $w_0>=1024 sqrt(N) slash v$ and $v>=20$, we have $w_0>=32C$, $log_2(e N slash w_0)<=v$ and $4^4 2^(-3w_0 slash 4^4)<=1 slash N$. Thus if $S_L>1 slash N$ a list exists. For $d=1$ the cost is at most $B$. Otherwise $d>=w_0 slash (3C)>=64$, so $14 C k(d+1) slash 3<=4B d slash 5$ by $B>=6C k$. The two ways of recording $I$ give
$ v+min(N,B v^2 slash 4)<=v+frac(1,2) v sqrt(N B)
    <= B^2 slash (3840v)<=B d slash 5. $
Indeed $sqrt(N)<=B slash 1024$ and $sqrt(B)>=32 dot 2^(v slash 4)>=2v^2$. Hence at each length at most $2^(B d)$ lists suffice.

= Smoothing a sum of random group elements <smoothing>
Let $G$ be finite abelian of order $g$, killed by $2^J$. Draw $h+m$ independent uniform elements $v_i$ of $G$, first a prefix of length $h$, then a last block of length $m$. Use independent fair bits $x_i$ to form the sum $sum_i x_i v_i$. We may include additional fixed elements with independent fair bits. With the $v_i$ held fixed, let $f(z)$ be $g$ times the probability that the sum equals $z$. The Fourier coefficient at $chi$ is the average of $overline(chi)$ on the sum. Its modulus is the product of the corresponding one-bit moduli.

Fix a set $cal(L)$ of nontrivial characters and $delta,H>=0$. We impose two conditions.
- On $cal(L)$ the Fourier coefficients of $f$ have total absolute value at most $delta$.
- For every other nontrivial character $chi$, the product of $abs((1+chi(v_i)) slash 2)$ over the prefix is at most $2^(-H)$.

For integers $a>=0$, $1<=s<=m$, a real $A>0$ and $epsilon>0$ assume
$ h-a>=log_2 g+s, quad 2^(s-m)(2^A+1+abs(cal(L)))<=epsilon slash 2. $

#lemma[
  Put $l=floor(h-log_2 g)+1$. The probability over the $v_i$ that both requirements hold and $max_z f(z)>1+delta+epsilon$ is at most
  $ e^2 g (2^(-A l)+(4 epsilon^(-2) 2^(-2H a slash h))^s). $

  In particular fix $0<d<1 slash 8$. Take $m=floor(d N slash 8)$, $h=N-k-m$, $g<=2^((1-d)N)$. The probability that $max f>1+d slash 2$ and every nontrivial character product on the final $m$ positions of the prefix is at most $2^(-C k)$ is at most $2^(-20 N k)$, for sufficiently large $C=C(d)$, sufficiently small $k slash N$ with $k>=1$ and all large $N$.
] <smooth>

The two terms pay for different parts of the argument. A bound on the maximum prefix density lets us discard dependent masks in the last block. A second bound on the squared norm of the remaining Fourier sum controls the independent masks.

== A moment for every subset
For $I$ a subset of the prefix of size $b$, write $f_I$ for the density from just these positions. For any integer $j>=1$,
$ bb(E)_v f_I (z)^j<=product_(i=0)^(j-1)(1+g 2^(i-b)). $
Indeed expand in $j$ binary masks. For a tuple of binary rank $d$, the probability that all sums hit $z$ is at most $g^(-d)$. Independent masks give independent uniform sums, since an odd minor is invertible modulo $2^J$. At step $i+1$ a fresh uniform mask fails to raise rank with probability at most $2^(i-b)$, in which case we charge a factor $g$ instead of one. This proves the product bound after normalizing. It is below $e^2$ when $g 2^(j-1-b)<=1$, by summing the geometric progression in the exponent.

For the prefix density $F$ we take $j=l$. Thus $max F>2^A$ costs at most $e^2 g 2^(-A l)$. For $b=h-a$ Jensen under the probability with density $f_I$ gives
$ bb(E)_v norm(f_I)_2^(2s)<=bb(E)_(v,z) f_I (z)^(s+1)<=e^2, $
where the norm and the average in $z$ use uniform measure.

== Averaging over subsets
Let $W$ be the part of $F$ on the nontrivial characters outside $cal(L)$. For such a character put $b_i=abs((1+chi(v_i)) slash 2)$. When the prefix requirement holds, a uniform subset $I$ of size $h-a$ satisfies
$ product_(i=1)^h b_i^2<=2^(-2H a slash h) bb(E)_I product_(i in I)b_i^2. $
For positive factors the geometric mean on the right before the multiplier is the full product to the power $1-a slash h$. A zero factor gives the inequality directly. Sum over characters and use Parseval and Jensen. The moment bound gives
$ bb(E)_v [bold(1)_("prefix passes") norm(W)_2^(2s)]<=e^2 2^(-2H a s slash h). $
This uses the moment on each subset separately, avoiding a count of the subsets.

== The independent last positions
Outside the first exceptional event, $norm(W)_infinity<=2^A+1+abs(cal(L))$ by subtraction. If both requirements hold and the maximum exceeds $1+delta+epsilon$, the convolution of $W$ with just the last $m$ positions exceeds $epsilon$ in absolute value somewhere. Indeed the constant term stays one, the final contribution from $cal(L)$ is at most $delta$ in absolute value, and the fixed elements only average translates. Thus for some $z$ the weights
$ w(x)=abs(W(z-sum_(i " last") x_i v_i)) $
on the last masks average more than $epsilon$.

Draw $s$ uniform masks $x^((1)),dots,x^((s))$ independently and let $D$ be the event of their linear independence modulo two. At each choice the span of the preceding masks removes at most $2^(s-m) norm(W)_infinity<=epsilon slash 2$ from the average. Thus
$ bb(E)_x [bold(1)_D product_(i=1)^s w(x^((i)))]>=(epsilon slash 2)^s. $
By Cauchy–Schwarz the analogous mean with squared weights is at least $(epsilon slash 2)^(2s)$. Conditional only on the prefix, its expectation over the last positions is at most $norm(W)_2^(2s)$ by independence of the sums. Markov's inequality, the subset estimate and a sum over $z$ prove @smooth.

For the three-block assertion the prefix product is at most the product on its final $m$ positions. In the general estimate take $cal(L)$ empty with zero allowance, $epsilon=d slash 2$, $s=floor(m slash 2)$, $a=m$, $H=A=C k$. Both $l$ and $s$ exceed $d N slash 32$ and $a slash h>=d slash 16$, so choosing $C$ first and then $k slash N$ small suffices.

= A maximal subgroup and the first crossing <crossing>
Fix the ordered pivots in @lifting. For $P<=U$ put
$ g=abs(P), quad G="Hom"(P,D_J), quad Delta=J k-log_2 g. $
A graph over $P$ keeps the pivot projections and assigns each nonpivot position an arbitrary $v_i in G$. Decomposition into cyclic groups shows that $abs(G)=g$ and that its characters are $v mapsto e(v(z))$ for $z in P$. A fair binary row annihilates the graph if its dot product with every graph vector vanishes in $D_J$. This asks for zero in the sum of @smoothing including the fixed pivots. Write $pi_0$ for the probability for one row.

Each graph contributes $pi_0^N$. At the uniform mass $pi_0=1 slash g$ the sum over graphs would be $g^(N-k) g^(-N)=2^(-J k^2+k Delta)$. The loss is $k Delta$ bits. There are at most $(J+1)^k 2^(k Delta)$ subgroups for a given $Delta$. Indeed $U slash P$ has order $2^Delta$ and at most $k$ cyclic factors of lengths at most $J$. For each list of lengths padded with zeros, specify the quotient map by the images of the $k$ generators. We must therefore recover $2k Delta$ bits.

== When the normalized mass is too high
We need to control both the fraction of graphs that pass our tests and the factor $pi_0^N$ for a passing graph. Counting all graphs with a high value of $g pi_0$ at once would leave the latter factor uncontrolled. Instead we count the first crossing of a threshold, where the overshoot is at most a factor of two. Outside this event we use a maximal quiet subgroup to account for lost precision.

Call a graph _quiet_ if $S_L$ on $P$ is at most $1 slash N$ and
$ product_(i " in the prefix") b(v_i (z)) <=2^(-H), quad H=N slash 672, quad z in P, quad 2^L z!=0. $
Recall $L=4$. We choose $H$ so that $384 H=4N slash 7$, leaving $3J k$ bits per witness in @price. Among all graphs on $P$ the fraction quiet with $g pi_0>c=1+2 slash N$ is at most
$ 2^(-2k Delta-10 N). $

Apply @smooth with $cal(L)$ indexed by the nonzero parameters killed by $2^L$, $delta=epsilon=1 slash N$, and
$ A=B slash 32, quad s=floor(7 B slash 16), quad a=Delta+floor(B slash 32). $
Indeed $h-log_2 g>=B slash 2-k+Delta$, so $h-log_2 g-a>=7 B slash 16$. Since $1+abs(cal(L))<=2^(4k)<=2^A$ and $m-s>=B slash 16-1$, the quantity $2^(s-m)(2^A+1+abs(cal(L)))$ in @smooth is at most $2^(2-B slash 32)<=1 slash (2N)$. The first exponent satisfies $A l>=(B slash 32)(B slash 2-k+Delta)>2k Delta+20N$. For the second use $2H slash h>=1 slash 336$ and $a>=Delta+B slash 32-1$ to get
$ (2H a slash h-2 log_2 (2N))s
  >= (Delta slash 336+B slash 24576)s
  >= 2 k Delta+16 N. $
The first inequality uses $B slash 24576>=sqrt(N) slash 24>=2 log_2(2N)+1 slash 2$ for $v>=20$. For the second, $s>=672k$ since $7 dot 1536 slash 16=672$, and $s>=3B slash 8$ gives $B s slash 24576>=B^2 slash 65536>=16N$. Both exponents absorb $2e^2 g<=2^(N+4)$.

Restriction to subgroups preserves quietness. If an annihilated quiet graph has $g pi_0>c$, restrict it along a chain from the trivial subgroup to $P$ with successive index two. The normalized mass starts at one and at most doubles per step, since $pi_0$ cannot increase. Thus at the first crossing $c<g pi_0<=2c$. For each $Delta$ at this crossing the probability of any such annihilated graph is at most
$ (J+1)^k 2^(k Delta) g^(N-k) 2^(-2k Delta-10N) (2c slash g)^N
  <= (J+1)^k 2^(-J k^2-8N). $

== Retaining every possible quiet direction
Suppose a lift has $S_L<=1 slash N$. Forbid the parameters of order greater than $2^L$ failing the prefix test. Take $P$ maximal among subgroups avoiding them and containing all elements killed by $2^L$. Its graph is quiet. In cyclic coordinates
$ P=⨁_(i=1)^k ⟨u_i⟩, quad "ord"(u_i)=2^(r_i), quad L≤r_i≤J. $
The two-torsion forces $k$ factors. The $2^(L k)$ points killed by $2^L$ force all lengths to be at least $L$. Let $I={i:r_i<J}$ and $b_0=abs(I)$. Then $Delta=sum_i (J-r_i)<=b_0 J$.

= The price of each deficient direction <price>
Maximality forces a failed Fourier test for each deficient direction. We will count the graphs on which all these failures can occur.

For $i in I$, every coordinate of $u_i$ in $D_J^k$ is even since its order is less than $2^J$. Take $y_i in U$ with $2y_i=u_i$. As a cyclic basis vector, $u_i$ has no half in $P$. Adjoining $y_i$ thus doubles $P$, and the extension contains a forbidden $w_i$ by maximality. Hence
$ w_i in y_i+P, quad z_i:=2w_i in u_i+2P. $
Doubling brings each witness back into $P$, where the graph records its evaluations. The next estimate will pay for either lift using that one recorded evaluation.

== Simultaneous evaluations
Fix the projected witnesses $z_i$. Draw a uniform graph, so each nonpivot coordinate is an independent uniform $v in G="Hom"(P,D_J)$. Conditional on the coset of $v$ modulo the subgroup killed by $2^L$, the evaluations $(v(z_i))_(i in I)$ are independent and uniform on shifted grids of $2^L$ points.

Indeed, a homomorphism into the order-$2^L$ subgroup of $D_J$ can assign arbitrary values there to all $u_j$, since $r_j≥L$. The coefficient matrix of the $z_i$ on the selected basis vectors is the identity modulo two, hence invertible modulo $2^L$. Counting fibers of the resulting surjection gives the conditional law. This is all the independence we need.

== A moment on sixteen points
For $x in D_J$ write $t=x slash 2^J$ using an integer representative. If $2w=x$, then
$ b(w)^384<=M(t):=cos^384(pi t slash 2)+sin^384(pi t slash 2). $
On any shifted grid of sixteen points modulo one the average of $M$ is at most
$ 2^(-383) sum_(j=0)^12 binom(384,32j)<1 slash 12<2^(-25 slash 7). $
Indeed adding the powers cancels the odd binomial indices $i$. The remaining frequencies $96-i slash 2$ survive grid averaging exactly when $32$ divides $i$. Their coefficients are nonnegative, so the maximum is the displayed sum at zero shift. There the sine terms supply the other half of a cosine grid. With $rho=exp(-3pi^2 slash 16)<4 slash 25$, the cosine bound of @short-lists gives
$ frac(1,16) sum_(j=-15)^16 cos^384(pi j slash 32)
  <= frac(1,16) (1+2 sum_(j>=1) rho^(j^2))
  <= frac(1,16) (1+frac(2rho,1-rho^3))<1 slash 12, $
since $j^2>=1+3(j-1)$ for integers $j>=1$.

For fixed witnesses $z_i$, their forbidden halves force the product of $M$ over the $h b_0$ evaluations $v_j (z_i)$ in the prefix to exceed $2^(-384H b_0)$ if $b_0>0$. By the conditional grid law, independence across positions and Markov's inequality, the necessary tests hold on a fraction at most
$ 2^((384H-25h slash 7)b_0)<=2^(-3J k b_0) $
of all graphs. Indeed $h>=N-k-B slash 2$ and $J k<=N-B$ give $25h slash 7-384H-3J k>=17 B slash 14-25k slash 7>=0$. The bound holds also for $b_0=0$. We imposed no condition on $S_L$ in this count.

= Summing the bounds and deleting columns <summing>
Outside the crossing event the maximal quiet graph has $g pi_0<=c$. Group the subgroups by quotient type and $b_0$. For each group @crossing gives at most $2^(k Delta)$ choices, with $Delta<=J b_0$. Fix one cyclic basis per subgroup. There are at most $g^(b_0)$ lists of projected witnesses. For a fixed list, @price bounds the number of possible graphs before testing annihilation. Thus for each type and $b_0$ the probability cost is at most
$ 2^(k Delta) g^(b_0) g^(N-k) 2^(-3J k b_0)(c slash g)^N
  <= c^N 2^(-J k^2), $
since $g^(-k)=2^(-J k^2+k Delta)$. The subgroup and the loss of precision cost $k Delta$ bits each. The witnesses cost $b_0 log_2 g$ bits. Each cost is at most $J k b_0$, so the unconditional grid bound pays for all three.

#block(breakable: false)[
Sum over the $(J+1)^k$ possible types and $k+1$ values of $b_0$. Add the crossing bound over at most $N+1$ values of $Delta$ and allow $N^k$ pivot orderings. Using $c^N<=exp(2)$ and $J k>=N-B-k$, the probability of the rank event with such a lift is at most
$ 16 N^k (J+1)^k (k+1) 2^(-J k^2)
  <= 2^(-(N-B-k-6v) k). $
]
== Deleting several columns at once
Otherwise @short-lists gives a list of $d$ independent kernel vectors modulo two. For a fixed list, choose $d$ pivot columns deterministically by elimination modulo two. Given all remaining columns the list forces every deleted bit, at cost $2^(-N d)$. Delete also the last $d$ rows. Rank cannot increase, so the remaining square has deficiency at least $k-d$ on the rank event. Since all the forced bits are independent of the retained square before imposition of the relations,
$ P(N,k)<=2^(-(N-B-k-6v) k)
    +sum_(d=1)^k 2^(-(N-B)d) P(N-d,k-d). $

Apply induction on $k$ starting with $P(N,0)=1$. The error $E=1540k+1025 sqrt(N)$ of @lifting drops by at least $d$ when both arguments drop by $d$. Thus after division by $2^(-(N-E) k)$ the sum costs at most $sum_(d>=1) 2^(-(E-B)d)<=1 slash 3$. The first term costs at most one half since $E-B-k-6v>=1$. This proves the bit estimate.

= Rectangles and exact rank <rectangles>
#corollary[
  Let $A$ be an $m times n$ matrix of independent fair signs with $m≤n$. For every $epsilon>0$, uniformly over $1≤k<m≤n$ with $n$ sufficiently large,
$ 2^(-n k) ≤ "Pr"("rank" A=m-k) ≤ "Pr"("rank" A≤m-k) ≤ 2^(-(1-epsilon)n k). $
For independent fair bits the bounds hold for $1≤k≤m≤n$.
] <rect>

Append $n-m$ independent rows. The rank increases by at most $n-m$, so the deficiency can only increase. The square upper bounds for signs and bits proved in @explicit therefore apply with the same cutoff on $n$, however small $m$ is.

For the lower bound put $t=m-k$. By Odlyzko’s projection bound #cited("O81")[Theorem 2 and Lemma 1, pp. 194–195], #cited("O")[proof of Proposition 2.2], a span of dimension $j$ contains at most $2^j$ cube vertices, since projection onto $j$ suitable coordinates is injective. For $t≥1$ the first $t$ rows are independent with probability at least $1-sum_(j=0)^(t-1) 2^(j-n)≥1-2^(-k)$. Require each remaining row to equal the first row or its negative. For bits use the first row or zero. These two distinct choices give conditional probability $2^((1-n) k)$. Now $(1-2^(-k)) 2^k≥1$ gives the lower bound at exact rank. For $t=0$ only the zero bit matrix qualifies.

// Only displayed equations explicitly marked with eq have numbers below.
#set math.equation(numbering: none)
= Proof of the explicit error bound <explicit>

For either probability $p$ of @rect we prove the #link(<minimum>)[minimum in @intro]. The lower bound follows from @rectangles. Padding and @border give $p<=P(N,k)$ with $N=n$ for bits and $N=n-1$ for signs. For $n>=3$, @summing gives
$ 1+frac(log_2 p,n k)<=frac(n-N+1540 k+1025 sqrt(N),n), $
which yields the first term. At $n=2$ both bounds are automatic.

For the logarithmic term assume $u=log_2 n>6350$. Fix rank $1<=t<=N-k$ and put $R=N-t$. Set
$ Q=floor((u-10 log_2 u) slash 4), quad j=min(R,ceil(t slash (Q-1))), quad a=t+j. $
Fix the pivot positions. Sum in @completions from step $R$ down through $j+1$ at a cost of at most $t+7n slash u$ bits per step by @moments. The remaining square has order $a$, real rank $t$ and deficiency $j$. Summing over the pivot entries counts each such square at most once, giving at most $2^(a^2)P(a,j)$ choices. By @summing the total cost in bits is at most
$ N t + (R-j) 7n slash u + j (1540 j+1025 sqrt(a)). $
Both errors per step are at most $6320 N slash u$ even for small $a$. Indeed $j<=N slash (Q-1)+1<=4.1 N slash u$ and $1025 sqrt(N)<=N slash u$. Thus the count costs at most $N t+6320 N R slash u$ bits, also valid at rank zero where there is only one matrix.

Allow $binom(N,R)^2<=n^(2R)$ pivot locations and at most $N+1$ ranks, costing at most $4R u<=N R slash u$ further bits. The resulting bound $N^2-(1-6321 slash u)N R$ is largest at $R=k$. Division by $2^(N^2)$ gives
$ 1+frac(log_2 p,n k)<=frac(n-N,n)+frac(6321 N,n u)<=frac(6350,u). $
This proves @main and @rect.

= Counting copies at every deficiency <wide>

Take an $m times n$ matrix of independent fair signs. A row _type_ identifies a row with its negative, and likewise for columns. Write $S(m,r)$ for the number of partitions of $m$ labels into $r$ nonempty classes. These Stirling numbers enter because at rank $r$ the simplest possibility is to use just $r$ row types.

#theorem[
  Put $r=m-k$, $g=n-m$ and $xi=2^15 slash log_2 n$. As $n->infinity$, uniformly for $1<=k<m$ and $g>=xi n$, the probabilities of rank $r$ and of rank at most $r$ are both
  $ 2^(-(n-1)k) S(m,r) (1+O(exp(-c g))) $
  for an absolute $c>0$. Given either event, the partition of the rows into types is within $O(exp(-c g))$ in total variation of a uniform partition into $r$ classes.
] <wide-count>

This includes every fixed limiting aspect ratio $n slash m>1$ and even $g tilde.op n slash (log_2 n)^(3 slash 4)$. The range is asymptotic and remains empty until $log_2 n>2^15$. For fair bits of size $m times n$ and target rank $r$, @border preserves $k$. Evaluate both the hypotheses and the two probability formulas at $(m+1,n+1,r+1)$.

Fix a partition and fill one representative of each class freely. Copying up to sign costs $n-1$ bits for each of the other $k$ rows. The representatives are independent for $r=1$, and except for a fraction $2^(-n+o(n))$ for $r>=2$ by @rect, uniformly in the partition. Then the partition is unique and the relative signs are independent fair signs. This gives the lower bound. The upper bound leaves a fraction $O(exp(-c g))$ outside these cases, proving the conditional assertion.

The two orientations have equal weight on squares. At $r>=2 log_2 n$ their combined equivalent is $2 S(n,r) 2^(-(n-1)k)$. To bound the overlap, choose both partitions, the $2k$ relative signs and the signs on the $r times r$ intersections of representatives. Relative to one side the count is at most
$ S(n,r)2^((1-r) k)<=(n r 2^(1-r))^k<=(2r 2^(-r slash 2))^k, $
since choosing representatives and assigning the remaining positions gives $S(n,r)<=binom(n,k) r^k$. At much smaller ranks @second-count also covers squares.

== Beyond the copy count <wide-residuals>

Divide labelled counts by $2^(m+n)$ as in @types. The copy prescriptions for $j$ classes have normalized count
$ F_j (m,n)=2^(-j) S(m,j) 2^((j-1)n), quad F=F_r (m,n). $
To convert any count in these units to probability multiply by $2^(m+n-m n)$. Thus $2^(m+n-m n) F=C(m,n)$. These are counts with multiplicity. If two representatives agree up to sign the intended rank fails and different partitions may describe the same array. We shall also need the following two kinds of prescriptions.

*Four rows.* Use $r+1$ classes. Choose four representatives with a signed sum zero. There are eight sign patterns up to reversal and each column then admits six choices on the four rows. This gives
$ H=frac(8 binom(r+1,4) S(m,r+1),2^(r+1)) (3 dot 2^(r-1) slash 4)^n. $

*One exceptional column.* Use $r-1$ classes on all but one column. Choose that column freely. It can split some or all of the classes into two types. Its position, its entries and the change of normalization give
$ J_* = n 2^(m-1) F_(r-1)(m,n-1). $

#theorem[
  In the range of @wide-count with $r>=n^(1 slash 3)$, the normalized counts at rank $r$ and at rank at most $r$ both equal
  $ F+H+J_* + O(exp(-c r)(H+J_*)). $
  At rank $r$ with more than $r$ types on both sides omit $F$. Within this last count, the parts with exactly $r+1$ row types and with a column whose deletion lowers rank have respective main terms $H$ and $J_*$ with the same absolute error.
] <wide-second>

At $k=1$, converting $H$ to a probability gives $8 binom(m,4)(3 slash 8)^n$, the correction stated by Kahn, Komlós and Szemerédi #cited("KKS")[remark after Corollary 4(a), p. 238] for $4≤m≤n-C$. On squares the two orientations together give the second term of Arratia and DeSalvo’s lower bound for singularity #cited("AD")[preprint v2, Theorem 1, pp. 5–6].

The error in @wide-second can exceed the smaller of $H$ and $J_*$. The exceptional column plays the role of the exceptional type in the opposite pairs of @types. There all $2(r-1)$ row types occur and the exceptional column type may repeat. At proportional rank some classes may remain unsplit.

== The two orientations at every width <proportional>

Write $F^top,H^top,J_*^top$ for the same prescriptions with $m,n$ interchanged, keeping $r$ fixed. Let $R=H+J_*+H^top+J_*^top$.

#theorem[
  There is an absolute $c>0$ such that uniformly for $m<=n$,
  $ r>=2 log_2 n, quad k=m-r>=1, $
  the normalized counts at rank $r$ and at rank at most $r$ both equal
  $ F + F^top + R + O(exp(-c r) R). $
  At rank $r$ with more than $r$ types on both sides omit $F+F^top$.

  Given either rank event, the law of the matrix is within $O(exp(-c r))$ in total variation of the following experiment. Use rows for $m<n$ and toss a fair coin between rows and columns for $m=n$. Choose a uniform partition of that side into $r$ classes. Give each class an independent uniform sign word and copy it with independent fair relative signs.
] <proportional-count>

For $m<n$ the term $F^top$ is exponentially smaller in $r$ than $F$, yet it can exceed the error. Take $m=n-1$ and $r=floor(n slash 3)$. Then $R tilde.op J_*$ by @wide-transition and @proportional-finish since $k slash n -> 2 slash 3>log_2(3 slash 2)$. Cancelling in @wide-residuals gives $F^top slash J_*=S(n,r) slash (n S(n-1,r-1))>=1 slash n$, where the inequality follows by adjoining a singleton.

Two extra columns can also leave the transposed copies ahead of both corrections. Take $m=n-2$, $r=floor(sqrt(n))$. By occupancy as in @bridge-count, $F^top slash F tilde.op (r slash 2^(r-1))^2$ and $R tilde.op J_*$. Thus
$ log_2 (F^top slash R)=(log_2 e-1) sqrt(n)+O(log n). $

#block(breakable: false)[
*Combining the six counts for $r>=2 log_2 n$.* Put $u=log_2 n$, $g=n-m$ and $xi=2^15 slash u$. Take $c_0>0$ sufficiently small. Read the first applicable line. The third column bounds the absolute error divided by $R=H+J_*+H^top+J_*^top$. Here $a>0$ can be reduced to the smallest of the constants in these five estimates.

#table(
  columns: (auto, auto, auto, auto),
  align: left,
  tcell[Range], tcell[Method], tcell[Error over $R$], tcell[Proof],
  [$k<=c_0 n$], [Cube sections], [$O(exp(-a n))$], [@relative-six],
  [$r<n^(1 slash 3)$], [Opposite pairs], [$O(exp(-a r))$], [@bridge-count],
  [$g>=xi n$], [Successive spans], [$O(exp(-a r))$], [@wide-second],
  [$r<=sqrt(n) u^2$], [Two sets of lines], [$O(exp(-a r))$], [@bridge-count],
  [Remaining ranks], [One pivot], [$O(exp(-a r))$], [@proportional-proof],
)
]

The first line pays for all omissions in units of $H<=R$, using @square-endpoint at square deficiency one. For @every-rank we can use @few-count directly instead. After the first line $k>=L n slash u$ eventually for any fixed $L$. For $r<n^(1 slash 3)$ the occupancy loss is $exp(-Omega(m slash r))$ and $n 2^(-r)<=2^(-r slash 2)$. At equality $r=n^(1 slash 3)$ the wide estimate applies if $g>=xi n$, including the boundary. In that range the transpose costs $exp(-Omega(r)) J_*$ or less by @proportional-finish. Otherwise @bridge-count covers ranks through $sqrt(n)u^2$, inclusive. The last proof also estimates ranks down to $r slash 2$ to handle the tail.

== The copy law at small deficiency <few>

#theorem[
  There are absolute $c,gamma>0$ such that uniformly for $1<=k<m<=n$, $k<=c n$, both probabilities of rank $r=m-k$ and rank at most $r$ are
  $ (1+bold(1)_(m=n)) C(m,n) (1+O(exp(-gamma n))). $
  Given either event, the experiment in @proportional-count has total variation error $O(exp(-gamma n))$.
] <few-count>

The proof is in @few-proof.

#note[*Inputs to the equivalent.* At small deficiency @few-count proves the equivalent independently of the finer expansion in @relative. At larger deficiencies we use the proof in @proportional-proof and @bridge. Neither the equivalent nor the uniform rate uses approximate duality or a singularity estimate from another paper.]

#proof(of: [@every-rank])[
  #set math.equation(numbering: none)
  Write $k=m-r$, $g=n-m$, $u=log_2 n$. In units of @wide-residuals the proposed main term is $Q=F+F^top$ for $r>=3$ and $Q=F$ otherwise. We treat both events together.

  *Small deficiency.* Use @few-count when $k<=c n$, taking $c<1 slash 6$. On squares $r>=3$ eventually. Only on proper rectangles with $r>=3$ need we restore an omitted term. Here
  $ F^top slash F=2^(-(r-1)g) S(n,r) slash S(m,r). $
  For $r>=n slash 2$ the recurrence bound in @proportional-finish gives at most $(r^2 2^(1-r))^g$, exponentially small even at $g=1$. Otherwise $g>=n slash 3$. Using $S(n,r)<=r^n$ and $S(m,r)>=r^(m-r)$ gives at most
  $ r^r (r 2^(1-r))^g <= 2^(r u-r g slash 8), $
  exponentially small even at $r=3$ since $log_2 r<=7r slash 8-1$ for $r>=3$.

  *Larger deficiency.* Now $m>k>c n$, so $k>=L n slash u$ eventually for any fixed $L$. This lets us use @proportional-count at $r>=2u$ without its separate small-deficiency argument. Its error is measured against $R$. By @wide-transition,
  $ H slash F <= 4 r binom(r+1,4) 2^(2m slash (r+1)) (3 slash 4)^n,
    quad J_* slash F <= 4n binom(r,2) 2^(-r-g). $
  The first is at most $2^(-n slash 3)$ eventually since $2m slash (r+1)<=n slash u$. The second is $O(r^2 2^(-r slash 2))$ since $n<=2^(r slash 2)$.

  To check the transposes, the recurrence bound at $j=r,r±1$ gives $S(n,j) slash S(m,j)<=r^(2g)$ for large $r$, even starting at $m=r+1$. Thus
  $ H^top slash H <= (r^2 (4 slash 3) 2^(1-r))^g,
    quad J_*^top slash J_* <= (m slash n) (r^2 2^(3-r))^g. $
  The latter ratio gains $2^g$ from the free line and loses $2^((r-2)g)$ on the other lines. Both bounds are at most one. Hence $R slash Q=O(2^(-r slash 3))=o(1)$ uniformly, including $r=2u$.

  For $16<=r<2u$ we have $512 r^2 ceil(log_2 (2r))=o(m)$. In @second-count the correction $R$ now uses opposite pairs. The total deviation divided by $Q$ is at most $2 exp(-m slash (4r))<=2 exp(-c n slash (8u))$.

  *Bounded ranks.* For $r<=15$ put $U=2^(r-1)$. We have $Q>=F>=2^(-r) r^(m-r) U^n$. By @model-counts copy failures cost at most $2^(r-m) Q$. For $r>=3$ the overlap divided by $Q$ is at most $2^(r^2+r) r^r (r slash U)^n=O((3 slash 4)^n)$. At $r<=2$ projection forces $r$ types on each side at rank $r$, so we count rows alone.

  Complete the remaining tables as in @complete-templates. There are boundedly many, since projection bounds either size by $U$. A table of sizes $a,b$ contributes at most $(a b)^m b^g$. At lower ranks @group-lemma gives $a b<=r U slash 2$. At rank three both sizes cannot exceed three since $16>3 U$. At $4<=r<=15$ with both sizes above $r$ we have
  $ frac(a b,r U) <= max lr({frac(3(r+1),4r),1-frac(5,8r)}) <= frac(23,24). $
  Indeed above the first bound, sorting the sizes and applying @groups with $s=r-q>=1$ extra signs gives $a b slash U<=q+s q E slash C<=q+3s slash 8$. This makes the remaining terms $o(Q)$.
] <rank-assembly>

== Which rank gives the largest error? <profile>

There are two candidates. One exceptional column can split almost every class of copies in two. Its contribution relative to copies peaks near $sqrt(m slash log 2)$. A relation on four of five row types has less room to grow with $m$ but loses less with each extra column. It can win at rank four.

Write $P_r$ for either probability of @every-rank and $Q_r$ for its displayed main term. Call an array a copy array if at least one side has at most $r$ types. To sample one, choose rows or columns with weights $C(m,n),C(n,m)$, using only rows at $r<=2$. Draw the corresponding copy prescription uniformly, including choices that fall short of rank $r$. For total variation we compare to the law conditional on the chosen rank event.

#proposition[
  #set math.equation(numbering: none)
  As $m->infinity$ take any $n>=m$. Put $g=n-m$, $a=log 2$, $rho=sqrt(m slash a)$ and
  $ A=4 (15 slash 16)^m (3 slash 4)^g, quad
    B(r)=4n r 2^(-g-r)(1-1 slash r)^m. $
  Define $j$ by $tau_(j-1)<m<=tau_j$, where
  $ tau_i=frac(log 2-log(1+1/i),-log(1-1/i^2)) quad (i>=2). $
  Then $j=rho+O(1)$. Set $M=max lr({A,B(j)})$. For $X_r$ take any one of
  + the relative error $P_r slash Q_r-1$,
  + the conditional probability of being outside the copy arrays,
  + the total variation error of the sampler above.

  Uniformly in width, for some absolute $c>0$,
  $ sum_(1<=r<m) abs(X_r-bold(1)_(r=4) A-B(r)) = O(exp(-c sqrt(m)) M). $
  In every case $max_(1<=r<m) abs(X_r)=M(1+O(exp(-c sqrt(m))))$. Eventually its rank is unique, $j$ if $B(j)>A$ and four if $A>B(j)$. Equality is eventually impossible.
] <worst-error>

The second quantity is the least total variation error of _any_ law supported on copy arrays. Restricting the target law to them and renormalizing attains the lower bound. Thus the elementary sampler has the optimal worst error to leading order. Its orientation weights matter. At exact rank $r=3$ with $g=1$, the fraction requiring the column orientation tends to $3 slash 7$ since $F^top slash F -> 3 slash 4$ and the overlap is negligible.

#proof[
  #set math.equation(numbering: none)
  *The two scales.* In the proof $c$ denotes a positive absolute constant which may decrease from line to line. Put
  $ E=frac(4n rho,sqrt(2)) 2^(-g) exp(-2a rho), quad t=r slash rho. $
  For $r>=2$, $log(1-x)<=-x-x^2 slash 2$ gives
  $ log frac(B(r),E)<=log t+frac(a,2)(1-t^(-2))-frac(a rho (t-1)^2,t). $
  Thus $B(r)=O(E)$, with an extra factor $exp(-Omega(rho))$ outside $rho slash 2<=r<=3rho$. At $r=rho+O(1)$ Taylor expansion gives $B(r) slash E=1+O(1 slash rho)$. Moreover
  $ log frac(B(i+1),B(i))=log frac(i+1,2i)+m log frac(i^2,i^2-1) $
  has the sign of $m-tau_i$ for $i>=2$. The thresholds increase strictly since the numerators increase and the positive denominators decrease. They satisfy $tau_i=a i^2-i+O(1)$. This proves the assertion about $j$ and $B(j) tilde.op E$. Both $A$ and $E$ are $exp(-Omega(rho))$ uniformly, since $n 2^(-g)<=m$.

  *One count for the three errors.* In units of @wide-residuals write $Q$ as in #link(<rank-assembly>)[the proof of @every-rank]. At rank $r$ let $V,T$ count the matrices inside and outside the copy arrays respectively. Let $L$ count all lower ranks. The sampler has $Q$ prescriptions in these units and covers each of the $V$ successes at least once. Thus $V<=Q$. Put $N=V+T$ or $V+T+L$ as appropriate, so $P_r slash Q_r=N slash Q$.

  The conditional mass outside copies lies between $T slash N$ and the total variation error. The latter is at most $1-V slash max(N,Q)$ by the common mass on successful copies. If $N>=Q$ this upper bound is at most $(T+L) slash N$. If $N<Q$ it equals $(Q-V) slash Q$, and $T<Q-V$. We charge every lower rank to $L$, including lower ranks with copies. Hence it suffices at each rank to show
  $ frac(Q-V+L,Q) = O(eta), quad
    frac(T,Q)=bold(1)_(r=4) A+B(r)+O(eta), quad
    eta=M exp(-c_0 rho) $
  for some sufficiently small absolute $c_0>0$. Indeed $N slash Q=1+O(M)$, so the change of denominator costs $O(M^2)=O(eta)$. Summing over ranks absorbs a factor $m$ by reducing the constant in the exponent.

  The table gives the comparisons for these estimates. Use the first applicable line. A term exponentially smaller than either $A$ or $E$ in $rho$ fits the error, even when that scale is the smaller one.

  #block(breakable: false)[
    #table(
      columns: (auto, auto, 1fr),
      align: left,
      tcell[Range], tcell[Input], tcell[What to compare],
      [$r>=2 log_2 n$], [@proportional-count], [$H$ against $A F$, $J_*$ against $E F$],
      [$r>=16$, $g<=m$], [@second-count], [Opposite pairs against $E F$],
      [$r<=3$], [Projection and @group-lemma], [Copy losses against $A F$],
      [$r=4$], [@finite-count], [Keep both orientations of $H$],
      [$g>=m$], [@table-code], [The factor $(5 slash 8)^g$ against $A$],
      [Remaining $5<=r<=15$], [@groups], [Compare with $E$ first, then $A$],
    )
  ]

  *Ranks at least $2 log_2 n$.* Use @proportional-count at all deficiencies. The three counts there give
  $ Q-V+L=O(exp(-c r) R), quad T=R+O(exp(-c r) R). $
  To see the first bound subtract $T$ from the exact count, then subtract the exact count from the tail. By the transpose bounds in #link(<rank-assembly>)[the proof of @every-rank],
  $ R slash Q=(1+O(exp(-c r))) (H+J_*) slash F, $
  with exact cancellation of the factors two on squares. For $r>=5$ we have
  $ H slash F = O(exp(-c m) A). $
  Indeed @wide-transition bounds the ratio to $A$ by $O(r^5) 2^(2m slash (r+1)) (4 slash 5)^m$ and $r<=m$. For $r>=6$ use $2^(2 slash 7) (4 slash 5)<1$, and for $r=5$ use occupancy in @crossover to give $O((24 slash 25)^m)$ instead.

  For $r<=3rho$ occupancy similarly gives $J_* slash F=B(r)(1+O(exp(-c rho)))$. Below $rho slash 2$ the small size of $B(r)$ absorbs the weaker precision $exp(-Omega(r))$. Above $3rho$ the bound $J_* slash F<=2n r^2 2^(-g-r)$ is exponentially small in $rho$ compared with $E$. This proves both estimates in this range.

  *Ranks below $2 log_2 n$.* Here $B(r)=O(eta)$. For $g<=m$ we have $r<rho slash 2$ eventually. For $g>=m$ use
  $ E slash A = (n rho slash sqrt(2)) exp(-2a rho) (16 slash 15)^m (2 slash 3)^g=exp(-Omega(n)). $

  If $g<=m$ and $r>=16$ apply @second-count and the same subtraction with its $R$. By @crossover the transpose terms cost at most a constant times the direct terms. We have already bounded $H slash F$. By @types and occupancy,
  $ frac(J,F) <= 2r (1-1 slash r)^m 2^(-g) (1+2^(2-r))^n
    <= 2r 2^(-g) exp(-m slash (2r)), $
  since $2^(3-r)<=1 slash (2r)$ and $n<=2m$. This is $O(eta)$ by comparison with $E$.

  It remains to treat $r<=15$ and the very wide case $g>=m$. We give the details since the rank-four term comes from this range. Write $U=2^(r-1)$ and use $F>=2^(-r) r^(m-r) U^n$. By @model-counts row failures cost at most $2^(r-n) F$. At $r>=3$, column failures and overlap divided by $F$ cost at most
  $ 2^(r-m) r^r (r slash U)^g + 2^(r^2+r) r^r (r slash U)^n. $
  Both terms are $O(A exp(-c m))$. For $r=3$ use $r slash U=3 slash 4$, and for $r>=4$ use $r slash U<=1 slash 2$. For growing ranks even $exp(O(r^2 log(2r)))$ is $exp(o(n))$ here, so it is absorbed by any exponential saving in $n$, or in $g$ when $g>=m$. There is no transpose to charge at $r<=2$.

  Complete the tables as in @complete-templates. For $x$ row and $y$ column types their total cost divided by $F$ is bounded by the largest
  $ (frac(x y,r U))^m (frac(y,U))^g $
  times $exp(O(r^2 log(2r)))$, by @table-code, enlarging the constant for bounded ranks. This includes assignments missing some types. At lower ranks the two bases are at most $1 slash 2$ by @group-lemma and projection. For $T$ both sizes exceed $r$, requiring $r>=4$.

  At rank four @finite-count gives exactly
  $ T=900(S(m,5) S(n,6)+S(m,6) S(n,5)+S(m,5) S(n,5)). $
  The first term counts the prescriptions in $H$ using all six column types, losing at most a fraction $6(5 slash 6)^n$ of $H$. The second counts their transposes. These two sets are disjoint and the last term is exponentially smaller. By occupancy,
  $ frac(T,Q)=A frac(1+(5 slash 6)^g,1+2^(-g)) (1+O(exp(-c m))). $
  This is $A+O(eta)$ since the fraction differs exponentially little from one for $g>=m slash 10$, while $A slash E=exp(-Omega(m))$ for $g<=m slash 10$.

  For $r>=5$ any $y>5 U slash 8$ likewise forces $H$, already bounded. For $y<=5U slash 8$ and $g>=m$ use $x y<=r U$. Even before the overhead the ratio to $A$ is at most $(16 slash 15)^m (5 slash 6)^g<= (8 slash 9)^g$. For $g<=m$ only $5<=r<=15$ remain. Here $x y slash (r U)<=23 slash 24$ by #link(<rank-assembly>)[the proof of @every-rank]. Put
  $ d=log(3 slash 2), quad beta=log(16 slash 15) slash d. $
  For $g<=beta m$ compare with $2^(-g)$. The ratio is at most $((23 slash 24)(5 slash 4)^beta)^m$, exponentially small since $beta<1 slash 6$. At $g=beta m$ we have $2^(-g)=A slash 4$ and for larger $g$ the ratio to $A$ can only decrease. This completes the estimates for the three errors.

  *Separating close ranks.* The profile already gives the maximum to the stated precision, since $B(4)=O(eta)$. We check that its error cannot reverse either comparison. In the adjacent log ratio above, equality to zero would imply $i^(2m-1)=2(i-1)^m (i+1)^(m-1)$, impossible modulo a prime divisor of $i-1$ for $i>=3$. At $i=j-1,j$ the Baker–Wüstholz bound #cited("BW")[statement in §5, pp. 5–6] therefore bounds its absolute value below by $exp(-O((log m)^3))$. Both rational bases have logarithmic heights $O(log m)$ and the integer coefficients have magnitude at most $m$. By monotonicity away from $j$ this separates it from every other value of $B$.

  For the comparison with four write
  $ D(g)=log frac(B(j),A)=log(n j)-j log 2 +m log frac(16(j-1),15 j)-g log frac(3,2). $
  Here $n=m+g$. As a function of real $g>=0$ this decreases strictly for large $m$. Since $B(j) tilde.op E$, $abs(D(g))<=1$ requires $g slash m -> beta$. Equality to zero would imply, by taking the exponent of three on each side of $A=B(j)$,
  $ n=v_3 (n j)+m (v_3 (j-1)-v_3 (j)). $
  This is impossible since $v_3 (n j)=O(log m)$ and $n slash m$ tends to a noninteger. Applying the same bound to $D(g)$ gives $abs(D(g))>=exp(-O((log m)^3))$ in this range. Here $n=O(m)$ and the four bases differ from one for large $m$. Only two have growing heights, both $O(log m)$, and all coefficients are $O(m)$. A log gap of at least $u$ with $0<u<1$ gives a difference of at least $u slash 2$ times the larger term. Since $(log m)^3=o(rho)$ the larger candidate exceeds every competitor by much more than $eta$, proving the rule for both rank events.
]

*Where the switch occurs.* On squares we can compare the two scales directly. The maximum is asymptotic to
$ E=frac(4n^(3 slash 2),sqrt(2 log 2)) exp(-2 sqrt(n log 2)). $
The relative error at rank four is asymptotic to $4(15 slash 16)^n$, which exceeds this expression until about $n=350$. This compares the two asymptotic expressions only.

For fixed large $m$, as columns are added the maximizing rank changes once. Write $G$ for the real zero of $D$ in the proof. With $d=log(3 slash 2)$ and $beta=log(16 slash 15) slash d$,
$ G=beta m+frac(-2 sqrt(m log 2)+(3 slash 2)log m + log((1+beta) slash sqrt(2 log 2)),d)+o(1). $
Indeed substituting the displayed approximation in $log(E slash A)$ gives $o(1)$, and $D'(g)=1 slash (m+g)-d$. The first winning integer for four is $floor(G)+1$. For the integer test one compares $A$ and $B(j)$ directly.

*The largest error and the sum of the errors.* Choose a threshold $r$ uniformly from $1,dots,m-1$, then draw a matrix conditional on the corresponding rank event. Call it a miss if both type counts exceed $r$. Put $W=E sqrt(pi rho slash a)$. Uniformly in width,
$ bb(P)("miss") tilde.op frac(A+W,m-1). $
Given a miss the following experiment recovers the joint law of threshold and matrix with $o(1)$ total variation error. Choose between two cases with weights $A,W$.
+ Take $r=4$ and sample the four-row prescription $H$ of @wide-residuals uniformly.
+ Choose $rho slash 2<=r<=3rho$ with probabilities proportional to $exp(-a(r-rho)^2 slash rho)$. Sample the exceptional-column prescription $J_*$ uniformly, transposing with probability $1 slash 2$ on squares only.

Thus rank four can give the largest error while almost every miss comes from one exceptional column. The weight $A$ catches up with $W$ later, at
$ g=G+frac(log(pi rho slash a),2d)+o(1). $
At bounded offset $s$ from this second location the rank-four share is $(1+exp(-d s))^(-1)+o(1)$. Indeed $log(A slash E)=d(g-G)+o(1)$ throughout $abs(g-G)=O(log m)$.

To check the experiment, put $z=(r-rho) slash sqrt(rho)$. Taylor expansion through the quadratic term in $log(1-1 slash r)$ gives $B(r) slash E=exp(-a z^2)+o(1)$ uniformly on bounded $z$. The bound in the proof on $rho slash 2<=r<=3rho$ is $O(exp(-a z^2 slash 3))$, and the remaining ranks together cost $o(E)$. Summing with mesh $1 slash sqrt(rho)$ proves the estimate for misses and the claimed law of $r$ by @worst-error.

For the matrices, each successful prescription has the same weight within its family. If $g<=m slash 10$, $A=o(W)$ and otherwise the six-type count in @finite-count counts the first component with relative error $o(1)$. If $g>=m$, $W=o(A)$. Otherwise the second component uses ranks above $2 log_2 n$. Put $h=r-1$. Generate the ordinary row partition by independent uniform labels in $1,dots,h$ conditioned on using all labels. Each label splits both ways under the independent exceptional column, except with probability at most
$ (2h exp(-m slash (2h))) slash (1-h exp(-m slash h)). $
Indeed after undoing the line signs the two labels for each class are equiprobable. The ordinary $h times (n-1)$ sign representatives have distinct column types and keep rank $h$ after any single column deletion except with probability $O(n^2 2^(-h)+n 2^(h-n))$ by projection and a union bound.

On these successes the new column lies outside the ordinary column span and is the unique deletion lowering rank. We recover the partition and signs from the other columns. There are $2h$ row types and $n$ column types, so on squares the two orientations are disjoint. The successful prescriptions therefore describe distinct misses. Their count divided by $Q$ is $(1+o(1)) B(r)$ by occupancy, with both factors two cancelling on squares. Since $N slash Q=1+o(1)$ uniformly, these successes and those at rank four exhaust the asserted probability up to relative error $o(1)$. For each threshold the successful draws within a component are uniform on their image. Removing all other misses from the target law thus costs $o(1)$ in total variation after averaging over thresholds. Replacing the successful counts by the stated weights and the Gaussian masses costs a further $o(1)$ by the summation above.

== A high moment of the number of types in a random span <span-moment>

Let $X$ consist of $r$ independent uniform draws from $lr({-1,1})^n$. Write $b$ for the number of sign types in their real span. Kalai and Linial proposed that signed triples give the leading term for an extra vertex, as Odlyzko records before his theorem #cited("O")[(1.1)–(1.3)]. Odlyzko proved this for $r<=n-10 n slash (log n)$. Kahn, Komlós and Szemerédi #cited("KKS")[Corollary 4(b), p. 238] extended the range to $r≤n-C$ for an absolute constant $C$, counting extra vertices up to sign as in #cited("X")[§1.3]. Irmatov #cited("I")[Theorem 1.2, p. 3, (1.7)] claims the triple estimate through $r=n-1$ with additive error $O((5/8+o(1))^n)$. Xie #cited("X")[p. 3, Theorem 3 and Remark 4] reports unresolved issues in that proof and proves that the chance of an extra type is $O_A (n^(-A))$ for every fixed $A>0$ throughout this range. The companion paper #cited("RS2")[Theorem 1.2] gives $4 binom(r,3)(3/4)^n+O(nu^n)$ for the probability of an extra vertex, uniformly for $1<=r<n$ with some $nu<3/4$.

Take $r=n-1$, put $d=r$ and condition on full rank. Make the first row and column positive as in @border. From each word starting with one subtract the first row, divide by $-2$ and drop the initial zero. This maps the types bijectively onto the bit vectors spanned by a uniform linearly independent set of $d-1$ bit rows of length $d$. Thus $bb(E)[b thin | thin rk X=r] tilde.op d^2 slash 2$ by Voigt and Ziegler #cited("VZ")[preprint, Corollary 1.2, p. 2] and the estimate $P(d,1) tilde.op d^2 2^(-d)$ of Hu, Song and Wu #cited("HSW")[Corollary 1.2, p. 2].

For higher moments we work farther from the endpoint. A signed sum of three rows can add one type. A pair differing at one coordinate puts the corresponding coordinate vector in the span, allowing that sign to be flipped in every row. This can nearly double $b$.

#block(breakable: false)[
#theorem[
  In the range of @wide-second put
  $ A = 4 binom(r,3) (3/4)^n (1+1/r)^k, quad
    C = 2 n binom(r,2) 2^(-n) (2-2/r)^k. $
  Then
  $ bb(E)[(b/r)^k bold(1)_(b>r)] = (A+C)(1+O(exp(-c r))). $
  This also holds conditional on linear independence. The contributions at $b=r+1$ and $b=2(r-1)$ are respectively $A$ and $C$, each up to relative error $O(exp(-c r))$. Given the latter size, a pair agrees up to sign except at one coordinate with probability $1-O(exp(-c r))$.
] <wide-span>
]

== When does the exceptional column prevail? <wide-transition>

The ratios in @wide-second are
$ H/F=4 binom(r+1,4) frac(S(m,r+1),S(m,r)) (3/4)^n, quad
  J_* /F=4n frac(S(m,r-1),S(m,r)) 2^(k-n). $

Here and below we use
$ binom(j+1,2)^(-1) <= frac(S(m,j+1),S(m,j)) <= j 2^(2m slash (j+1)) quad (1<=j<m). $
For the lower bound split a nonsingleton class, with at most $binom(j+1,2)$ inverse choices. For the upper bound merge the two smallest classes. The inverse chooses one class and splits at most $2m slash (j+1)$ elements.

Put $alpha=log_2 (3 slash 2)$. For $r slash n->a>0$, the ratio $J_* slash H$ is $2^(k-alpha n+O(log n))$, and so is $C slash A$. For example, take $a=1 slash 4$. Among matrices in @wide-second with more than $r$ types on both sides, four rows predominate when $m slash n->3 slash 4$ and an exceptional column when $m slash n->7 slash 8$.

For a closer comparison suppose $k slash n->alpha$, still with $g>=xi n$. Define $lambda>0$ by $lambda slash (1-exp(-lambda))=1+alpha slash a$. Then
$ J_* /H tilde.op frac(24, a^2 (exp(lambda)-1)^2) 2^(k-alpha n-log_2 n), quad
  C/A tilde.op frac(3,2a) exp(-2alpha/a) 2^(k-alpha n). $
Thus the change in the rank count comes $log_2 n+O(1)$ units of deficiency later than in the moment. A limiting ratio $z$ gives share $z slash (1+z)$ to the exceptional column or the exceptional coordinate, respectively.

For the first ratio use $S(m,r-1) slash S(m,r+1) tilde.op r^2 slash (exp(lambda)-1)^2$. Here is a short verification. Choose $x$ so $x slash (1-exp(-x))=m slash r$, hence $x->lambda$. For a sum of $j=r,r±1$ independent positive integers with probabilities $x^i slash (i!(exp(x)-1))$, the probability of total $m$ is $j! S(m,j) x^m slash (m!(exp(x)-1)^j)$. All three probabilities are asymptotic to $(2pi r sigma^2)^(-1 slash 2)$ for the limiting variance $sigma^2$. Indeed on $[-pi,pi]$ the centered characteristic function has modulus uniformly below one away from zero, by the positive masses at one and two. Near zero it is $1-sigma_x^2 t^2 slash 2+O(abs(t)^3)$ with $sigma_x^2->sigma^2>0$. In Fourier inversion put $t=y slash sqrt(r)$. The powers are dominated locally by $exp(-c y^2)$ and converge to $exp(-sigma^2 y^2 slash 2)$, with the bounded displacement from the mean giving phase tending to one. This proves the ratio. The moment ratio follows directly.

== Counting by the first independent rows <first-rows>

First take $g>=xi n$ and $r<n^(1 slash 3)$. For a short proof of @wide-count at exact rank, complete the table as in @complete-templates. If more than $r$ row types occur, the completed numbers $a,z$ of row and column types satisfy $a>r$ and, by @group-lemma and the extra form test in @complete-templates,
$ a z<=r 2^(r-1), quad z<=(3 slash 4) 2^(r-1). $
Thus each table contributes at most $(a z)^m z^g <= 2^r r^r (3 slash 4)^g F$ by $S(m,r)>=r^(m-r)$.
By @table-code there are at most $2^(O(r^2 log(2r)))=exp(o(g))$ tables, enlarging the constant for bounded ranks. This suffices at exact rank.

The same proof works with earlier bounds whenever $r^2 log^3(2r)=o(g)$, even without $g>=xi n$. Rank one has only copies. For $r>=2$, orient a row and column positively and replace each sign $s$ by $(1-s) slash 2$. This gives a binary matrix of rank $r-1$ (@border) without repeated rows or columns. It is maximal since an extension at the same rank would preserve the zero border by linearity and lift to a sign extension. Thus Fiorini, Macchia and Pashkovich #cited("FMP")[Theorem 19, p. 9] give $2^(O(r^2 log^3(2r)))$ tables up to line signs and permutations. Kupavskii and Weltge #cited("KW")[preprint, Theorem 1, p. 1] applied to a rank factorization give the bound on $a z$. An extra row uses at least two basis rows. Fixing all but two such inputs allows at most three of four sign assignments, giving the bound on $z$. Copy representatives fail with probability at most $2^(r-n)$ by projection. The sum over lower ranks below still applies.

Now take $g>=xi n$ and $r>=n^(1 slash 3)$. The cost of listing tables can exceed the saving. Scan the matrix from the top, keeping a row precisely when it increases rank. Sum over all ordered lists $X$ of the $r$ kept rows by drawing them as in @span-moment. Write $b_i$ for the number of types spanned by the first $i$, so $b_r=b$. Define
$ h_k (z_1,dots,z_r)=sum_(k_1+...+k_r=k) product_(i=1)^r z_i^(k_i), quad
  D = frac(h_k (b_1,dots,b_r), S(m,r)), quad M=(b/r)^k. $
Give $D,M$ weight zero when the draws are dependent. The weight $D$ counts all histories of the rank increases. The simpler $M$ uses only the final span. We can afford an exponential factor between them for large systems, but must return to $D$ to count the surviving cases. For the unconditional moment we restore dependent samples in @survivors.

The normalized count at rank $r$ is exactly $F bb(E)[D]$. Once the rank reaches $i$, let $k_i>=0$ be the number of rows skipped before the next increase or the end. Each has $2 b_i$ choices. Thus the labelled count is $2^(r n+k) bb(E)[h_k (b_1,dots,b_r) bold(1)_(rk X=r)]$. Keeping just copies replaces $b_i$ by $i$ and gives $h_k (1,dots,r)=S(m,r)$ by recording the first appearances of the classes. In particular, more than $r$ row types require $b>r$. Since $S(m,r)>=r^k$ we also have $D<=binom(m-1,k) M<=2^n M$.

@wide-proof bounds the two weights on $b>r$ together. It proves @wide-span and the exact-rank assertions of @wide-second. This implies @wide-count at exact rank in the remaining range since $H slash F$ and $J_* slash F$ in @wide-transition are at most $exp(-c g)$. Indeed $n slash r+log n=o(g)$.

Finally $F_(j-1)(m,n) slash F_j (m,n)<=2^(1-n) binom(j,2)$ for $2<=j<=r$ by @wide-transition. Lower ranks thus cost $2^(-n+O(log n)) F$, within both errors since $H slash F>=(3 slash 4)^n$ for large $r$. #h(1fr)$square$

== An expansion with growing deficiency <relative>

Write $r=m-k>=1$, $g=n-m$. Each sign column is a point of the cube. The probability it lies in an $r$-plane $V subset.eq bb(R)^m$ is $2^(-k) p(V)$, where
$ p(V)=2^(-r) abs(V inter lr({-1,1})^m). $
This fraction is at most one by projection. The copy planes attain one. If $p(V)>1/2$ the sign columns in $V$ span it, since any proper subspace contains at most $2^(r-1)$ of them. So the following sum is finite.
#eq[$ Z=(1+bold(1)_(m=n)) 2^(-n k) sum_(V : p(V)>1/2) p(V)^n. $] <relative-mass>

We give three results. The first uses the same answer for the point and the tail. The second separates them and reaches any fixed exponential precision when $k$ grows and $k=o(n)$. The third locates the change of sign of the error in the first.

#theorem(name: "above half the copy mass")[
  There are absolute constants $c,K>0$ such that for $1<=k<=c n$ and $1<=r=m-k<m<=n$, putting
  $ B=sqrt(n)+k log_2 (exp(1)n slash k), quad E=2^(-n+K B), $
  the probabilities of rank $r$ and of rank at most $r$ both equal
  $ Z + O(C(m,n) E). $
  For either conditioning the following draw has total variation error $O(E)$. Choose $V$ in @relative-mass with weight $p(V)^n$, then draw $n$ independent uniform sign columns from $V$. On squares transpose the result with probability one half.
] <relative-count>

For $k=o(n)$ this gives relative error $2^(-n+o(n))$. The exponent is best possible for a *common* approximation when $r>=2$. The probabilities differ by the tail one rank lower. By @few-count its ratio to $C(m,n)$ is within constant factors of $2^(1-n) S(m,r-1) slash S(m,r)$. By @wide-transition its base-two logarithm is $-n+O(log n+m slash r)=-n+o(n)$ since $m slash r=1+k slash r$.

The cutoff is relative to the maximum one-column probability $2^(-k)$. A fixed positive cutoff on that probability would eventually keep no terms as $k$ grows. At fixed deficiency and fixed difference of dimensions #cited("RE")[Theorems A and B] gives the sum above half, excluding square deficiency one, and counts the spaces. We include the derivation in @relative-cores. For square deficiency one we derive the four terms from @square-endpoint. Every other case follows from @orders below.

*Evaluating the sum.* Merge coordinates equal up to sign on $V$, retaining the least label in each class. Drop every remaining coordinate absent from all equations defining the projected space. Call the resulting system the core. It has $s$ coordinates and $l$ independent equations. Neither operation changes $p$. For each line below let $A$ count the possible systems on $s$ labelled coordinates. The last line runs over $j>=3$.
#block(breakable: false)[
  #align(center)[#table(
    columns: (auto, auto, auto, auto, auto),
    align: (left, center, center, center, center),
    tcell[Core], tcell[$s$], tcell[$l$], tcell[$p$], tcell[$A$],
    [Empty], [$0$], [$0$], [$1$], [$1$],
    [One signed sum zero], [$4,6,8$], [$1$], [$2^(1-s) binom(s,s/2)$], [$2^(s-1)$],
    [Two disjoint fours], [$8$], [$2$], [$9 slash 16$], [$2240$],
    [Two fours meeting once], [$7$], [$2$], [$9 slash 16$], [$4480$],
    [Equal signed sums on pairs], [$2j$], [$j-1$], [$1 slash 2+2^(-j)$], [$2^(j-1)(2j)! slash j!$],
  )]
]
Here a four means a vanishing signed sum on four coordinates. In the sum in @relative-mass use the following contribution for each line with $l<=k$ and $s<=r+l$.
#eq[$ S(m,r+l) 2^(k-l) binom(r+l,s) A p^n. $] <lift-mass>
Indeed the partition into $r+l$ classes requires $k-l$ relative signs. Choose the $s$ representatives supporting the core. All remaining representatives are free. The reconstruction is unique since the core has no two proportional coordinates. The empty line gives the copy term and $s=4$ gives $H$ after converting units.

In the full list the next base below $3/4$ is $5/8$. It occurs for a signed sum on six coordinates when $r>=5$ and for three equal signed pair sums when $k>=2$ and $r>=4$. The last line runs through $3<=j<=min(k+1,r-1)$. Within this family the spacings halve at each step. The theorem controls the sum, and the error can exceed an individual contribution close to the cutoff.

== Separating the point and the tail <order-statement>

Fix an integer $h>=1$. Use the original orientation with $s=0$ and, if $g<h$, also the transpose with $s=g$. Thus the size in either orientation is $l times N$ with $l=m+s$, $N=n-s$. Keep the two lists separate even on squares. We use $p$ in the dimension of the space being tested.

In each list take the subspaces of $bb(R)^l$ spanned by sign vectors and satisfying
#eq[$ t=dim V=r-j>=1, quad j>=0, quad 2^(-j-s)p(V)>2^(-h). $] <order-test>
This requires $j+s<h$. Put
#eq[$ w(V)=2^(-(l-t)N) p(V)^N, quad b(V)=w(V)-sum_(U subset.neq V) b(U) $] <order-weights>
in order of increasing dimension, summing only over the same list. The weight $w$ counts all arrays with columns in $V$. Subtracting smaller spans makes $b$ an approximation to the probability of spanning exactly $V$.

#theorem(name: "any fixed depth")[
  For every $h$ there are $c_h,K_h>0$ such that, uniformly for
  $ 1<=k=m-r<=c_h n, quad r>=1, quad m<=n, quad n-r>h, $
  we have, with $B$ as in @relative-count and $E_h=2^(-h n+K_h B)$,
  $ pr(rk A=r) &= sum_(dim V=r) b(V)+O(C(m,n)E_h), \
     pr(rk A<=r) &= sum_V b(V)+O(C(m,n)E_h). $
  The constants may depend on $h$. Both sums include both lists when present. For fixed $h$ the sums can be computed exactly in polynomial time in $n$. For either event there is an expected polynomial time sampler with total variation error $O(E_h)$.
] <orders>

For example, at $h=2$ we keep $p>1/4$ in dimension $r$ and $p>1/2$ one dimension lower on the original side. Take an array that spans a listed $(r-1)$-plane contained in $d$ listed $r$-planes. Before subtraction it contributes $d$ times to the point sum and $d+1$ times to the tail. Subtraction leaves zero and one. In @order-sum we control missing spans and the overlap between orientations. A single extra column still allows the transposed contribution in dimension $r$ with $p>1/2$. Two extra columns remove that list.

For any fixed $lambda$ with $2^(-h)<lambda<=1$, one may instead keep $2^(-j-s)p(V)>=lambda$. With $c_h$ decreased depending on $lambda$, the relative error is then $O(lambda_0^n)$ for some $lambda_0<lambda$ (@order-gap). Paper 4 #cited("RG")[Theorem 2 and Corollary 16] uses inclusion and subtraction for fixed dimensions of the two kernels, including other entry laws. Here the dimensions may grow. The proof of @orders uses no result of that paper.

The separate appendix _Rare ranks to exponential precision in rectangular sign matrices_ (Theorem 1) uses @every-rank and @orders to treat the full range $1<=r<m<=n$ with $n-r>=h+2$. For fixed $h$ it gives relative error at most $2^(-h(r+n slash r-1))$ for either probability and the same bound in total variation for conditional sampling, for all sufficiently large $n$. For $r>=eta n$ with fixed $0<eta<1$ the bound improves to $2^(-h n)$. The bit cost is polynomial in $n$, in expectation for sampling. At $n-r=h+1$ we already have $k<=h+1$, so @orders gives $2^(-h n+O_h (sqrt(n)))$ for both errors.

*Sampling.* Choose a listed space with probability proportional to the raw weight $w(V)$, restricting to dimension $r$ for the point. Sample $N$ independent uniform sign columns in that space. Restart the whole experiment unless they span it. Return to the original orientation. On a draw from the transposed list also restart if the column span in the original orientation belongs to its list. The law is uniform on the covered part of the event. The polynomial bound includes the choice of space and the restarts. Its degree depends on $h$ and is large.

== When the sum above half changes from too small to too large <change>

The sum $Z$ misses planes with $p=1/2$. In the other direction, some draws from the planes it keeps have lower rank. The two errors need not be comparable. For fixed $k$ and fixed $n-m$ with $n-r>=2$, the first wins by #cited("RE")[Theorem D], and #cited("RE")[Theorem E] gives the optimal sampling error on the retained support. We show that the second can win by an exponential factor.

Put $S=S(m,r)$, $R_0=S(m,r-1) slash S$ and let $S_*$ count partitions with weight $product_A (2^abs(A)-1)$ over their blocks $A$. At an impossible number of blocks either count is zero. Let $D$ count sign-spanned $r$-planes in $bb(R)^m$ with $p=1/2$, divided by $2^k S$. Put
$ L_0=frac(S_* (m,r-1)-S(m,r-1),S), quad T=bold(1)_(g=1) 2^(k+2)(r+R_0). $
The extra term $T$ allows copies on the other side. These are the coefficients of #cited("RG")[Corollary 13, fair signs] for fixed deficiencies. The issue here is uniformity.

#theorem(name: "the sign of the error")[
  Let $F_0$ be the point event and $F_1$ the tail event. Write $Q$ for the draw in @relative-count and $P_e$ for the true conditional law given $F_e$, $e=0,1$. Put $G=D+T$ for the mass missing from the sum, and $M_e=L_0-2e R_0$ for its excess due to lower ranks, both in the units below. Uniformly for $1<=k<=c n$, $r>=1$, $m<=n$, $n-r>=3$, for some absolute $c,eta>0$,
  $ frac(pr(F_e)-Z,(1+bold(1)_(g=0))C(m,n)) &= 2^(-n) (G-M_e+O(2^(-eta n))), \
     d_"TV"(P_e,Q) &= 2^(-n) (max(G,M_e)+O(2^(-eta n))). $

  Suppose $k->infinity$ and $m<=2r$. Set
  $ X=frac(9 dot 3^k,4 k(k-1)(k+1) m^2). $
  For $lim sup X<1$ the sum $Z$ is eventually too small for both events and $Q$ minimizes total variation among laws supported on its support. For $lim inf X>1$ the sum is eventually too large and $Q$ is not optimal.
] <change-sign>

Thus under these hypotheses the change occurs at $k=2 log_3 m+3 log_3 log m+O(1)$. For $k->infinity$, $k=O(log m)$, comparing $G$ and $M_e$ decides the sign for all sufficiently large sizes, with a positive remainder at a tie (@order-location). Cancellation can improve the probability estimate even while the variation distance retains the larger of the two errors.

The rate $2^(-n+o(n))$ in @relative-count cannot hold throughout $k<=c n$. For instance at any sufficiently small positive limiting ratio $k slash n$ on squares, $M_e$ grows exponentially while $G$ is polynomial. The sampler in @orders corrects the multiplicities instead of accepting draws of deficient rank.

#show: appendices
= Remarks on the method <remarks>

== A common proof method
The small-corank proof uses Tikhomirov’s inversion of randomness #cited("T")[preprint, pp. 3–4]. We draw constraints at random to count those with large concentration. The companion paper #cited("RF")[§§6–9] uses three disjoint blocks and counts a first crossing. For fixed deficiency, typical strings and deletion on both sides allow a single chain of precisions for any finitely supported law. Here growing deficiency calls for simultaneous tests in @price. The proof in @few-proof specializes the companion’s count of short relations, tests on two strips and denominator argument to signs. We give all three steps here.

== A second route to the incidence bound <route>
*Approximate duality.* The submatrix lemma of Bhowmick, Dvir and Lovett #cited("BDL")[#link("https://www.cs.princeton.edu/~zdvir/papers/BDL12.pdf#page=20")[full version, Lemma 6.3]] assumed the polynomial Freiman–Ruzsa conjecture. For fixed $q$ the covering bound it needs follows from the bounded-torsion theorem of Gowers, Green, Manners and Tao #cited("GGMT")[Theorem 1.1]. In @incidence without translates take $q≥4 slash eta$. The bias in @moments is at least $1 slash q$, above the threshold $2 slash (3q^(3 slash 2))$ in #cited("HMST")[Theorem 3.7]. Applied to $V X$ and $Y$, that theorem gives subsets of relative product size at least $2^(-O_q (t slash log t))$ on which the pairing is constant. Their spans of differences are orthogonal, so projection onto independent coordinates gives $|X| |Y|≤2^(t+O_q (t slash log t))$. Blackthorn #cited("Bla")[Theorem 1.2, p. 2] lets $q$ grow, with loss $q^(O(1)) sqrt(t) log q$ in place of $O_q (t slash log t)$. We use neither theorem.

*A growing prime.* In @restriction we can let $alpha$ approach $log_2 q$ as the dimension grows.

#lemma[
  Let $q>=2^10$ be prime, $s>=1$ and $V$ invertible of order $s$ over $bb(F)_q$. Let $X,Y subset.eq E^s$ be nonempty, where more than a $4 slash q$ fraction of the pairs satisfy $y V x in E+a_y$ for given $a_y in bb(F)_q$. Then
  $ log_2 (abs(X) abs(Y)) <= s+2^15 q^4 (log_2 (2s q))^2. $
] <near-incidence>

#proof[
  Put $nu=log_2 q$, $alpha=nu-1 slash s$ and $l=ceil(64 q^2 log_2 (2s q))$. We first verify @scalar. Near zero and for $r<=1 slash (4nu)$ the proof in @restriction needs only $alpha log_2 (256 l)<=l$ and $sqrt(l slash 128)>=4 nu$. For $1 slash (4 nu)<=r<=1 slash 2$ we have $q r>=1$ and $(1+r)^alpha<=1+q r<=2q r$ by convexity. With the bound there on $M$ this gives
  $ (1+r)^alpha M<=1 slash q+r+q sqrt(pi slash l)<1. $
  For $r>=1 slash 2$ each term of $M$ with $j!=0$ is at most $exp(-l slash q^2)$, since $sin(pi slash q)>=2 slash q$. Hence
  $ (1+r)^alpha M<=2^(-1 slash s) (1+q exp(-l slash q^2))<=1. $
  Thus @restrict holds in every dimension for these $alpha,l$. In @moments the bias is at least $1 slash q$, so $q^(-4l^2)<=q^s (abs(X) abs(Y))^(-alpha)$. Consequently $log_2 (abs(X) abs(Y))<=(s+4l^2)nu slash alpha<=s+1+5 l^2$, and $l<=65 q^2 log_2 (2s q)$.
]

#lemma[
  For $a>=s>=1$ and a prime $q>=2^10$ the number of $a times a$ matrices over $E$ of rank $s$ modulo $q$ is at most
  $ 2^(a s+s^2 slash log_2 (q slash 4)+2^16 a q^4 (log_2 (2s q))^2). $
  Those with a pivot modulo $q$ among at most $2^(s^2-w)$ given matrices number at most $2^(-w)$ times this.
] <modular-count>

#proof[
  Fix the positions of a pivot of order $s$ and sum in @completions with $eta=4 slash q$. The first $j=min(a-s,floor(s slash log_2 (q slash 4)))$ steps cost at most $2s$ bits each by direct counting. In every later step $2^(2s) eta^i<=2^s$ and @near-incidence gives $K$. Such a step costs at most $s+1+2^15 q^4 (log_2 (2s q))^2$ bits. Add $s^2$ bits for the pivot and $2a$ for its positions.
]

Take $q$ between $n^(1 slash 8)$ and $2n^(1 slash 8)$ by Bertrand’s postulate. Reduction cannot increase rank. Summing @modular-count over $s<=n-k$ gives
$ log_2 P(n,k)<=-n k+O(n^2 slash log n). $
This is a shorter proof of the sharp rate for $k log n slash n->infinity$.

= Numerical cutoffs and the prescribed pivot <fast>

The three numerical bounds below follow from the #link(<minimum>)[minimum proved in @explicit]. The Lean files include @log-rate, @quant, @faster and its two auxiliary lemmas.

#theorem[
  Write $p$ for any of the probabilities of @rect, with the same ranges for signs and bits. For each integer $u>=16$,
  $ 0<=1+frac(log_2 p,n k)<=7 slash u $
  under either of the following conditions.
  + $log_2 n>=2^61 u^2$.
  + $n>=2^66 u^2 ceil(log_2 u)$ and $k<=n slash (2^56 u)$.

  Thus the relative error is $O(1 slash sqrt(log_2 n))$ uniformly in $k$. For $k=o(n)$ it is also
  $ O(k slash n + sqrt(frac(log_2 n,n))). $
] <faster>

Under the first condition the second term of the minimum is at most $6350 slash (2^61 u^2)$. Under the second condition the first term is at most $(1540 slash 2^56+1025 slash 2^33+1 slash 2^66) slash u$. The orders follow directly from the minimum.

The two intermediate bounds compared separately in Lean use $L=16$. For the bit square set
$ v=ceil(log_2 u), quad rho=1 slash (2^55 u), quad tau=1 slash (4u v), $
$ N>=2^64 u^2 v, quad 1<=k<=rho N, quad R=k+u, quad J=floor((1-1 slash u) N slash k). $
Use the lift $V$ of @lifting over $U=D_J^k$ with $k$ identity pivots. Reserve the last $m=floor(N slash (8u))$ nonpivot positions for an independent sum. The other $h=N-k-m$ form the prefix. We have
$ R<=2 rho N, quad h>=7N slash 8, quad L=16<=J. $
Call an element killed by $2^L$ low order and write $S(V)=S_L (V)$ as in @lifting.

== Many short words have a short description <cluster>
#lemma[
  If $S(V)>1 slash (4u)$, the binary kernel contains an independent list of some length $d$, $1<=d<=k$, from a collection of at most $2^(N d slash u)$ lists of that length. The collection depends only on $N,k,u$.
] <cheap>

#proof[
  Use @short-lists with $C=2^34$ and $w_0=tau N>=2^62 u$. We have $4^L 2^(-3w_0 slash 4^L)<=1 slash (4u)$ and $h_2(tau)<=tau log_2(e slash tau)<=1 slash u$. For the longer lists $d>=w_0 slash (3C)>4u$ and $5C k<=N slash (4u)$, so even $log_2 N+N+5C k(d+1)<=N d slash u$.
]

== Averaging the Fourier bound <overlap>

For a graph over $P<=U$ use the notation and the two quietness tests of @crossing, now with $L=16$, low-order allowance $1 slash (4u)$ on all positions and prefix threshold $2^(-4096 u R)$ for higher orders. Both tests still pass to subgroups. Put
$ D=N-log_2 g>=N slash u, quad X=u R D slash N>=R, quad c=1+1 slash (2u). $

#lemma[
  Among the $g^(N-k)$ graphs on $P$, the fraction that are quiet here and have $g pi_0>c$ is at most $2^(-5R D)$.
] <overlap-lemma>

#proof[
  Use @smooth with $cal(L)$ indexed by the nonzero low-order parameters, $delta=epsilon=1 slash (4u)$,
  $ A=128R, quad H=4096u R, quad s=floor(m slash 2), quad a=floor(D slash 4). $
  Indeed $h-a-log_2 g=D-k-m-a>=D slash 2$, $s>=N slash (32u)$ and $abs(cal(L))<=2^(16k)$. Since $R<=2rho N$ we have $m-s>=129 R+log_2(8u)$, verifying the second hypothesis. The first exponent $A l$ is at least $64R D$, and $a>=D slash 8$ gives
  $ (2H a slash h-2 log_2(8u))s >= (1024X-2 log_2(8u))N slash (32u)>=30 R D. $
  Since $R D>=N$, the resulting bound $2e^2 g 2^(-30R D)$ suffices.
]

== Cutoffs in the public comparisons

#block(breakable: false)[
#theorem[
  For either probability $p$ of @rect, for signs or bits in the ranges there, put $u=log_2 n$. If $u>=2^66$ then
  $ 0<=1+frac(log_2 p,n k)<=frac(2^65,u). $
  In particular the relative error is $O(1 slash log n)$ uniformly.
] <log-rate>
]

For the same probabilities the loss is at most $7 slash w$ whenever $w>=16$ is an integer and $log_2 n>=2^61 w$. Both bounds follow from @explicit since $6350<2^61$. The threshold $u>=2^66$ in @log-rate ensures error at most $1 slash 2$.

#corollary[
  For any integer $u≥16$, if $log_2 log_2 n≥211u$, then
  $ 0 ≤ 1 + frac(log_2 p,n k) ≤ 7/u. $
  This holds for signs at $1≤k<m≤n$ and bits at $1≤k≤m≤n$. In particular the relative error in the exponent is $O(frac(1,log log n))$.
] <quant>

Apply the linear cutoff with $w=u$, since $2^(211u)>=2^61 u$ throughout this range.

== Keeping the real pivot in the corner count <real-corner>
Stopping the count at the smaller square in @explicit requires a real rank bound on that square. A modular obstruction alone can be spurious. For instance the matrix with zero diagonal and ones elsewhere of order $q+1$ has eigenvalues $q,-1$ over the reals, but modulo $q$ its rows sum to zero. The reduction below preserves the real compatibility test throughout the count.

=== Reducing differences modulo a prime <pivot-differences>
We prove the multiplier used in @moments for a prescribed real pivot $U$ on either alphabet. Take $u=log_2 n>=6350$, $Q=floor((u-10 log_2 u) slash 4)$, $eta=2^(-Q)$ and $gamma=1 slash Q$.

*Choosing a prime.* There is a prime $4 dot 2^Q<q<=Q^2 2^Q$ with
$ v_q (det U) log_2 q <= t slash u, $
where $v_q$ counts prime factors with multiplicity. Indeed $log_2 abs(det U)<=t u slash 2$ by Hadamard's bound and there are more than $u^2$ primes in this interval. To see the latter, set $2b=Q^2 2^Q$. Each prime power dividing $binom(2b,b)$ is at most $2b$, since each power of a prime contributes at most one to its valuation in the factorial quotient. Thus
$ (2b)^(pi(2b)) >= binom(2b,b) >= 2^(2b) slash (2b+1) $
for the prime counting function $pi$. Subtracting even $4 dot 2^Q$ from the resulting lower bound on $pi(2b)$ leaves more than $u^2$.

*The residue classes.* Take the integer Smith form $A U B="diag"(d_1,dots,d_t)$, with $A,B$ unimodular. For each $i$ with $e_i=v_q (d_i)>0$, record $(A x)_i$ modulo $q^(e_i+1)$. This partitions the columns into at most $2^(2t slash u)$ classes. Within each class
$ U^(-1)(x-x') ≡ V(x-x') "mod" q $
with denominators prime to $q$ on the left and one invertible $V$ over $bb(F)_q$ on the right. Indeed take $V=B "diag"(c_1,dots,c_t) A$ with $c_i=d_i^(-1) "mod" q$ if $e_i=0$ and $c_i=1$ otherwise. In the latter case both the recorded difference and its quotient by $d_i$ vanish modulo $q$.

Consequently for each fixed $y$, on one class all compatible $x$ satisfy $y V x in E+a_y$ for some $a_y in bb(F)_q$. Compare with one compatible column there, or use any translate if none works.

For nonempty $X subset.eq E^t$ let $X_y$ be the compatible columns in $X$. A row with $abs(X_y)>2 eta abs(X)$ must pass a fraction greater than $eta$ in classes of total size at least $eta abs(X)$, since all other classes together supply at most $eta abs(X)$ compatible columns. In each class of size $a>0$ at most $K_t slash a$ rows pass this threshold, by incidence on that class. Summing with weight $a$ bounds the number of rows with $abs(X_y)>2 eta abs(X)$ by
$ frac(2^(2t slash u) K_t,eta abs(X)). $

=== Summing up to a smaller square <stop-square>

For $j>=ceil(t slash (Q-1))$ the multiplier of @completions is therefore at most
$ 2^(2t slash u) K_t slash eta + 2^(2t)(2 eta)^j
   <= 2^(t+7n slash u). $
Indeed the second term costs at most $t$ bits. For the first, $(Q-1)^(-1)<=4.09 slash u$ since $(10 log_2 u+8) slash u$ decreases for $u>=6350$. Also $q<=Q^2 2^Q<=n^(1 slash 4) slash (16 sqrt(u))$, so $log_2 C_0+Q+1<=2^12 q^4+Q+1<=n slash u^2$. This proves the step estimate in @moments.

In particular for $u>=8500$ and $t+R<=n$ we have $C_R (U)<=2^(R t+10 n t slash u+R n^(3 slash 4))$. For $t>=n^(3 slash 4)$ use the bound at pivot order $t$ in @moments, and otherwise count all $2^(2R t)$ choices.

= What low rank looks like <small-rank>

When $k=m-r$ is close to $m$, @rect gives the leading exponent of the probability of rank $r$. Which matrices account for that probability? Under the size condition in @second-count, almost all have just $r$ distinct rows or just $r$ distinct columns up to sign. Call these the copy cases. We count what remains after excluding them. Two families compete, and widening the rectangle changes which one prevails. The argument counts sign matrices directly, independently of the uniform rate.

== The terms of the count <types>

Take $m<=n$ and $r>=16$. A type identifies a row or column with its negative. Put
$ h=r-1, quad l=r+1, quad U=2^h, quad B=U slash 2, quad D=3U slash 4. $
Divide all labelled counts by $2^(m+n)$, allowing for the choices of line signs. To convert back to probability multiply by $2^(m+n-m n)$. Let $S(x,j)$ be a Stirling number of the second kind. Describe each family with $x$ rows and $y$ columns.

*Copies.* Partition the rows into $r$ nonempty classes. Choose a sign vector for each representative and copy it up to sign throughout the class.
$ F(x,y)=2^(-r) S(x,r) U^y. $

*Opposite pairs.* Arrange $2h$ row types in $h$ pairs. After changing line signs, paired rows are opposite except on a single exceptional column type, where all entries are positive. This type must occur.
$ J(x,y)=frac((2h)! S(x,2h),2^r h!) ((B+1)^y-B^y). $

*Four rows.* Use $l$ row types. Four distinct representatives have a signed sum equal to zero.
$ H(x,y)=frac(8 binom(l,4) S(x,l),2^l) D^y. $

These weights include line signs. They may count a matrix more than once or include choices falling short of rank $r$. Sum both orientations by writing $F_+=F(m,n)+F(n,m)$ and similarly for $J_+,H_+$. The contribution beyond copies is measured by $R=J_++H_+$.

#theorem[
  Let $L=ceil(log_2 (2r))$. If $m>=512 r^2 L$, put $delta=exp(-m slash (32r))$. With the above normalization,
  + the count at rank $r$ with both type counts greater than $r$ differs from $R$ by at most $delta R$,
  + the counts at rank $r$ and at rank at most $r$ each differ from $F_++R$ by at most $delta R$.

  Moreover $R<=exp(-m slash (4r)) F_+$. Thus the error is relative to the smaller contribution. The two unrestricted conclusions transfer to fair bits of size $(m-1) times (n-1)$ at rank $r-1$ by applying @border to the rectangle and keeping the same probability multiplier.
] <second-count>

Even above this generous cutoff the ordinary columns need not use all $B$ types. In $J$, subtracting $B^y$ enforces an exceptional occurrence. Omitting it gives a wrong equivalent when $2^r$ is large compared with $y$.

== The change with shape <crossover>

Let $r$ tend to infinity as in @second-count and put $g=n-m$. Conditional on rank $r$ with more than $r$ types on each side, the probability of exactly $2h$ row types is
$ frac(J(m,n),R)+O(delta). $
Replace $J$ by $H$ for $l$ row types, and interchange $m,n$ for the corresponding column counts. The proof bounds each numerator and denominator error by $delta R$, hence the probability error by $2delta slash (1-delta)$.

On a square the two orientations have equal weight. Even one extra column favors putting the smaller set of types on the row side. For $g>=1$,
$ frac(J(n,m),J(m,n))<=2 (frac(2h,B+1))^g, quad
  frac(H(n,m),H(m,n))<=2 (frac(l,D))^g. $
Here and below we use the occupancy bound
$ 1-j exp(-x slash j) <= frac(j! S(x,j),j^x)<=1, $
obtained by bounding the chance that one of $j$ boxes is missed in $x$ independent uniform draws.

The square bases are $2h(B+1)$ and $l D$. Each extra column multiplies the principal terms by $B+1$ and $D$ respectively. If $g slash m$ tends to a finite $t>=0$, then
$ frac(1,m) log frac(J(m,n),H(m,n)) --> log(4 slash 3)-t log(3 slash 2). $
Indeed the ratio of the square bases tends to $4 slash 3$, whereas $D slash (B+1)$ tends to $3 slash 2$. The remaining logarithms cost $O(r log(2r))$, including the contribution of $1-(B slash (B+1))^n>=1 slash (B+1)$. Thus, counting both orientations, opposite pairs predominate for limiting aspect ratios below
$ frac(n,m)=1+frac(log(4 slash 3),log(3 slash 2)) approx 1.7095, $
and the four-row relation predominates above it. The transition is narrow even at fixed $r$. Each extra column multiplies $H(m,n) slash J(m,n)$ by a factor between
$ frac(D,B+1) frac(n,n+1) quad "and" quad frac(D,B+1). $
Indeed, for $z=B slash (B+1)$ a geometric sum places the additional factor $(1-z^n) slash (1-z^(n+1))$ between $n slash (n+1)$ and one. The comparison excludes copies.

#let splitbar(p) = box(width: 128pt, height: 9pt)[#box(width: p * 128pt, height: 9pt, fill: teal)[]#box(width: (1-p) * 128pt, height: 9pt, fill: rgb("#d18a4a"))[]]
#figure(
  table(columns: 4, align: (right, right, center, right),
    tcell[Columns], tcell[30 row types], tcell[The two shares], tcell[17 row types],
    [918,171], [54.953%], splitbar(.5495273), [45.047%],
    [918,172], [44.852%], splitbar(.4485223), [55.148%],
  ), kind: table,
  caption: [A single extra column changes which explanation is more likely. Take 655,360 rows and condition on rank 16 with more than 16 types on both sides. Teal shows 30 row types and orange 17. The two probabilities need not sum to one. Here the difference is below the displayed precision.],
) <width-example>

At rank 16 the switch in @width-example occurs near $1.401$, well below the limiting ratio. The percentages follow from the weights and the error bound without sampling.

== Counting the three families <model-counts>

Even the error in counting copies must be small compared with $R$. To bound all errors on this scale, put
$ P=2h(B+1), quad A=l D, quad W=max lr({P^m (B+1)^g, A^m D^g}). $
The occupancy estimate in @crossover and $1-(B slash (B+1))^n>=1 slash (B+1)$ give
$ 2^(-4r L) W<=R<=4W, quad F_+>=2^(-3r L) r^m U^n. $
Since $max(P,A)<=(1-1 slash (2r)) r U$, this proves the last inequality of @second-count.

As in @first-rows, the two type counts of a reduced rank-$r$ sign table are the sizes of two spanning families with binary scalar products in dimension $h$. Their product is at most $r U$ by #cited("KW")[preprint, Theorem 1]. When both counts exceed $r$, Kupavskii and Tsarev #cited("KT")[preprint, Theorem 3, p. 2] give the sharper bound $P$. Their Examples 3 and 4 give the opposite-pair table up to orientations and transposition.

Both complete tables occur already in the rectangular construction of Haemers and Peeters #cited("HP")[#link("https://journals.uwyo.edu/index.php/ela/article/download/1151/1151/1151#page=3")[§3, p. 5]]. At binary rank $h$ restore the zero vector on each side and replace each entry $a$ by $1-2a$. Their $k=2$ gives the four-row table. At $k=h-1$ transpose and reverse the rows whose last index bit is one to obtain the opposite pairs. We count labelled realizations below.

*Copies.* For each partition into $r$ classes there are $2^(x-r)$ choices of signs relative to the first position of each class and $2^(r y)$ choices of representatives. Dividing by $2^(x+y)$ gives $F$. When the representatives are independent, the classes and signs are unique. Failure costs at most a fraction $2^(r-y)$ by projection as in @rectangles.

Specifying an $r times r$ table first bounds the overlap of the two orientations by $2^(r^2) r^(m+n)$. Together these errors cost at most $2^(2r^2) 2^(-m slash 2) W$, using $r U slash (2P)<0.54$ and $r^2 slash P<1 slash 2$.

*Opposite pairs.* Label the $2h$ slots $(i,+),(i,-)$ for $1<=i<=h$. An ordinary column has entries $v_i,-v_i$ in each pair, with $B$ choices of the sign vector $v$ up to sign. The exceptional column has all ones. Map the $x$ rows onto the slots, fill the columns including at least one exceptional occurrence, and choose line signs freely.

Require more than $2h$ ordinary types to occur. They must span dimension $h$ even after deleting any one ordinary type.

Then the rank is $r$. Only the exceptional type lowers rank upon deletion. Use it to make all rows positive there. Spanning now identifies the opposite pairs uniquely. Each matrix has exactly $2^r h!$ descriptions from $h!$ orders of the pairs, $2^h$ orders within them and two simultaneous sign choices. These operations act freely whenever all slots occur, even without the extra requirements. Thus $J$ bounds the count from above and is exact up to the failed requirements.

Bound failures among all words on $B+1$ types, before requiring the exceptional type. The fraction with fewer than $y slash 2$ ordinary columns is at most $2^y (B+1)^(-y slash 2)$. Otherwise, given their positions, the respective failure probabilities are at most
$ B^(2h) (2h slash B)^(y slash 2), quad
  B^h (1 slash 2+1 slash B)^(y slash 2). $
For the second bound choose $h-1$ ordinary types spanning a hyperplane and one type to delete. A smaller nonspanning collection extends to such a hyperplane using sign vectors. Projection bounds its fraction by one half. Together the three bounds are at most $2^(3r^2) exp(-m slash 4)$. Multiply by at most $W$ per orientation.

When bounding other families in @complete-templates we must also allow assignments that miss slots. A union bound over the $2h$ slots costs at most $2h exp(-m slash (2h))W$ per orientation.

*Four rows.* Partition the $x$ rows into $l$ classes. Choose relative signs within each class, then four classes and their signs up to a common sign. Six of the sixteen assignments on those four positions satisfy the relation, leaving $2D$ words per column. This gives $H$.

Require that the columns span the relation hyperplane and have more than $2h$ types. The relation is then unique up to scale, ruling out proportional representatives. All choices are unique. Failure costs at most the fraction
$ D^(r-1) (2 slash 3)^y + D^(2h) (2h slash D)^y <= 2^(3r^2) exp(-m slash 4). $
For the first term, the allowed words span dimension $r$. After sign changes, the six words with two ones on the four positions span their three-dimensional hyperplane by differences, and all other entries are free. Thus any nonspanning collection lies in the span of $r-1$ independent allowed types, extending a basis if necessary. Projection onto $r-1$ coordinates gives at most $2^(r-2)=U slash 2$ projective words in that span.

With these requirements the four families, two in each orientation, are disjoint. One side has $2h$ or $l$ types and the other has more than $2h$. This proves the lower estimates and identifies the numerators in @crossover. It remains to bound the other matrices.

== Why no other families contribute <complete-templates>

Keep one representative of each type and adjoin new types at the same rank until no more are possible. This terminates since projection bounds each side at rank $j$ by $2^(j-1)$. Write $a>=b$ for the completed sizes. For a fixed complete table, assign labels to types and choose line signs. Either orientation contributes at most
$ a^n b^m=(a b)^m a^g $
in our normalization. Assigning the larger type set to the longer side gives this upper bound for both placements. We must therefore control the product $a b$ for the square and $a$ for the extra columns.

*The leading term from earlier bounds.* For $r>=4$ and $r^3 log^3(2r)=o(m)$, the estimates of @first-rows and @model-counts already give the equivalent $F_+$ for both unrestricted counts. Indeed, when both observed counts exceed $r$, #cited("KT")[preprint, Theorem 3] gives $a b<=P=(r-1)(U+2)<=(1-1/(4r))r U$. At lower ranks #cited("KW")[preprint, Theorem 1] gives $a b<r U slash 2$. Since $a<=U$ and $F_+>=2^(-r) r^(m-r) U^n$, summing over the tables of #cited("FMP")[Theorem 19] costs at most
$ exp(O(r^2 log^3(2r))-m slash (4r)) F_+=o(F_+). $
The copy failures and overlap are negligible by the bounds $2^(r-m) F_+$ and $2^(r^2) r^(m+n)$ in @model-counts, since $r slash U<=1 slash 2$.

For the smaller error in @second-count return to $r>=16$. By @table-code there are at most $2^(4r^2 L)$ complete tables of ranks $1$ through $r$, including orientations. By @group-lemma the product at rank $j$ is at most $j 2^(j-1)$. We will need a more economical count when $a b>A$.

*Lower ranks.* For $j<r$ each table contributes at most
$ ((r-1) U slash 2)^m (U slash 2)^g<=2^(-m) W. $
We can now assume rank $r$ and that both observed counts exceed $r$, so $b>r$ as well.

*Many words on one side.* Suppose $a>5 U slash 8$. Restrict the $a$ words to $r$ independent coordinates. Each extra coordinate must be a linear form giving signs on more than $5 slash 8$ of the sign cube. A single coefficient would repeat a type. Two nonzero coefficients work on at most half the cube.

For $s>=4$ nonzero coefficients, flip signs to make them positive. Strict increase along a chain in the subset lattice allows at most two hits on the two levels. Averaging over uniform maximal chains bounds the size by the sum of the two largest binomial coefficients of order $s$. Dividing by $2^s$ gives at most $5 slash 8$, starting at four and nonincreasing by Pascal’s rule.

Thus $s=3$, with at least three of the four sign triples up to sign permitted. Change coordinate signs so three permitted triples have one minus each. They are independent. The eight assignments of values give the six signed coordinates and the two signed sums of all three. Only a signed sum can occur.

Its forbidden triple up to sign excludes one quarter of the cube. Two distinct exclusions intersect in at most one eighth, since each fixes two relative signs and together they are inconsistent or fix at least three independent relative signs. This would leave at most $5 slash 8$ of the cube. Hence there is just one extra coordinate. Completeness gives $a=D$, $b=l$. Observing more than $r$ types on each side forces all $l$ slots to occur, so $H$ covers these matrices.

*Smaller products.* Now $a<=5 U slash 8$. If $a b<=A$, each contribution is at most $exp(-m slash 25) W$. For $g<=m slash 2$ compare to $P^m (B+1)^g$ using
$ (A slash P) (5 slash 4)^(1 slash 2)<=0.85 sqrt(5 slash 4)<exp(-1 slash 25). $
For $g>=m slash 2$ compare to $A^m D^g$ with ratio at most $(5 slash 6)^g$.

*Large products.* Suppose $a b>A$. By @group-lemma the full table has $q$ column groups and $k$ extra signs, with $q+k=r$ and $k>=1$. Specifying which signs vary in each group costs $k q$ bits. Each group contains all choices of its varying signs. There are $C=2^(q-1)$ ordinary rows constant on the groups. Each further row reads one sign wherever it varies, with a constant choice in each remaining group.

For $k>=2$ let $t$ be the largest number of groups fixing any one sign. By @groups, $q>=8$, $k,t<=T=floor((q-4) slash 2)$ and $q 2^T<=C slash 4$. We have $a<=C+k 2^t<2C<=B$ and $b<=(q-t slash 2)2^k$. If $t>=1$ then $k q 2^t<=t q 2^T<=t C slash 4$, since $2^t slash t$ is nondecreasing. Thus $a b<=q U$ in this case. Including $t=0$ gives
$ a b<=q U(1+k slash C)<=(h-k slash 4) U, $
since $q slash C<=1 slash 16$. The cost of each table relative to $W$ is at most $exp(-k m slash (4r))$.

For $k=1$ let $t$ count the groups in which the sign is fixed. Then
$ a=B+2^t, quad b=2h-t, quad t<(h-3) slash 2 $
by the strict lower bound on $b$ in @group-lemma. At $t=0$ the columns within each group agree on every ordinary row and disagree on the single further row. Reverse one column in each pair and transpose. The ordinary words are all sign choices on $h$ coordinates up to reversal. Rank $r$ forces the exceptional type to occur. This is the opposite-pair model, including the missing slots already bounded above.

When $t>=1$, use $b<=2h-1$ and $a<=(B+1)(1+1 slash (8r))$, since $2^t slash B<=2^(-(h+1) slash 2)<=1 slash (8r)$. If $g<=m$, the ratio to $P^m (B+1)^g$ is at most
$ (1-1 slash (2h))^m (1+1 slash (8r))^(2m)<=exp(-m slash (4r)). $
For $g>=m$ compare to $A^m D^g$. Since $a b<=P$, $P slash A<=4 slash 3$ and $a slash D<0.69$, the ratio is at most $(4 slash 3)^m (0.69)^g<=exp(-m slash (4r))$.

*Total error.* Including both orientations, the cost of the uncounted large products is bounded by
$ W sum_(k>=1) 2^(1+k r) exp(-k m slash (4r))<=4 W exp(-m slash (8r)). $
Add the cost of missed slots here and group the other errors with the smaller products. The resulting absolute errors in @second-count are all at most
$ (2^(8r^2 L) exp(-m slash 25)+2^(6r) exp(-m slash (8r))) W
    <= exp(-m slash (32r)) R. $
For the last inequality use $W<=2^(4r L) R$ and $m>=512 r^2 L$. Each summand is then less than half the stated bound. #h(1fr)$square$

== A finite check without a dimension cutoff <finite-count>

At any size we can still bound counts at each rank. Work with an $M times N$ bit matrix, using @border to reduce both dimensions and the target rank by one for signs. Write $s_x=S(x+1,j+1)$ and $T(x,j)=product_(i=0)^(j-1) (2^x-2^i)$. A lower bound at real rank exactly $j$ is
$ C_j=s_M T(N,j)+s_N T(M,j)-s_M s_N T(j,j). $
Include a distinguished zero in the row partition and assign the other $j$ classes rows independent modulo two. An odd minor gives real independence. Repeat for columns and subtract the overlap. For fixed partitions the intersection consists of the invertible $j times j$ binary tables modulo two.

The bound is exact for $j=0,1,2$. At rank two restrict columns to two independent rows. If all three nonzero bit pairs occur, only zero and the coordinates are linear forms giving bits on them. Otherwise there are just two nonzero column types. Thus on one side the two nonzero types are independent modulo two. For $M=N=d$, substituting $2 S(d+1,3)=3^d-2^(d+1)+1$ in $C_2$ gives the square formula proved by Živković #cited("Ziv")[preprint, Theorem 8(b), p. 13] and listed by Firdous Ahmad Mala in #link("https://oeis.org/A401073")[OEIS A401073].

*The next rank exactly.* Here is a finite form of the rank-four term in @worst-error. In the units of @wide-residuals the exact count of sign matrices of rank four at _any_ size $m times n$ is
$ sum_(i,j) c_(i j) S(m,i) S(n,j), quad c_(i j)=c_(j i). $
The only nonzero entries on and above the diagonal are
$ c_(4 4)=87, quad c_(4 j)=frac(8!,16(8-j)!) quad (5<=j<=8), quad c_(5 5)=c_(5 6)=900. $
The three ordered pairs $(5,5),(5,6),(6,5)$ count everything outside copies. By @border twice the sum counts bit matrices of rank three with dimensions $m-1,n-1$. For binary squares a formula at this rank already appears in Firdous Ahmad Mala's #link("https://oeis.org/A401074")[OEIS A401074]. We give a direct count by the two type sizes.

Partition both sides into types. Fix the first representative of each type and choose the other line signs freely. Thus $c_(i j)$ is the number of reduced labelled $i times j$ sign tables of rank four divided by $2^(i+j)$. With four rows choose ordered distinct column types from eight. Any five span by projection. Of the $binom(8,4)$ four-sets exactly twelve fail. A relation on three or four nonzero coefficients permits at most three types by the single-level chain bound in @complete-templates. Thus only equality up to sign of two rows is possible, giving $2 binom(4,2)$ distinct four-sets. This gives $c_(4 4)=(70-12)4! slash 16$.

If both sizes exceed four their product is at most 30 by @group-lemma since $q>=5$ is impossible. By symmetry take $i=5$, $j=5,6$. A relation on the five rows must permit at least ten sign columns with both orientations. It cannot use fewer than four coefficients. With five nonzero coefficients orient them positively and view the plus sets as an antichain closed under complements. To attain $binom(5,2)=10$, all sets must have size two or three by averaging over maximal chains. The five pairs would have to meet each other, since the complement of each also occurs. Intersecting pairs form a star or lie in a triangle, allowing at most four.

Four coefficients remain. They must admit at least five sign patterns on their support, hence six by parity and the chain bound. Equality forces the full middle level, so the coefficients agree in magnitude. There are $5 dot 8$ signed relations up to reversal. Choose $j$ distinct ordered column types from the six allowed. They span the hyperplane by projection, so the relation is unique and the five row types distinct. Hence
$ c_(5 j)=frac(5 dot 8 dot 6!,2^5 (6-j)!)=900. $

For binary squares at ranks four and five, Mala’s #link("https://oeis.org/A401076")[A401076] and #link("https://oeis.org/A401077")[A401077] list formulas, the latter contributed by Vladeta Jovovic. By @border these would also give the counts for sign squares at ranks five and six. We do not use these formulas.

An upper bound on the number of matrices of real rank at most $j$ is
$ sum_(i=0)^j frac(T(M,i) T(N,i),T(i,i)). $
Rank modulo two is at most real rank. For each rank $i$ modulo two, count factorizations through dimension $i$ with both factors of rank $i$, then divide by the number of basis choices. Subtract $sum_(i=0)^(j-1) C_i$ for an upper bound at exact rank. For example, a seven by seven sign square has rank at most three with probability exactly $frac(28 thin 309,1 thin 073 thin 741 thin 824)$.

= Counting and recognizing complete sign tables <table-proofs>

Here we prove the bounds used in @complete-templates. The companion _Equality cases for binary scalar products and two-level polytopes_ gives a sharper upper bound at each sign rank $j>=2$ (Theorem 15 with $d=j-1$), proves Yi’s product bound #cited("Yi")[Theorem] at every integer level (Theorem A) and gives a split graph completion for large products (Appendix B.1). We use the lattice and quadratic tests of that paper directly on signs. For the large products a single induction at the threshold $A$ suffices. We retain one close pair of columns at the lower rank to control the cost of the next step. We need no classification of all maximal size pairs.

Call a sign table _reduced_ if it has no repeated types on either side. All ranks are real. We allow line reversals and permutations.

== Encoding a complete table <table-code>

For $r>=16$ there are at most $2^(4r^2 L)$ complete tables of ranks $1$ through $r$, with $L=ceil(log_2 (2r))$. Take an invertible $j times j$ submatrix $M$ at rank $j$. Record row labels $x$ by restriction to its columns and column labels $y$ by restriction to its rows, using column vectors and both orientations. An entry is $x^top M^(-1)y$. By completeness each label set $X,Y$ consists of *all* sign vectors giving only signs against the other.

Record $M$ and call its first row $x_0$. Form the lattice generated by twice its rows. While some $x in X$ has $x-x_0$ outside the lattice, record $x$ and adjoin the difference. Each step at least halves the index, initially $2^j abs(det M)<=2^j j^(j slash 2)$. For the quadratic test below and short generating lists see Fiorini, Macchia and Pashkovich #cited("FMP")[proofs of Theorems 17–19, pp. 7–9]. Pad the extra list by repeating $x_0$ to length $floor(j+(j slash 2) log_2 j)$. For any candidate with $x-x_0$ in the final lattice, $z^top y$ is an odd integer for every $y in Y$, where $z^top=x^top M^(-1)$. Indeed $x_0$ gives a sign and every lattice generator gives an even integer against $y$.

Choose $Y_0 subset.eq Y$ whose matrices $y y^top$ form a basis of the span of all such matrices from $Y$. Record only $T=sum_(y in Y_0) y y^top$. Among the candidates passing the lattice test, $X$ is cut out by
$ z^top T z-T_(1 1)=sum_(y in Y_0)((z^top y)^2-1)=0. $
Every summand is nonnegative. Equality makes the linear functional $N mapsto z^top N z-N_(1 1)$ vanish on the basis, hence on every $y y^top$ from $Y$. This recovers $X$, then $Y$ by testing all sign vectors. With #box[$p=j(j+1) slash 2$], the upper triangle costs at most $p log_2 (2p+1)<=2p L$ bits. The lists including $M$ cost at most $j^2(2+L slash 2)$ bits. Summing over ranks and allowing both orientations gives the stated bound.

== Groups of columns <groups>

Write $h=r-1$ and $U=2^h$ for any rank $r>=1$. Split $r=q+k$ with $k$ counting extra coordinates. Consider a table with $q$ column groups. In each group choose which of $k$ signs may vary. Include all choices of those signs as columns. Require at least one group in which all $k$ signs vary.

- Ordinary rows are all sign choices on the $q$ groups up to reversal, constant within each group.
- For each $i=1,...,k$ include rows reading sign $i$ in every group where it varies, and taking an arbitrary constant sign in each other group.

The full table is reduced and has rank $q+k$. Ordinary rows span the group indicators and each further coordinate supplies one independent row modulo these. The group with all signs varying distinguishes those rows up to sign. Ordinary rows distinguish groups, and the other rows distinguish columns within a group.

#lemma[
  Every reduced $a times b$ table of rank $r$ has $a b<=r U$. If
  $ a>=b>r, quad a b>3(r+1)U slash 4, $
  there are $q,k$ such that on some set of rows the columns restrict to $q$ independent types. The table embeds in a full table as above, with
  $ q>=5, quad k>=1, quad 3(q+1)2^k<4 b<=4 q 2^k. $
  A complete table is then the full table.
] <group-lemma>

*Recovering the groups.* First suppose we have the indicated rows and the lower bound on $b$. Orient the columns alike within each of these $q$ groups. Extend a basis of the retained rows to a row basis with $k$ more rows. Within each group the columns have distinct $k$-sign words on these rows. One group has more than three quarters of all words.

On this group any row is affine in the word. An affine function giving signs on more than three quarters of a cube is a constant sign or a signed coordinate. Indeed its square minus one, reduced using $u_i^2=1$, vanishes identically. Otherwise fixing all variables outside a monomial of highest degree leaves that coefficient nonzero and at least one of at most four assignments gives a nonzero value. Compare coefficients to conclude.

The linear part is the same in every group. If nonzero, orient the row to read a coordinate positively. Wherever that coordinate varies the additive shift must vanish. This gives precisely the embedding claimed. For a complete table, no type can be omitted. Both sides already span, so any missing line could be added and the opposite span would preserve all distinctions.

*Consequences for induction.* Put $C=2^(q-1)$ and $E=2^floor((q-4) slash 2)$. Each coordinate is fixed in fewer than $(q-3) slash 2$ groups, since each such group loses at least $2^(k-1)$ columns from the capacity $q 2^k$. Thus there are at most $E$ rows per coordinate, and
$ a<=C+k E, quad frac(a b,U)<=q (1+k E slash C), quad (3-4q E slash C)k<q-3. $
In the group with more than three quarters of the words there are two differing in just one coordinate, so their columns differ on at most $E$ rows.

We record also that $a>2 b$ except possibly at $(a,b)=(17,10)$. Indeed $q E slash C<=3 slash 8$ for $q>=5$ and at most $1 slash 4$ for $q>=7$, by checking two consecutive values and stepping by two. Thus $k=1$ for $5<=q<=7$, and $k<(q-3) slash 2$ for $q>=7$. At $q=5$ the size bounds force $(17,10)$. Otherwise use
$ frac(a,b)>frac(3(q+k+1)2^(q-1-k),4q^2). $
This exceeds two for $q=6,7$ directly, and for $q>=8$ use $q-1-k>=(q+2) slash 2$ and $3 dot 2^((q+2) slash 2)>8q$.

== A closest pair <pair-cut>

Assume $r>=2$. Choose two column types and orientations with the fewest disagreements $d$. Retain their $a_0=a-d$ agreement rows, so $a_0>=d$. The restricted table has rank at most $h$. Each of its $c$ column types has one or two lifts. Lifts oriented alike on the retained rows must disagree everywhere else by minimality. Let $x,y$ count doubles and singles respectively. Thus $c=x+y$ and $b=2x+y$.

This projection uses the single and double lifts of Kupavskii and Weltge #cited("KW")[preprint, Claim 2, p. 3] and the loss term of Kupavskii and Tsarev #cited("KT")[preprint, (12), p. 12]. Edison Yi #cited("Yi")[#link("https://github.com/edisonymy/binary-scalar-products-stability/blob/v1/PROOF.md")[§2]] minimizes the size of a level set of a nonconstant binary affine function in his proof of #cited("KT")[preprint, Conjecture 1, p. 3] for integer parameters.

The $x$ half-sums of paired lifts vanish on the discarded rows. If their rank is $p$, projection gives $x<=2^(p-1)$ and $d<=2^(r-p-1)$, since the discarded rows annihilate $p$ independent forms in a rank factorization. Hence
$ a b=2a_0 c+2d x-(a_0-d)y, quad 2d x<=U. $
The retained rows remain distinct up to sign after merging lifts. Induction from rank one gives $2a_0 c<=h U$ and proves $a b<=r U$. If the restriction has rank at most $r-2$ we even have $a b<=r U slash 2$.

Assume now the two strict size tests in @group-lemma. The restriction has rank $h$, so the half-differences are all equal up to sign. They span the kernel of restriction and have absolute value one on the discarded rows. Orient those rows to make one such difference equal to one there.

*The projected product stays large.* We claim $2d x<=3U slash 4$, so $2a_0 c>3r U slash 4$. Otherwise, putting $w=r-p-1$, we have $d>3 dot 2^w slash 4$ and $x>3 dot 2^(p-1) slash 4$. Choose $p$ retained rows independent on the half-sums. There the half-sums with both orientations fill more than three quarters of the sign cube. The affine observation of @groups shows that on these half-sums every retained row is a copy up to sign of one of the $p$ rows. Orient the copies alike.

Each of the $p$ classes has size at least $d$. Pair words across the corresponding basis position. Some pair is present in full, so we can choose two lifts differing just on this class by making both positive on the discarded rows. They are distinct even up to sign, also when $p=1$.

Take a basis of $p$ half-sums, the common half-difference and $w$ single columns completing them. On each of the $t=p+1$ classes, including the discarded rows, the first $t$ values are fixed. The remaining $w$ signs therefore distinguish the rows and fill more than three quarters of their cube. Every column is affine in them on each class with the same linear part. Each class is dense, so every column is either constant on each class or a single signed coordinate on all classes. Thus
$ a<=t 2^w, quad 3 dot 2^(t-1) slash 4 < b<=2^(t-1)+w. $
At $t=2$ this gives $b<=r$. At $t>=3$ the product test requires
$ t-3>(3-4t slash 2^(t-1))w. $
This excludes $t=3$, and at four it forces $w=0$, contradicting $a>=b$. For $t>=5$ it gives $w<3(t-3) slash 5$. But $t 2^(3(t-3) slash 5)<3 dot 2^(t-1) slash 4$, first at five and then by growth. This proves the claim.

== Lifting a close pair <pair-lift>

We now prove the assertion about the groups by induction on rank. Ranks at most three cannot pass the strict product test by the unconditional bound, so $h>=3$. We have $a_0>h$. Otherwise $c>3(h+1)2^(h-1) slash (4h)$ but $c<b<=a<=2h$, impossible from $h=4$ onwards, and at three $c<=2^(h-1)$.

*Independent restrictions.* If $c=h$, take $q=h$, $k=1$. The doubles have independent restrictions, so $p=x=b-h>=2$, $d<=2^(h-x)$ and $a<=2^(h-1)+2^(h-x)$. Hence
$ (h+x)(1+2^(1-x))>3(h+2) slash 2. $
On $[2,(h+3) slash 2]$ the left side is convex and at most the right side at both endpoints, using $h+1<=2^((h+1) slash 2)$. Thus $x>(h+3) slash 2$. This rules out $h=3$, and $h=4,x=4$ gives equality. Now $q>=5$ and $b>3(q+1) slash 2$, as required for @groups.

*Dependent restrictions.* For $c>h$ apply the induction hypothesis to the reduced $a_0 times c$ restriction. Its longer side is $a_0$, since $2a_0>=a>=b>c$ and the only other possibility from @groups would be $a_0=10,c=17$. In that case $r=7$, $a>=b>=18$ and $d=a-10$. The Gram matrix of the columns normalized to unit length has off-diagonal entries of absolute value at most $(a-2d) slash a<=1 slash 9$. Cauchy–Schwarz on its eigenvalues gives $b^2<=7 b (1+(b-1) slash 81)$, impossible.

Write $q,k-1$ for the parameters of this restriction, so $q+k=r$ and $k>=2$. It supplies a pair of columns differing in at most $E$ places and
$ a_0<=C+(k-1) E, quad b<=2 c<=q 2^k, quad b E<=U q E slash C<U. $

We show $d<=3E$. Let $v$ be the half-difference of lifts of this close pair and $z$ the original half-difference supported on the discarded rows. The three vectors $v,v+z,v-z$ have the same nonzero restriction, of support size at most $E$. On every discarded row $z=1$ and $v in {-1,0,1}$, so one of the three vanishes there. By averaging, some vector in the column span has support of size at most $E+2d slash 3$. If $d>3E$, deleting that support lowers rank while preserving all $b$ column types by minimality. The unconditional bound then contradicts
$ (a-E-2d slash 3)b>=(2a slash 3-E)b>h U slash 2. $

Consequently $a<=C+(k+2)E<=C(1+k slash (q+1))$, using $2(q+1)E<=C$ for $q>=5$ and $k>=2$. The original product test now yields $4b>3(q+1)2^k$. The rows yielding $q$ independent groups in the restriction still do so in the original table, as merging lifts removed no restriction. Applying @groups finishes the induction. #h(1fr)$square$

= Sign types in the spans of successive rows <wide-proof>

We prove @wide-span and the exact-rank assertions of @wide-second. Use $D,M$ of @first-rows, with $r>=n^(1 slash 3)$ and $g>=xi n$. When there are many independent ways to form extra types our bound on $M$ absorbs the factor $2^n$ in passing to $D$. Otherwise we estimate $D$ directly.

== Two disjoint bases <two-bases>

Take $X$ of rank $r$. A _form_ is a row $y$ of $r$ coefficients for which $y X$ is a sign vector. Identify opposite forms. Thus there are $b$ forms. Let $t$ be largest such that a matrix $L$ of $t$ forms admits two disjoint column bases $I,J$. If $b>r$ then some form uses at least two inputs, so $t>=1$.

*A collision bound.* For any such $L$ and a fresh uniform sign column $z$,
$ pr(L z in lr({-1,1})^t) <= (3/4)^(t/2) <= 2^(-t/5). $
Indeed, condition on the other coordinates. The collision probability for the sum on $I,J$ is the inner product of the two difference laws. Each has squared Euclidean norm $(3 slash 8)^t$ since a difference of signs has probabilities $1 slash 4,1 slash 2,1 slash 4$ and each basis map is injective. Cauchy–Schwarz bounds the collision probability by $(3 slash 8)^t$. Apply it again on the $2^t$ targets.

*Maximality.* Let $W$ be the span of the rows of $L$ and of the coordinate forms in $I union J$, of dimension at most $3t$. Every form belongs to some
$ W_i=W+ "span"(e_i), quad 1<=i<=r. $
Indeed subtract combinations of the rows of $L$ matching the form on $I$ and on $J$, separately. If both remainders had at least two nonzero entries outside $I union J$, we could select distinct such entries and enlarge both bases on adjoining the form. Thus one remainder has at most one there. Projection gives $b<=r 2^(3t)$.

== A restriction on square exceptions <square-obstruction>

For a basis $X$ consisting of sign vectors write $t(X)$ for the maximum in @two-bases. The following preliminary result needs only the estimates of this section.

#block(breakable: false)[
#theorem[
  Let $epsilon n<=r<=(1-epsilon)n$ with $epsilon>0$ fixed, and $u=log_2 n$. Among sign squares of rank $r$, count those for which the row space or the column space has a sign basis with
  $ t(X)<frac(r^(1 slash 3),12 u^2). $
  In the normalization of @wide-residuals their count is $2 F (1+O(exp(-c_epsilon n)))$. The part with more than $r$ types on both sides is $O(exp(-c_epsilon n) F)$.
] <square-small>
]

A change of sign basis increases $t$ by at most a factor twelve. Indeed modulo $W X$ of dimension $h<=3t$, all sign vectors lie in at most $r$ lines. A new sign basis supplies $r-h$ independent projected lines. Enlarge $W X$ by representatives of the at most $h$ remaining lines. In the new coordinates every form is now a vector from a space of dimension at most $2h$ plus a multiple of a single coordinate. If $t'$ forms have two disjoint column bases, the sum of the two restricted ranks is at most $4h+t'$, since each single coordinate contributes to at most one restriction. Hence $t'<=4h<=12t$.

Thus it suffices to consider the first independent rows or columns as in @first-rows. We deduce @square-small in @shared-shift.

== Fitting forms and counting extensions <large-systems>

Put
$ u=log_2 n, quad T=floor(u slash 64), quad G=ceil(r^(1 slash 3) slash u^2). $
We prove in the range of @wide-second that
$ bb(E)[M bold(1)_(t>=T)] <= 2^(-3n). $
For the square in @square-small we will need this estimate only for $T<=t<G$.

*Fitting a list.* Fix $a=r+p<=n$ column positions as a prefix. Reveal $X$ there and count nothing if the prefix has rank below $r$. Otherwise enumerate all ordered lists of $p$ forms giving signs there and admitting two disjoint column bases $I,J$. Include both signs. The mean number of lists is at most
$ 2^(a p) pr(rk Y<=r) <= 2^(6350 n p slash u) $
for a uniform sign square $Y$ of order $a$. Indeed, appending the outputs as rows gives a rank-$r$ square from which the prefix and list are recovered. Divide the count by $2^(a r)$ and apply the second bound in @explicit with $a slash log_2 a<=n slash u$. For $p<G$ we use the first bound instead, giving exponent $p(1540p+1025 sqrt(a)+1)=o(n)$.

Every full-rank sample has such a prefix among at most $2^n$ choices of positions. For each fixed prefix the $N=n-a$ remaining columns are independent and uniform. We test each listed choice on them before imposing maximality.

*Extending in a small space.* Form $W,W_i$ from this list and $I,J$ as in @two-bases, with $p$ in place of $t$. For fixed $i$ the space $W_i$ has dimension $2p<=l<=3p+1$ and a basis among the listed forms and coordinate forms. Conditional on the prefix let $B_i$ count all forms in $W_i$ valid on the full sample, with both signs. Set $B_i=0$ if the list fails on any remaining column. Write $E_0$ for success of the list, of conditional probability at most $2^(-p N slash 5)$.

Choose $l$ independent columns of the basis outputs on the prefix as a pivot $U_i$. Each output array on the $N$ fresh columns has conditional probability at most $2^(-l N)$ by projection. On $E_0$ append an ordered list of $N$ forms counted by $B_i$, allowing repetitions. On the pivot and fresh columns this gives a sign square of rank $l$. Its top rows recover the array, and the pivot columns determine the appended forms. Thus, conditionally on the prefix,
$ bb(E) B_i^N <= 2^(-l N) C_N (U_i). $
For $p>=G$, eventually $log_2 l>=u slash 9-2 log_2 u>=6350$. Since $N+l<=n$, @moments bounds this by $2^(7n l slash log_2 l)$. For every $p$ we also have
$ log_2 bb(E) B_i^N <= N log_2(2l)+O(l^2 log_2(2l)). $
Indeed even without fixing the pivot each completed table admits at most $2^(2(N+l))(l 2^(l-1))^(N+l)$ labelled assignments by @group-lemma. Sum by @table-code and subtract $l N$ bits for the output probability.

*Large systems on rectangles.* Suppose $t>=G$. To every ordered list of $k$ forms attach $G$ further forms having two disjoint column bases. These exist by restricting a witnessing matrix to $G$ rows and then taking minors. Mark a largest sublist of the combined list admitting two disjoint column bases. If its size is $p$, then
$ G<=p<=k+G, quad j=k+G-p, quad N-j=g-G>=g slash 2. $
Here $j$ is the number of unmarked forms. Fit only the marked forms as above. Maximality within the combined list puts each unmarked form in some $W_i$. This is why fitting $p$ forms can use up $p$ columns without using up the width $g$.

The number of original lists, divided by $r^k$, bounds $M$ if we count both signs. For fixed positions and marked list the remaining contribution is bounded on $E_0$ by
$ r^(-k) (sum_i B_i)^j <= max_i B_i^j, $
since $j<=k$. Sum over the maximizing index. For each index Hölder gives
$ bb(E)[bold(1)_(E_0) B_i^j] <= (bb(E) B_i^N)^(j slash N) 2^(-p(N-j) slash 5), $
using just the probability for $j=0$. Since $l>=p>=G>=n^(1 slash 9) slash u^2$ and $l<=3p+1$, the first factor costs at most $(189+o(1)) n p slash u$ bits.

The prefix, marked positions and $p,I,J,i$ cost $O(n)=o(n p slash u)$ bits since $p slash u>=G slash u->infinity$. Including the fitting cost, the net saving for $g>=2^15 n slash u$ is at least
$ p(g-G) slash 5-(6350+189+o(1))n p slash u
  >=10 n p slash u>=4n, $
since $G=o(n slash u)$ and $2^15 slash 5-6539>14$. For a square this construction gives $N-j=-G$. In @observed-forms we mark only observed rows, giving $N=j$ and no saving from Hölder.

== Forms sharing a shift <shared-shift>

Now let $1<=t<G$, for either the rectangles or the proportional-rank squares. Fix a maximal list $L$ and $I,J$ as in @two-bases. We first bound the total number of forms in terms of shifts with small support. Write
$ V=W X, quad h=dim V<=3t, quad delta=1 slash (G u^2), quad f=ceil(G^2 u^3). $
Every sign vector in the span is in $V$ or has the form
$ a X_j+w, quad X_j in.not V, quad w in V, quad a!=0. $

*Exceptional indices.* At a fixed $V$, if $a!=±1$ the row $X_j$ is forced by $a,w$ since both input signs cannot work at any position. There are at most $(4n)^(h+1)$ possible rows. Indeed fit $a,w$ using $h+1$ positions invertible on $V+"span"(X_j)$ and the input and output signs there.

Otherwise orient to $a=1$. The shift $w$ takes values in $lr({0,±2})$, giving at most $3^h$ choices by projection. Each prescribes the input on its support. Call an index exceptional if it admits a representation with $a!=±1$ or with a shift of support greater than $delta n$ at $a=1$. The probability of at least $f$ exceptional indices is at most
$ binom(r,f) ((4n)^(h+1) 2^(-n)+3^h 2^(-delta n))^f $
at fixed $V$, using the independent draws before imposing rank or maximality. We may sum over all $V$ at a cost of at most $(3G+1)2^(3G n)$ since $V$ has a sign basis. The resulting probability is at most $2^(-10 G n)$, since $h log n=o(delta n)$ and $delta f>=G u$. Even weighted by $D+M<=2^(4G n)$ this is negligible.

*Short shifts.* Let $d$ be the dimension of the span of all shifts in $V$ taking values in $lr({0,±2})$ with support at most $delta n$. For each index affine projection allows at most $2^d$ sign vectors from these shifts. To count $b_i$, the index must belong to the at most $i+h$ indices with $X_j$ in the sum of $V$ and the span of the first $i$ rows. The remaining forms are in $W$ or in some $W_j$ for an exceptional index. With $B_*=max_j B_j$ for this list, we obtain
$ b_i<=(i+h) 2^d+(f+1)B_*, quad b<=r 2^d+(f+1)B_*. $

Deleting the supports of a basis of the short shifts removes at most $d delta n$ columns. Rank drops by at least $d$, since these shifts are independent vectors of the row span in the kernel of projection. Without specifying $V$, the probability of such a deletion for given $d>=1$ is at most
$ 2^(n h_2(d delta)) 2^(-(1-o(1 slash u)) d (1-d delta)n) = 2^(-d n+o(d n slash u)) $
by the first term in @explicit. Indeed $d<=3G$, $d delta<=3 slash u^2$, and the remaining width exceeds $r$ by at least $2^14 n slash u$ eventually in both ranges. The relative exponent error is $O(d slash n+1 slash sqrt(n))=o(1 slash u)$ and $h_2(d delta)=O(d delta u)=o(d slash u)$.

*Intermediate systems.* For $T<=t<G$, bound $M$ by the sum of
$ 2^((d+1)k) quad "and" quad (2(f+1) B_* slash r)^k. $
For the first term, if $d>=t slash 20$, the deletion bound gives at most
$ 2^(k-d(n-k)+o(d n slash u)) <= 2^(-5n) $
per $d$, since $n-k>=2^15 n slash u$ eventually and $t>=T$. If $d<t slash 20$, fit $p=t$ forms as in @large-systems and use the collision bound. With $N=n-r-t=k+g-t$ the contribution per $t$ is at most
$ 2^((1+t slash 20)k-t N slash 5+4n+o(n)) <= 2^(-5n). $
Indeed $t N>=t k+2^15 t n slash u-t^2$ on rectangles. On squares $t N=t k-t^2$ with $k>=epsilon n$.

For the second term fit the same $t$ forms and choose the maximizing index. Here $N>=k-t$, and by projection $B_*<=2^l$ at this index. The small-space table bound, using Hölder if $k<=N$ and allowing $t$ extra powers otherwise, gives a conditional logarithmic cost at most
$ k log_2 frac(4(f+1)l,r)+O(t^2 log_2(2t)). $
The ratio inside the logarithm is $O(G^3 u^3 slash r)=O(u^(-3))$. On squares $k>=epsilon n$, so this absorbs the $2^(4n+o(n))$ fitting and choice costs. On rectangles also retain the Hölder saving $t(N-k) slash 5>=t g slash 10$ bits from $E_0$, enough even for $k=1$. This proves the exclusion in @large-systems after summing over $t,d$.

*Small systems.* If $1<=t<T$ then $B_*<=2^(3T+1)$ and $h+(f+1)2^(3T+1)<=P=ceil(r^(9 slash 10))$ eventually, since $r>=n^(1 slash 3)$ and $f=O(r^(2 slash 3))$. Hence
$ b_i<=2^d (i+P), quad
 D <= 2^(d k) frac(S(m+P,r+P),S(m,r)) <= 2^(d k+o(n slash u)), quad M<=2^(d k+o(n slash u)). $
For the bound on $D$ add the missing variables $1,dots,P$ to $h_k (P+1,dots,P+r)$. Use the merging bound of @wide-transition in the Stirling recurrence at each step. The total logarithmic cost is $O(P(log n+n slash r))=o(n slash u)$. Thus the total weighted contribution at $d>=2$ is at most $2^(-2(n-k)+o(n-k))$. At $d=1$ it is at most $2^(-(n-k)+o(n-k))$.

*One relation or one form.* We record two elementary estimates for up to $r$ draws of length $n'<=n$ with $n'-r>=xi n slash 2$, $n'>=n slash 2$.
+ Dependence without a pair of rows equal up to sign costs at most $2^(o(n))(3 slash 8)^(n')$.
+ At full rank, the existence of an extra sign type costs at most $2^(o(n))(3 slash 4)^(n')$. An extra type other than a signed triple, or two distinct successful signed triples, costs at most $2^(o(n))(5 slash 8)^(n')$.

Indeed let $p=ceil(n^(1 slash 5))$. For a minimal dependence on more than $p+1$ rows, choose the support, express one row in terms of the others there, and fit the coefficients on independent columns. For a form on more than $p$ inputs, fit on independent columns of the full sample by prescribing the output signs there. In either case we have at most $2^(4n)$ choices and each remaining column passes with probability at most $4 slash sqrt(p)$ by the chain bound of @complete-templates and the central binomial estimate. At least $xi n slash 2$ tests remain, enough for a bound $2^(-2n)$. Shorter forms and normalized minimal relations have descriptions of $O(p^2+p log n)$ bits by recording the support, an invertible sign minor and the corresponding outputs. A relation on at least three inputs costs at most $3 slash 8$ per column by the one-level chain bound. The bounds for extra forms and two triples are in @complete-templates.

*Proof of @square-small.* By @square-obstruction the first independent rows in one orientation have $t<G$. More than $r$ row types require $b>r$. In units of $F$ their count for $T<=t<G$ is at most $2^(-2n)$ by @large-systems and $D<=2^n M$. For $1<=t<T$ the weight at $d>=1$ is at most $2^(-r+o(n))$. At $d=0$ use $D<=2^(o(n))$ and the extra-type estimate above. For the lower bound, in either orientation all but an exponentially small fraction of copy prescriptions have independent representatives with $b=r$, hence $t=0$, by @rect and the same estimate. Sum over orientations and use the overlap bound in @wide. #h(1fr)$square$

Continue with $1<=t<T$ on both the rectangles of @wide-second and the squares of @square-small. In both ranges $n-r>=xi n$ eventually. For $d=0$ this leaves only the single signed triple on $b>r$, up to weighted error $2^(o(n))(5 slash 8)^n$. For $d=1$, delete the support of a nonzero short shift. The restricted rows are dependent since a nonzero vector in their original span vanishes there. If none agree up to sign there, the first estimate and $2^(o(n))$ choices of support give the weighted bound
$ 2^(k+o(n))(3/8)^n. $

== A pair with a few disagreements <few-disagreements>

It remains to consider $d=1$ with a pair. Orient the pair to agree off the deleted set. Their actual disagreement set $S$ of size $l<=delta n$ is nonempty by linear independence. At given indices, orientation and $S$ this costs $2^(-n)$. If $k<n slash 2$, the $d=1$ bound and $2^(o(n))$ choices give total weight at most $2^(-n slash 2+o(n))$, negligible beside the triple term. Suppose $k>=n slash 2$.

Condition only on the prescribed pair and disagreement set. Off $S$ the $r-1$ rows after omitting one of the pair are independent fair draws. Except for conditional probability $2^(-Omega(n))$ they are linearly independent and span only their own types, by the one-form estimate. The exceptional contribution is at most $2^(k-n-Omega(n))$, summing even over all allowed $S$. On success, projection of the span off $S$ has a one-dimensional kernel generated by the difference of the pair.

If $l=1$, then $b=2(r-1)$, since each ordinary type has both extensions. Every matrix counted from this basis loses rank on deleting that column, and the remaining rows have precisely $r-1$ types.

For $l>=2$ we show that both contributions are exponentially small in $r$ relative to $J_* slash F,C$ respectively. Until the second row of the pair appears projection is injective, so $b_i=i$. Afterwards $b_i<=2(i-1)$. Thus
$ b<=2(r-1), quad
 h_k (b_1,dots,b_r) <= h_k (1,2,4,dots,2(r-1)) <= 2^(k+1) S(m,r-1). $
Indeed expanding in the first variable gives the sum of $2^j S(r-1+j,r-1)$ for $0<=j<=k$. Thus after including the pair cost $2^(-n)$ the bounds for $D,M$ are at most $J_* slash F,C$ respectively, before summing over choices.

Two extensions of one oriented ordinary type differ by a nonzero multiple of the pair difference. They must be opposite on $S$ and agree there with the pair up to sign. For the $r-2$ other rows these are independent events of probability $2^(1-l)$. The probability that at least $4 slash 5$ of them qualify is at most
$ 2^((r-2)(h_2(1/5)-(4/5)(l-1))) <= 2^(-c (l-1)r). $
This saving absorbs $n^l$ choices of positions and the pair labels, even summing over $l>=2$, since $r>=n^(1 slash 3)$.

Otherwise $b<=a=19r slash 10$ for large $r$, saving a factor $exp(-c k)$ for $M$. For $D$ put $z=(1,2,4,dots,2(r-1))$ and $z'_i=min(z_i,a)$, so $b_i<=z'_i$. Each of the largest $floor(r slash 40)$ entries loses at least $r slash 20$, so $lambda=frac(sum_i z'_i,sum_i z_i)<=1-1 slash 1600$ eventually.

For every integer $p>=2$, $phi(x)=x^p-p a^(p-1)x$ decreases up to $a$ and is minimized there on $[0,infinity)$. Thus $phi(z'_i)<=phi(lambda z_i)$ whether $z_i<=a$ or $z_i>a$. Summing cancels the linear terms and gives $sum_i (z'_i)^p<=sum_i (lambda z_i)^p$, with equality at $p=1$ by definition. Now use
$ sum_(k>=0) h_k (z) x^k=exp(sum_(p>=1) frac(x^p,p) sum_i z_i^p). $
Coefficient comparison gives $h_k (z')<=h_k (lambda z)=lambda^k h_k (z)$, the required saving. It absorbs the $2^(o(n))$ choices of $S$ since $k>=n slash 2$, proving the claim.

== Counting the surviving cases <survivors>

For comparison put $B=max((3 slash 4)^n,2^(k-n))$. Then $A+C$ and $(H+J_*) slash F$ are each at least $B 2^(-O(log n+n slash r))$. This follows from the two Stirling bounds in @wide-transition and $(1-1 slash r)^k>=2^(-O(n slash r))$. In both ranges $n-k=r+g>=xi n$ eventually, so $log n+n slash r=o(n-k)$. Thus all discarded contributions above are $O(exp(-c r))$ relative to the respective sums. For example the ratio of the term at $d>=2$ to $B$ is at most $2^(-(n-k)+o(n-k))$. If $k<n slash 2$, even the full terms $J_* slash F,C$ are exponentially small relative to $(3 slash 4)^n$.

Consequently among rank-$r$ matrices with $t<G$ for the first independent rows, all but $O(exp(-c r)(H+J_*))$ in normalized count are covered by $F,H,J_*$. Beyond copies the surviving triple forces all $r+1$ row types to occur, giving $H$. The surviving pair leaves $r-1$ types on deleting its one disagreement, giving $J_*$. On the rectangles of @wide-second this holds for every $t$ by @large-systems. We now restrict to these rectangles.

*Four rows.* For a lower estimate take all prescriptions of $H$ as in @model-counts. The $r$ representatives after eliminating one of the four are independent fair draws conditioned on their specified signed triple giving a sign word. This conditioning costs $(3 slash 4)^n$ in probability. By @rect the chance before conditioning of rank failure after some single column deletion is at most $2^(-n+o(n))$. Thus except for an exponentially small fraction, the rank is $r$ and no column deletion lowers it. The relation is unique and the prescription is recovered. Also each pair of columns agrees up to sign with probability $1 slash D_0$, where $D_0=3 dot 2^(r-1) slash 4$ is the number of allowed column types. This loses at most $exp(-c r)$ in relative count.

*One exceptional column.* For $k>=n slash 2$ start with the prescriptions counted by $J_*$. Except for an exponentially small fraction the ordinary table has rank $r-1$ even after deleting any one ordinary column by @rect. The fraction with repeated ordinary column types is at most $n^2 dot 2^(2-r)$.

With exponentially high probability the exceptional column splits at least three row classes. Indeed for a uniform partition into $r-1$ classes, the chance of a class larger than $n slash 16$ is at most
$ (r-1) 2^m (r-1)^(-n/16) exp(r), $
by drawing box labels independently and using $(r-1)! slash (r-1)^(r-1)>=exp(-r)$ for the chance to fill the boxes. Otherwise, for any two classes allowed to split, constancy after the prescribed sign changes on the others costs at most $2^(-k-1+n slash 8)$, since the total excess of sizes over one is $k+1$. Sum over at most $r^2$ choices.

On success the exceptional column raises rank, since ordinary columns are constant after orienting the rows of each class alike. This is the unique column lowering rank on deletion. Thus the prescription is recovered, and there are at least $r+2$ row types. These successful prescriptions are disjoint from the successful ones for $H$.

Together the successful prescriptions give the lower counts with both type counts greater than $r$. All prescriptions and the discarded cases bound from above even the count with more than $r$ row types alone. The failed prescriptions and discarded cases therefore also bound the errors in both subcounts of @wide-second. Adding the copies, with error $2^(-n+o(n)) F$ as in @wide, proves the remaining exact-rank assertion.

*The span moment.* First count only full-rank samples, without conditioning. The four-row relation in $H$ arises from one signed triple in the basis. Each triple has four sign patterns up to reversal and each succeeds with probability $(3 slash 4)^n$. By @rect and @shared-shift, rank failures, multiple successes and other extra types cost exponentially less even allowing polynomial multiplicity. At $b=r+1$ multiplication by $(1+1/r)^k$ therefore gives $A$ up to relative error $O(exp(-c n))$.

For $J_*$ the corresponding event is a pair differing up to sign at one coordinate. There are $2n$ choices of orientation and position per pair, each costing $2^(-n)$. Two different pairs cost $2^(-2n)$ even if they meet, by conditioning on the shared row. Given a prescribed pair, deleting the coordinate and merging the pair leaves independent draws. Except with probability $2^(-Omega(n))$ they have full rank and no extra types. Then the original sample has full rank and $b=2(r-1)$ by @few-disagreements. Multiplying by $(2-2/r)^k$ gives $C$ up to relative error $O(exp(-c n))$ from these pairs. Together with the discarded terms in the comparison above this proves the estimate for $A+C$ on full-rank samples.

*A specific span size.* For typicality conditional on $b=2(r-1)$, work without the moment weight for all $k$. On full-rank samples the large-system exclusion applies since $M>=1$. For $t<T$, $d=0$ would give $b<=r+P<2(r-1)$. The exclusions for $d>=2$ and a nonpair at $d=1$ cost at most $2^(-2n+o(n))$ and $2^(o(n))(3 slash 8)^n$ respectively. For a pair, projection fails with probability at most $2^(-n-Omega(n))$ including the pair cost and summing over all choices, as in @few-disagreements. If $l>=2$ and projection succeeds, all $r-2$ other rows must qualify. This has probability $2^(-(l-1)(r-2))$ given the pair, so these cases sum to at most $2^(-n) exp(-c r)$. For deficient samples delete one row preserving the span. The others must span an extra type, of probability $2^(-Omega(n))$ even including dependence. Given exactly $2(r-1)$ types the deleted row lands there with probability $4(r-1) 2^(-n)$. Sum over the $r$ choices. Thus pairs differing at one coordinate with successful projection account for all but a fraction $O(exp(-c r))$ at this size, also after weighting.

*Deficient samples.* We now remove the zero weight at dependent samples from the moment formula. For each $j<r$ select $j$ rows as a basis. Given them with span count $b'$, the other draws land there with probability $(2 b' slash 2^n)^(r-j)$. On multiplying by $(b' slash r)^k$, the expectation at this choice is at most
$ (2j/2^n)^(r-j) bb(E)[(b'/j)^(m-j) bold(1)_("full rank")]. $
The expectation is bounded by two for $j>=n^(1 slash 3)$ by the just-proved estimate at $j$ with $m$ unchanged. For smaller $j$ it is bounded by $2^(o(n))$. Indeed complete the $j$ rows together with all sign rows in their span to a table with $a$ row types and $z$ column types. Then $a>=b'>=j$ and $a z<=j 2^(j-1)$ by @group-lemma. For each table the $j$ samples have at most $(2a)^j (2z)^n$ choices, giving after division by $2^(j n)$ and weighting at most
$ (2a)^j (j/a)^(n-m+j) <=2^(j^2). $
Use @table-code to sum over tables. Including the choices of basis rows this gives at most
$ 2^(o(n)) ((1+2r dot 2^(-n))^r-1)=2^(-n+o(n)). $
This error is exponentially small relative to $A>=(3 slash 4)^n$. The estimate at $b=2(r-1)$ above controls that size separately even when $C$ is much smaller. For the conditional statements divide the full-rank contributions by $1-2^(-n+o(n))$ using @rect. This proves @wide-span. #h(1fr)$square$

= Counting at every width <proportional-proof>

We prove @proportional-count here when $k>=L n slash u$ and $r>=sqrt(n) u^2$. In this deficiency range @bridge covers smaller ranks. The separate proof in @relative-six covers $k<=c n$. Call a rank-$r$ matrix covered if it arises from one of the six prescriptions in @proportional-count. Write $u=log_2 n$ and take
$ r>=sqrt(n) u^2 slash 2, quad k>=L n slash u, quad g=n-m<xi n, $
with $L$ a sufficiently large absolute constant. The factor of two will allow summation over lower ranks. We first show on squares that the uncovered count is
$ O(exp(-c r) (H+J_*)). $
Either orientation is available. Short lists of forms will also be treated directly on rectangles.

== The forms actually used <observed-forms>

Take the first independent rows $X$ as in @first-rows. Let $t=t(X)$ and let $p$ be the maximum in @two-bases using only forms giving observed rows. Thus $p<=t$. Large $t$ gives many tests on $X$. Large $p$ gives rows of the actual matrix that we can mark. Put
$ beta=min(r,n-r), quad v=frac(n u,n-r), quad G_0=ceil(n v^(3 slash 2) slash beta), quad P=floor(2^(-32) beta). $
For $r<=n^(3 slash 4)$ replace $G_0$ by $256 p_0$ with $p_0=ceil(A_0 n slash r)$ for a sufficiently large absolute $A_0>=1$. For $r>n^(3 slash 4)$ take $p_0=ceil(n u^(5 slash 4) slash beta)$.
We deal here with $t>=G_0$ but $p<=P$ on squares, then with $t<G_0$. For an upper bound relative to $F$, draw $X$, retain full rank and count choices for the other $k$ rows divided by $(2r)^k$, allowing $2^n$ for positions since $S(m,r)>=r^k$.

To deal with $p<p_0$, note that the probability of $t>=G_0$ is at most $2^(O(n)-G_0 (k-G_0) slash 5)$ by fitting $G_0$ forms as in @large-systems and testing the remaining columns by @two-bases. The fitting error is $O(G_0^2+G_0 sqrt(n))=o(n)$ by @explicit. Given $X$, choose the $p$ witnessing forms and their bases in at most $2^(r p+2r)$ ways by projection. Maximality limits every other row to $r 2^(3p+1)$ choices. Including positions the cost is at most $4n p_0+O(n)$. For $r>n^(3 slash 4)$ this is $o(G_0 k)$ since $v=n u slash k$ on squares. For $r<=n^(3 slash 4)$ we have $k tilde.op n$ and $G_0=256 p_0$. This leaves a contribution below $2^(-3n)$.

*Preparing a list.* For $p_0<=p<=P$ mark $p$ witnessing rows with coefficient matrix $L_0$ and bases $I,J$. For the fixed basis $X$, every observed row belongs to one of the spaces $W_i X$ from @two-bases. Assign each sign word in their union to one such space and select the $p$ indices with the largest classes. Start $C$ with $I union J$ and the selected indices. Enlarge $C$ to at most $23p$ positions so that on its complement $L_0$ has rank $z$ and three pairwise disjoint independent column sets of sizes at least $z,9z slash 10,9z slash 10$ respectively. Try successive maximal independent sets, each outside the preceding ones. If the second or third is too small add the preceding sets to $C$. This adds at most twice the current rank and lowers it by more than a tenth. Repeat, allowing empty sets at rank zero. Make the choices deterministically.

Let $V$ be the span of the rows of $L_0$ and the coordinate forms on $C$. Write $B$ for the number of sign words in $V X$ with both signs. Then $l=dim V<=24p<=r slash 4$. Our choice of indices ensures at most $r B slash p$ possibilities for each observed row. The indices may depend on all columns. We sum over them before testing.

For arbitrary pivots we will need a bound even when one set of words is small. We shall use the fact that almost every pair is compatible. In @typical-pivot we require large sets on both sides, but allow many failures and gain a saving in the exponent outside a small exceptional set of pivots.

*The cost at smaller rank.* When $l<=24p$ and $l<=a<=n$, the labelled count of sign squares of order $a$ and rank $l$ is at most
$ p^a 2^(a l+2^(-22) beta p). $
For $p<=2^(-40) beta slash u$ list the completed tables by @table-code and assign their types to the lines by @group-lemma. The excess over $a l+a log_2 p$ is at most $6a+2^12 p^2 u+O(1)$ bits, and $beta p>=A_0 n$. For larger $p$ fix a prime $q>=2^12$ and sum @modular-count over the ranks $s<=l$ modulo $q$. The excess over $a l$ is at most $l^2 slash 10+O_q (n u^2)$. Here $l^2<=24^2 2^(-32) beta p$, and $n u^2=o(beta^2 slash u)=o(beta p)$ by the lower bounds on $r,k$. Choose $A_0$ large enough.

*Fitting the marked rows.* Fix the positions of the $p$ marked rows among the $k$ nonbasis rows, the bases $I,J$, the selected indices and the $r+p$ prefix columns. For each list fitted on this prefix as in @large-systems, $C,z$ and the space $V$ are determined. The fitting cost in bits including all positions is at most
$ O(n)+6350(r+p)p slash log_2(r+p)<=2^(-21) beta p $
eventually, since $beta p>=A_0 n$ with $A_0$ sufficiently large and we can take $L$ large when $beta=k$.

Given only the prefix, the $N=k-p>=k slash 2$ fresh columns remain independent and uniform. There are exactly $N$ unmarked nonbasis rows. On success $E_0$ of the marked forms, the remaining row choices divided by $(2r)^k$ are at most $(r B slash p)^N slash (2r)^k<=(B slash p)^N$. Thus the part with $B<=2^(p slash 20)$ has conditional expectation at most $2^(p N slash 20) "Pr"(E_0)<=2^(-3p N slash 20)$.

*Many independent coefficients outside $C$.* If $z>=beta p slash (200k)$, a fixed output for a basis of $V$ on one fresh column has probability at most
$ 2^(-l-z slash 20). $
Indeed use the coordinates on $C$ followed by $z$ rows of $L_0$ independent off $C$. The first coordinates cost $abs(C)$ bits. Conditional on them take the three disjoint sets above and fix all remaining inputs. The sum on the first two sets has collision probability at most $(3 slash 8)^((z+9z slash 10) slash 2)$ by the difference laws in @two-bases. Its inner product with a translated reflection of the law on the third set is at most
$ (3 slash 8)^((z+9z slash 10) slash 4) 2^(-9z slash 20) <= 2^(-11z slash 10). $

Use the extension count of @large-systems with this basis, which has sign outputs on the prefix and, on $E_0$, throughout. Bound the square of order $N+l$ as above, even allowing its pivot to vary. Thus
$ log_2 bb(E)[bold(1)_(E_0) (B slash p)^N] <= -z N slash 20+l^2+2^(-22) beta p+l log_2 p. $
Here $l^2<=24^2 2^(-32) beta p<=2^(-22) beta p$, $l log_2 p=o(beta p)$. The saving $z N slash 20>=beta p slash 8000$ absorbs these errors and the fitting cost.

*Few independent coefficients outside $C$.* Suppose $z<beta p slash (200k)$ and $B>2^(p slash 20)$. Count all $k$ rows together without fitting $L_0$. Choose $C$ and replace the $z$ rows of $L_0 X$ in the basis by arbitrary sign words. They and the rows indexed by $C$ determine $V X$, hence $B$. To recover the candidate set of sign words in $union_i W_i X$ also specify $I,J$ and the $p$ marked words within $V X$, costing at most $2r+l p$ bits by projection. This recovers $W X$ and thus every $W_i X$ given $X$. Count only choices for which the candidate set has size at most $r B slash p$.

Sum over replacement words by taking independent uniform draws and paying $2^(z n)$. Together with the chosen rows of $X$ they form $l$ independent draws of length $n$. Require full rank as for the actual basis. Appending $n-l$ words gives a square of order $n$ and rank $l$. Dividing the smaller-rank count by $2^(l n)$ yields
$ bb(E)[B^(n-l) bold(1)_("full rank")] <= p^n 2^(2^(-22) beta p). $
Thus the relative contribution is at most
$ 2^(z n-p (r-l) slash 20+2^(-22) beta p+l p+r log_2 p+O(n)) <= 2^(-Omega(p r)), $
since $beta n slash k<=2r$, $l p<=24 dot 2^(-32) beta p$ and $r log_2 p=o(beta p)$. Take $A_0$ large enough also to absorb the $O(n)$ cost. All these bounds sum to less than $2^(-2n)$.

*Short lists at larger ranks.* Let $r>n^(3 slash 4)$ and $1<=t<G_0$, including the rectangles above. At $t=0$ only copies occur. We prove the uncovered bound in this range using @shared-shift. Apply the list preparation to $t$ forms witnessing the maximum for *all* sign types, replacing $p$ by $t$ and starting $C$ with only $I union J$, so $abs(C)<=22t$. Put $V_i=V+"span"(e_i)$, $B_i$ the number of sign words in $V_i X$, $l=dim V_i<=24t$ for each chosen index and $B_*=max_i B_i$. In the output estimate for $V_i$ we can ignore the possible last coordinate since $z>=20$ whenever the saving is used. Use $V X$ in place of the space of shifts in @shared-shift and set
$ w=floor(beta slash v^2), quad f=ceil(n v^4 slash beta). $
A short shift has support at most $w$. As there let $d$ be the dimension spanned by short shifts with values in $lr({0,±2})$. We will use
$ G_0^2 u=o(n), quad G_0 u=o(w), quad G_0 w=O(n slash sqrt(v)). $
Indeed $v<=2u$ for $r<=n slash 2$ and otherwise $v<=u^2 slash L$, $beta>=L n slash u$.

First discard samples with at least $f$ exceptional indices in the sense of @shared-shift. We explain why their contribution in units of $F$ is below $2^(-3n)$ even with weight $D$. If $z>=v^(3 slash 2)$, fit the list as above and use the improved output probability. With $N=n-r-t$ the conditional cost for $B_i^N$ on $E_0$, by the table bound of @large-systems, is at most
$ N log_2(2l)+O(l^2 u)-z N slash 20 $
bits. We can bound $D<=2^n B_*^k$ using $b<=r B_*$. As $k<=N+t$, Hölder for $k<=N$ or at most $t$ extra factors $2^l$ otherwise give a saving of order at least $k v^(3 slash 2)>=n u^(3 slash 2) slash 2$, since $g<=k$. Fitting and choices cost $O(n)$ bits, as in the estimate at $G_0$.

For $z<v^(3 slash 2)$ sum over $C$, a maximizing index $i$ and whether $e_i$ is needed in the basis of $V_i$. Replace the $z$ listed basis outputs as above and condition on the replacement words, the rows on $C$ and also $X_i$ if needed. These determine the shift space $V X$ and the number $B$ of sign words in $V_i X$, equal to $B_*$ on the choices counted. The other rows are independent and each is exceptional with probability at most
$ (4n)^(l+1) 2^(-n)+3^l 2^(-w)<=2^(-w slash 2) $
by @shared-shift. At least $f slash 2$ of these must be exceptional since $l<=24G_0=o(f)$. Thus we gain a factor $2^(n-f w slash 4)$ even when weighting by $B^k$. Here $l<r$, so the same appending argument with the table bound gives $bb(E)[B^k bold(1)_("full rank")]<=2^(O(n u+l^2 u))$. The gain absorbs this cost and $2^(z n+O(n))$ since $f w tilde.op n v^2$.

*Testing the deleted columns.* For $1<=d<=24G_0$ the probability that $X$ has full rank and its span contains $d$ independent short shifts is at most
$ 2^(-d n+o(d r)). $
Specify the vectors in $O(d w u)=o(d r)$ bits. Their joint support has size $s<=d w=o(n)$, and $n-s>=r$. Indeed for $r>n slash 2$ use $G_0 w slash (n-r)<=(1+o(1)) sqrt(v) slash u<1 slash 24$ for large $L$. Let $j$ be the rank loss on deleting the support. Then $d<=j<=s$ by full rank. By @explicit this costs probability at most $2^(-j(n-s)+O(j(j+sqrt(n))))$. The kernel of restriction in the coefficient space has dimension $j$. Choose $j$ of the deleted columns giving an injective evaluation on that kernel, possible at full rank. They fix the coefficients of all $d$ shifts. On each remaining deleted column the specified values now cost $d$ bits by projection since these coefficients are independent. For fixed shifts, including the choice of the $j$ columns, the logarithm is at most
$ -d n-(j-d)(n-s)+O(j(j+sqrt(n)+u)). $
Since $j<=s=o(n)$ and $d+sqrt(n)+u=o(r)$, this gives the claim after summation, splitting at $j=2d$.

*The weight of the shifts.* Outside the discarded cases @shared-shift gives
$ b_i<=(i+24t)2^d+(f+1) B_*, quad b<=r 2^d+(f+1)B_*. $
For $t>=T=floor(u slash 64)$ and $d<t slash 20$, split $M$ into the same two bounds as in @shared-shift. For $2^((1+d)k)$ fitting and the collision bound save $t N slash 5$ bits, enough even with $D<=2^n M$ since $k>=L n slash u$. For $(2(f+1) B_* slash r)^k$ the conditional table bound costs at most
$ k log_2 (4(f+1)l slash r)+O(t^2 u) $
bits as there.

In the other cases put $Q=min(r,(d+1)r^2 slash ((n+r u) sqrt(u)))$. When $(f+1)B_*>Q 2^d$ we have $M<=(2(f+1)B_* slash Q)^k$ and the same table estimate with $Q$ replacing $r$ in the denominator. For $r<=n slash 2$ both ratios inside the logarithms are at most
$ O(frac(n u^(11 slash 2) (n+r u),r^3))=O(u^(-1 slash 2)), $
since $v<=2u$ and $t=O((d+1)u)$ whenever $Q$ is used. Here $k>=n slash 2-g$. For $r>n slash 2$ the ratios are $O(u^15 slash n)$ since $G_0=O(u^4)$, $f=O(u^9)$ and $Q=Omega(n slash u^(3 slash 2))$. Here $k>=L n slash u$. Thus these bounds absorb $2^(O(n))$ for choices, fitting and passage to $D$, leaving at most $2^(-3n)$ in all discarded cases together.

In the remaining cases $b_i<=(i+a)2^d$ with $a=24t+ceil(Q)$. The Stirling recurrence in @shared-shift gives
$ log_2 D<=d k+O((t+Q)(u+n slash r))=d k+o((d+1)r). $
For the $t$ term use $t=O((d+1)u)$. The bound on short shifts therefore leaves at most $2^(-2(n-k)+o(n-k))$ at $d>=2$. For $d=0,1$ we have $t<T$ eventually. The one-form and one-relation estimates of @shared-shift apply even after deleting $w$ columns since $n-r-w>=xi n slash 2$. With $d=0$ only the signed triple survives beyond copies, up to error $2^(o(n))(5 slash 8)^n$. For $d=1$ the same argument leaves a pair agreeing up to sign off the support, with error $2^(k+o(n))(3 slash 8)^n$. The proof in @few-disagreements applies with $w$ as the support limit since choices of support cost $o(n)$ bits. As $log n+n slash r=o(r)$, comparison with $H slash F,J_* slash F$ as in @survivors gives the asserted uncovered bound for $t<G_0$.

#[
#set math.equation(numbering: none)
*Short lists at smaller ranks.* Now let $r<=n^(3 slash 4)$, $1<=t<G_0$, including the rectangles under consideration. Here $k tilde.op n$. A difficulty with @shared-shift is charging every exceptional index for a whole list of possible words. Instead we count the words at several indices together and use @wide-span after deletion.

Choose $t$ forms witnessing the maximum among *all* sign types. Form $W,W_i$ as in @two-bases. Set
$ w=floor(r slash (2^16 A_0 u)), $
where $A_0$ is the constant in $p_0$. Use $W X$ as the space of shifts in @shared-shift. Call a shift short if it takes values in $lr({0,±2})$ and has support at most $w$. Let $d<=3t$ be the dimension spanned by the short shifts, and $f$ the number of exceptional indices as there, using this support limit. We use
$ G_0<=w slash 256, quad 3 G_0 w<=n slash 32, quad G_0^2 u=O_(A_0)(n). $
These follow from $r^2>=n u^4 slash 4$.

*Sampling exceptional indices.* We first discard $b>(1+1 slash 64) r 2^d$ with weight $D$ below $2^(-3n)$ in expectation. Ordinary indices outside $W X$ account for at most $r 2^d$ types by @shared-shift. Assign the other types to $W X$ or to one of the $f$ spaces $W_i X$ for exceptional indices. Select at most $t$ indices accounting, together with $W X$, for at least $b t slash (65(t+f+1))$ types by taking the largest classes.

Include these indices in $C$ from the outset in the preparation above, along with $I union J$. Thus $abs(C)<=23t$ after enlargement. Form $V$ from the list and the coordinates on $C$. It contains all the selected spaces in coefficient coordinates. Put $l=dim V<=24t$ and let $B$ count sign words in $V X$, with both signs. Thus on the event in question
$ D<=2^n M<=2^n (rho B)^k, quad rho=frac(65(t+f+1),r t). $

Fit the $t$ forms as in @large-systems on a prefix of length $r+t$. The fitting cost including positions and the selected indices is $O_(A_0)(n)$ bits, by the first bound of @explicit. Write $z$ for the rank off the enlarged $C$, $N=n-r-t$ and $E_0$ for success of the list. Use a basis of $V$ consisting of the coordinates on $C$ and $z$ listed forms. As above, on a fresh column a prescribed output costs at least $l+z slash 20$ bits by the three disjoint sets, now with no last coordinate to ignore. This includes $z=0$. The conditional table bound of @large-systems gives
$ log_2 bb(E)[bold(1)_(E_0) B^N]<=N log_2(2l)-z N slash 20+O(l^2 u). $
Use Hölder if $k<=N$, and $B<=2^l$ for at most $t$ extra powers otherwise. Since $2l rho<=3120(t+f+1) slash r$, the logarithmic cost including all choices is at most
$ k log_2 frac(3120(t+f+1),r) - z min(k,N) slash 20 + O_(A_0)(n). $
Thus a sufficiently large constant $z_0$ and a sufficiently small constant $epsilon_0>0$ leave cost below $-5n$ whenever $z>=z_0$ or $f<=epsilon_0 r$.

Otherwise use the replacement words above for the $z$ listed basis outputs, paying $z n$ bits. Together with the rows indexed by $C$ they give $l$ independent draws. Require full rank as before. Given the draws, their span contains $W X$ on the choices counted. Each of the other rows independently either lies in this larger span or admits an exceptional representation using it with probability at most
$ 2^(l-n)+(4n)^(l+1) 2^(-n)+3^l 2^(-w)<=2^(-w slash 2) $
by @shared-shift. At least $epsilon_0 r slash 2$ must do so. Hence we gain a factor $2^(r-epsilon_0 r w slash 4)$ while weighting by $B^k$. Appending $n-l>=k$ words and using the table bound of @large-systems at order $n$ gives
$ bb(E)[B^k bold(1)_("full rank")] <= (2l)^k 2^(O(l^2 u)), $
by Hölder. In particular $2l rho=O(1)$, so replacement, choices and the weighted moment together cost $O_(A_0,z_0)(n)$ bits before this gain. Now $r w slash n->infinity$, which proves the exclusion.

*Testing the deleted columns.* We are left with
$ D<=binom(m-1,k) M<=2^(d k+n slash 32), $
since $r<=n^(3 slash 4)$ and $log_2(1+1 slash 64)<1 slash 32$. Specify a basis of $d$ short shifts in at most $d r slash 1024$ bits by listing their entries and positions. Delete their joint support of size $s<=d w<=n slash 32$. Let $j$ be the rank loss, so $d<=j<=r$. The remaining $n-s$ columns have rank $r-j$, of probability at most $2^(-j(n-s)+O(j(j+sqrt(n))))$ by @explicit. As in the larger-rank argument choose $j$ deleted columns determining the coefficients of the shifts, and test the others at cost $d$ bits per column. Thus the probability at given $d,j$ is at most
$ 2^(-d n+d r slash 512-(j-d)n slash 2). $
Indeed the logarithm is at most $-d n-(j-d)(n-s)+d r slash 1024+O(j(j+sqrt(n)+u))$. For $j<=2d$ the last term is $o(d r)$, and otherwise it is $o((j-d)n)$. This discards $j>d$ with weight at most $2^(-n slash 3)$ after summation.

At $j=d$ we also discard an extra type in the projected span, meaning more than $r-d$ projected types in that span. Choose $r-d$ projected rows forming a basis and let $b'$ count the types they span. Given them, the remaining $d$ projected rows land there with probability $(2 b' slash 2^(n-s))^d$. For $d>=1$ apply @wide-span with $r-d$ draws of length $n-s$ and deficiency $d$. Its hypotheses hold since $r-d tilde.op r>=sqrt(n) u^2 slash 2$ and $r<=n^(3 slash 4)$. On $b'>r-d$ the moment of $(b' slash (r-d))^d$ is at most $2^(-n slash 3)$ by its two explicit terms, since $d=o(n)$ and $s<=n slash 32$. For $d=0$ use the one-form estimate of @shared-shift. Including basis choices and the tests on the deleted columns as above gives probability at most
$ 2^(-d n+d r slash 512-n slash 3), $
since testing only $s-d$ deleted columns loses $d^2$ bits and the remaining overhead is $O(d u)$ bits. For $d>=1$ we have $d^2+d u=o(d r)$ uniformly. Hence the weighted error here is at most $2^(-n slash 4)$ after summation. Both errors are negligible compared with $J_* slash F>=2^(-r-g-O(u+n slash r))=2^(-o(n))$.

*Projection with no extra type.* The projected span has exactly $r-d$ sign types and they are independent. The first $i$ projected rows therefore span at most $i$ sign types. Each such type has at most $2^d$ lifts in the original span by projection on the kernel, so $b_i<=2^d i$ and $D<=2^(d k)$. For $d>=2$ the deletion estimate now gives total weight at most $2^(-1.9(n-k))$, exponentially small in $r$ relative to $J_* slash F$ since $u+n slash r=o(r)$. At $d=0$ only copies remain. At $d=1$ the $r$ projected rows use exactly $r-1$ types, with one repeated pair. Apply @few-disagreements with support limit $w$. Off the actual disagreement set the pair still agrees up to sign and the other representatives still span exactly their own types, since projection onto the undeleted columns is injective on their span. One disagreement gives $J_*$, and larger sets cost $O(exp(-c r) J_*)$ in normalized count. This proves the required uncovered bound for the remaining short lists.
]

== Incidence at most pivots <typical-pivot>

The bound of @near-incidence is nearly attained when $V$ is the identity, by two cubes of bits on complementary sets of coordinates. We show that few pivots allow this for two large sets.

#lemma[
  Let $q$ be prime with $2^10<=q<=s^(1 slash 32)$ and let $1 slash (log_2 s)^2<=theta<1 slash 4$. For large $s$, except for at most $2^((1-theta slash 32)s^2)$ invertible sign matrices $A$ of order $s$ over $bb(F)_q$, the following holds. If $X,Y subset.eq lr({-1,1})^s$ have sizes at least $2^(theta s)$ and more than a $4 slash q$ fraction of pairs satisfy $y A^(-1) x in lr({-1,1})$ over this field, then
  $ abs(X) abs(Y) <= 2^(s-sqrt(s)). $
] <balanced-incidence>

When $q$ is at most a sufficiently small power of $s$, the approximate duality theorems of @route give a saving proportional to $theta s$. The smaller saving suffices for us. If the product is larger, then a sum of $4l$ random elements of $X$ is hardly more spread out than a sum of $l$. We deduce that a subspace of nearly the least possible size carries a large part of $X$. Entropies are in bits, a prime on a variable denotes an independent copy, and $Delta(Z)=H(Z-Z')-H(Z)$.

#lemma[
  Let $q$ be an odd prime and $T$ a random element of a finite vector space over $bb(F)_q$. Some subspace $V$ satisfies
  $ H(T "mod" V)<=32 q^4 Delta(T), quad log_2 abs(V)<=H(T)+32 q^4 Delta(T). $
] <entropy-subspace>

Gowers, Green, Manners and Tao #cited("GGMT")[Theorem 1.3] prove this with $O(q^3)$. We specialize their minimization and their grid of group elements, using an arrangement in which every line contains every law once.

#proof[
  For independent $A,B,C$ we have
  #eq[$ H(A+B+C)-H(A+B)&<=H(A+C)-H(A), \
  H(A-C)+H(B)&<=H(A+B)+H(C+B). $] <entropy-sums>
  The first is data processing for the information about $C$. In the second, the two sums on the right determine $A-C$, and given $A,C$ they retain the entropy of $B$. Take copies in the second, and in the first add two copies in turn to $-Z''$. This gives
  $ H(Z+Z')-H(Z)<=2Delta(Z)<=4(H(Z+Z')-H(Z)). $
  For possibly dependent $U,V$ with sum $S$ we also use a weaker form of #cited("GGMT")[Proposition A.1(iii)], proved as in #cited("Bla")[(2.2), p. 4],
  #eq[$ bb(E)_z Delta(U thin | thin S=z)<=2(I(U;V)+I(U;S)+I(V;S)). $] <entropy-fibres>
  Indeed take two copies $(U_i,V_i)$ of the pair, independent given $S$, and put $L=U_1-V_2=U_2-V_1$. Each of the pairs $(L,U_1),(L,V_1)$ has entropy at most $H(U)+H(V)$, and together they determine all four variables. By submodularity $H(L)<=2H(U)+2H(V)-2H(U,V)+H(S)$. Given $S=z$ we have $L=U_1+U_2-z$, and $H(U thin | thin S)=H(U,V)-H(S)$. The preceding display proves @entropy-fibres.

  *A minimizing tuple.* For $Z$ independent of $T$ put $R(Z)=H(Z+T)-(H(Z)+H(T)) slash 2>=0$. By @entropy-sums, adding independent $N$ to $Z$ raises $R$ by at most $(H(Z+N)-H(Z)) slash 2$. Conditioning $Z$ on a label $Lambda$ raises the mean of $R$ by at most $I(Z;Lambda) slash 2$, since $H(Z+T)$ can only drop. Among tuples of independent $X_i$, $i in bb(F)_q$, choose one minimizing $d+epsilon P$, where
  $ t=H(sum_i X_i), quad h=1/q sum_i H(X_i), quad d=t-h, quad P=1/q sum_i R(X_i), quad epsilon=frac(1,8q^3). $
  It exists by compactness. The numbers $t-H(X_i)$ are nonnegative with sum $q d$.

  *A grid.* For $i,j in bb(F)_q$ let the cells $Z_(i j)$ be independent with the laws of $X_(i+2j)$. As $q$ is odd, each line on which $i$, $j$ or $i+j$ is constant contains every law once. Its sum has entropy $t$. Averaging over its cells bounds $R$ of this sum by $P+d slash 2$. Let $W$ be the sum of all cells. Comparing the $q$ sums of parallel lines with the minimum gives $H(W)>=t+d-epsilon d slash 2$.

  Let $A,B$ be the lists of line sums for two of the three directions, which we call rows and columns. Let $L_j$ consist of $A$ and all cells before column $j$, and let $h_j$ be the mean of $H(Z thin | thin L_j)$ over the cells $Z$ of that column. Given $L_j$ these cells are independent, so minimality gives $H(B_j thin | thin L_j)>=h_j+d-epsilon(h-h_j) slash 2$. The last cell of each row is determined. By the chain rule the other $h_j$ sum to $q h-t$, and hence the $h-h_j$ to $d$. Dropping the last column we get
  $ H(B thin | thin A)>=q h-t+(q-1)d-epsilon d slash 2, quad
    I(A;B thin | thin W)=q t-H(W)-H(B thin | thin A)<=epsilon d. $
  Put $U=sum i Z_(i j)$, $V=sum j Z_(i j)$, $S=U+V$. These are functions of the line sums for $i$, $j$ and $i+j$ respectively. Thus @entropy-fibres given $W$ yields $bb(E) Delta(U thin | thin S,W)<=6 epsilon d$.

  *The minimizing tuple has $d=0$.* We claim $H(U thin | thin S,W)>=t-q d$ and $H(U)<=t+3q^3 d$. For the first fix all cells except $(0,0),(1,-1)$. Then $S$ is known, $W$ gives the sum of the two and $U$ gives the second. Their laws $X_0,X_(-1)$ are different members of the tuple, so their sum has entropy at most $t$, while their entropies sum to at least $2t-q d$.

  For the second let $Sigma$ be a line sum. For each $i$ some $k!=i$ has $t-H(X_k)<=3d slash 2$. By @entropy-sums adding a copy of $X_i$ to $Sigma$ costs no more than adding it to $X_k$, at most $3 d slash 2$. Hence $H(Sigma+Sigma')<=t+kappa$ for $kappa=3q d slash 2$, so $H(Sigma-Sigma')<=t+2kappa$ and $H(Sigma+Sigma'-Sigma'')<=t+3kappa$. The variables $(a-1)Sigma'+Sigma''$ and $Sigma+Sigma'-Sigma''$ determine $Sigma+a Sigma'$, and given $Sigma,Sigma'$ they retain entropy $t$. Thus $H(Sigma+a Sigma')<=t+3a kappa$ by induction. Adding the row sums for $i=2,dots,q-1$, with their weights, to the row $i=1$ proves the claim.

  Averaging over the cells of the row $i=1$ gives $R(U)<=P+(H(U)-h) slash 2$, so the mean of $R$ for $U$ given $S,W$ is at most $P+4q^3 d$. Compare the minimum with $q$ independent copies of $U$ given $S,W$. By @entropy-sums their sum exceeds one of them in entropy by at most $2(q-1)Delta$. Hence $d<=(12q+4q^3)epsilon d$ and $d=0$.

  *The subspace.* Each $H(X_i)$ now equals the entropy of the whole sum. Hence the law of $X_i$ is invariant under differences of the support of every other $X_k$. Interchanging indices, all $X_i$ are uniform on cosets of one subgroup $V$, which is a subspace since $q$ is prime. Thus $P=H(T "mod" V)+(log_2 abs(V)-H(T)) slash 2$. The tuple of copies of $T$ has excess at most $2(q-1)Delta(T)$ and penalty at most $2Delta(T)$, so $P<=16 q^4 Delta(T)$. Both claims follow from $H(T)<=H(T "mod" V)+log_2 abs(V)$.
]

For a random $X$ let $c_j (X)$ be $-log_2$ of the probability that two independent sums of $j$ copies of $X$ agree.

#lemma[
  Let $X$ be a random element of a vector space as in @entropy-subspace and $j>=1$. Put $c=c_(4j)(X)$, $e=c-c_j (X)$. Some coset of a subspace $V$ with $log_2 abs(V)<=c+2^10 q^4 e$ contains $X$ with probability at least $2^(-2^10 q^4 e)$.
] <heavy-coset>

#proof[
  Let $mu$ be the law of the difference of two independent sums of $j$ copies. Its largest atom is $mu(0)=2^(-c+e)$. As in #cited("Bla")[§3], draw four independent variables with law $mu$ and condition on total zero, which has probability $2^(-c)$. Let $U,V$ be the first two and $S=U+V$. If a partial sum has law $P$ before conditioning and the complementary sum $Q$, its new law is $lambda(x)=2^c P(x)Q(-x)$. Writing $D_"KL"$ for relative entropy and $Q^- (x)=Q(-x)$, this gives
  $ H(lambda)+D_"KL" (lambda || P)+D_"KL" (lambda || Q^-)=c. $
  Hence $H(U),H(V),H(S)<=c$. The joint atoms of $U,V$ are at most $2^(-2c+3e)$, so the three informations in @entropy-fibres are at most $3e$ and $bb(E)_z Delta(U thin | thin S=z)<=18e$.

  Let $P_z$ be the law of $U$ given $S=z$. The law of $U$ is at most $2^e mu$ pointwise, so $bb(E)_z D_"KL" (P_z || mu)<=3e+e$. By the identity $bb(E)_z [H(P_z)+D_"KL" (P_z || mu)]<=c$. For each $z$ the bracketed sum is at least $c-e$ by the largest atom of $mu$. Choose $z$ for which $Delta$, the relative entropy and the excess of this term over $c-e$ sum to at most $18e+4e+e=23e$. Apply @entropy-subspace to $T$ of law $P_z$. Then $log_2 abs(V)<=c+22e+736 q^4 e$. On passing to the quotient by $V$, the relative entropy cannot increase by the log-sum inequality. Thus the mean negative log mass of a coset under the image of $mu$, averaged over the image of $P_z$, is at most $736q^4 e+23e$, so some coset has $mu$-mass at least $2^(-2^10 q^4 e)$. The law of $X$ is a factor of the convolution $mu$, so some coset has at least this probability under it.
]

#proof(of: [@balanced-incidence])[
  Take $nu=log_2 q$ and $alpha,l$ as in @near-incidence at our $s$. For sets we use the uniform law. By @restrict, $c_j (X)>=alpha log_2 abs(X)$ for $j>=l$ and $X$ in a sign cube of any dimension. Consider $X subset.eq bb(F)_q^a$, $Y subset.eq bb(F)_q^b$ and a phase $e_q (y M x+f(x)+g(y))$ of mean at least $1 slash (4q)$ in absolute value, with $rk M=rho$. As in @moments,
  #eq[$ c_j (X)+c_j (Y)<=(a+b-rho)nu+4j^2 (nu+2), $] <rank-moment>
  since $z mapsto z M$ takes each value at most $q^(b-rho)$ times.

  *Two structured pieces.* Suppose $X,Y$ violate the conclusion for $A$. Fix a nonzero frequency of bias at least $1 slash q$ from @moments, so $M$ is a multiple of $A^(-1)$. We pass to subsets $X_1,Y_1$ still having bias at least $1 slash (4q)$. If $abs(X_1) abs(Y_1)>=2^(s-delta)$ with $0<=delta<=s$, put $w=nu(delta+100 l^2)$. Then @rank-moment at $j=4l$ and the lower bounds on $c_l,c_(4l)$ give
  $ c_(4l)(X_1)<=nu log_2 abs(X_1)+w, quad c_(4l)(X_1)-c_l (X_1)<=w. $
  By @heavy-coset an affine subspace of dimension at most $log_2 abs(X_1)+2^10 q^4 w$ contains a fraction at least $2^(-2^10 q^4 w)$ of $X_1$. The same holds for $Y_1$.

  Remove such parts from $X$ successively until at most a fraction $1 slash (4q)$ is left or the bias with $Y$ is below $1 slash (4q)$. The rest contributes at most $1 slash (4q)$ to the original mean, so one part $X'$ has bias at least $1 slash (2q)$ with $Y$. Now remove parts of $Y$ in the same way against $X'$, to find $Y'$ having bias at least $1 slash (4q)$ with $X'$. In each application take $delta=max(0,s-log_2(abs(X_1) abs(Y_1)))$. Here $delta<=sqrt(s)+log_2 (4q)$ in the first round. In the second $delta$ also includes the loss from the first. All logarithmic losses and excesses of dimension are therefore
  $ O(q^8 (log_2 q)^2 (sqrt(s)+l^2))=O(s^(3 slash 4) (log s)^4). $
  Let $a,b$ be the affine dimensions of $X',Y'$, and $D,E$ the direction spaces of their spans. For $d=ceil(s^(4 slash 5))$ and large $s$ we get
  $ abs(X')>=2^(a-d), quad abs(Y')>=2^(b-d), quad a+b>=s-d, quad a,b>=theta s slash 2. $
  Project the two spans onto $a,b$ independent coordinates. The losses above are $o(d)$, so @rank-moment at $j=l$ and the lower bounds on $c_l$ show that the pairing of $D$ and $E$ has rank $rho<=d$. Since $A^(-1) D inter E^perp$ has dimension $a-rho$, the map $E^perp -> bb(F)_q^s slash D$ induced by $A$ has rank $s-a-b+rho<=2d$.

  *Counting the spans with signs.* Project the first affine span onto $a$ independent coordinates. The other coordinates are affine forms on these inputs. Among their linear parts take a largest list of length $t$ admitting two disjoint column bases. As in @two-bases the fraction of sign inputs giving signs throughout is at most $2^(-t slash 5)$. The argument works with translated targets over an odd prime field since $0,2,-2$ are distinct. Hence $t<=5d$.

  Count the spans together with an ordered affine basis from the projected $X'$. Each span has at least $2^((a-d-1)(a+1-d))$ choices. Indeed in choosing the first $a+1-d$ points the preceding affine span removes at most $2^(a-d-1)$ choices at any step by projection, and the points extend to a basis. Record the basis inputs in $a(a+1)$ bits and the values of the selected forms there in $t(a+1)$ bits. By maximality in @two-bases each remaining affine form belongs to one of $a$ known spaces of dimension at most $3t+2$ including constants. Evaluation on the basis is injective, so each space allows at most $2^(3t+2)$ sign outputs by projection. Including all positions and dividing by the basis multiplicity, the logarithmic cost per span is at most
  $ 2d s+3s t+O(s log s)<=17d s+O(s log s). $

  *Counting pivots.* Choose bases of $D^perp$ and $E^perp$ with identity minors. After fixing the entries of $A$ outside the corresponding $(s-a) times (s-b)$ block, the matrix of the induced map is this block plus a known translate. A matrix of rank at most $2d$ is determined by at most $2d$ pivot rows and columns, each entry here having at most two choices. The block thus costs at most $4d s+O(s)$ bits. Since $a+b<=s+rho$, $min(a,b)>=theta s slash 2$ and $max(a,b)>=s slash 3$,
  $ (s-a)(s-b)>=a b-s rho>=theta s^2 slash 6-d s. $
  As $d=o(theta s)$, counting both spans gives at most $2^((1-theta slash 32)s^2)$ matrices.
]

#note[Hu, Song and Wu #cited("HSW")[Theorem 3.1, p. 9 and Proposition 3.4, p. 14] count real subspaces meeting a product set in many points and the possible outputs of interpolation. The real analogue of our count of spans follows from their estimates, after projecting onto $a$ coordinates and moving one sign vertex to zero.]

== Large lists in both orientations <both-large>

Suppose that on a square the observed maximum $p$ exceeds $P$ on both sides. The factor-twelve basis comparison in @square-obstruction applies also to observed forms alone when changing between bases of observed rows. Indeed these forms still contain every basis vector and the proof uses only their containment in the indicated spaces. Likewise for columns. Thus for any such bases we can mark
$ h=floor(tau beta), quad tau=min(2^(-48),c_0 slash 4) $
additional rows and as many additional columns, each list having two disjoint column bases in its coefficients. Here $c_0$ is the constant $c$ of @few-count. Restrict a longer list and take minors if needed.

Put $theta=h slash (32r)$, $eta=2^(-2^20 r slash h)$ and take a prime $4 slash eta<=q<=8 slash eta$ by Bertrand's postulate. Let $s$ be the rank of the whole matrix modulo $q$. For $s>=r slash 2$ we verify the hypotheses of @balanced-incidence. Here $log_2 s>=u slash 2$ eventually. For $beta=r$, $r slash h$ and $q$ stay bounded. Otherwise $r>=n slash 2$ and $r slash h<=2u slash (tau L)$ eventually. Thus $theta>=tau L slash (64u)$ and $log_2 q<=3+2^21 u slash (tau L)<=u slash 64$ for $L$ sufficiently large and then $n$ sufficiently large.

*Exceptional pivots.* Use a modular pivot $A$ of order $s$. If $s<r slash 2$ or $A$ is exceptional, use @modular-count at order $n$. The second term there is at most $r h slash 2^20$. The third is $o(r h)$. Indeed for $beta=r$ it is $O_tau (n u^2)$ while $r^2>=n u^4 slash 4$, and otherwise it is $O(n^(17 slash 16) u^2)$ while $r h>>n^2 slash u$. In the exceptional case with $s>=r slash 2$ save a further $theta s^2 slash 32>=h r slash 4096$ bits. The total count in either case is at most $2^(n r-Omega(r h))$, including the choice of $s$.

*Restricting both sets.* Extend a remaining $A$ to a real pivot $U$ of order $r$ by extending first its rows and then its columns to bases. This is possible since $A$ is invertible over the reals. Mark $h$ additional rows and columns for these bases as above. The positions of $A,U$ and the marks cost $O(n)$ bits as six subsets.

Fix $U$ and the marked rows on its columns and marked columns on its rows. These entries determine both lists of real coefficients. Require both basis tests and that the forced entries at the intersections of marks are signs. Every further column on the pivot rows must give signs under the $h$ marked row forms. Thus there are at most
$ 2^(r-h slash 5) <= 2^(r-3theta r) $
available columns by @two-bases, and likewise for rows.

Write $A=U_(I_0,J_0)$ and project a column $x$ and row $y$ to $hat(x)=x_(I_0)$ and $hat(y)=y_(J_0)$. Modular rank $s$ requires
$ x=U_(dot,J_0) A^(-1) hat(x), quad y=hat(y) A^(-1) U_(I_0,dot) quad "over" bb(F)_q. $
Keep only words satisfying these equations. Both projections are now injective since reduction distinguishes signs. A pair used in the corner must give a sign both at $y U^(-1)x$ over the reals and at $hat(y) A^(-1) hat(x)$ over $bb(F)_q$.

*Reverse summation.* Let $X$ be the nonempty set of columns still available after any initial rows. Let $Y'$ be the available rows passing both tests on more than an $eta$ fraction of $X$. Then
$ abs(X) abs(Y')<=2^(r-sqrt(r)). $
If either size is below $2^(theta s)$ the product is at most $2^(r-3theta r+theta s)$, and $2theta r>=sqrt(r)$ eventually. Otherwise @balanced-incidence on the projections applies since $eta>=4 slash q$. Sum in @completions from $j=k-h$ down through $h+1$. Since $eta^j<=2^(-2^20 r)$, each multiplier is at most
$ 2^(r-sqrt(r))+2^(2r) eta^j<=2^(r-sqrt(r)+1). $

Stop with $h$ unmarked rows and columns. Together with the marks and $U$ they form a square of order $N=r+2h$ and real rank $r$. At fixed positions it records all the entries fixed above, so summing over those choices counts each square at most once. Since $2h<=c_0 N$, @few-count applies to this square. Its proof in @few-proof does not use the present section. With $S(N,r)<=N^(4h)$, by merging classes, it bounds the number of these squares by
$ 2^(r N+2h+2) S(N,r)<=2^(r N+O(h u)). $
The leading costs sum to $r(r+2h)+r(k-2h)=n r$. The $k-2h>=k slash 2$ multipliers save at least $k sqrt(r) slash 4$ bits. This exceeds any multiple of $h u+n$ eventually, since $h<=k$, $k>=L n slash u$ and $sqrt(r)>=n^(1 slash 4)$. Including positions this leaves at most $2^(n r-k sqrt(r) slash 8)$ labelled matrices. Both savings, $Omega(r h)$ and $k sqrt(r) slash 8$, are of larger order than $n$, and $H>=(3 slash 4)^n F>=2^(n r-O(n))$ by @wide-transition. This proves the uncovered bound on squares.

== Transferring the error and counting prescriptions <proportional-finish>

Suppose $0<g<xi n$. Extend any uncovered rectangle by $g$ arbitrary sign rows from its span. Every resulting square is uncovered. Indeed there are already more than $r$ types on both sides. A four-word prescription at full rank has exactly $r+1$ distinct types on its prescribed side, since a coincidence would give a second independent relation. On the row side the original rectangle already has more than $r$ types, so all $r+1$ remain. For columns, restriction preserves types because the added rows are linear combinations of the original ones. An exceptional column leaves at most $r-1$ ordinary row types also on restriction. An exceptional row must lower rank on deletion, so it cannot be a new row, and the ordinary column classes persist.

For $b$ types in the row span the extension gains $b^g$ in normalized count. For $j=r,r+1,r-1$ and $m<=a<n$ we have
$ S(a+1,j) slash S(a,j) <= j + binom(j,2) slash (a-j+1). $
Indeed each partition into $j-1$ classes allows at least $a-j+1$ splits, since a class of size $v$ allows $2^(v-1)-1>=v-1$. Use the Stirling recurrence.

For $r>=n slash 4$, division by $r^g$ already transfers the square bound with a smaller $c$. Both corrections grow by at most $(O(r n slash k))^g$ on extension, including the factor $2^g$ in $J_*$. Here $g log(2n slash k)=o(n)$. For $r<n slash 4$ the square $H$ is negligible beside $J_*$ by @wide-transition. For $b>=2r$, divide the square bound by $(2r)^g$. The residual factor for $J_*$ is at most $(1+O(r slash n))^g=exp(o(r))$. For $b<2r$ the case $t<G_0$ was treated directly in @observed-forms. At $t>=G_0$ use $D<=2^n M<=2^(2n)$ and the probability bound from fitting $G_0$ forms, now with $n-r-G_0$ tests. This proves the transfer in all cases.

*The six counts.* The Stirling recurrence above applies at all widths. The comparison below uses $r>=sqrt(n)u^2 slash 2$, or $r>=n^(1 slash 3)$ with $g>=xi n$. For $g>=1$ all three transposed counts are exponentially small in $r$ relative to the corresponding original ones. Indeed the Stirling ratio above is at most $r^2$ for large $r$, so each ratio is at most $2^(-r g+O(g log n))$ by @wide-residuals. For $g>=2$, since $k-n=-r-g$, @wide-transition gives $F^top slash J_* <= 2^(-(g-1)r+O(g log n+n slash r))<=exp(-c r)$. Only at $g=1$ can the transposed copy term exceed the error here. For smaller ranks and $g<xi n$, @bridge-count keeps both copy terms, as the example after @proportional-count requires. For $g>=xi n$ the counts now follow from @wide-second.

For smaller widths the upper bound at exact rank follows by adding the prescriptions to the uncovered bound. For the lower bound the successes in @survivors for $H,J_*$ apply unchanged since $n-r>=xi n$. These have more than $r$ types on both sides. As there we may drop $J_*$ when $k<n slash 2$, at exponentially small cost compared with $H$. On squares also include the transposed successes. They are disjoint from the original ones. Indeed the successful prescriptions have $n$ distinct column types, but $H^top$ has at most $r+1$ and $J_*^top$ at most $2(r-1)$, the latter used only when $k>=n slash 2$.

The copies in either orientation give their indicated counts up to relative error $2^(-n+o(n))$ by @rect, since $g=o(n)$. On proper rectangles we retain both copy counts. Their overlap has at most $2^(r^2)(2r)^(m+n)$ labelled matrices, negligible since $n log n=o(r(n-r))$. This proves both exact-rank formulas since $H slash F >= (3 slash 4)^n$.

Finally sum the exact-rank bounds down to $r slash 2$. The comparison in @first-rows bounds these lower ranks by $2^(-n+O(log n)) F$. For still lower ranks and $g<xi n$ use @rectangles to choose $j<r slash 2$ spanning rows and project the others, at cost at most $n+n j+(m-j)j<=n r-r^2 slash 4+n$ bits. Since $n=o(r^2)$ this proves the tail assertion. For the sampling law, the successful copy prescriptions recover their partitions uniquely at full rank. Their failures, overlaps, the smaller orientation on proper rectangles and all other contributions have relative weight $O(exp(-c r))$ by @wide-transition. On squares the two copy counts are equal. This proves @proportional-count for $r>=sqrt(n) u^2$. #h(1fr)$square$

= From complete tables to labelled matrices <bridge>

We finish @proportional-count at smaller ranks for $k>=L n slash u$. The difficulty is already present at $r=floor(sqrt(n))$. A constant loss in the product of the type counts saves order $n$ bits. Simply listing the complete tables in @table-code can cost order $n log n$. Instead we describe two sets of possible lines and specify the labelled lines in them. Some entries needed to reconstruct the table will come from the lines themselves.

== Two sets of possible lines <pools>

Put $u=log_2 n$. For the two-set description and grouped count a short description uses $u^(O(1))$ bits. A short rational has numerator and denominator of this length. We assume
$ n^(1 slash 3) slash 2 <= r <= sqrt(n) u^2. $
Complete a rank-$r$ sign matrix as in @complete-templates. In a rank factorization write $X,Y$ for the two spanning sets in dual real spaces of dimension $r$, taking *both* orientations. Thus $X$ consists of all $x$ giving signs against every $y in Y$, and conversely.

#lemma[
  Suppose $abs(X) abs(Y)>=2^(r-u^6)$. The original labelled matrix admits a description consisting of
  + at most $r u^(O(1))$ bits specifying two finite sets and a reconstruction rule,
  + one element per row from the first set, and one per column from the second.

  The sizes of the two sets are at most $(1+n^(-2)) abs(X)$ and $(1+n^(-2)) abs(Y)$ respectively.
] <pool-bound>

*Finding two large subsets.* We first obtain $X_0,Y_0$ with constant pairing and
$ log_2 abs(X_0)+log_2 abs(Y_0)>=r-O(u^6). $

On any nonempty subset of either side with linear span of dimension $a$ and size $2^(a-e)$, project onto $a$ independent coordinates supplied by the opposite side. Every opposite line gives a linear form on these coordinates. A largest list having two disjoint column bases has length at most $5e$ by @two-bases. Hence every form is in a fixed space of dimension at most $15e$ plus a multiple of one coordinate. The fixed space is spanned by forms giving signs, including the coordinates used in the two bases.

Put $m_X=log_2 abs(X)$ and similarly for $Y$. Among nonempty $Z subset.eq X$ minimize
$ d=max(m_X-log_2 abs(Z), a-log_2 abs(Z)), quad a=dim "span"(Z). $
Apply the observation to $Z$. Keep a largest class $Y_1$ using the same single coordinate. It has size at least $abs(Y) slash r$, and its span has dimension $b<=r-a+15d+1$ by restriction to the span of $Z$. Thus $b-log_2 abs(Y_1)=O(d+u^6)$. Grouping $X$ by the single coordinate on $Y_1$ in a second application gives $X_1 subset.eq X$ of size at least $abs(X) slash r$ whose pairing with $Y_1$ has rank $j=O(d+u^6)$.

A rank-$j$ sign matrix has a constant rectangle retaining a fraction $2^(-O(sqrt(j) log(2j)))$ of its entries. We give the short argument below. Apply this to get $X_0,Y_0$. The span of $X_0$ annihilates the differences of $Y_0$, so its dimension is at most $r-log_2 abs(Y_0)$ by affine projection. Minimality gives
$ d<=O(u^6+sqrt(d+u^6) u), $
hence $d=O(u^6)$, as required.

*Constant rectangle.* We recall the random hyperplane argument of Rothvoß #cited("Rot")[§3] for Lovett’s bound #cited("Lov")[preprint, §§3–4]. Factor a sign matrix by vectors $p_i,q_j$ in dimension $s$ equal to its rank. Maximize the determinant of a convex combination $M$ of $q_j q_j^top$. The maximum is positive since the vectors span. Differentiating towards each summand gives $q_j^top M^(-1) q_j<=s$. Also $p_i^top M p_i=1$. Use $M^(1 slash 2) p_i$ and $M^(-1 slash 2) q_j slash sqrt(s)$, padding the latter to unit length in an extra coordinate. Two such vectors have inner product $plus.minus 1 slash sqrt(s)$. A random central halfspace contains both with probability
$ p_±=1 slash 4 ± arcsin(1 slash sqrt(s)) slash (2pi) $
by the angle in their plane. Assume at least half the entries positive. Retain the vectors lying in each of $l=O(sqrt(s) log(2s))$ independent such halfspaces, taking $(p_- slash p_+)^l<=1 slash (16s)$. The expected number of positives retained minus $8s$ times the number of negatives is at least $p_+^l slash 4$ times the original area. For a rectangle attaining this bound discard rows with at least a fraction $1 slash (2s)$ negative. At least half the rows remain. On at least half the columns a basis of these rows is all positive. Every remaining row is constant there and must be positive.

*Single coordinates on two subsets.* Apply the initial observation to $X_0$, for which $e=O(u^6)$ by projection and orthogonality. Fix the signs on the generators of the fixed space to their most frequent joint values. Do the same independently on $Y_0$. The resulting subsets $X_*,Y_*$ still have product at least $2^(r-O(u^6))$. On $X_*$ each opposite line is constant or a signed coordinate, since it is affine in one sign.

Let $D,E$ be the spans of differences in $X_*,Y_*$ respectively, with dimensions $a,b$. They are orthogonal and $c=r-a-b=O(u^6)$. Choose observed columns $y_1,dots,y_a$ restricting to a basis on $D$, and observed rows $x_1,dots,x_b$ similarly on $E$. This is possible since the original matrix has rank $r$. Write $lambda_y,mu_x$ for the column vectors of coefficients in these respective bases. Each list of possible coefficient vectors is contained in the union of zero, the signed unit vectors and at most $O(u^6)$ further vectors. Indeed on $X_*$ there were at most $dim "span"(X_0)<=a+O(u^6)$ coordinate directions up to sign, and similarly on $Y_*$.

*Short coefficients.* Every entry of the further vectors is a short rational. For $lambda=lambda_y$, on at least $2^(a-O(u^6))$ affinely spanning inputs $S=(x dot y_j)_(j<=a)$ with $x in X_*$ we have $lambda^top S+"const"=±1$. Take a maximal sublist of its coefficients admitting no nonzero relation with coefficients in $lr({0,±1})$. If its length is $h$, the sums over those $h$ signs are distinct. Fixing all other signs leaves at most two possibilities, so $h=O(u^6)$. Each coefficient is a ternary combination of this list by maximality. Substitute these expressions and solve for the $h$ numbers and the constant. The system has full column rank by affine spanning and the identity rows on the list. Its entries are integers of size at most $a+1$, giving the claim by determinants. All coefficients on both sides therefore have a common short denominator, by multiplying denominators for the short lists of generators.

*Coordinates for reconstruction.* Put
$ x'=x-sum_i mu_(x,i) x_i, quad y'=y-sum_j lambda_(y,j) y_j. $
These vectors belong to $E^perp,D^perp$ respectively. Their pairing has kernels $D,E$ on the two spaces, and rank $c$. The corrected observed vectors span the two spaces, since correction is a projection and the observed lines span at rank $r$. Choose $c$ on each side forming bases modulo the kernels, with pairing matrix $G$. Write $v_x$ for the $c$ pairings of $x'$ with the second basis, $w_y$ for those of the first with $y'$, as column vectors. Put
$ S_x=(x dot y_j)_j, quad T_y=(x_i dot y)_i, quad A=(x_i dot y_j)_(i j). $
Then
$ x dot y = lambda_y^top S_x+mu_x^top T_y-mu_x^top A lambda_y+v_x^top G^(-1) w_y. $
Omit the last term at $c=0$. The entries of $G,G^(-1),v_x,w_y$ are short rationals by expansion in signs with the common denominator above and inversion in dimension $c$.

The coordinates $(mu_x,v_x,S_x)$ give a linear isomorphism on the ambient space. Indeed zero in the first two puts $x$ in $D$, where the last coordinates distinguish vectors. Likewise use $(lambda_y,w_y,T_y)$ on the other side. Take the chosen observed rows and columns with their actual signs. Store the lists of possible coefficient vectors (using just indices for unit vectors), $G$ and the ordered positions of these lines in $r u^(O(1))$ bits. Crucially $A$ comes from the words $S_(x_i)$ of the chosen rows and costs no further bits.

*Keeping few tests.* For each fixed $mu=mu_x$, allow all short vectors $v$ up to a common polynomial bit bound as above, and all sign words $S$ of length $a$. The exact tests indexed by $y in Y$ are
$ (lambda_y^top S + f_y (v))^2=1, quad
 f_y (v)=mu^top T_y-mu^top A lambda_y+v^top G^(-1) w_y. $
The affine functions have short coefficients. By completeness and the isomorphism, taking the union of the passing triples over $mu$ gives exactly the row set.

Group the tests by $lambda_y$ up to sign, reversing the whole form if needed. For each group that we keep, choose a basis from the test polynomials after subtracting one and store its numerical coefficients including the contributions from $A$, treating $lambda_y^top S$ as a single variable along with $v$. This takes a short description since the degree is two in $c+1$ variables. Keep every group except possibly the signed unit vectors. For the unit vector groups we use the following selection.

Choose a basis from among the affine functions $f_y$ in the remaining unit groups and keep all groups it meets. Remove those groups and repeat for $N$ rounds, with $N$ a sufficiently large fixed power of $ceil(u)$. This keeps at most $(c+1)N$ unit groups. If some omitted test fails on a word passing the retained tests, then its $f_y (v)$ is nonzero. In each round some basis member must therefore be nonzero at $v$. Each such member forces at most one value of the corresponding sign $S_j$, since adding a nonzero shift cannot preserve both signs. The rounds use disjoint coordinates. For fixed $mu,v$ this leaves at most $2^(a-N)$ spurious words, since the coordinates forced depend only on $mu,v$. There are at most $2^(u^(O(1)))$ choices of $mu,v$ with exponent independent of $N$. Choose $N$ to absorb these and the $O(u^6)$ loss in $abs(X)>=abs(X_*)>=2^(a-O(u^6))$, leaving at most $n^(-2) abs(X)$ extra words.

This costs a short description per $mu$, hence $r u^(O(1))$ bits in all. Repeat for columns. The stored tests define both sets before we read any words, even though the full matrix $A$ is supplied only by the words. This proves @pool-bound. #h(1fr)$square$

== Counting the remaining matrices <bridge-count>

Take $g<xi n$ and $n^(1 slash 3) slash 2<=r<=sqrt(n) u^2$. In particular $m tilde.op n$. At exact rank $r$ we bound the part outside the six prescriptions by $O(exp(-c r) J_*)$. Write $a>=b$ for the two completed type counts, now up to sign, and $U=2^(r-1)$. We need only $b>r$. By occupancy in @crossover,
$ F tilde.op frac(r^m U^n,2^r r!), quad
 frac(J_*,F) tilde.op 4 n r 2^(-r-g) (1-1 slash r)^m = 2^(-o(n)). $

*Products at most $3(r+1) U slash 4$.* If $4a b<2^(r-u^6)$ sum over the $2^(O(r^2 u))$ tables in @table-code, each contributing at most $a^n b^m$. The loss of at least $m u^6$ bits from $r^m U^n$ absorbs $O(r^2 u)=O(n u^5)$. Otherwise @pool-bound bounds the normalized count by
$ 2^(r u^(O(1))) (1+n^(-2))^(m+n) (3(r+1) U slash 4)^m U^g = 2^(-Omega(n)) F, $
since $r u^(O(1))=o(n)$. Here division by $2^(m+n)$ removes the two signs included in each set.

*Larger products.* By @group-lemma there are $q$ groups and $z=r-q>=1$ extra signs. Let $t$ count groups fixing at least one sign. With $C=2^(q-1)$,
$ b<=(q-t slash 2)2^z, quad a<=C+z 2^t, quad 2t<q-3, quad q>=2r slash 3. $
Indeed $4b>3(q+1)2^z$ gives the third bound, and the last follows from @groups. The number of tables at fixed $z,t$ is at most $binom(q,t)2^(z t)$ per orientation.

Each of the $z$ extra signs must be read by at least one exceptional line, by rank. For $z=1$ an uncovered matrix must use at least two exceptional lines counted with multiplicity. A single one would leave exactly $r-1$ independent types on the opposite side after deletion, giving $J_*$ or its transpose. Mark $p=max(z,2)$ occurrences. For $z>=2$ mark one for each sign in index order. For $z=1$ mark an ordered pair of distinct positions, allowing repeated types. Each mark has at most $2^t$ choices of type.

There are at least $2^q (q-t)!$ descriptions of each labelled matrix in a fixed table. Permute the groups fixing no signs and independently reverse each group's columns, multiplying all varying signs in that group by the same reversal. On ordinary rows change the corresponding group signs and on exceptional rows change the constants in groups fixing the sign they read. Adjust line orientations throughout. An absent group would leave at most $q-1$ group indicators and $z$ extra coordinates, contradicting rank. The action is therefore free since both group labels and column signs are recorded.

Thus at fixed $z,t$ the normalized count, allowing both placements, is at most the maximum over the tables of
$ 2 binom(q,t) 2^(z t) frac(n^p 2^(t p) a^(n-p) b^m, 2^q (q-t)!). $
Here we used $a>=b$ even when the side with $a$ types has fewer positions. Use $(a slash C)^n<=1+o(1)$, $r! slash (q-t)!<=r^(z+t)$ and $C 2^z=U$. Then the base-two logarithm relative to $J_*$ is at most
$ r-p(q-1-2t) + O((z+t) u) + m log_2 frac(q-t slash 2,r-1) . $
We dropped the nonpositive term $-(z-1)g$. Since $z>=1$,
$ m log_2 frac(q-t slash 2,r-1)
  <= -frac(m (z+t-1),2(r-1) log 2). $
For $z+t>=2$ this absorbs $O((z+t)u)$ since $m slash r$ grows faster than $u$. At $z+t=1$ the latter cost is only $O(u)$. If $z+t>=r slash 32$, the logarithm saves order $m$ and $q-1-2t>0$. Otherwise $q-1-2t>=15r slash 16-1$ and $p>=2$, saving at least $7r slash 8-2$ bits before the error term. Summing over at most $r^2$ pairs proves the bound.

*Adding the prescriptions.* The successes and overlaps of @proportional-finish apply unchanged since $n-r>=xi n$, $r>=n^(1 slash 3) slash 2$ and $n log n=o(r(n-r))$. Here $H slash F=2^(-Omega(n))$, and the transposed corrections on proper rectangles are negligible by occupancy. Retain both copy terms. For $r>=n^(1 slash 3)$ sum down to $r slash 2$ as there. At ranks $j<r slash 2$, choosing spanning rows and projecting costs at most $n+2n j$ bits before normalization, at most $n r$ by integrality. This suffices since $2^(m+n) F>=2^(n r+Omega(n log n))$. For $r>=n^(1 slash 3)$ and $g>=xi n$ use @wide-second. The same Stirling ratio bound as in @proportional-finish makes the transposed prescriptions negligible since $g r$ dominates $g log n+n slash r$.

Finally take $2u<=r<n^(1 slash 3)$ and $k>=L n slash u$. Now @second-count applies. With $h=r-1$, $B=2^(r-2)$ and either placement $x,y$, the ratio of its opposite-pair term to the exceptional-column term is
$ frac(J(x,y),J_*(x,y)) =
 frac((2h)! S(x,2h),2^x h! S(x,h))
 frac((B+1)^y-B^y,y B^(y-1)). $
The first factor is $1+O(exp(-c m slash r))$ by occupancy and the second is $1+O(n slash B)=1+O(exp(-c r))$. This gives the same six counts. In all the added ranges @wide-transition and occupancy give $(H+J_*) slash F=O(exp(-c r))$ and $F^top slash F=O(exp(-c r))$ for $g>=1$, even when $r$ is only logarithmic.

*Sampling.* Put $Q=F+F^top$. Subtraction of the count with both type counts above $r$ from the exact count leaves $Q+O(exp(-c r) R)$ distinct copy matrices of rank $r$, in the same normalization. Keep one successful prescription per such matrix. This discards at most $O(exp(-c r) R)$ prescription mass, including failures and repeats. The uniform law on the retained prescriptions gives the uniform law on these matrices, whose complement under either rank conditioning has mass $O(R slash Q)$. The uniform choice among all prescriptions uses equal orientation weights on squares. On proper rectangles the transposed weight is $O(exp(-c r))$. This proves the sampling assertion. #h(1fr)$square$

= Copies at small deficiency <few-proof>

We prove @few-count. Reduction modulo three keeps the two signs distinct. It also gives a simple alternative for a system of short relations. Either each pivot is a signed copy, or the system loses a fixed fraction of its mass on every trial. We first bound the cost of the remaining rank loss when all short relations have been used.

== Several normals on a rectangle <few-normals>

Fix $0<epsilon<=1 slash 32$. Take $W=C_* k$ with a sufficiently large integer $C_*$, and $1<=k<=c n$ with $c>0$ sufficiently small, in that order. We take $C_*>=2$ and $W<=n slash 4$. All bounds are uniform as $c$ decreases. Call a nonzero kernel vector modulo three _short_ if its weight is at most $W$. Take
$ n slash 2<=N<=n, quad 1<=d<=k, quad 0<=u<=2d. $
For an $(N+u) times N$ matrix $Y$ of independent fair signs, even with arbitrary fixed integer translates of its entries,
$ pr(rk Y<=N-d, " no short right relation") <= 2^(-(1-4epsilon)N(d+u)). $

*Changing the prime.* Use @lifting with $D=bb(Z) slash 3^J bb(Z)$,
$ J=floor(frac((1-epsilon)N,d log_2 3)), quad U=D^d. $
The construction works unchanged for an integer rectangle, clearing denominators, dividing out powers of three and normalizing a unit at each step. It gives a graph $V:U->D^N$ annihilated by $Y$, with the identity on $d$ pivots. Every nonzero $V z$ has weight above $W$, since multiplying to order three gives a relation modulo three on at most its support.

Fix the pivots and order the nonpivots by position. As in @crossing, for $P<=U$ take $G="Hom"(P,D)$ of order $g=abs(P)$. A graph on $P$ has fixed pivot maps and $N-d$ arbitrary maps $v_i in G$. Let $pi_*$ be the largest atom of $sum_i x_i v_i$ for fair bits $x_i$, including the pivots. Each row annihilates the graph with probability at most $pi_*$, since a sign is $2x_i-1$ and two is a unit. The largest atom can only increase on restriction to a subgroup.

The proof of @smooth works for groups killed by $3^J$. Use mask rank modulo three in both moments. An invertible minor still gives independent uniform sums, and an $i$-dimensional span contains at most $2^i$ bit masks by projection, as in @rectangles. Thus the same bounds hold for dependent masks.

*Quiet graphs.* Put $L=12$, $m_0=floor(epsilon N slash 8)$ and $h=N-d-m_0$. Call a graph quiet if it satisfies the two conditions of @smoothing, using the first $h$ nonpivots as prefix and
$ cal(L)=P[3^L] without {0}, quad delta=epsilon slash 4, quad H=C d, $
where $P[3^L]$ denotes the elements killed by $3^L$, indexing characters as in @crossing. Use $epsilon slash 4$ also for the second error in @smooth. The first condition uses all positions, including pivots. For the full lift its sum is at most
$ 3^(L d) cos(pi slash 3^L)^W <= epsilon slash 4 $
for $C_*$ large. Quietness persists on restriction.

Among graphs on each $P$ the fraction quiet with $g pi_*>b=1+epsilon slash 2$ is at most $2^(-20N d)$. Indeed take $A=C d$, $a=m_0$ and $s=floor(m_0 slash 2)$ in @smooth. We have $h-a>=log_2 g+s$ and
$ 2^(s-m_0)(2^(C d)+1+3^(L d))<=epsilon slash 8 $
for small enough $c$. Both $s$ and $h-log_2 g$ exceed $epsilon N slash 32$, and $a slash h>=epsilon slash 16$. Thus a sufficiently large $C=C(epsilon)$ gives the fraction claimed, taking $c$ small after $C$. If an annihilated quiet graph exceeds this threshold, follow its restrictions from the trivial subgroup in index-three steps. The first crossing has $b<g pi_*<=3b$. There are at most $abs(U)^d<=2^(N d)$ subgroups by generation. For each the cost of such a crossing with annihilation is at most
$ g^(N-d) 2^(-20N d) (3b slash g)^(N+u) <= 2^(-16N d). $

*Deficient directions.* Take $c$ small enough that $J>=L$. Outside the crossing event, take $P$ maximal with quiet restriction containing $U[3^L]$, which itself is quiet. As in @crossing the $3^d$ points killed by three force $d$ cyclic factors, and the $3^(L d)$ killed by $3^L$ force their lengths to be at least $L$. For each possible $P$ fix cyclic generators $u_j$ of orders $3^(r_j)$, $L<=r_j<=J$. Let $I={j:r_j<J}$, $l=abs(I)$. For each $j in I$ take $y_j in U$ with $3y_j=u_j$, possible since $r_j<J$. As $u_j in.not 3P$, adjoining $y_j$ triples $P$. Some $w_j$ in the extension fails the prefix test, so
$ z_j=3w_j in plus.minus u_j+3P. $
For fixed such $z_j$, at each nonpivot the evaluations $v_i (z_j)$ in a uniform graph are conditionally independent on shifted grids of $3^L$ points as in @price. Indeed after conditioning modulo maps into $D[3^L]$, the selected coefficient minor is diagonal with unit entries modulo three.

For $x in D$ write $theta(x)$ for the distance of $x slash 3^J$ to an integer. Then
$ abs(cos(pi theta(y)))^T <= cos(pi theta(3y) slash 3)^T. $
The right side as a function of $3y$ averages at most $2 dot 3^(-L)$ on any shifted grid for a fixed large $T$. All but at most one grid point have distance at least $3^(-L) slash 2$. Now $V(w_j)$ gives a prefix product above $2^(-C d)$ and tripling each argument gives the evaluations at $z_j$. Thus for fixed projected witnesses the graph fraction is at most
$ (2^(T C d)(2 dot 3^(-L))^h)^l <= 2^(-10N l) $
by Markov's inequality over the prefix, using $T C d<=N$ and $h>=3N slash 4$. This count imposes no other tests.

Write $g=3^(J d-Delta)$, so $Delta<=J l$. As in @summing there are at most $(J+1)^d 2^(N l)$ subgroups for this $l$, by specifying the quotient type and generator images. The projected witnesses have at most $g^l<=2^(N l)$ choices. The graph count times annihilation cost before the witness saving is bounded by
$ g^(N-d)(b slash g)^(N+u) <= b^(N+u) 3^(-J d(d+u)) 2^(3N l). $
The witness saving pays all three losses even after summing in $l$. Summing and allowing pivot choices gives at most
$ N^d (2^(-15N d)+2(J+1)^d b^(N+u) 3^(-J d(d+u))). $
This proves the estimate since $J d log_2 3>=(1-2epsilon)N$, $log_2 b<=epsilon$ and $d log N=o(N d)$.

=== A sharper bound at fixed depth <order-normals>

Keep $d,u,N$ as in @few-normals. We need two variants, first for one missing dimension and later for @orders. Fix $R>=2$ and allow $0<=u<=R d$. The translates may be rational with denominator prime to three. Clear a common denominator in constructing the lift, then cancel that unit in each test. The sign probabilities are unchanged and the atom bound is uniform in the target.

+ The estimate with fixed $epsilon$ holds as stated for the larger range of $u$, with constants depending on $R$. We may take any short weight cutoff $W>=C_* d$.
+ For $d$ bounded we can take $W>=C_0 ceil(log_2 n)$ and obtain
  #eq[$ 2^(-N(d+u)+O(sqrt(N))) $] <few-tight>
  for the upper bound, with $C_0$ sufficiently large depending on $R$ and the bound on $d$.

Here are the parameter details. Increase $L$ to $ceil(R)+12$ and fix the grid exponent $T>=1$ accordingly. For fixed $epsilon$, increase $C$ in the proof of @few-normals to give a quiet exceptional fraction at most $2^(-(R+20)N d)$. Indeed both negative exponents in @smooth grow at least as a constant times $C N d$ before losses $O(N)$ for fixed $epsilon$, taking $d slash N$ sufficiently small after $C$. Require also $u<=N slash 4$, $J>=L$ and $T C d<=N$. At the first crossing $(3b)^(N+u)<=2^(3N)$. Summing over at most $2^(N d)$ subgroups gives $2^(-(R+16) N d)$ as an upper bound before the pivot choices. For each deficient direction the grid test saves at least
$ h' (L log_2 3-1)-N >= (R+8)N $
bits where $h'>=3N slash 4$ is the prefix length. The loss from shortening a cyclic factor is at most $J(d+u) log_2 3<=(1+R)N$ bits. The count of subgroups and projected witnesses costs another $2N$ bits per direction apart from the common factor $(J+1)^d$. This proves the first variant by the same summation.

For the second take $epsilon=M slash sqrt(N)$ with $M$ a sufficiently large constant. The low-order character sum is at most $epsilon slash 4$ for $C_0$ large. Keep $m_0=floor(epsilon N slash 8)$ and use in @smooth, with both tolerances $epsilon slash 4$,
$ a=m_0, quad s=floor(m_0 slash 2), quad A=m_0 slash 4, quad H=N slash (2T). $
Use this $H$ also for the prefix test in the deficient directions. Here $h'-log_2 g>=epsilon N-d-m_0$, and $m_0-s-A$ grows at least as a constant times $sqrt(N)$. Dividing $A floor(h'-log_2 g)$ and $2H a s slash h'$ by $N$ gives lower limits at least $7M^2 slash 256$ and $M^2 slash (128T)$. The loss $O(s log(1 slash epsilon))$ is $o(N)$. Thus we obtain the same quiet exceptional fraction by increasing $M$, while $T H<=N$ in the grid test. Finally $J d log_2 3=N-O(sqrt(N))$ and $N log(1+epsilon)=O(sqrt(N))$, giving @few-tight.

*One normal.* We will need one more conclusion _before_ summing full quiet graphs. Take $R=2,d=1,u=0$ in the second variant. Except with probability at most $2^(-3N)$, every primitive integer right normal $v$ with more than $W$ nonzero coordinates modulo three satisfies
#eq[$ sup_z pr(sum_i v_i Y_i=z) <= 2^(-N+O(sqrt(N))) $] <normal-price>
for independent fair signs $Y_i$.

Indeed reduce $v$ modulo $3^J$ and normalize a unit pivot. The weight bound gives the low-order test for this graph. A first crossing costs at most $2^(-18N)$ before pivot choices. On a proper maximal quiet subgroup the one deficient direction saves $10N$ bits, against at most $3N$ for shortening and $2N$ for subgroup and witness choices, apart from polynomial factors and $b^N=2^(O(sqrt(N)))$. On every remaining graph the maximum atom modulo $3^J$ is at most $b slash 3^J$. This bounds each exact sign atom since two is a unit.

=== Exposing short relations <long-elimination>

Fix a positive integer $h$. Let $1<=u<=h$ and $q=u+1$. Choose $D$ large enough that $2^(-z)binom(z,floor(z slash 2))<=2^(-h-1)$ for all $z>D$. For at most $N-u$ independent fair sign rows of length $N$, the chance of dependence over the reals with no dependence on at most $D$ rows is at most
#eq[$ 2^(-q N+O(sqrt(N))). $] <long-row>

Put $w=C_0 ceil(log_2 N)$ as in @few-tight. First count minimal real dependences on $z$ rows with $D<z<=u w$. List their positions and a nonsingular $(z-1)$-minor with its entries and the dependent row there. This determines the relation at cost $O(log^2 N)$ bits. After orienting coefficients positively, the solutions on signs form an antichain. The maximal chain bound in @complete-templates gives success probability at most $2^(-q)$ on each other column.

Otherwise pad to $N-u$ rows preserving absence of real dependences through $u w$. At a first failure the new row lies in the span of fewer than $u w$ previous ones, with conditional probability at most $2^(-N+O(log^2 N))$ even after summing over their positions and the padding steps, by projection. It suffices to bound the padded event.

We now expose up to $q$ short modular relations successively. After deleting $z$ rows and $z$ columns the residual array must still have dependent rows. Its entries are fresh signs with fixed translates of denominator prime to three. If there is no modular row relation on at most $w$ positions, apply @few-tight on the transpose with $d=1$ and excess $u$. This gives @long-row since $z=O(log N)$.

For a specified modular relation on $b<=w$ rows pay $2^(-(N-z))$ by matching one entry in each column. If this is the $q$th such payment stop. Otherwise $z+b<=u w$. The selected rows must be independent over the reals, since a dependence lifts with at most the $z$ earlier rows. Expose just these $b$ rows. On them choose a nonsingular column minor of order $b$ minimizing the exponent of three in its determinant, breaking ties by position. Express the other columns on these rows in the chosen basis. By Cramer's rule all coefficients have denominators prime to three. Expose the remaining entries of the chosen columns. Subtract the same combinations from the full columns and delete the $b$ rows and the chosen columns. This leaves independent signs with translates of the same kind.

Indeed the rank drops by exactly $b$. A dependence among residual rows lifts by adding a combination of the deleted rows that cancels the chosen columns, and hence lifts through all previous steps. We used no conditioning on the overall rank or on which relation occurs first. Summing over specified relations and their positions costs $O(log^2 N)$ bits in all. Either @few-tight applies at some stage or the $q$ payments give @long-row.

== Counting systems of short relations <few-systems>

Put $U_0=k log(exp(1)n slash k)$. We may make $U_0 slash n$ uniformly small by decreasing $c$. Consider spans of $l<=k+1$ independent short vectors on $M<=n$ positions. Solve their equations for $l$ pivots, giving forms in $M-l$ free variables. Let $t$ be the largest number of these forms for which two disjoint sets of $t$ coordinates each give an invertible coefficient matrix. With $f=max(1,M-l)$, for each $t$ we have
$ "number of systems" <= f^l exp(O((t+1)U_0)), quad
  "mass on one sign word" <= 2^(-l-t slash 5). $

Indeed the two arguments of @two-bases apply over $bb(F)_3$. The difference law still has three distinct values of masses $1 slash 4,1 slash 2,1 slash 4$, so the chosen $t$ outputs are signs with probability at most $(3 slash 4)^(t slash 2)$. Matching all pivots costs a further $2^(-l)$. Every other form lies in the span of the chosen forms and their $2t$ basis coordinates plus a multiple of one coordinate. This follows by the same two subtractions on the disjoint bases.

Record the pivots, the chosen forms' indices and both bases as sets, at cost $O(U_0)$ bits by the binomial estimate in @short-lists. The single extra positions cost at most $f^l$ choices, using a zero coefficient when unnecessary. Off these and the basis coordinates the forms have rank at most $t$. Their restrictions are spanned by the restrictions of the original short vectors, since elimination only changes the row basis. Record at most $t$ such restricted vectors at $O(U_0)$ bits each by the same binomial bound and the two choices per nonzero entry. The chosen forms are now specified by coefficients in this span and entries on the omitted free positions. Together with the coefficients of the remaining forms this costs $O(k(t+1))$ bits, proving the count.

When $t=0$ each form is zero or a signed coordinate. A zero output rules out the system, and the others give actual signed copies. Thus $k$ independent short row relations on our $m times n$ matrix, outside the copy prescriptions of @wide-count, cost at most
$ (m-k)^k 2^(-n k) exp(-Omega(n)) $
by summing the bounds for $t>=1$. On squares the same holds for columns.

== Deleting pivots and testing two strips <few-strips>

First consider a square of rank at most $n-k$ with both short relation spans of dimensions below $k$. We show for $k>=2$ that this costs at most
$ n^k 2^(-n k) exp(-Omega(n)). $
Fix both spans and their pivots. Transpose if needed so the row and column dimensions $d_1,d_2$ satisfy
$ 1<=a=k-d_1 <= b=k-d_2. $
Delete the pivot rows and columns. Given the remaining entries the specified relations determine the rest modulo three and hence exactly if possible, first the missing columns on retained rows, then the missing rows. The conditional cost is at most
$ 2^(-n(d_1+d_2)+d_1 d_2). $
The remaining matrix has no short relation on either side. For instance a short row relation would extend by zeros since the deleted columns are spanned modulo three by the rest. It would belong to the specified row span but vanish at its pivots, forcing it to be zero.

Keep $n-k+b'$ columns with $b'=min(b,max(a,2))$, retaining a column basis modulo three extended to a real column basis and then filling to the stated size. This is possible since a minor nonsingular modulo three is nonsingular over the reals, and the real rank is at most $n-k$. Both exclusions persist, by spanning on one side and extension by zeros on the other. Put
$ d=ceil(a slash 2), quad N=n-k+d, quad s=a-d, quad t=b'-d. $
Retain an $N$-square of the reduced matrix's real rank by including a maximal nonsingular minor. All these index choices cost $exp(O(U_0))$. The strips of $s$ rows below and $t$ columns beside the square must separately preserve its rank. With the row strip there is no short right relation, with the column strip no short left relation, again by extension by zeros.

For fixed indices, test these necessary conditions on independent remaining entries before charging for reconstruction. Given the square let $f,g$ be the respective strip passing probabilities, both set to zero above rank $N-d$. The strips are conditionally independent. Ignore the corner. Two independent passing row strips give an $(N+2s) times N$ matrix of rank at most $N-d$ without a short right relation. Likewise after transposing for the other strip. Since $0<=s,t<=d$, @few-normals gives
$ bb(E)(f g)<=sqrt(bb(E) f^2 bb(E) g^2)<=2^(-(7 slash 8) N(a+b'-d)). $

Put $D=a+d_2$. Including reconstruction, the saving in bits beyond $n k$ is at least
$ n(d_2+(7 slash 8)(a+b'-d)-a)-O(k D)>=n D slash 6-O(k D). $
Indeed for $a>=2$ use $d<=2a slash 3$. For $a=1$ either $b'=2$ or $d_2=k-1>=1$.

Write $t_1,t_2$ for the two counts of forms in @few-systems. If $t_1<=10D$, then $t_2<=d_2<=D$ and all choices cost at most
$ n^(d_1+d_2) exp(O(D U_0))<=n^k exp(O(D(U_0+log n))). $
This fits the saving for small $c$. If $t_1>10D$, impose only the row system. Its mass bound saves $n(t_1 slash 5-a)>=n t_1 slash 10$ bits beyond $n k$, paying for the factor $exp(O(t_1 U_0))$ besides $n^k$. Summing over the polynomially many parameters proves the claim.

== A common divisor at two positions <few-denominator>

On a square at deficiency one both strips are empty. We will recover two independent tests by leaving out two columns. The number of possible normal directions then depends on a common divisor of two entries of the opposite normal. This is the disk argument of #cited("RG")[proof of Theorem 15]. We give it below with the sign atom @normal-price and an elementary estimate for the common divisor. These suffice for the error in @relative-count.

As in Xie #cited("X")[Lemma 7 and Proposition 2], passing to bits lets us use all prime powers, including powers of two. Here we only need the following two properties of a square $B$ of $d$ independent fair bit rows of length $d$. A row $v$ modulo $Q>=2$ is primitive if its entries generate $bb(Z) slash Q$. Write $P(v)=pr(v X=0 " mod " Q)$ for a fresh bit column $X$.

#lemma(name: "relations on a bit square")[
  There are absolute constants $c,C,J>0$ with the following property. On real invertibility, outside an event of probability $2^(-d+O(log^3 d))$, the following hold for every primitive relation $v B=0$ modulo $Q$.
  + If $Q<=Q_0=2^(c d)$ then
    $ P(v)<=(1+d^(-2)) slash Q, quad sum_i log_2 gcd(v_i,Q)<=C d^(3 slash 2). $
  + If $Q>Q_0$ is prime, fewer than $J$ entries of $v$ vanish modulo $Q$.
] <bit-relations>

*An atom bound at all moduli.* First we need a weaker atom estimate with a smaller exceptional probability. Call $Q$ admissible if no prime dividing $Q$ has a nonzero left relation on $B$ of support at most a fixed $K$. This property passes to divisors. On invertibility every prime above $K^(K slash 2)$ is admissible by Hadamard on a nonzero minor of the selected rows. We claim that for $K$ sufficiently large and some $c_0>0$, except at cost $2^(-4d)$ on invertibility, each primitive relation at an admissible modulus has
$ P=P(v)<=max(2 slash Q,exp(-c_0 d)). $

To see this, take independent $xi_i$ of mass $beta slash 4$ at each sign and otherwise zero, for a small fixed $beta>0$. Write $L=pr(sum_i xi_i v_i=0)$ and $s(h)=sum_i norm(h v_i slash Q)^2$, where the norm is distance to an integer. Fourier inversion gives
$ P<=frac(1,Q) sum_h exp(-2s(h)), quad L>=frac(1,Q) sum_h exp(-2pi^2 beta s(h)). $
Indeed $abs(cos(pi x))<=exp(-2 norm(x)^2)$, and $1-beta sin^2(pi x)>=exp(-2 pi^2 beta norm(x)^2)$ for $beta<=1 slash 2$.

Fix $H=2^10$, take $D$ with $H exp(-D)<1 slash 2$ and set $T=13 H$. If $P>2 slash Q$ and $L<H P$, take $S={h:s(h)<=D}$. With $2pi^2 beta<=1$, the first sum outside $S$ after division by $Q$ contributes at most $exp(-D)L<P slash 2$, so $abs(S)>P Q slash 2>1$. On the sumset $T S$ the triangle inequality gives $s<=T^2 D$. Choose $beta$ small enough that each auxiliary exponential there is at least one half. Then $abs(T S)<=2Q L<4H abs(S)$, so $T S$ is a subgroup. Indeed until stabilization each three additions gain at least $abs(S)$, since for $x in (i+2)S without (i+1)S$ the sets $x+S,i S$ are disjoint in $(i+3)S$ by symmetry.

Averaging $s$ on this subgroup shows that all but at most $K=ceil(2pi^2 T^2 D)$ entries are killed by every member. Each exception contributes at least $1 slash (2pi^2)$ by averaging $1-cos(2pi h v_i slash Q)$. Taking a nonzero member and reducing $v$ modulo a prime dividing its order gives a nonzero relation on at most $K$ positions, contrary to admissibility.

*Encoding a violation.* If there is a violation, choose one with $Q$ minimal among admissible moduli. The auxiliary zero probabilities $L_i$ through position $i$ decrease from one to $L>=H P$ by the nonnegative Fourier factors. Mark $i$ free when $L_i<(1-beta slash 4)L_(i-1)$. Their number $r$ satisfies
$ 1<=r<=tau d, quad tau=c_0 slash (-log(1-beta slash 4)), $
since the first nonzero position is free and $exp(-c_0 d)<L<=(1-beta slash 4)^r$. Elsewhere the preceding auxiliary sum equals $v_i$ with probability
$ frac(L_i-(1-beta slash 2)L_(i-1),beta slash 2)>=L_(i-1) slash 2>=H P slash 2. $

Break ties among minimal violations deterministically. For each proposed free set independently draw a $d times r$ integer matrix $Z$ with identity rows there, using at every other position a fresh auxiliary combination of the preceding rows. For $g$ the free entries of $v$, the probability of $v=g Z^top$ is at least $(H P slash 2)^(d-r)$ by successive conditioning. Weight a successful representation by $(H P slash 2)^(r-d)$, giving weight zero unless this is the chosen violation’s free set and the representation succeeds. On a violation the conditional expectation of the sum of the weights given $B$ is at least one.

Now fix $Z$. Remove a prime factor $p$ with its full power $p^a$ from $Q$, leaving $Q'$. A prime on a row denotes reduction to $Q'$. The reduction is still primitive and $P>exp(-c_0 d)$, so minimality gives
$ P<=P(v')<=2 slash Q', quad Q'<=2 exp(c_0 d), $
allowing $Q'=1$. Choose $r$ columns $I$ of $Z^top B$ minimizing the power of $p$ dividing a nonzero determinant. Full rank ensures existence. By Cramer's rule all other columns are in their span modulo $p^a$, since the denominators after cancellation are prime to $p$. Also $p^a$ divides the determinant by primitivity of $g$ and the adjugate identity. Its absolute value is at most $exp(O(d^2))$, since the sum of absolute values in each column of $Z$ is at most $2^d$ by induction. Thus exposing $I$ leaves $O(d^2)$ candidate prime powers.

For the upper bound enumerate $I,Q'$ before exposing any columns, together with the at most $(Q')^r$ choices of $g'$ with $P(g' Z^top)<=2 slash Q'$. For each choice of $g'$ the tests on $I$ modulo $Q'$ cost at most $(2 slash Q')^r$. For each candidate power coprime to $Q'$ choose, using only the exposed columns, an extension $tilde(g)$ of $g'$ killing these columns with least $P_* = P(tilde(g) Z^top)$, skipping impossible choices and breaking ties deterministically. For fixed exposed data the selected violation can contribute only one weight, regardless of how many extensions there are. Here $P_*>0$ by the zero column. If the witness exists with these data, $tilde(g)$ kills every column of $Z^top B$ by spanning modulo $p^a$ and the common projection modulo $Q'$. The weight is at most $(H P_* slash 2)^(r-d)$. Drop the spanning condition and test only $d-r$ other independent columns, at cost $(H P_* slash 2)^(r-d) P_*^(d-r)= (2 slash H)^(d-r)$ including weight. Altogether the probability is bounded by
$ O(d^2) exp(c_0 d) sum_(r<=tau d) binom(d,r)^2 2^r (2 slash H)^(d-r) <= 2^(-4d), $
for large $d$, choosing $c_0$ so $tau<=1 slash 8$ and $exp(c_0)<=2$. This proves the atom bound.

*Small moduli.* Take $Q_0=2^(c d)$ with $c>0$ sufficiently small that $P<=2 slash Q$ for $Q<=Q_0$ in the preceding bound. First exclude on invertibility every relation over a prime field with support at most $F log d$, where $F$ is a large fixed constant. Hadamard on that support bounds the prime by $exp(O(log d log log d))$. Thus $2^(O(log^3 d))$ choices, each costing at most $2^(-d)$, suffice. All moduli are now admissible.

For each $Q<=Q_0$ and frequency $h$ of order above a large fixed $R$, fewer than
$ Q^d 2^d (1 slash R+2 sqrt(2 sigma))^(d slash 2) $
vectors have $s(h)<sigma d$ for small fixed $sigma>0$. Indeed at least half the entries then lie within $sqrt(2 sigma)$ of zero on the frequency grid. In counting relations keep only vectors with $P<=2 slash Q$, each costing at most $(2 slash Q)^d$ on $B$. Sum over at most $Q_0^2$ choices of $Q,h$. Take $R$ large, $sigma$ small and then $c$ small, giving probability at most $2^(-2d)$ and $Q_0 exp(-2 sigma d)<=d^(-4)$. For orders from two to $R$, reduction modulo a prime dividing the order gives $s(h)>=F log(d) slash R^2$. Choose $F$ so the $O(R^2)$ such frequencies together contribute at most $d^(-3)$ to the unnormalized Fourier sum. This proves the sharper atom bound in @bit-relations.

For a uniform residue $U$ modulo $Q<=Q_0$ we have
$ bb(E) sqrt(gcd(U,Q))<=sum_(a∣Q) a^(-1 slash 2)<=product_(p∣Q) (1-p^(-1 slash 2))^(-1)<=2^(O(sqrt(d))), $
where the product is over primes. For the last inequality order the $O(d)$ distinct primes and bound the sum of their inverse square roots. Apply Markov's inequality to the product over $d$ independent residues. For large $C$ the fraction of vectors failing the logarithmic bound in @bit-relations is at most $2^(-d^(3 slash 2))$. Multiply by $Q^d ((1+d^(-2)) slash Q)^d$ to count relations satisfying the atom bound and sum over $Q$.

*Large primes.* If a relation at $p>Q_0$ vanishes on $J$ positions, omit those rows. On the others choose $d-J$ columns minimizing the exponent of $p$ in a nonzero determinant. Enumerate the two index sets before exposure. The determinant of this square is divisible by $p$, giving only $O(d log d)$ possible primes. On each such square the first atom estimate applies except at cost $2^(-4(d-J))$. All primes above $Q_0$ are admissible there. Thus any one nonzero left relation selected on the square modulo such a prime has atom at most $2 slash Q_0$ for large $d$.

The selected relation has to work on the $J$ other columns, even if the modular kernel has dimension greater than one. Indeed each remaining column is in the span of the exposed columns modulo $p$, by Cramer's rule and the minimum exponent choice. Drop that choice condition before testing the $J$ columns. They cost at most $(2 slash Q_0)^J$ by independence. Taking $c J>3$ absorbs the polynomial choices and proves @bit-relations. #h(1fr)$square$

== Two fresh columns on a singular square <few-one>

#lemma(name: "the square endpoint")[
  Let $M$ be a square of order $n$ with independent fair signs. The probability that $M$ is singular but no signed sum on $2,4,6$ or $8$ rows or columns vanishes is at most $4^(-n) 2^(O(sqrt(n)))$.
] <square-endpoint>

The stronger expansion in #cited("RG")[Theorem 15] keeps the leading coefficient at base $1/4$. We need the bound above. We follow that paper in separating the event on which every cofactor is nonzero and counting possible directions of the shorter normal. Here @normal-price supplies the cost of each fresh test, and @bit-relations controls how many directions we have to test.

*Zero cofactors.* Write $F=4^(-n)2^(O(sqrt(n)))$ for the error allowance, absorbing polynomial factors. If a singular square has a zero cofactor, some row or column deletion leaves rank at most $n-2$. This is immediate below rank $n-1$. At rank $n-1$ the adjugate is a nonzero outer product of the two normals up to scale, so one normal omits a label.

Apply @long-row at $h=u=1,D=8$ to each possible rectangle of $n-1$ rows of length $n$, transposing as needed. The central probabilities at nine and ten are $63 slash 256$ and never increase thereafter. Outside cost $F$ there is a minimal dependence on at most eight labels. List these equations by specifying the labels and the signs on a basis of the restricted columns. There are only polynomially many. Two unequal nonzero coefficient magnitudes give at most one choice in four per independent test. Equal magnitudes give one of the excluded sums.

*The two normals.* Let $cal(Q)$ be the event of rank $n-1$ with every cofactor nonzero. Its primitive integer normals $x,z$, with $x^top M=0$ and $M z=0$, have full support. Outside cost $F$ on this event, each has maximum atom against fresh signs at most
$ rho=2^(-n+O(sqrt(n))). $

Indeed put $w=C_0 ceil(log_2 n)$ as in @few-tight. Any specified nonzero relation modulo three on at most $w$ columns costs $2^(-n)$ or less. Those columns are independent over the reals on $cal(Q)$. Eliminate them by the minimum exponent pivot of @long-elimination, transposed. The remaining square must be singular and has independent signs with fixed translates given the exposed entries. Retain the original cutoff $w$, at least the logarithmic cutoff for the smaller square. Drop the cofactor condition before testing its remaining entries. Another short relation costs at most $2^(-n+O(log^2 n))$ by enumeration, otherwise @few-tight with $d=1,u=0$ costs at most $2^(-n+O(sqrt(n)))$. Sum over $2^(O(log^2 n))$ first prescriptions and transpose. Now @normal-price applies on both sides.

*One row pays for the exceptions.* Delete the last row to get $T$. On $cal(Q)$ the primitive $z$ is determined up to sign by $T$. An exceptional set of such rectangles of probability $b$ contributes at most $rho b$ to the remaining square event. Keep only rectangles passing the atom bound for $z$ and test the last row independently.

Fix distinct column labels $k,l$. Change column signs to make the first row positive, then row signs to make column $l$ positive. Remove the first row and columns $k,l$ of $T$ and apply $s |-> (1-s) slash 2$ to the remaining signs. The result is a square $U$ of order $d=n-2$ of independent fair bits, by conditioning on the normalizing row and column. It is invertible on $cal(Q)$ by subtracting the first row in the cofactor omitting column $k$. By the one-row test we may require @bit-relations on $U^top$ for every $k,l$ in both orientations, at cost
$ O(n^2) rho 2^(-d+O(log^3 d))<=F. $

*Selecting a pair.* Put $q=abs(z_k)<=n^(n slash 2)$ by Hadamard on the maximal minors of $T$. Adjust $z$ by the column signs. The adjusted entries sum to zero. At every divisor $Q>=2$ of $q$, omitting $k,l$ gives a primitive right relation $v$ modulo $Q$ on $U$. Indeed the entry at $l$ is determined modulo $Q$ by the retained ones. The relation holds even at even moduli, since we subtract the first row and divide by two over the integers before reducing.

We claim that for some $j$ distinct from $k,l$ we have
$ g=gcd(q,z_j)<=Q_0. $
For each prime factor above $Q_0$ discard positions divisible by that prime. This discards $O(log n)$ positions by @bit-relations and the bound on $q$. Group the remaining prime factors, with multiplicity, into batches of product at most $Q_0$ by starting a new batch only when necessary. Consecutive products multiply to more than $Q_0$, so there are $O(log n)$ batches. Summing the logarithmic bound of @bit-relations over them gives
$ sum_j log_2 gcd(q,z_j) <= O(n^(3 slash 2) log n) $
on the remaining positions, since the gcd with a product is at most the product of the gcds. The mean is $o(n)$, proving the claim. For $q=1$ any available $j$ works.

*Count before testing.* Orient so $norm(x)_2<=norm(z)_2$, take $k$ maximizing $abs(z_k)$ and take $j$ as above. In the count we sum over fixed orientations and triples $j,k,l$, using the original independent law each time. We keep no conditioning on $T$.

Expose only the block $B$ of the full $M$ omitting columns $j,k$. Its bit interior, formed as for $U$ with reference column $l$, has $d+1$ rows and $d-1$ columns. Let $G(B)$ be the largest $a<=Q_0$ with a primitive right relation on this interior modulo $a$ of zero atom at most $(1+d^(-2)) slash a$, taking one if none. On the retained event $g<=G(B)$. Indeed if $g>1$, drop the zero coordinate $j$ of the relation modulo $g$ on $U$. This preserves primitivity and its atom. The last row satisfies it too because $M z=0$.

For fixed $a>=2$ the existence probability is at most
$ frac(a^(d-1),phi(a)) ((1+d^(-2)) slash a)^(d+1)<=frac(O(1),a^2 phi(a)). $
Test only vectors with the stated atom on the independent bit rows. Each primitive vector gives $phi(a)$ distinct unit multiples, where $phi$ denotes Euler's function. Hence $bb(E) G(B)=O(1)$ since $phi(a)>=sqrt(a slash 2)$ by the product formula.

*A disk in a plane.* Keep $B$ of full column rank. The integer vectors in $ker B^top$ form a lattice of rank two. Let $A_B$ be the least area spanned by two independent lattice vectors. We will put $x$ in the disk
$ norm(x)_2^2<=A_B n G(B). $

Write $M^j$ for the omitted column and let $p$ be its distance from the span of $B$, positive on $cal(Q)$. Choose a lattice vector $y$ with $a=y^top M^j$ least positive. Pairing with $M^j$ has image $a bb(Z)$ and kernel $bb(Z)x$ on the lattice, by primitivity. Thus $x,y$ are a lattice basis. In the plane the projection of $M^j$ has length $p$ and is perpendicular to $x$. Hence the height of $y$ above the line through $x$ is $a slash p$, giving $A_B=norm(x)_2 a slash p$. Pairing $M z=0$ with $y$ gives $z_k∣a z_j$, so $abs(z_k) slash g ∣ a$ and $abs(z_k)<=a g$. Consequently
$ frac(norm(x)_2^2,A_B) <= frac(p norm(x)_2 g,abs(z_k)) <= n G(B), $
using $p<=sqrt(n)$ and the choice of $k$ and orientation.

The disk is determined by $B$ alone. Any two distinct lattice directions in it have angular separation modulo $pi$ at least $1 slash (n G(B))$ by the minimum area. Each line gives at most two primitive candidates. Keep only candidates of sign atom at most $rho$. For each, both fresh columns must pass, independently given $B$. This costs at most
$ O(n rho^2) bb(E) G(B)<=F $
for each fixed triple and orientation, proving @square-endpoint after summation. #h(1fr)$square$

For $k=1$ in @few-strips the two short spans have dimension zero and $W>=8$. Every excluded sum of @square-endpoint would reduce to a short relation modulo three. This proves the required estimate there, with room to spare.

== Padding and the two orientations <few-finish>

On a proper rectangle of rank at most $m-k$, suppose the short row span has dimension below $k$. Here $m>W$, since reduction cannot increase rank, so $m-k>=k$. Pad first to $n-1$ rows. At any padding, including the final step to a square, a short relation involving a new row prescribes that entire row given the others. Even summing over short vectors this costs at most $exp(O(U_0)) 2^(-n)$ conditionally on the original rows. Thus at least half the paddings preserve the row exclusion. Rank loss stays at least $k$.

At $n-1$ rows the event of $k+1$ independent short column relations costs at most
$ n^(k+1) 2^(-(n-1)(k+1)) exp(O(U_0)) $
by @few-systems, summing over $t$. Otherwise the span of short column relations has dimension at most $k$. This span can only shrink on appending a last independent row. If its dimension is $k$, retaining that dimension costs at most one half by testing a single nonzero vector. Hence at least a quarter of the last rows keep both dimensions below $k$, and the square bound applies. Thus we pay at most twice the probability of the $k+1$ column relations at height $n-1$, plus eight times the square bound. Since
$ n^(k+1) slash (m-k)^k <= n (n slash k)^k <= exp(O(U_0)), $
both bounds are at most $(m-k)^k 2^(-n k) exp(-Omega(n))$ for small $c$. The square bound has the same comparison since $n-k>=k$.

Together with @few-systems this bounds everything outside the copy prescriptions in the stated orientations. Their summed probability is $(1+bold(1)_(m=n))C(m,n)$ with $C(m,n)>=(m-k)^k 2^(-n k)$ by assigning the last $k$ rows to the first $m-k$. For each partition the representatives are linearly independent except with probability at most $2^(-n+o(n))$ by @rect for $m-k>=2$, trivially also for $m-k=1$. This gives exact rank and a unique partition. On squares discard also any match up to sign on the other side, costing at most $binom(n,2) 2^(1-(n-k))$ by testing on the representatives. The surviving prescriptions are disjoint and the sampler gives equal mass to every surviving matrix. This proves both probability estimates and the sampling assertion of @few-count. #h(1fr)$square$

= Relative expansions at small deficiency <orders-proof>

We prove @orders first. Fix $h$. We use $O_h$ throughout this proof, also when the subscript is omitted. We can make $B slash n$ as small as needed by decreasing $c_h$ and taking $n$ large.

*Proof plan.* Up to the required error, an array of rank $r-j$ has enough short relations modulo three on one side to determine all but $r-j$ rows or columns. The first step uses the two strips in @few-strips. We then lift the description to short real equations. A single long real relation would pay almost the whole error by itself. This reduces the probability estimate to an incidence calculation among the listed spaces. To evaluate the sum, we show that every listed system has only boundedly many free variables that occur together in complicated ways.

== The error at successive steps <order-route>

Compare all errors with $C(m,n)$. In the lists below the gap $g=n-m$ must be less than $h$ for transposed terms to occur. Each rank drop costs one factor $2^(-n)$ and transposition costs $g$ such factors, up to the counting error. A plane of sign fraction $p$ supplies the further factor $p$ in each column. Thus the test at depth $h$ is on $2^(-j-s)p$, where $j$ is the rank drop and $s$ is zero in the original orientation and $g$ in the other one. The counts of descriptions may change this estimate by $2^(O(B))$. We absorb that factor in the error.

For example, with $h=2$ and one extra column, the original orientation can contribute at $j=0,1$. In the other orientation only $j=0$ survives, with $p>1/2$. At $j=1$ there the factor $2^(-j-s)$ already equals the cutoff. We now justify the count, including the cost of all discarded cases.

== Finding one side with enough short relations <order-strips>

Fix $t=r-j>=1$, $0<=j<h$, and put $K=m-t=k+j$. Call relations modulo three short up to weight
$ W=C_* (K+h+ceil(log_2 n)), $
with $C_*$ large enough for @order-normals with $R=2h$, $epsilon=1 slash (128h)$ and all $d<=2h+1$ in @few-tight. The counts of systems in @few-systems apply up to $K+2h$ pivots with cost $O(B)$ in place of $O(U_0)$ per description, by the same binomial bound. The added $O(log^2 n)$ bits fit in $O(B)$.

At rank at most $t$, except for probability at most
#eq[$ t^K 2^(-n K-h n+O(B)), $] <order-budget>
there are $K$ independent short row relations, or, if $g<h$, there are $K+g$ independent short column relations.

First take $g<=h$ with both short spans below their required dimensions. Let their dimensions be $d_1,d_2$, ordered after possibly transposing so that the remaining excesses satisfy
$ 1<=a=K+alpha-d_1 <= b=K+beta-d_2. $
Here $(alpha,beta)=(0,g)$ or $(g,0)$ and the size after orientation is $(n-beta) times (n-alpha)$. Fix both systems. Delete the pivots, retaining $t+a$ rows and $t+b$ columns. Reconstructing costs
$ (n-alpha)d_1+(n-beta)d_2-d_1 d_2 $
bits of probability. There is no short relation on either side after deletion, by the argument in @few-strips.

Trim to $t+b'$ columns and choose a central square of order $N$ as there, with
$ b'=min(b,a+h), quad d=ceil(b' slash (h+1)), quad N=t+d. $
Indeed $1<=d<=a$ and $a-d,b'-d<=h d$. Retain a modular column basis extended to a real one before filling to size, and keep a maximal nonsingular minor in the central square. Only the retained index sets and square positions need specifying, at cost $O(B)$ bits. Each strip must separately preserve rank and exclude short relations on the opposite side. At fixed positions use the unrestricted sign law to test these conditions. Doubling the strips by Cauchy–Schwarz (allowing width zero) gives excesses $2(a-d),2(b'-d)$ as in @few-strips. By @order-normals this saves at least $(1-4epsilon) N A$ bits, where
$ A=a+b'-d, quad P=d_1+d_2+A-K=alpha+d_2+b'-d. $

The point of this choice is $P>=h$. If we trimmed, $b'-d>=h$. Otherwise
$ P=K+g-d>=K+g-ceil((K+g) slash (h+1))>=h $
since $K+g>=n-r>h$. Also $a<=b'<=2P+1<=3P$ since $d<=ceil(b' slash 2)$. Thus $A<=4P$ and $d_2<=P$. Including reconstruction, the saving beyond $n K$ is at least
$ n(P-4epsilon A)-O(K P). $

Let $v_1,v_2$ be the two parameters counting forms with disjoint bases in @few-systems. For $v_1<=40P$ we have $v_2<=d_2$ and the number of choices is at most $n^K 2^(O(P B))$ since $d_1+d_2<=K+P$. If $P>=h+1$ then $4epsilon A<=P slash (8h)<=(P-h) slash 4$. Thus we can absorb these costs beyond $n^K$ and retain $h n$ bits. If $P=h$, then $d$ is bounded. Use @few-tight on both doubled strips to save $h n-O(B)$ bits instead. If $v_1>40P$, impose only the first system. It saves at least $n(v_1 slash 5-a)-O(K)>=n v_1 slash 10-O(K)$ bits beyond $n K$, paying the $O(v_1 B)$ bits of choices beyond $n^K$ and leaving $h n$. Summations over polynomially many parameters cost $O(log n)$ bits. Here $t>=K$ and $n^K slash t^K<=2^(O(B))$, proving @order-budget.

When $g=h$ even the event of $K+h$ independent short column relations costs at most
$ n^(K+h) 2^(-(n-h)(K+h)+O(B)) $
by summation in @few-systems. This fits @order-budget. Finally take $g>h$ with fewer than $K$ independent short row relations. Then $m>W$ by reduction modulo three, so $t>=K$. Pad to $n-h$ rows. Rank loss stays at least $K$. A short relation involving any new row prescribes that row given the others, so the chance of any such relation conditional on the old rows is at most $2^(-n+O(B))$. Apply the preceding bounds at gap $h$, with rank threshold $n-h-K$ and unchanged $K,W$, using the factor $n^K$ there. At least half the paddings preserve the exclusion, proving the claim also in this case.

== Turning modular relations into real ones <order-long>

Choose $D$ for this $h$ as in @long-elimination. Take exact rank $t=r-j$ in @order-strips. Use an orientation with $l=m+s$ rows, $N=n-s$ columns and at least $a=l-t$ independent short row relations. Put
$ u=h-j-s. $
If $u<=0$, the whole event costs at most $t^a 2^(-N a+O(B))$ by @few-systems. This fits our target whenever $s+j>=h$. From here on the common error allowance is
#eq[$ C(m,n) 2^(-h n+O(B)). $] <order-error>
In fact $t^a 2^(-N a)<=C(m,n) 2^(-(j+s)n+O(B))$ since $S(m,r)>=r^k$, $a=k+j+s$ and $s<h$.

Assume $u>=1$. We may dismiss $a+u$ independent short relations by the same count. Otherwise take the entire short span of dimension $a+b$ with $0<=b<u$. A large parameter $v>=5(h+1)$ in @few-systems gives @order-error at once, since the saving $N v slash 5$ pays also for the choices. For bounded $v$ there are at most $t^a 2^(O(B))$ systems. If no free coordinate remains, the system is impossible on signs.

Fix such a system. Its $t-b$ free rows determine the $a+b$ pivot rows. A short modular relation among the free rows would extend by zeros and vanish on all pivots of the entire span. Thus it is impossible. So a real dependence on at most $D$ of them is impossible too, by reduction of a primitive integral relation, since $W>=D$ eventually. If the free rows are dependent use @long-row and then match the pivots. This is valid since
$ t+1<=N-u $
by $n-r>h$. Otherwise extend the free rows to a real basis using $b$ pivot rows. If another row uses more than $D$ inputs in this basis, the basis and that row give a dependence with no dependence on at most $D$ rows. Apply @long-row to those $t+1$ rows alone, leaving $a-1$ pivots each costing $N$ bits since the free rows are exposed. At fixed positions this costs
$ 2^(-(u+1)N+O(sqrt(N))) 2^(-(a-1)N). $
There are only polynomially many choices of the $b$ rows and the extra row. Both cases fit @order-error.

== Counting real systems <order-real>

We have reached graphs of $a$ real linear forms on $t$ inputs with at most $D$ nonzero coefficients each. Start the count afresh. The coefficients belong to a finite set depending only on $h$, by solving on a nonsingular minor of the input rows used. Let $v$ be the maximum number of forms admitting two disjoint column bases as in @two-bases. The number of systems is at most
#eq[$ t^a 2^(O(B+v log n+a v)). $] <real-cost>
Indeed choose the free rows in $2^(O(B))$ ways, then the $v$ marked positions and their forms in $n^(O(v))$ ways. Every other form uses only indices in the union of the marked supports, of size at most $D v$, and at most one further index. Two further inputs would extend both bases, one input per basis. This gives at most $t (C'(1+v))^D$ choices per remaining form.

Each system defines a $t$-plane $V$. The probability of meeting it on every column is $2^(-N a)p(V)^N$, with $p(V)<=2^(-v slash 5)$ by @two-bases. For $v>=5(h+1)$ this gives @order-error after summing @real-cost. For smaller $v$ discard the systems with $p(V)<=2^(-u)$, again within @order-error.

Conversely every space in @order-test has a presentation in this count on *any* basis of coordinate functions. Its sign vectors span it. Each output equation including its pivot accepts a fraction greater than $2^(-h-1)$ of independent signs. The antichain bound used above gives the support restriction, and @two-bases bounds $v$. Thus at each dimension the list has size at most $t^a 2^(O(B))$. We have proved that at rank $t$ the probability of missing both lists fits @order-error. If $r>h$, all ranks at most $r-h$ together fit it by @few-count at loss $k+h$ and the Stirling ratios in @first-rows.

== Subtracting smaller spans <order-sum>

Let $a(V)$ be the probability that the columns in the chosen orientation span exactly $V$. We show
$ sum_V abs(b(V)-a(V))<= C(m,n) 2^(-h n+O(B)). $

First control overlaps between orientations, which require $g<h$. At most $2^(r^2)$ arrays meet a specified plane on each side by projection on both sets of free coordinates. Sum over the lists and divide by $C(m,n)$. By @real-cost the result is at most
$ 2^(-r(n-r)+O((k+h) log n+B))<=2^(-h n+O(B)). $
Indeed $n-r=k+g>=h+1$. For bounded $k$ the loss apart from $-r(n-r)$ is $O(B)$ and for $k>=4h$ we can use $r>=n slash 2$.

Second, any sign-spanned space $U$ of dimension at least $r-h+1$, listed or not, has at most $2^(O(B))$ listed superspaces on its side. Fix a basis of coordinate functions on $U$. Extend it to one on a superspace $V$ in the list by adding at most $h$ positions. In the graph for $V$ specify the coefficients on the added positions, from the fixed finite set, at cost $O(k+h)$ bits. The coefficients on the original basis are now forced by restriction to $U$.

In $w(V)$ we count every actual span inside $V$. Consider those spans that are missing from the list, first at dimension at least $r-h+1$. If such a span is covered from the opposite side, the array lies in a listed plane on each side. Thus the uncovered estimate and the overlap estimate bound the total by @order-error even after multiplying by the number of superspaces. For dimensions at most $r-h$, test directly on the $r-j$ free rows of $V$ at loss $h-j$, then match the prescribed outputs. By @few-count this costs at most
$ 2^(-N(l-r+j)) 2^(-N(h-j)+O(log n)) $
per plane when $r>h$, and zero otherwise. The list size bound again gives @order-error in total.

Thus replacing $w(V)$ by the sum of $a(U)$ over listed $U subset.eq V$ costs @order-error in aggregate. In @order-weights the errors propagate up chains by at most $h$ steps, with at most $2^(O(B))$ choices per step. This proves the asserted absolute error bound. Summing over dimensions and using the overlap estimate proves the probability formulas in @orders.

*The draw.* In each trial every pair consisting of a chosen plane and an array in it has the same probability by cancellation of $w(V)$. The two restart tests leave one representation of every covered array in the desired event. Hence the total variation error is exactly the uncovered fraction. For the expected number of trials, the sum of the weights for all listed planes is at most
$ (1+bold(1)_(g=0)+exp(-Omega(n))) C(m,n). $
To see this, at fixed $j,s$ the total weight of planes with $2^(-j-s)p(V)<=rho<=1$ is at most $C(m,n) 2^(O(B)) rho^(n-s)$ by @real-cost, since $t^a<=r^k n^(j+s)$ and the orientation change costs $2^(k s)$. A noncopy output has at least two nonzero coefficients and admits at most three of four choices on these inputs. Thus $p<=3/4$ off the copy planes, which pays for $2^(O(B))$ beyond $C(m,n)$ by decreasing $c_h$. For copies, $j+s>=1$ gives another factor at most $2^(-n+O(B))$. The exact copy planes at $j=s=0$ contribute the main term. By @few-count the chance of restarting is exponentially small. We next show how to draw from the lists.

== Computing a fixed number of orders <order-time>

Expanding the recurrence in @order-weights reduces either sum to strict chains
$ V_0 subset.neq dots subset.neq V_d, $
with weight $(-1)^d w(V_0)$ and the dimension test on $V_d$. We have $d<h$. We count these chains in polynomial time for fixed $h$. The point is to group coordinates *before* assigning labels.

*Copies and bases.* Merge equal coordinates up to sign on the largest space, keeping one of each. Proportional coordinates are equal up to sign since the space contains a sign vector. If $q$ distinct coordinates remain, a chain on $q$ labels lifts in $S(l,q)2^(l-q)$ ways, preserving all section sizes. Order the blocks by least member and use independent relative signs for their other members.

Mark a basis of $t=dim V_d$ coordinate functions on the reduced largest space. In these coordinates every other function is a form from @order-real. Mark also an ordered subset $I$ of the basis, of bounded size, as follows.
- Each coordinate form uses at most one basis variable outside $I$.
- Each smaller space, viewed on the $t$ basis coordinates, is defined by equations involving only $I$.

Such $I$ exist. For the first property take the union of the supports of the marked forms in @real-cost. For the second, project a smaller space onto the $t$ coordinates. Its sign fraction cannot decrease since projection is injective here. Choose a basis among these coordinates for the smaller space. Each remaining coordinate gives one equation with bounded support by the same antichain argument. Add all their supports to $I$. For instance the size bound $5(h+1)D+h^2(D+1)$ suffices. Allow every ordered $I$ with the two properties within this bound.

*Finite descriptions.* On $I$ record the nested subspaces, the axes and all other coordinate forms supported there. These choices are bounded in number in terms of $h$ alone, since each subspace there is spanned by sign words. For each other basis variable $x$ record the set of forms
$ f(z)+a x, quad a!=0, $
including $x$ itself, where $z$ are the variables in $I$. Take forms up to sign, choosing the first nonzero coefficient positive in the order of $I$ followed by the outside variable if present. There are only finitely many possible sets, called types here. Record only the multiplicity $m_A$ of each type $A$. There are polynomially many choices of these integers, which sum to $t-abs(I)$. Require $q$ coordinate forms in total.

For each space try all sign assignments on $I$ respecting the recorded conditions. For each such assignment, the other axes independently admit zero, one or two values. Multiply to count words. Test spanning by taking, for each nonempty product, one word and the unit directions of every independently flippable variable on the basis. These span the product by taking differences. Check dimensions, strict inclusions and @order-test. This validates the descriptions without enumerating the full cube.

*Removing the marks.* For a description let $A_*$ be the number of coordinate bases of its reduced top space, and $D_*$ the number of allowed ordered subsets for the particular basis. Besides the lifting factor, give it multiplicity
#eq[$ frac(q! 2^(q-t), A_* D_* product_A m_A !). $] <mark-factor>
Indeed assign labels to the coordinate forms and signs to the nonbasis forms. The basis functions themselves define the positive axes. With the marks fixed, the only redundancy is permuting axes of the same type along with their attached forms. Each attached form identifies its axis by its nonzero coefficient outside $I$. Dividing by $D_*$ removes the second mark for each basis separately, even if the numbers of choices vary. Division by $A_*$ then removes the first mark. These factors can be fractional.

Compute $D_*$ by trying all ordered subsets of bounded size. For $A_*$, every basis must select at least one form for each axis outside $I$, since only that group of forms sees the axis. Thus at most $abs(I)$ groups supply more than one form. Enumerate those groups and their selections and the selections supported on $I$. From every other group take any one form and multiply by the number of choices. It is the only selected form involving that axis, so its choice does not affect independence. Test the resulting sets by ordinary rank. All integer and rational computations have polynomial bit cost for fixed $h$, including summation over polynomially many descriptions.

*Implementation of the draw.* Use chains of length zero with @mark-factor and the lifting factor. Clear denominators of the rational weights before choosing a description. Randomize labels, signs and the partition uniformly. Stirling recursion gives the uniform partition by deciding whether the last element is a singleton. Draw each column by choosing among the products above in proportion to size. To check the other orientation, compute its actual span and choose a coordinate basis. Try all bounded sets $I$ for the first property. If none works, membership is impossible. Otherwise the product count tests membership. Uniform integers up to a given bound can be drawn by rejecting out-of-range bit strings, using the bit length of the bound. This proves the expected time assertion and completes @orders. #h(1fr)$square$

=== Including a cutoff <order-gap>

In each of the product counts, $p$ is a sum of a bounded number of terms that are zero or powers of two with nonpositive integer exponents. In any infinite sequence of such sums we can pass to a subsequence on which every term is nonincreasing. Thus no positive value can be approached strictly from below. This also holds for $2^(-j-s)p$. Discarding values below $lambda$ as after @orders therefore gives a strict gap. In the chain formula, if any member is discarded then the smallest member has one-column mass no greater than its mass. The list bounds and superspace counts lose at most $2^(O(B))$ beyond $C(m,n)$, allowing also for $N=n-s$. Decrease $c_h$ to keep a strict gap after this loss. The same argument bounds missed arrays for the draw. For fixed $lambda$ take a fixed dyadic number strictly between the discarded values and $lambda$, above $2^(-h)$. Testing against it suffices.

== Which spaces survive? <relative-cores>

We include a short derivation of the list in @relative, following #cited("RE")[Theorem B]. Melo and Winter #cited("MW") study the possible sizes of binary cube sections. For the large sizes see Groenland and Johnston #cited("GJ")[Theorems 1 and 9]. To pass from signs to bits, flip coordinates so $V$ contains the all-ones word. Take the half of its sign words ending in one, subtract them from that word and divide by two. Dropping the last coordinate gives precisely the binary section of the $(r-1)$-plane obtained by setting that coordinate to zero. The fraction of the maximum size is unchanged.

Use $r$ independent sign columns in $V$ as witnesses and solve for the other coordinates in terms of $r$ independent ones. Each equation holds on more than a quarter of independent signs including the output. Two unequal nonzero coefficient magnitudes would produce four distinct sums after fixing the other signs. Thus all nonzero coefficients have magnitude one. Parity and the central binomial coefficients allow only one, three, five or seven inputs.

In the core no solved form has just one input. The test on coefficient magnitudes works for every choice of free coordinates. Two forms therefore have the same relative signs on their shared inputs. Otherwise exchanging a shared input with the first output would give a coefficient of magnitude two in the second form. Thus distinct forms have distinct supports.

Take a longest form of length $u>=5$, succeeding with probability at most $5/8$. A second form using at least two fresh inputs succeeds conditionally with probability at most $3/4$, by fixing all but two. This gives less than half jointly. With one fresh input its conditional chance is at most half plus half the indicator that its shared sum vanishes. This vanishing together with first success has probability at most $3/8$. For at least four shared signs use the central atom. For two, cancellation has chance one half and leaves at least three inputs on the first form. Again joint success is at most $1/2$.

For a contained form of length $v<u$, the joint chance is its own success probability times the chance that $u-v$ signs sum to zero or two, by alignment and symmetry. This gives $15/32$ at $(u,v)=(7,3),(7,5)$ and $9/16$ at $(5,3)$. Of the twenty successful words for five positive inputs, each contained triple fails on the two words where it is the majority set. Two triples would leave only sixteen words. With one triple, write $y=x_1+x_2+x_3$, $z=y+x_4+x_5$ after sign changes. These are two fours meeting at $y$.

It remains to consider triples. If each pair shares at most one input, the failure events are pairwise independent by conditioning on that input. Three such triples fail somewhere with probability at least $3/4-3/16>1/2$ by inclusion-exclusion. This leaves at most two, giving the first three nonempty types of core in the table.

Otherwise normalize two forms to $x_1+x_2+x_3$ and $x_1+x_2+x_4$. When $x_1=-x_2$ both succeed. A triple missing either common input still sees three independent signs then and succeeds with probability $3/4$. At $x_1=x_2$ the first two successes together contribute only $1/8$ unconditionally. Hence every form uses both common inputs. By alignment this says exactly that $j$ signed pair sums agree. Cancellation of the first pair suffices and otherwise each other free sign is prescribed. Thus $p=1/2+2^(-j)$.

For one signed sum, choices of signs are taken up to reversal. For two fours the only relations on four coordinates are the two generating lines, since combinations using both have support at least six. The numbers of support pairs are $binom(8,4)/2=35$ and $7 binom(6,3)/2=70$, each allowing $8^2$ orientations. For equal pair sums the proportional classes of columns in an equation matrix recover the matching. Their directions in suitable coordinates are $e_1,dots,e_(j-1),-bold(1)$. A change of basis preserving each direction is scalar, so only simultaneous reversal identifies sign choices. Multiply $(2j)! slash (2^j j!)$ matchings by $2^(2j-1)$ orientations. In all cases the given relations impose no copies. This verifies @lift-mass.

== Proof of the common approximation <relative-proof>

For $n-r>=2$ use @orders with $h=1$. The only possible dimension is $r$. The list comprises exactly the spaces in @relative-mass and the weights need no subtraction. The draw in @relative-count omits the restarts. Each rejected trial has an unlisted smaller span inside the chosen plane or lies in both orientations. The absolute incidence bounds of @order-sum for these two cases give rejection probability $O(E)$.

For a square of deficiency one the possible equations are single signed sums on $2,4,6$ or $8$ coordinates by the coefficient test in @relative-cores. Thus $Z$ sums their probabilities on both sides, counting repeated incidences. By @square-endpoint the missing probability for either event is at most $4^(-n)2^(O(sqrt(n)))$.

Within a prescribed plane, rank failure requires dependence of the $n-1$ free rows. Test first on these rows by @few-count at loss one, then match the last row. This costs $O(n^2 4^(-n))$ per plane. At rank $n-1$ the span in either orientation is unique. A plane on each side allows at most $2^((n-1)^2)$ arrays by projection, so each such overlap costs at most $2 dot 4^(-n)$. There are only polynomially many planes.

Since $C(n,n)=n(n-1)2^(-n)$ at this rank, the total of omissions, failures and repeated incidences divided by $C(n,n)$ is at most $2^(-n+O(sqrt(n)))$. Every incidence has equal weight in the draw. Removing the exceptions leaves the same uniform law for the draw and for either conditioning. This proves @relative-count. #h(1fr)$square$

== The six counts at small deficiency <relative-six>

To complete @proportional-count take $r>=2 log_2 n$ and $k<=c n$. Put $lambda=log_2(4/3)$ and $u=log_2 n$. We compare every error with $H$, which is at most $R$ and satisfies $H slash F>=(3/4)^n$ by @wide-transition.

In @relative-mass the terms with $p>=3/4$ give exactly $F+H$ in normalized units, doubled on squares. All remaining terms have $p<=5/8$. Their total is at most $F 2^(O(B)) (5/8)^n$ by @real-cost and the bounded-$v$ converse in @order-real at $h=1$. That support count uses only $p>1/2$, even at the square endpoint. The estimate @relative-count, including @square-endpoint when $n-r=1$, adds at most $F 2^(-n+O(B))$. Also $J_* slash F<=4n binom(r,2) 2^(k-n)$. Dividing by $H$ gives a common bound
$
  2^(O(B)) (5/6)^n + 2^(-(1-lambda)n+O(B)).
$
Both terms are exponentially small in $n$ for sufficiently small $c$.

*Transposition on proper rectangles.* For $g=n-m>=1$, @proportional-finish and @wide-transition give
$
  F^top slash F &<= (r^2 2^(1-r))^g, \
  H^top slash F^top &<= 4 binom(r+1,4) r 2^(2n slash (r+1)) (3/4)^m, \
  J_*^top slash F^top &<= 4m binom(r,2) 2^(g-r).
$
Thus
$
  log_2 frac(F^top+H^top+J_*^top,H)
  <= lambda n-g(r-1-2 log_2 r) + max(0,g-r) + O(u+n slash r).
$
For $g<=n/2$, $r>=(1/2-c)n$ with $1/2-c>lambda$. The right side is at most $lambda n-r+O(u)$ since $max(0,g-r)<=g$ and $g>=1$. For $g>n/2$ we have $r>=2u$ and $r-1-2 log_2 r>r slash 2$ eventually, so $g r$ dominates $n$. This proves the count in both orientations.

At rank $r$ having at most $r$ types on some side is exactly the union of the two copy prescriptions. The row prescriptions lose a fraction at most $2^(-n+O(sqrt(n)))$ to rank failures by @explicit and never repeat at rank $r$. On squares the same holds on the other side, with overlap at most $binom(n,2) 2^(1-r) F$ by testing on the representatives. On proper rectangles the whole transposed count fits the error. Subtraction gives the assertion with more than $r$ types on both sides. The sampling statement follows from @few-count. This proves the remaining range of @proportional-count. #h(1fr)$square$

== Proof of the sign change <change-proof>

*The two errors.* Take $h=2$ with $lambda=1/2$ in @order-gap. We work in units of $(1+bold(1)_(g=0)) C(m,n) 2^(-n)$, allowing error $O(2^(-eta n))$ in these units and decreasing $eta>0$ when necessary. Beyond the planes counted by $Z$, at dimension $r$ we gain the planes with $p=1/2$ and, if $g=1$, transposed copies. The latter contribute
$ 2^n C(n,m) slash C(m,n)=2^(k+2)(r+R_0) $
by the Stirling recursion. Thus we gain $G$. One dimension lower the only retained planes are copies, contributing $2R_0$ for the tail. All estimates here hold in aggregate by @order-sum. In particular, discarding a smaller plane below the cutoff costs exponentially little even with its multiplicities.

As in #cited("RG")[Corollary 13], we must count how often a copy plane $W$ of dimension $r-1$ occurs in @relative-mass. Orient each block so its coordinates agree on $W$. Adjoining a sign word outside $W$ gives a plane with $p>1/2$ since $W$ already supplies $2^(r-1)$ words. The image of the new word modulo $W$ records one choice for a constant block and $2^b-2$ choices of a nonconstant pattern for each block of size $b$. Two nonzero images span the same line precisely up to simultaneous reversal, by comparing a nonzero difference within one block. Thus the number of extensions is
$ (product_A (2^abs(A)-1)-1) slash 2. $
Every such $W$ occurs. Summing this number over the $2^(k+1)$ signings per partition gives the subtraction $L_0$. Hence the probability coefficient is $G-M_e$. At $r=1$ there is no lower plane and the sums over it are zero.

*Variation distance.* Let $J$ count representations by the oriented planes of @relative-mass. The missing probability $"Pr"(F_e,J=0)$ has coefficient $G$ in the same units. Indeed the lower copy planes are covered, and an exact span of dimension $r$ on a given side cannot have two representations there. The overlap on opposite sides fits the error by @order-sum. The draw has density $J slash Z$ against the original sign law. If $"Pr"(F_e)>=Z$ this dominates the target density wherever $J>=1$, so the variation distance is exactly the missing conditional mass, the best possible with this support. Otherwise we must add
$ (1-"Pr"(F_e) slash Z) "Pr"(J=1 thin | thin F_e) $
to that distance. No higher multiplicity contributes a deficit since $"Pr"(F_e) slash Z->1$. At rank $r$ repeated representations require opposite-side overlap. Lower ranks have exponentially small conditional mass by @few-count and @first-rows. Thus the probability of a single representation given $F_e$ is $1-exp(-Omega(n))$ by @order-sum. Both normalizers divided by $(1+bold(1)_(g=0))C(m,n)$ equal $1+O(exp(-Omega(n)))$. Since the coefficients cost only $2^(O(B))$, decreasing $c$ proves the variation estimate.

=== Counting the dominant half sections <order-half>

Let $U(d,s)$ count cores as in @relative with $p=1/2$, spanning signs, $d$ equations and $s$ coordinates. Then
#eq[$ S D=sum_(d,s) 2^(-d) S(m,r+d) binom(r+d,s) U(d,s). $] <order-D>
This is the same lift as @lift-mass. For the complete table see #cited("RG")[Proposition 12]. We prove the two facts about the list we need, following #cited("RE")[Theorem F]. It is finite, and $s<=2d+3$ except that $U(2,8)=26 thin 880$.

As soon as some of the equations already succeed on half the free cube, every remaining expression must work there for every choice of unused signs. An expression using a fresh variable would then be a copy. Indeed flipping that sign forces its coefficient to have magnitude one and the rest of the expression to vanish on all successful words, which span. Thus only the inputs of the subsystem can occur in the core. A bounded number of inputs bounds the whole core, since all forms are determined by their values on a basis of successful sign words and no form repeats up to sign.

If some choice of free coordinates gives unequal nonzero coefficient magnitudes in an equation, the four sums test of @relative-cores forces that equation alone to attain half. With $v$ terms including its output, every sum on the other $v-2$ terms must take one of four values. Successive flips in the increasing direction give at least $v-1$ values. Hence $v<=5$, so $s<=d+4$.

Otherwise keep the aligned signs of @relative-cores. The possible input counts are still three, five and seven. A seven cannot occur. Alone it exceeds half, and with another form it gives strictly less than half by @relative-cores. With a five, a second form using two fresh inputs gives less than half. A second form with one fresh input forces equality, using six inputs in all. If every other support is contained in the five, then $s<=d+5$ with $d>=2$.

For triples alone a pair always exceeds half. Three whose pairwise intersections have size at most one give less than half. For two sharing two variables we need a third missing one of the common variables, since otherwise equal signed pair sums exceed half. The third forces equality by @relative-cores and the three use at most six inputs. Seven would make the third disjoint from the first two and give $(5/8)(3/4)<1/2$. Thus $s<=d+6$ with $d>=3$.

To reach $s=2d+4$ we are left with a five and a second form using one fresh variable. The two equations equate signed sums on three classes of sizes $2,2,4$, whether the second form has three or five inputs. The classes are the common terms and the two sets of remaining terms including the respective outputs. There are $2 dot 2 dot 6+2 dot 4=32$ successful words on the eight coordinates. The zero sums span five dimensions by differences of balanced words, and common sum two supplies the sixth. The classes are recovered as the proportional columns of the two equations. Only simultaneous reversal is redundant, giving $8! 2^7 slash (2!2!4!2!)=26 thin 880$ spaces. No two coordinates agree up to sign, since a nonzero relation uses at least two whole classes. This proves the claims about @order-D.

=== Locating the change <order-location>

First take $k->infinity$, $k=O(log m)$. For $b<=k+1$ we have
$ frac(m! slash (m-2b)!,2^b b!)<=S(m,m-b)<=frac(m^(2b),2^b b!). $
Use $b$ disjoint pairs below and a forest with $b$ edges connecting the blocks above. The bounds differ by a factor $1+O(k^2 slash m)$. For $S_*$ multiply both bounds by $3^b$, using $2^v-1<=3^(v-1)$ for a block of size $v$. Thus
$ R_0 tilde.op frac(m^2,2(k+1)), quad L_0 tilde.op 3^(k+1) R_0. $
In @order-D, for each fixed $d$, $S(m,r+d) slash S tilde.op (2k slash m^2)^d$. The exceptional core therefore gives
$ D tilde.op frac(2,3) k(k-1)m^4 $
as $26 thin 880 slash 8!=2 slash 3$, while all other terms together cost at most $m^3$ times a fixed polynomial in $k$. Also $T=o(L_0)$. Thus $L_0 slash D tilde.op X$.

Even a near tie can be decided by the exact coefficients. Any nonzero $G-M_e$ has absolute value at least $1 slash (2^k S)=2^(-O(log^2 m))$. At equality return to @orders with $h=2$ before discarding the terms strictly below half. Disjoint signed sums zero on four and six coordinates, together with $k-2$ disjoint copies, give a positive term with $p=15 slash 32$. The balanced signs span each sum-zero plane by differences, and symmetry gives the direct sum. After division by $C(m,n)$ this contributes at least $(15 slash 32)^n 2^(-O(log^2 m))$. All subtractions involving lower copies are already in $L_0$, since every extension of such a copy plane has $p>1/2$. Remaining negative terms can come only from smaller spans. A noncopy one rank lower has $p<=3/4$ and contributes at most $(3/8)^n$ up to the common factor $2^(O(B))$ even after summing multiplicities. The error @order-error at $h=2$ is smaller still since $B=o(n)$. Thus a tie gives a positive remainder.

Finally let $k slash log m->infinity$ and $m<=2r$. In @order-D each ratio $S(m,r+d) slash S$ is at most polynomial in $m$, by successively merging the two smallest blocks. Each merged block has bounded size and can be specified and split again at polynomial cost. On the other hand
$ L_0>=(2^(k+1)-1)R_0, quad R_0>=1 slash ((r-1)2^(2m slash r)) $
by $2^v-1>=2^(v-1)$ and @wide-transition. If $g=1$ we also have $k<=2 c m$ and need a bound beating $T$. Retain only the partitions with $k+1$ doubletons in the numerator of $L_0$. The forest bound above gives
$ L_0 >= (3^(k+1)-1) frac(m^2,2(k+1)) exp(-O(k^2 slash m)). $
For small $c$ this exceeds $2^k$ times any fixed polynomial in $m$ eventually. Hence $M_e$ dominates. Together the two regimes give the claim by passing to subsequences. The optimality statements follow from the variation calculation, since almost all conditional mass has $J=1$. This finishes @change-sign. #h(1fr)$square$

= When a small bias favors a single block <biased-block>

A vanishing bias can make one block of identical rows account for the entire deficiency. We give sufficient conditions. The precise onset remains open here.

Let $m<= (1-epsilon)n$ for fixed $0<epsilon<1$. Give each entry the value $+1$ with probability $p$ and $-1$ with probability $q=1-p$, independently. Put $lambda=log(p slash q)>0$, using natural logarithms.

#block(breakable: false)[
#theorem[
  For $1<=k<m$, $r=m-k$, assume
  $ frac(n lambda,(log n)^2)->infinity, quad frac(n lambda^2,log n)->0, quad k lambda->infinity. $
  Then the probabilities of rank $r$ and of rank at most $r$ both equal
  $ (1+o(1)) binom(m,k+1) (p^(k+1)+q^(k+1))^n. $
  Given either rank condition, the following experiment has total variation error $o(1)$. Choose a uniform set of $k+1$ rows. Fill them with one common word whose entries are independent, taking value $-1$ with probability $1/(1+exp((k+1)lambda))$. Fill the other rows independently with the original law.
] <one-block>
]

For instance take $lambda=n^(-2 slash 3)$. At $(k+1)lambda-log n->x$ finite, the number of negative entries in the common word tends in law to a Poisson variable of mean $exp(-x)$ by the binomial limit. In particular, the chance that the block is entirely positive tends to $exp(-exp(-x))$.

For square sign matrices and fixed $k$, Jain, Sah and Sawhney #cited("JSS")[preprint v1, p. 2, after Conjecture 1.2] suggest that the deficiency usually comes from one block of equal rows or columns up to sign. This holds for fixed unequal weights. For fair signs and $k≥2$, disjoint pairs predominate #cited("RF")[§§13.1 and 22]. The paragraph after #cited("JSS")[Conjecture 1.3, p. 2] allows several groups and leaves sign changes unspecified. For rectangular counts and conditional sampling at fixed $k$ with varying weights, see #cited("RF")[Theorem 21.1 and §21.3]. In @one-block, $k->infinity$ and the repeated rows agree without sign changes.

== A moment and a deletion estimate <tilt-estimates>

Appending rows turns @wide-count into a high moment bound. The bias favors words with few minuses. Deleting those positions limits how many independent such words can occur.

For $r$ draws $X$, possibly dependent, write $V$ for their span and $B$ for its number of sign words, counting both signs. Use subscript zero for fair sampling. Put $K=k+floor(epsilon n slash 2)$ and $L=k+floor(epsilon n slash 4)$.
If $K$ appended rows all land in $V$, the enlarged matrix $Y$ has rank at most $r$. Since $r+K<=(1-epsilon slash 2)n$, @wide-count gives
$ bb(E)_0 B^K <= 2^(n K) pr_0(rk Y<=r)
  <= 2^(K+1) S(r+K,r) <= 2^(K+1+n) r^K, $
where the last bound records each class minimum, giving $S(r+K,r)<=binom(r+K,r) r^K$.

For the likelihood ratio $D$ of $X$ relative to fair sampling, $log norm(D)_s<=s lambda^2 n^2 slash 8$ in the fair norm for $s>=1$. Each factor is $exp(±lambda slash 2) slash cosh(lambda slash 2)$ and $cosh(x)<=exp(x^2 slash 2)$. Hölder with $s=K slash (K-L)=O_epsilon (1)$ gives, since $L>=epsilon n slash 5$ eventually and $lambda^2 n=o(log n)$,
$ (bb(E) B^L)^(1 slash L)<=r 2^((K+1+n) slash K) exp(s lambda^2 n^2 slash (8L))<=n^2. $

Put
$ w=ceil(frac(20,lambda)(log n+n/k)), quad
  h=ceil(frac(512,epsilon)(1+frac(k log n,n))). $
Call a sign word near if it has at most $w$ minuses. Write $d$ for the dimension spanned by near words of $V$. We have $h w slash n=O_epsilon ((log n)^2 slash (n lambda)+1 slash (k lambda))=o(1)$. We claim
$ pr(d>=j) <= 2^(-(1-o(1)) j n) quad (1<=j<=h). $

Take $1<=j<=min(h,r)$ since $d<=r$. Delete the minus positions of $j$ independent near words. All project to the ones vector. Thus $V$ loses at least $j-1$ dimensions and adding the ones row costs no rank. This gives rank at most $r+1-j$ for the augmented matrix after deleting at most $j w$ columns. There are $2^(o(n))$ choices of deleted set. The remaining width $N=n-o(n)$ has $N-r>=epsilon n slash 2$.

At fair sampling, flipping each column independently makes the augmented matrix independent and fair without changing rank. Hence @rect gives the stated bound there. This proves the claim also under the actual law for $j>=epsilon (log_2 n) slash 1000$. Indeed $s=sqrt((log n) slash (n lambda^2))$ tends to infinity and $s lambda^2 n=o(log n)$. By Hölder the probability costs at most the fair probability to power $1-1 slash s$ times $exp(o(n log n))$.

For smaller $j$ work directly with the augmented matrix. Extend the ones row to a row basis. Express each remaining row as a form on that basis. If some form uses more than $n^(1 slash 5)$ random rows, choose the basis and row, fit on independent columns and test the remaining columns. There are fewer than $2^(4n)$ choices including the signs on the fitting minor's output. Each fresh column passes with probability $O(n^(-1 slash 10))$. Indeed, generate each input by a fair sign with probability $2q$ and by a fixed positive sign otherwise. Among $a$ inputs at least $a slash 2$ are fair except for probability at most $2^a (1-2q)^(a slash 2)$. Condition on their locations and apply the two-level chain bound. Thus long forms together cost at most $2^(-epsilon n (log_2 n) slash 30)$ eventually.

Otherwise choose $j$ nonbasis rows. Their labels and short forms cost $o(n)$ bits together, recording each support, invertible sign minor and outputs as in @shared-shift. Only rows actually used in a form need be labelled, and its support avoids the $j$ chosen rows. Given all other rows, the chosen ones are prescribed at cost at most $p^(j N)$. This proves the claim.

The same test gives one more bound. Fix any sign word $y$. The probability that $y in V$ but no row equals $±y$ is at most $2^(o(n))(3 slash 8)^n$. For a minimal relation involving $y$, fit a long form as above, starting the basis with $y$ instead of the ones row. A short relation has at least three terms. At a given coordinate with fixed entry of $y$, its probability for the remaining fair signs is at most $3 slash 8$ by symmetry and the one-level chain bound on all terms. For biased signs the factor is at most $(2p)^(1+n^(1 slash 5))=1+o(1)$.

== Which completions contribute? <bias-completions>

Write $a(y)$ for the number of minuses in a word and $Z$ for the sum of $exp(-lambda a(y))$ over sign words of $V$. Then $k$ new draws land in $V$ with probability $p^(n k) Z^k$. Split $Z=U+W$ into near and other words. We compare $bb(E) Z^k$ with $R=p^n (1+exp(-(k+1)lambda))^n>=2^(-n)$.

*Two or more independent near words.* Since $w<n slash 2$, the near words include at most one from each opposite pair. Thus $U<=2^(d-1)$ when $d>=1$. At $d=0$ we have $U=0$. For $2<=d<h$ the deletion estimate bounds the total contribution to $bb(E) U^k$ by
$ sum_(j=2)^(h-1) 2^((j-1)k-(1-o(1)) j n) <= 2^(-n-Omega_epsilon (n)). $
For $d>=h$, Hölder gives at most $n^(2k) pr(d>=h)^(1-k slash L)<=2^(-3n)$ since $1-k slash L>=epsilon slash 5$ eventually.

*One near word.* For $d=1$ call the unique near word $y$. If some row equals $y$, summing over all choices gives weight at most
$ r sum_y p^n exp(-(k+1)lambda a(y))=r R. $
If a row equals $-y$, the analogous bound is $r q^n (1+exp(-(k-1)lambda))^n$. Its ratio to $r R$ is at most $exp(-n lambda slash 2)$ eventually, since the difference of the two logarithms of the parenthesized factors is at most $2lambda exp(-(k-1)lambda)$. Otherwise use the fixed-word estimate above and sum over $2^(o(n))$ near words. These last two costs are $o(R slash n^2)$.

*Other words.* We have $W<=B exp(-lambda w)$. With $eta=n^(-6)$,
$ (U+W)^k-U^k <= ((1+eta)^k-1) U^k+(1+1/eta)^k W^k $
by convexity. The expectation of the last term is bounded by $((1+n^6)n^2 exp(-lambda w))^k<=exp(-10n)$ by the moment estimate. The remaining error is $O(n^(-5)) bb(E) U^k=o(R slash n^2)$.

At rank at most $r$ some $r$ rows span the whole matrix, padding a basis if necessary. For each such choice the only surviving completions have $d=1$, all $k$ new rows equal to $y$, and one of the $r$ rows equal to $y$. Hence outside the event of $k+1$ equal rows the rank probability is at most
$ binom(m,r) p^(n k) o(R/n^2)=o(binom(m,k+1) (p^(k+1)+q^(k+1))^n). $

Here $p^(n k)R=(p^(k+1)+q^(k+1))^n$ and $binom(m,r) slash binom(m,k+1)=(k+1) slash r<=n$.

Finally, for a given set of $k+1$ rows equality costs exactly $(p^(k+1)+q^(k+1))^n$ and gives the law stated in the theorem. Given their common word the remaining $r-1$ draws extend it to an independent family except for probability at most $n p^(n-r+1)$ by projection, since in a span of dimension $i$ all but $i$ coordinates are forced. On success rank is $r$ and the set is unique. These disjoint successes give the lower bound and have probability $1-o(1)$ under the experiment and either rank conditioning. On them the experiment assigns mass proportional to the original law, as each matrix arises from exactly one set. Thus conditioning further on success gives identical laws. This proves @one-block. #h(1fr)$square$

#verification[
#lean-intro The exception is #comparison("Signs", public: true). Its #release-file("Challenge.lean")[`Challenge.lean`], #release-file("Solution.lean")[`Solution.lean`] and #release-file("comparator.json")[`comparator.json`] are at the root of the #release-file("README.md")[public repository].

*Checked in Lean.* #comparison("Signs", public: true) has two statements. `uniform_square` gives both bounds of @main and a relative error of at most $epsilon$ in the exponent. `rectangular_exact_and_tail` gives the bounds of @rect for signs, for exact rank and for the tail, with the same logarithmic form. In both, the cutoff for $n$ depends on $epsilon$ alone.

#comparison("CorankBits", public: true) has seven statements. They count sign and bit matrices of each size, give the border identity of @border as a construction, count and law, and prove the bounds of @rect for square and rectangular bit matrices. They also give the square bit upper bound with the error in the base, as in Song and Wang #cited("SW")[Theorem 1.1].

#comparison("CorankExplicit", public: true) has three statements giving @quant with its constants for signs and bits, and the order of the error with a numerical constant.

#comparison("CorankLog", public: true) proves @log-rate, the sharper linear cutoff following it and the order of the error with one constant for every $n>=2$. These four comparisons contain fifteen statements.

#comparison("CorankFast") has three statements giving @faster for signs and bits, for exact rank and for the tail. `faster` bounds the relative error by $7 slash u$ under either condition. `uniform_order` and `small_order` give the two orders of error, each with one constant for all $n>=2$ and all $m$ and $k$. The two statements of #comparison("CorankFastLemmas") are @cheap and @overlap-lemma.

#comparison("CorankLow") has two statements giving @second-count. `second_count` has the three counts for signs and the comparison of $R$ with $F_+$, and `fair_bits` transfers the two unrestricted counts to bits with one fewer row and column and rank one less.

The seven statements of #comparison("CorankTransition") cover @crossover. They bound the errors in the four conditional probabilities and give the occupancy bound, the comparison of the two orientations and the limit of the logarithmic ratio. They also show which family predominates on each side of the limiting aspect ratio, give this ratio to four decimals, and bound the effect of one more column.

#comparison("CorankFinite") has six statements on @finite-count. They give the lower bound at each rank and its exactness for $j<=2$, the upper bounds for the tail and at exact rank, the reduction from signs to bits, and the probability of rank at most three for the seven by seven sign square. The exact rank-four formula in that section has a written proof only.

*Complete tables.* The Lean proof of @second-count uses results proved and counted in three comparisons of the binary products paper. In `ProductComplete`, `all_ranks` gives the bound in @table-code for every $r>=1$. `BinaryProducts` gives the product bounds. `ProductSplit` gives the split graph completion for $r>=6$ and the maximality of the full tables. The direct encoding of signs and the single induction in @table-proofs are specific to the paper proof.

*Proved only on paper.* The #link(<minimum>)[minimum in @intro] proved in @explicit and the general smoothing estimate in @smooth have written proofs only. The prescribed-pivot count in @stop-square and the restriction on square exceptions in @square-small have written proofs only. The nine comparisons here omit @wide and its proof in @wide-proof and @proportional-proof, including the uniform copy law, the two corrections to the rank count, the error profile, maximizing rank and sampling results in @profile and the high moment of the span size. In particular @every-rank, the incidence bounds @near-incidence and @balanced-incidence, the entropy estimates used for the latter, the continuation to smaller ranks in @bridge and the small-deficiency count in @few-proof have written proofs only. The same applies to @bit-relations, @square-endpoint, @relative-count, the expansion and algorithm in @orders and the transition in @change-sign. These proofs assume no theorem on approximate duality. The transition in @wide-transition concerns $J_* slash H$ and $C slash A$. The comparison `CorankTransition` treats $J slash H$ in the different range of @second-count. The result for vanishing bias and its sampling law in @biased-block are also proved only on paper.

*The choice of pivot.* For @log-rate Lean can choose the pivot after fixing one prime. A maximal minor modulo that prime is nonsingular over the reals. Extend it to a pivot of full real rank. This pivot still captures the modular rank. The modular Schur formula on the inner minor then recovers each exterior word along the pivot from its projection, while the real Schur formula gives the smaller square of @stop-square. For a prescribed pivot in @large-systems the modular rank can drop, which is why @pivot-differences handles that case separately.

*Other steps.* No comparison here states @incidence, @smooth, @restrict or @scalar. The Lean library has versions of these steps in `FiniteMath/Corank`. In order they are `uniform_incidence` in `Large.lean`, `binary_small_corank` for the special last-block estimate with explicit constants in `Smooth.lean`, `restriction_sum` in `Restrict.lean` and `eventually_binary_real` in `Scalar.lean`.

The Lean project for this paper proves both sides of the equivalence at the end of @main separately. It omits the equivalence itself, the count at rank at most $n slash 2$ in @intro (immediate from @main), the conclusions drawn from other work in @previous except the fair-bit rates, and the second route in @route.

*Differences.* The comparisons express rank probabilities as fractions of all sign or bit matrices, with rank over the reals. The sign counts in @second-count use the normalization of @types. The probability model in `FiniteMath/Corank/FairSigns.lean` uses one independent fair Boolean per cell. `Client.lean` in the same directory connects the two formulations and proves the uniform limit in @main. The formal argument can differ locally. For example, its restriction estimate uses arbitrary complex weights, and the proof of `CorankExplicit` uses other constants in some intermediate steps.

*Computed.* The singularity probability $0.580$ at $n=7$ in @intro comes from an exact count outside these comparisons. The program #release-file("papers/corank/small_ranks.cpp")[`small_ranks.cpp`] counts the bit matrices of order six by rank and applies the border identity of @border. #link("https://oeis.org/A064231")[OEIS A064231] also lists the sign counts at order seven for ranks one through six. #link("https://oeis.org/A064230")[A064230] gives all seven rank counts for $6 times 6$ bit matrices. No proof depends on these entries.

The program `copy_law.cpp` counts the $9 times 9$ sign matrices of each rank and all square sign matrices of rank four. It merges equivalent spans by an invariant that is not proved complete. A separate enumeration with canonical forms gave the same values. It gives the order-nine comparisons with @every-rank in @intro. At rank four the exact count in @finite-count gives the ratios in @intro directly, independently of the program. For $r=1,dots,8$ the exact probability of rank $r$ at order nine is $1$, $0.996$, $0.850$, $1.523$, $2.428$, $3.085$, $2.772$ and $1.455$ times the formula.

The program #release-file("papers/corank/bounds.py")[`bounds.py`] gives finite enclosures for both rank events and evaluates the cutoffs in @quant, @faster and the paragraph following @log-rate. Its `loss` command bounds the error from @explicit by rounding the square root up and the base-two logarithm down. The conditional percentages in @width-example have no Lean statement. They come from #release-file("papers/corank/residual.py")[`residual.py`]. It uses outward rounding and the occupancy bound of @crossover. For the displayed example, integer inclusion and exclusion independently locates both sides of the crossing. No part of @faster or @second-count depends on either program.

#lean-checks(statements: 35, "Signs", "CorankBits", "CorankExplicit", "CorankLog", "CorankFast", "CorankFastLemmas", "CorankLow", "CorankTransition", "CorankFinite")

*Earlier Lean work.* #link("https://github.com/google-deepmind/formal-papers-2025/blob/6ef2753ce1aa0af97ab518e696ca3cd9f6a75421/arxiv/2510.12933/Papers/arxiv_2510_12933/MainTheorem.lean#L193-L199")[Google DeepMind] formalized #cited("HKSS")[Theorem 1.1], with an unspecified $c>0$ in $exp(-c n k)$. As of 16 December 2026, #link("https://leanprover.github.io/lean-eval-leaderboard/problems/annals_random_bernoulli_matrices/")[Lean Eval] lists nine accepted submissions for Tikhomirov’s singularity theorem #cited("T"), which includes the square sign case $k=1$. For $2<=m<n$ and $k=1$, Xie’s #link("https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000020&version=1")[BooleanThreshold] formalization gives a #link("https://github.com/XinyuanXie-hub/BooleanThreshold/blob/20954df4139daa40da1659eaf5bbc44ab65350a7/Solution.lean#L129-L137")[finer estimate] with a leading term and an error bound #cited("X")[Theorem 7].
]

#ai-disclosure(
  read: 15, of: 35,
  written: [@every-rank on the probability of every rank and the formulas of @wide have written proofs only, including their error terms, the counts beyond copies, the relative expansions, the polynomial time algorithm, the change of sign and the sampling laws. So have the exact rank-four count in @finite-count, the minimum in the explicit bound of @explicit, the bound with a growing prime in @route and the result for small bias in @biased-block.],
  assumed: [The exact integer decisions in @worst-error use the Baker–Wüstholz theorem.],
)

#references()

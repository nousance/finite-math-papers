#import "expansion-common.typ": *

= Integer relations modulo a varying modulus <modular>

A large $E_A$ has either a large prime factor or a divisor of moderate exponential size. Every divisor $q$ gives a character of order $q$ on $G_A$, hence a row relation modulo $q$. Counting moderate orders (@characters) and excluding large primes (@primes) both require a bound on the chance that a fresh column obeys such a relation.

Let $A_0$ have $m$ rows and $l in lr({m,m+1})$ columns of the indicated law. Write $Y$ for an independent column. A row $v$ modulo $q$ is primitive if its entries generate $bb(Z) slash q bb(Z)$. Define
$
  P_q (v)=pr(v Y=0 " modulo " q).
$
Only the atom at zero enters this section.

#lemma(name: "simultaneous modular bound", number: "4")[
  Suppose each sign has probability at least $1/4$ and no value has probability above $3/5$. There is an absolute $c_0>0$ such that, for all sufficiently large $m$, the probability of full rational row rank *and* a failure of the following implication for *some* $q≥2$ and primitive $v$ is at most $exp(-m/16)$.
  $
    v A_0 = 0 " modulo " q
    quad ==> quad P_q (v)≤max lr({16/q,exp(-c_0 m)}).
  $
] <modular-bound>
The probability bound is unconditional and uniform over both widths and all the stated laws. For fixed $q,v$ the cost is $P_q (v)^l$ by independence. The difficulty is that both $q$ and $v$ may depend on the entire matrix. We encode $v$ by a few entries, then recover a prime power dividing $q$ from a minor.

== Excluding a bounded support

First fix $L$ and restrict to full row rank. A primitive annihilator of order $q>2$ on $s≤L$ coordinates singles out $s$ rationally independent rows. Choose a nonzero $s$-minor on those rows. Multiplying the modular equations by its adjugate kills the determinant times each coefficient. Since the coefficients generate the cyclic group, $q$ divides this determinant. Thus $q≤s^(s/2)$ by Hadamard's inequality.

This leaves polynomially many choices of support, modulus and coefficients. One coefficient has additive order greater than two. Conditional on the other entries of a column, the values $0,1,-1$ at that coordinate have distinct images. The column passes with probability at most $3/5$. Even after the union bound the exception is at most $exp(-m/8)$ eventually. Order two is allowed throughout, since signs can give such relations on just two rows.

== An auxiliary sum with a larger atom

To encode a normal we need a second random sum that vanishes more often than $v Y$. Let $D(x)=dist(x,bb(Z))$, $Q=q/gcd(2,q)$ and $s(h)=sum_i D(h v_i/Q)^2$ for $h$ modulo $Q$. For the characteristic function $chi(u)=bb(E) exp(2 pi i u X)$, put $r_+=pr(X=1)$ and $r_-=pr(X=-1)$. Then
$
  abs(chi(u))^2=1-4r_+ r_- sin^2 (2 pi u)-4rho_n (1-rho_n)sin^2 (pi u).
$
Using $abs(sin(pi x))≥2D(x)$ gives $abs(chi(u))≤exp(-D(2u)^2/2)$. The same estimate holds conditional on a nonzero sign. By Fourier inversion and the image of multiplication by two,
#eqn("4.1")[$
  P:=P_q (v) ≤ frac(1,Q) sum_(h mod Q) exp(-s(h)/2).
$] <aux-atom>

Take $R=16$, $k=96$. Let $epsilon_i$ independently take each sign with probability $beta/4$ and otherwise zero. Take $beta in (0,1/2)$ so small that
$
  2 beta pi^2≤1/4, quad 2 beta pi^2 k^2 R≤log 2.
$
Its Fourier factor $phi(u)=1-beta sin^2 (pi u)$ is positive and at least $exp(-2 beta pi^2 D(u)^2)$. Write $L_d (v)=pr(sum_i epsilon_i v_i=0 " modulo " d)$. Retaining the even frequencies for even $q$ gives
$
  L_q (v)≥1/2 L_Q (v), quad
  L_Q (v)≥ frac(1,Q) sum_(h mod Q) exp(-2 beta pi^2 s(h)).
$
For odd $q$ we have $Q=q$. The comparison below returns to the original modulus $q$.

#statement("Comparison", number: none)[
  For a primitive annihilator surviving the bounded-support exclusion at $L=ceil(2 pi^2 k^2 R)$, if $P>16/q$ then $L_q (v)≥4 P$.
]

#proof[
Set $H=lr({h:s(h)≤R})$. If the terms outside $H$ in @aux-atom, after division by $Q$, contribute at least $P/2$, then $L_Q (v)≥exp(R/4)P/2≥8P$. Otherwise $abs(H)>P Q/2>4$. The set is symmetric and contains zero. Its $k$-fold sumset lies in $lr({h:s(h)≤k^2 R})$ by the triangle inequality for distance in the product torus.

The latter set contains no subgroup of order $d>2$. In such a subgroup each frequency is a multiple of $Q/d$. For each $v_i$ nonzero modulo $d$ the average over the subgroup of $sin^2 (pi h v_i/Q)$ is $1/2$ by character orthogonality. Thus that coordinate contributes at least $1/(2 pi^2)$ to the average of $s$. At most $L$ coordinates survive modulo $d$. This contradicts the bounded-support exclusion, since $d∣q$ and the reduced vector is still a primitive annihilator.

To see that $abs(k H)≥floor(k/3) abs(H)$, consider successive sumsets. If $(j+2)H=(j+1)H$ for some $j+3≤k$ with $j≥0$, all subsequent sumsets agree. Their union would be a subgroup containing $H$, of order greater than two. Thus take $x in (j+2)H without (j+1)H$. Symmetry makes $x+H$ disjoint from $j H$, and both lie in $(j+3)H$. Iterate in steps of three starting from $0 H=lr({0})$. Each auxiliary term on $k H$ is at least $1/2$, so
$
  L_Q (v)≥frac(k abs(H),6Q) ≥ k P/12=8P.
$
This proves the comparison.
]

== Representing a normal by a few entries

Take a primitive annihilator outside the bounded-support exception with $P>max lr({16/q,exp(-c_0 m)})$. Reveal the auxiliary sum modulo $q$ one term at a time. In this step $L_i$ denotes the zero mass after $i$ terms. The Fourier factors lie in $[0,1]$, so
$
  1=L_0≥L_1≥dots≥L_m≥4P.
$
Mark $i$ free if $L_i<(1-beta/4)L_(i-1)$. There are at most $c_0 m/(-log(1-beta/4))$ free indices, say $r$ in all. The first nonzero coefficient is free. At each nonfree index symmetry gives
$
 pr(sum_(j<i) epsilon_(i j) v_j=v_i " modulo " q)
   = frac(L_i-(1-beta/2)L_(i-1),beta/2)
   ≥ L_(i-1)/2 ≥ 2P.
$
Thus the probability of reproducing a nonfree entry is at least twice the one-column cost.

Use independent auxiliary variables for different rows. Build an integer $m times r$ array $Z$ with identity rows at the free indices in order. At every other index set $Z_i=sum_(j<i) epsilon_(i j) Z_j$. Only the free set and the auxiliary variables enter this construction. In each column of $Z$ the sum of absolute values through row $i$ is at most $2^i-1$. An identity row adds at most one and every other step at most doubles the previous sum.

For fixed $v$ these tests are independent. When all succeed, induction on the rows gives
$
 v = g Z^top " modulo " q,
$
where $g$ consists of the free entries. Thus any *one* violating $v$ has representation probability at least $(2P)^(m-r)$. Its free entries generate all $v_i$, so $g$ is primitive.

== Paying for the complementary factor

Given a violation of the implication in @modular-bound on full rank outside the bounded-support exception, pass to a minimal divisor $q≥2$ retaining a violation. Reduction preserves primitivity and keeps the atom above $exp(-c_0 m)$. Hence for each proper divisor $q'$ the reduced atom is at most $16/q'$, trivially so at $q'=1$. Factor
$
 q=q' p^e, quad p " prime", e≥1, quad p∤q'.
$
Since $P≤16/q'$, we have $q'≤16 exp(c_0 m)$. This controls the number of complementary factors $q'$ independently of $p^e$.

Group witnesses by $u≤P<3u/2$ in $O(m+1)$ successive levels starting at $exp(-c_0 m)$. Fix a level and a set of $r$ free positions and draw $Z$ independently of $A_0$. Given a matrix admitting a witness in this class, the probability that $Z$ represents some such witness is at least $(2u)^(m-r)$ by the bound for any one of them. We bound the joint probability by fixing $Z$.

First suppose the representation succeeds. Since $A_0$ has full row rank and $Z$ contains identity rows, $C=Z^top A_0$ has rank $r$. Choose $r$ columns $I$ minimizing the $p$-adic valuation among nonzero minors $det C_I$.

+ Every column of $C$ belongs to the span of $C_I$ modulo $p^e$. Indeed, by Cramer's rule its rational expansion coefficients have denominators prime to $p$ after cancellation, since every nonzero replacement determinant has valuation at least that of $det C_I$.
+ The prime power $p^e$ divides $D=abs(det C_I)$ by primitivity and the adjugate identity. Each entry of $C_I$ has magnitude at most $2^m-1$ by the column-sum bound. The number of prime powers dividing $D$, counting all positive exponents, is therefore
  $
    sum_(p∣D) v_p (D) ≤ log_2 D ≤ r(m+1/2 log_2 r) ≤ 2m^2
  $
  by Hadamard's inequality.

== Expose a fixed minor before checking the other columns

Fix $Z$. Take a union over fixed $r$-sets $I$, $q'≤16 exp(c_0 m)$ and reductions $g'$ modulo $q'$ with zero atom of $g' Z^top$ at most $16/q'$. For each choice, expose just the columns in $I$. They must satisfy $g' C_I=0$ modulo $q'$, at cost at most $(16/q')^r$.

Discard a zero determinant. For each prime power divisor $p^e$ of $D$ with $p∤q'$, choose one extension $tilde(g)$ of $g'$ modulo $q=q'p^e$ killing $C_I$ with $P_q (tilde(g) Z^top)<3u/2$, skipping the case if none exists. This uses only the exposed data and the one-column law.

Why can one extension suffice? If a witness was represented with this factorization, reduction and minimizing set $I$, every remaining column satisfies
$
   g' C_j=0 " modulo " q',
   quad C_j in "span"(C_I " modulo " p^e).
$
The first condition gives $tilde(g) C_j=0$ modulo $q'$ and the second gives it modulo $p^e$, hence modulo $q$. We now require only these hits, dropping minimality and all other restrictions on the unseen columns. Given the exposed data the remaining columns are independent. The conditional union over at most $2m^2$ prime powers costs at most $2m^2 (3u/2)^(l-r)$. Summing over reductions, the joint probability for fixed $Z,I,q'$ is at most
$
   (q')^r (16/q')^r dot 2m^2 (3u/2)^(l-r)=2m^2 dot 16^r (3u/2)^(l-r).
$

Divide by the conditional lower bound $(2u)^(m-r)$. Sum over levels, free sets, column sets and complementary divisors. Since $l=m$ or $m+1$ and $u≤1$, the total bound, apart from the sparse exception, is at most
$
  m^C exp(c_0 m)
     sum_(1≤r≤lambda m) binom(m,r) binom(l,r) 16^r (3/4)^(m-r),
  quad lambda=frac(c_0,-log(1-beta/4))
$
for an absolute $C$ and all large $m$. The logarithm per row of each summand including the prefactor is bounded above by
$
  c_0+2 H(lambda)+lambda log 16+(1-lambda)log(3/4)+o(1),
$
when $lambda<1/2$, with $H$ the binary entropy in natural units. For fixed $beta$ the limiting expression approaches $log(3/4)< -1/8$ as $c_0$ decreases to zero. Choose $c_0$ to keep it strictly below $-1/8$. The polynomial number of summands and the earlier sparse exception leave a bound of $exp(-m/16)$ for large $m$. This proves @modular-bound.#qed

= The character count at moderate orders <characters>

Return to the $m times (m+1)$ matrix $A$ on full row rank. Testing $q^m$ candidates on $m+1$ columns at cost $16/q$ per column would leave $16^(m+1)/q$. We need a closer estimate of the atom. First exclude the modular rows that could prevent one.

There are constants $c_2,c_3>0$ such that outside exponentially small probability every primitive modular annihilator $v$ of order $3≤q≤exp(c_2 m)$ satisfies
#eqn("5.1")[$
   sum_i D(v_i/q)^2 ≥ c_3 m.
$] <metric>

For $3≤q≤Q_0$ with fixed $Q_0$, a primitive row has some coordinate of order greater than two. For each such row the probability of annihilating the matrix is at most $(3/5)^(m+1)$ by the one-coordinate test. There are at most
$
  Q_0 sum_(s≤alpha m) binom(m,s) Q_0^s
$
rows on at most $alpha m$ coordinates over these moduli. Take $alpha$ sufficiently small. Every remaining row contributes at least $alpha m/Q_0^2$ to @metric.

For larger $q$ the number of rows violating @metric is at most
$
  (exp(1) (1+C q sqrt(c_3)))^m.
$
Majorize the indicator by $exp(m-sum_i D(v_i/q)^2 / c_3)$, separate the coordinates and bound the two Gaussian tails by integrals. On the good event of @modular-bound, for $c_2≤c_0$ only candidates with $P_q (v)≤16/q$ can occur. Each fixed candidate with this deterministic property costs at most $(16/q)^(m+1)$ on the original product law. Taking $Q_0$ large, then $c_3$ small, then $c_2$ small makes the sum of these bounds exponentially small. The exception in @modular-bound is common to all orders.

== Why the parity kernel must stay in the estimate

A character of $G_A$ of order $q$ is specified uniquely by a primitive $v$ modulo $q$ annihilating $A$, via $x↦exp(2 pi i v x/q)$. The trivial character has order one. Write $Y$ for the number of characters of order at most $exp(c_2 m)$ and $K_2$ for the subgroup killed by two. For fair signs $abs(K_2)=2^(m-1)$ even when $E_A$ is small. We therefore estimate the count *per element of $K_2$*. For every sufficiently small fixed $lambda>0$ we will show
#eqn("5.2")[$
 bb(E) [1_cal(G) Y/abs(K_2)] ≤ exp((lambda log 2+o(1))m),
$] <character-mean>
where $cal(G)$ includes full rank, @metric and a mask condition below. Set $Y$ and the integrand to zero on rank failure. A bad mask or a failure of @metric on full rank has exponentially small probability.

== Conditional Fourier estimates

Fix the mask $Z_(i j)=1_(A_(i j)≠0)$. Require that every row and column has at most $lambda m$ zeros. A union over choices of coordinates costs at most $(2m+1)2^(m+1) rho_n^(lambda m)$, exponentially small since $rho_n→0$. Conditional on $Z$, the visible signs are independent with their original conditional bias. The group $K_2$ is identified with $ker(Z^top " modulo " 2)$ and is determined by the mask.

Fix $q≤exp(c_2 m)$ and a primitive $v$. Keep only candidates for which every frequency reduction of order at least three satisfies @metric. Explicitly, for an integer $h$, divide $2h v$ and $q$ by $gcd(2h,q)$ to get a primitive row of order $d=q/gcd(2h,q)$. It annihilates $A$ if $v$ does. We can therefore impose this restriction on candidates before testing the independent columns.

If $d≥3$, at each column the Fourier product at $h$ has modulus at most $exp(-c_4 m)$ with $c_4>0$ fixed. Indeed @metric for the reduced row bounds the sum of $D(2h v_i/q)^2$ from below. Omitting the masked coordinates costs at most $lambda m/4$. Apply the conditional characteristic function bound of @modular, taking $lambda≤c_3$ and, for example, $c_4=c_3/4$. Shrink $c_2$ to be less than $c_4/2$.

For odd $q>1$, only frequency zero remains and the conditional cost per column is at most $(1+q exp(-c_4 m))/q$. For even $q$ the frequencies with $d=1$ are $0,q/2$. The two frequencies with $d=2$ occur only when $4∣q$, at $q/4,3q/4$. Fix an odd coordinate of $v$. In every column where it is visible, each of those two products has modulus at most $2 abs(delta_n)$ by evaluating the sign characteristic function at an odd multiple of $1/4$. The coordinate is hidden in at most $lambda m$ columns. Hence a fixed even-order candidate costs at most
#eqn("5.3")[$
  (2/q)^(m+1) exp((lambda log 2+o(1))m).
$] <even-order>
For example, after extracting $2/q$ the factors are bounded by $1+2 abs(delta_n)+q exp(-c_4 m)$ in ordinary columns and $2+q exp(-c_4 m)$ in the others. The error is uniform in the candidate, order and admissible mask.

At even order, reduction modulo two requires the parity vector of $v$ to lie in $K_2$. There are at most $abs(K_2)(q/2)^m$ candidates. Multiply by @even-order and divide by the *same* $abs(K_2)$ to get a bound of $2/q$ times the exponential factor. For odd $q$ use at most $q^m$ candidates and $abs(K_2)≥1$. Summing the reciprocal orders up to $exp(c_2 m)$ costs $O(m)$. This proves @character-mean. We conditioned only on the mask.

= The remaining large primes <primes>

== A direct estimate for rational rank failure

We will find the possible large primes among the divisors of determinants of nested squares. To ensure these determinants are nonzero, the argument of @modular gives a coarse estimate independent of earlier singularity bounds. For a square $B$ of order $m$ under the entry bounds of @modular-bound, we claim
$
  pr(rk B<m) ≤ exp(-c_0 m/2)
$
eventually, with the small $c_0$ chosen above. All rational relations may be scaled to nonzero integer rows $v$. Write $P=pr(v Y=0)$ over the integers.

If the columns are dependent and every left normal has $P≤exp(-c_0 m)$, retain $m-1$ spanning columns, padding a basis if needed. For each fixed choice select a nonzero integer left normal from the retained columns alone. If its atom is small the omitted column costs at most $exp(-c_0 m)$. Sum over $m$ choices.

A normal on at most $L$ coordinates costs at most a polynomial times $(3/5)^m$. On each support a proper hyperplane cuts out one of finitely many subsets of the ternary grid, each of one-column probability at most $3/5$.

It remains to count a chosen normal on more than $L$ coordinates with $P>exp(-c_0 m)$. Its auxiliary zero atom over the integers is at least $4P$. To see this, take a prime $q>16/P$ larger than twice the sum of the absolute coefficients. Both zero atoms are unchanged modulo $q$, and the reduced vector is primitive. In the comparison in @modular the only subgroup of order greater than two is now the entire group. It is excluded by the support size of this vector alone. No full rank assumption enters that comparison.

Use the same free indices, levels and random triangular array $Z$ over the integers. Representation has probability at least $(2u)^(m-r)$ for a fixed witness at level $u$. If it occurs, the columns of $Z^top B$ have rank $j<r$ over the rationals. Union over $j$ positions spanning them. After exposing these columns choose any nonzero integer row $g$ killing them for which $g Z^top$ has atom below $3u/2$, discarding choices with no such row. The actual witness guarantees existence. Every remaining column must pass this single test, with cost at most $(3u/2)^(m-j)$. We use spanning only as a necessary condition, without conditioning on the unexposed columns.

Dividing by the representation probability costs at most $(3/4)^(m-r)$ since $3u/2≤9/10$ by the one-coordinate bound. The choices of $j$ and the free set cost at most $r binom(m,r)^2$ for a fixed $r<m/2$. The entropy estimate at the end of @modular applies with the factor $16^r$ omitted. This gives the claimed bound after including the other two cases.

== Growing the leading square

Choose $0<t_0<min(kappa,c_2/3)$ and then $lambda>0$ small enough for the previous argument and for $lambda log 2<t_0/4$. We claim that outside probability $exp(-Omega(m))$ no prime $p>exp(t_0 m)$ divides $abs(G_A)$ on full row rank.

Expose nested leading squares $B_j$ for $floor(m/2)≤j≤m$. All have full rational rank outside exponentially small probability. Apply the preceding bound at each size $j$. Also impose @modular-bound on the squares and their transposes, paying for all failures unconditionally.

For each old square of nonzero determinant the deficient primes divide that determinant, so there are $O(m log m)$ candidates by Hadamard. At each large deficient prime choose a nonzero left normal over the prime field. The independent new column belongs to the old column span only if it passes that test. Conditional on the old square satisfying its bounds, this costs at most
$
  max lr({16 exp(-t_0 m), exp(-c_0 j)}).
$
The same holds for the new row using the transposed square. We may union over the candidates determined by the old square and then over steps. The exception remains exponentially small.

If both vectors escape their respective spans, adding the column increases rank by one, and adding the row increases it by one more whatever the corner value. Thus a positive modular corank decreases by one. From zero it grows to at most one. At the initial size $j=floor(m/2)$ the corank is at most $j≤m-j$. There are at least that many steps left. Once the corank reaches zero or one it stays in this range. The final square therefore has corank at most one at every large prime.

The final independent column of $A$ can now repair every deficiency, by the same test and another polynomial union. It could not repair a corank of two.

== Finishing the proof of @exponent

On full rank the character group has the same invariant factors as $G_A$. If $E_A≥exp(kappa m)$ and every prime factor is at most $exp(t_0 m)$, multiply prime factors of $E_A$ with multiplicity until the product first reaches $exp(t_0 m)$. This gives a divisor $h$ of $E_A$ with
$
 exp(t_0 m)≤h≤exp(2 t_0 m).
$
There is a cyclic subgroup $C$ of characters of order $h$. Its intersection with $K_2$ has size at most two. The product subgroup therefore has at least $h abs(K_2)/2$ elements, and each has order at most $2h≤exp(c_2 m)$ for large $m$. Consequently
$
  Y/abs(K_2) ≥ exp(t_0 m)/2.
$
Markov's inequality and @character-mean bound the probability of this event on $cal(G)$ by $2 exp((-t_0+lambda log 2+o(1))m)$. Adding the mask, metric and large-prime exceptions proves the theorem.#qed

== Explicit exponential saving

These rates hold in sufficiently large dimensions, with no specified onset. In @modular take
$
 beta=2^(-24), quad c_0=2^(-36).
$
Both restrictions on $beta$ follow from $2 beta pi^2 k^2 R=9 pi^2/512<1/4$. The free proportion is at most $4c_0/beta=1/1024$. Using $H(x)≤x log(e/x)$ and $log(3/4)≤-1/4$, the limiting exponent in the last sum of @modular is at most
$
  c_0 + (2+24 log 2)/1024 - 1023/4096 < -1/8.
$

In @characters take $Q_0=512$, $alpha=1/512$, $c_3=2^(-30)$ and $c_2=2^(-40)$. For small orders, $alpha/Q_0^2≥c_3$ and
$
 H(alpha)+alpha log Q_0+log(3/5)< -1/4.
$
For larger orders the two Gaussian tails allow $C=sqrt(pi)<2$. Thus $16 exp(1)(1/Q_0+2 sqrt(c_3))<1/4$ even before the extra column is used. The modulus count costs at most $exp(c_2 m)$. Also $c_2<c_3/8$ as required by the conditional Fourier estimate.

Put $t_0=min(kappa/2,2^(-42))$ and use $lambda=t_0/8$ for the mask. Its failure has upper exponential base zero because $rho_n→0$. The preceding rational rank bound on each square costs at most $exp((-c_0/4+o(1))m)$ after summation. @modular-bound costs $exp((-1/32+o(1))m)$ on the nested squares, and the tests at the large primes together cost $exp((-t_0+o(1))m)$. The character estimate loses at most $lambda log 2$ in the exponent. Thus in @exponent we may take
$
    c_kappa=t_0/2=min(kappa/4,2^(-43)).
$

== Two checks on the mechanism

*Choice of modulus.* The minor in @modular serves twice. Its columns test the complementary factor and its determinant supplies the remaining prime power. A union over all divisors up to the Hadamard bound would exceed the saving.

*Parity.* The conditional estimate in @characters and the subgroup lower bound above use the same $abs(K_2)$. A worst-case estimate on just one side would leave a factor as large as $2^(m-1)$, losing the bound for small $kappa$.

Xie #cited("X") studies the normalized binary problem for random spans. Working with the original integer matrix here permits rare zeros. The extra column supplies the reciprocal order in @characters and the final test at large primes. We now need the other factor in the square bound, the probability of a successful test on the deleted row.

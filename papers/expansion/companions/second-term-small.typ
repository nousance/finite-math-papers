#import "second-term-common.typ": *

= Orders on a fixed set of primes <small>

#proposition[
  For any fixed $D≥2$, the probability of full row rank and a divisor $h$ of $E_A$ on primes $p≤D$ with $exp(0.31m)≤h≤D exp(0.31m)$ has upper base less than $exp(-C)$.
] <fixed-primes>

We return to the original matrix. At the fixed primes we can count annihilating characters directly, but even orders pose a problem. When every entry is a sign, the matrix modulo two is constant. A large family of characters can then annihilate it for parity reasons alone. In @parity we count relative to the size of this family.

Consider all orders $q≤exp(0.32m)$ supported on the fixed primes. We first control their Fourier sums before revealing the zero positions. Put
$
  f(t)=sqrt(1-0.98 sin^2 (pi t)).
$
At frequency $h$ the Fourier modulus for $X$ with coefficient $v_i$ is at most $f(2 h v_i/q)$ for all large $m$, by @frequencies. The same holds conditional on $X≠0$. Thus we use the doubled frequency $g=2h$ throughout.

== A moment estimate under the uniform counting measure <moment>

#lemma[
  Fix $A_1>0$. There are constants $K$ and $b_1>0$ such that for any $q≤exp(0.32m)$ the following holds for all but a fraction at most $exp(-A_1 m)$ of the vectors $v$ modulo $q$. Simultaneously for every $I subset.eq [m]$ of size at least $0.99m$,
  #eq[$
    sum_(g mod q, "ord"(g)>K) product_(i in I) f(g v_i/q) ≤ exp(-b_1 m).
  $] <moment-bound>
  Here $"ord"(g)=q/gcd(g,q)$.
] <high>
#proof[
  For fixed $I$ take the $k$th moment over uniform $v$. By independence a tuple $g_1,…,g_k$ contributes the $abs(I)$th power of
  $
     bb(E)_x product_(j=1)^k f(g_j x/q),
  $
  with $x$ uniform modulo $q$. Choose a maximal subtuple with no nontrivial relation modulo $q$ having coefficients in $lr({0,±1})$. If it has length $r$, there are $O_k (q^r)$ possible tuples, since maximality expresses each remaining frequency as a signed sum of selected ones.

  Large $r$ gives cancellation. Drop the unselected factors and apply Cauchy–Schwarz. Since $f(t)^2=0.51+0.49 cos(2 pi t)$, only the constant term survives averaging the product of the squares. Thus the squared expectation is at most $0.51^r$. As
  $
     0.32+0.99 log(0.51)/2 < -0.01,
  $
  the total from $r≥r_0$ is at most $O_k (exp(-0.01 r_0 m))$.

  For $r<r_0$ we need the large orders of the frequencies. Each $k$th moment is at most $1/K+K_0/sqrt(k)$ for an absolute $K_0$, by summing $f(t)^k≤exp(-1.96 k dist(t,bb(Z))^2)$ on the subgroup of order $"ord"(g_j)$. Hölder on all $k$ factors gives the same bound on the product expectation. These tuples contribute at most
  $
    O_k (exp(0.32 r_0 m) (1/K+K_0/sqrt(k))^(0.99m)).
  $
  Choose $r_0$ large, then $k,K$ large, making both exponents less than $-A_1-3$. Take $0<b_1<1/k$, apply Markov’s inequality and sum over at most $2^m$ choices of $I$.
]

== Restricting the list before conditioning <fixed-atoms>

Take $A_1=10+log(4D)$ in @high. We must turn its small fraction of bad vectors into a small probability for matrices. Make two exclusions under the unconditional law.

First exclude primitive annihilators at orders $3≤d≤K$ supported on fewer than $gamma m$ coordinates. Some coefficient has additive order greater than two. Given the other letters, at most one choice works there, so each candidate costs at most $p_*^N$ with $p_*→1/2$. There are at most $K exp((H(gamma)+gamma log K+o(1))m)$ candidates. Choose $gamma>0$ small enough to bound the probability by $exp(-0.4m)$.

Second exclude primitive annihilators on our list that fail @moment-bound and have $P_q (v)≤4D/q$. By @high this costs at most
$
   sum_(q≤ exp(0.32m)) q^m exp(-A_1 m)(4D/q)^N ≤ exp(-m).
$
Why is it enough to exclude failures with this extra probability bound? If some primitive annihilator has $P_q (v)>4/q$, reduce it to the smallest divisor $q$ where this persists. For any prime $p∣q$, reduction modulo $q/p$ preserves primitivity. A hit modulo $q$ implies one modulo $q/p$, so minimality gives $P_q (v)≤4p/q≤4D/q$, even for $q/p=1$. The second exclusion now gives @moment-bound for this witness.

In Fourier inversion $g=2h=0$ occurs once for odd $q$, twice for even $q$, contributing at most one per term. Order two for $g$ requires $4∣q$ and $h/q=1/4$ or $3/4$. An odd coordinate of $v$ then gives modulus at most $rho+2abs(delta)=o(1)$. For $3≤d="ord"(g)≤K$, reduction modulo $d$ gives a primitive annihilator with at least $gamma m$ nonzero coordinates. On each, $g v_i/q$ has distance at least $1/K$ from an integer. The product is exponentially small.

There are at most $2sum_(d≤K) d$ frequencies of bounded order. All remaining products sum in modulus to at most $2exp(-b_1 m)$ by @moment-bound. Thus $P_q (v)≤(2+o(1))/q$, a contradiction. Every surviving primitive annihilator therefore satisfies $P_q (v)≤4/q$ and hence @moment-bound.

== Counting after fixing the zero positions <parity>

Take $0<lambda<min(gamma/2,0.005)$. By a union bound and $rho→0$, the event that any row or column has more than $lambda m$ zeros has upper base zero. Expose the zero positions. This mask determines the group $K_2$ of annihilating characters killed by two, since it determines the left kernel modulo two.

Fix a candidate satisfying the support and moment bounds above. In one column the visible coordinates form an allowed $I$ in @moment-bound. At orders $3$ through $K$ at least $gamma m/2$ of the relevant coordinates remain visible. Thus the terms with $"ord"(g)>2$ still have negligible total modulus.

For even $q$, choose one odd coordinate of $v$. It is visible in all but at most $lambda m$ columns. When $g$ has order two its factor there has modulus at most $2abs(delta)$. In each exceptional column the two possible terms cost at most one each, doubling the bound from $g=0$. For odd $q$ there is only the constant term at these low orders. Conditional on the mask, multiplying the independent column bounds gives annihilation probability at most
#eq[$
  cases(
    q^(-N) exp(o(m)) & q " odd",
    (2/q)^N exp((lambda log 2+o(1))m) & q " even".
  )
$] <masked>
The signs were conditioned only on the mask. The other restrictions selected the candidates for the count.

Let $Y$ count all annihilating characters of the listed orders, including the trivial one. Let $cal(G)$ impose full row rank, the mask condition and the two exclusions in @fixed-atoms. An odd order $q$ gives at most $q^m$ candidates. For even $q$ the parity vector of $v$ lies in $K_2$, leaving at most $abs(K_2)(q/2)^m$ candidates.

Divide the count by $abs(K_2)$ before taking expectations conditional on the mask. Multiplying by @masked leaves at most $2/q$ per order apart from a common exponential factor. Summing up to $exp(0.32m)$ gives
$
   bb(E)[1_cal(G) Y/abs(K_2)] ≤ exp((lambda log 2+o(1))m).
$
On the event of @fixed-primes take a cyclic subgroup $H$ of order $h$. Every character in $H K_2$ has order dividing $2h≤exp(0.32m)$ eventually, on permitted primes. Thus $Y/abs(K_2)≥h/abs(H inter K_2)≥h/2$, since $H$ has at most two elements killed by two. Markov’s inequality saves exponent at least $0.31-lambda log 2>C$. Every discarded probability has upper base below $exp(-C)$ as well. This proves @fixed-primes and completes @denom by @split and @swap, hence @ternary and @main.

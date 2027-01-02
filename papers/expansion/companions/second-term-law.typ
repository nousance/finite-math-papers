#import "second-term-common.typ": *

= A replacement with small individual atoms <fresh>

To prove @new-law we need a large probability for one congruence and a small probability for *each* word satisfying it. First we show that every relevant congruence involves many coordinates, even after reduction modulo a prime.

For all large $m$, an original letter $Z$ or one from a dominating product law satisfies, with a common $a>0$,
#eq[$
  abs(bb(E) exp(2 pi i t Z)) ≤ exp(-a dist(2t,bb(Z))^2).
$] <one-char>
In the squared modulus use the pair of letters $1,-1$ for the original law and $0,2$ for the new ones. Both products of probabilities are bounded away from zero.

#lemma(name: "rectangular test")[
  Consider a matrix of height and width $m+O(1)$ with independent integer entries satisfying @one-char and bounded by two in magnitude. Fix $0<xi<1$ and $A_0>0$. For sufficiently large fixed $L,D$, the following event has probability at most $exp(-A_0 m)$ eventually. There is no rational column relation on at most $L$ indices, yet a set of at most $(1-xi)m$ columns is dependent over the rationals or modulo some prime $p>D$.
] <rect-test>
#proof[
  For a linear test with $s$ nonzero coefficients modulo an odd prime $p$, Fourier inversion, Hölder with exponent $s$ and @one-char bound every atom by
  $
    frac(1,p) sum_(j=0)^(p-1) exp(-a s dist(j/p,bb(Z))^2) ≤ 1/p+K/sqrt(s).
  $
  Multiplication by a doubled nonzero coefficient permutes the residues. Two Gaussian integrals give the last bound. For rational relations clear denominators and reduce at arbitrarily large primes to drop the $1/p$.

  For a minimal rational dependence on $s>L$ columns expose $s-1$ rows determining its coefficient line. Test that line on all remaining rows.

  It remains to count minimal modular dependences on rationally independent sets of $s$ columns. They have rank $s-1$ modulo $p$. Choose $s-1$ rows of that rank. They are rationally independent, so they extend to $s$ rows with nonzero rational determinant.

  To count without knowing $p$, fix the $s$ columns and $s$ rows first. Expose their square. Its nonzero determinant has $O(m log m)$ prime divisors by Hadamard’s inequality, none above $D$ for $s≤L$ if $D>(2sqrt(L))^L$. At each prime giving rank $s-1$ and a full-support null line, test that line on the other rows.

  In either count we sum over at most $4^(m+O(1))$ choices of rows and columns, apart from polynomial factors. Exposure leaves at least $xi m-O(1)$ independent rows at cost at most $1/D+K/sqrt(L)$ each. Choose $L$, then $D$, large enough.
]

Apply @rect-test to the transpose of the original matrix with $xi=1/2$, $A_0=2$. Full row rank rules out rational dependence there. For each $p∣q$ a primitive witness in @new-law reduces to a nonzero relation modulo $p$. Thus outside the stated exception its support modulo *each* such prime exceeds $m/2$.

== Two frequency ranges <frequencies>

For $q,v,u,alpha$ as in @new-law we compare Fourier transforms at each frequency $h$ modulo $q$. Put
$
    r_i=sin^2 (2 pi h v_i/q), quad B(h)=sum_i r_i, quad
    U_i=abs(bb(E) exp(2 pi i h v_i X/q)), quad U(h)=product_i U_i.
$
The two signs give $U_i^2≤1-(1-rho)^2 (1-4delta^2) r_i$. Hence $U(h)≤exp(-b B(h))$ eventually for $b=0.499$. Fourier inversion gives $q P_q (v)≤sum_h U(h)$. Set $R=10^(-8)m$.

Suppose $sum_(B(h)>R) U(h)≥0.001 q P_q (v)$. Here we can improve the product frequency by frequency. Use independent letters equal to zero with probability $p'_0=3/4-5 dot 10^(-11)$ and otherwise equiprobable $±2$. Their Fourier factors are positive,
$
   phi_i=1-(1/2+10^(-10))r_i.
$
Since $rho,delta→0$, eventually $phi_i^2-U_i^2≥r_i^2/4-3 dot 10^(-10) r_i$. For $U_i>0$,
$
   log(phi_i/U_i)≥frac(phi_i^2-U_i^2,2 phi_i^2)
     ≥ r_i^2/8-8 dot 10^(-10) r_i.
$
When $B(h)>R$ and $U(h)>0$, summing gives at least $B(h)^2/(8m)-8 dot 10^(-10)B(h)≥4 dot 10^(-18)m$. By Fourier inversion and positivity the probability of the congruence increases by a factor at least $0.001 exp(4 dot 10^(-18)m)$, sufficient eventually. The largest word probability is $(p'_0)^m≤u exp(-10^(-11)m)$ by @cost.

Otherwise the frequencies with $B(h)≤R$ must supply almost the entire required sum. Define
#eq[$
  M(s)=sum_(B(h)≤R) exp(-s b B(h)), quad
  M(1)≥0.999 q P_q (v) ≥0.999 exp((0.31-C)m).
$] <M>
The exponential growth in @M will let us ignore additive errors. We need a multiplicative gain from taking $s<1$.

== Growth of a ball of frequencies <doubling>

#lemma[
  For fixed $0<z<1$,
  #eq[$
    frac(M(z), M(1)) ≥ (1-o(1)) times cases(
       2 & z≤1/4,
       2^((1-z)/3) & z>1/4.
    )
  $] <gain>
] <ball>
#proof[
  By the sine addition formula and the Euclidean triangle inequality, $sqrt(B)$ is subadditive. The ball $B≤R$ contains no coset of a nontrivial subgroup. Otherwise it contains a translate of a subgroup of prime order $p$. On that translate, each of the more than $m/2$ coordinates nonzero modulo $p$ contributes an average of $1/2$ to $B$ by orthogonality, since $p$ is odd.

  If a sumset $S+T$ of nonempty finite sets in an abelian group contains no such coset, its size is at least $abs(S)+abs(T)-1$. Induct on $abs(T)$, starting at one. Some $x+T$ meets $S$ without lying in it. Otherwise all differences of $T$ preserve $S$, forcing a coset in $S+T$. Replace $S,T$ by $S union (x+T), T inter (S-x)$. Their sizes have the same sum, the second decreases and their sumset lies in $S+T$.

  For $A(t)=abs(lr({h:B(h)≤t}))$, adding the ball $B≤t/4$ to itself gives $A(t)≥2 A(t/4)-1$ when $0≤t≤R$. Fix $s>0$ and integrate at $t=min(y,R)$ against $s b exp(-s b y) dif y$. On $[0,infinity)$ this gives
  $
    M(s)≥2 sum_(B(h)≤R/4) exp(-4 s b B(h))-1
      ≥2 M(4s)-2 exp(-3s b R/4) M(s)-1.
  $
  At $s=1/4$, the additive error of one is negligible by @M. Monotonicity gives the first line of @gain. At $s=1$ we get $M(4)≤(1/2+o(1))M(1)$. Hölder gives $M(1)^(4-z)≤ M(z)^3 M(4)^(1-z)$ and hence the second line.
]

== A difference of two typical words <words>

We now seek a column whose transform dominates the summands of $M(z)$ for some $z<1$. Let $T,T'$ be independent words of $m$ independent bits of mean $p$. The difference $2(T-T')$ has Fourier factors
$
  1-4p(1-p)r_i ≥ exp(-z b r_i), quad z=frac(-2log(1-2p),b),
$
by concavity of the logarithm. The all-zero word has probability $(1-2p(1-p))^m$, which can exceed the word bound in @ratio. We therefore condition *each word separately* to have its number of ones within $10^(-4) m$ of $p m$. Let $Y'$ be twice the difference of the independent conditioned words.

Each conditioning discards at most $2exp(-2 dot 10^(-8)m)$ in probability by Hoeffding’s inequality. Thus the law is admissible for the parameters below, by comparison with the unconditioned law. The Fourier transform stays nonnegative since it is a squared modulus. It changes by at most $8 exp(-2 dot 10^(-8)m)$, uniformly $o(exp(-z b B(h)))$ on $B(h)≤R$. Hence
#eq[$
    pr(v Y'=0 space "modulo" space q) ≥ (1-o(1)) M(z)/q.
$] <typical>
Fixing the second word, a prescribed difference determines the first. Thus the largest atom of $Y'$ is bounded by the largest conditional bit-word probability. With $H(p)=-p log p-(1-p)log(1-p)$ this is at most
$
   exp((-H(p)+10^(-4) abs(log((1-p)/p))+o(1))m).
$
Indeed a specified word with $k$ ones has unconditioned probability $p^k (1-p)^(m-k)$. We choose $p$ by the interval containing $alpha$.

#figure(
  table(
    columns: 5, align: (right, right, right, right, right),
    tcell[Range of $alpha$], tcell[$p$], tcell[$z$ below], tcell[$H(p)$ above], tcell[$alpha+log G$ above],
    [$[0,0.132]$], [0.030], [0.249], [0.134], [0.693],
    [$[0.132,0.148]$], [0.035], [0.291], [0.151], [0.295],
    [$[0.148,0.164]$], [0.040], [0.335], [0.167], [0.301],
    [$[0.164,0.194]$], [0.050], [0.423], [0.198], [0.297],
    [$[0.194,0.223]$], [0.060], [0.513], [0.226], [0.306],
    [$[0.223,0.248]$], [0.070], [0.605], [0.253], [0.314],
    [$[0.248,0.274]$], [0.080], [0.699], [0.278], [0.317],
    [$[0.274,0.290]$], [0.090], [0.796], [0.302], [0.321],
  ),
  caption: [Choice of bit law. $G$ is the constant on the applicable line of @gain. The last three columns are bounds on the actual expressions, rounded outwards.],
) <laws>

To verify @laws, reduce logarithm arguments to $[1,2]$ by powers of two and take ten terms of $log x=2 sum_(j≥0) t^(2j+1)/(2j+1)$ with $t=(x-1)/(x+1)$. The tail is at most $2t^21/(21(1-t^2))$.

The entropy exceeds each right endpoint by more than $0.002$ and the conditioning correction is below $0.0004$. This gives the word bound. For the congruence, $alpha+log G≥0.295$ and $0.999 exp(0.295)>exp(0.293)$. Thus @M, @gain and @typical give @ratio. Together the two frequency cases prove @new-law with $d=10^(-11)$.

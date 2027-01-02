#import "second-term-common.typ": *

= Removing a column at many primes <removal>

In @remove one index must work over the rationals and at *every* prime power in $q$. Write $N=m+1$. A *right relation* is a column $w$ with $A w=0$ in the specified ring. We work under the dominating product laws, allowing for the factor $exp(o(m))$.

== Two right relations per prime <right>

We can solve a right relation for the desired column if its coefficient is nonzero over the rationals, or a unit modulo $p^e$. The Chinese remainder theorem combines the expressions for the exact prime powers in $q$ into one expression modulo $q$.

Fix an eligible $q$. At each exact prime power $p^e$ in $q$, choose two right relations modulo $p^e$ whose reductions modulo $p$ are independent. In Smith coordinates the last diagonal position works since $p^e∣E_A$, and the surplus position gives a second relation. The change of basis stays invertible modulo $p$.

Failure at $p^e$ requires a *common zero* modulo $p$. We can thus count failures using only distinct primes. Each common zero will give a summable factor $1/p^2$.

== A small-order estimate <metric-input>

#lemma[
  There exist constants $b_0>0$, $tau>0$ and sufficiently large $L,D$ such that the following holds outside an event of probability at most $exp(-4m)$. Suppose there is no rational column relation on at most $L$ indices. For every squarefree $Q$ with $1<Q≤exp(b_0 m)$ supported on primes above $D$, each primitive right relation $w$ modulo $Q$ satisfies
  #eq[$
      sum_(i=1)^N dist(2 w_i/Q,bb(Z))^2 ≥ tau m.
  $] <dist>
  We may take $2b_0<a tau$ with $a$ from @one-char.
] <small-order>
Its proof is in @uniform. We may decrease $b_0$ and increase $L,D$ after it is proved.

== Counting simultaneous zero coordinates <many>

Take $Q$ as in @small-order. For each $p∣Q$ prescribe a pair of independent vectors in $bb(F)_p^N$ and require both to be right relations. This gives two tests per prime on each row of the matrix.

In Fourier inversion a nontrivial character selects a linear combination $u_p$ of the pair at each prime. At the active primes the combination is nonzero by independence. For their product $Q'$ we have $sum_p u_p/p=w/Q'$ with $w=sum_p (Q'/p) u_p$. Only the term for $p$ survives modulo $p$, so $w$ is primitive. If the pairs are right relations, so is $w$.

Outside the exception of @small-order each such $w$ must satisfy @dist at its own order. Discard families failing any of these deterministic tests. By @one-char every nonconstant Fourier term for a surviving family is at most $exp(-a tau m)$ in modulus, so one row passes with probability at most
$
  Q^(-2) (1+Q^2 exp(-a tau m)).
$
Since $2b_0<a tau$, all $m$ rows pass with probability at most $(1+o(1))Q^(-2m)$ uniformly. We restricted the list of families, leaving row probabilities unconditional.

Let $s_p$ count the common zeros at $p$. Give each family weight $exp(F sum_(p∣Q) s_p)$ with $F>0$ fixed. Each coordinate has one zero pair out of $p^2$ possibilities. Summing even over dependent pairs bounds the total weight by
$
  product_(p∣Q) (p^2-1+exp(F))^N
    ≤ Q^(2N) exp(N exp(F)/(D-1)).
$
Here $sum_(p>D) 1/p^2≤1/(D-1)$ and $Q^(2N) Q^(-2m)=Q^2$. For fixed $eta>0$, Markov’s inequality and a union over $Q≤exp(b_0 m)$ bound the probability of a surviving family with $sum s_p≥eta m$ by
#eq[$
    (1+o(1)) exp(3 b_0 m + N exp(F)/(D-1) - F eta m).
$] <pairs-est>
Choose $F$ large enough, then $D$ large enough, to make this at most $exp(-4m)$.

== Dividing the primes into groups <groups>

#proof(of: [@remove assuming @small-order])[
  With $b_0,tau$ fixed in @small-order, set aside each prime above $exp(b_0 m/2)$ as a singleton. For the other distinct primes of $q$, start a new group whenever the product reaches $exp(b_0 m/2)$. Each product is at most $exp(b_0 m)$. Only the final group may fall short. A prime $q$ needs one group. Otherwise $q≤exp(0.62m)$, so altogether there are at most $J_0=2+ceil(1.24/b_0)$ groups.

  Take $eta=epsilon/(2J_0+2)$, choose $F$ for @pairs-est and increase $L,D$ as needed there and in @rect-test with $xi=eta$, $A_0=4$. Outside this exception, every nonzero rational right relation and every nonzero relation at a singleton prime has fewer than $eta m+1$ zeros. Use a rational relation supplied by the extra column and one reduced relation at each singleton prime.

  For each other group, @pairs-est bounds the number of common zeros summed over its primes by $eta m$. Thus @right leaves at most $(J_0+1)(eta m+1)≤epsilon m$ failures. All estimates hold simultaneously over the choices of groups. Including @small-order and the change of law, the exceptional probability is at most $exp(-2m)$.
]

= Proof of the small-order estimate <uniform>

The extra column guarantees a rational right kernel. We adapt the triangular representation of #cited("RG")[§4] to this case, allowing arbitrary rank at one prime.

The dominating laws can differ between columns but give $m$ independent rows of the same law. Let $Z$ have this law and put $P(w)=pr(Z w=0 space "modulo" space Q)$. All rows pass a fixed test with probability $P(w)^m$. To count vectors violating @dist we first prove
#eq[$
    P(w) ≤16/Q
$] <bounded>
for every right relation in @small-order, taking $b_0$ sufficiently small and allowing an exception of probability $exp(-6m)$ when there is no short rational column relation.

== An auxiliary probability <aux>

Assume no rational relation on at most $L$ columns. For each $p∣Q$ the reduction of $w$ has support larger than $L$ if $D>(2sqrt(L))^L$. Otherwise those columns have a nonzero minor of their full size divisible by $p>D$, contradicting Hadamard’s inequality.

To control a vector with large $P=P(w)$ we will generate many of its coordinates from earlier ones. Set $G=exp(20)$. We first choose a fixed $0<lambda<1/2$ such that whenever $P>16/Q$ and the support condition holds,
#eq[$
   pr(sum_i epsilon_i w_i=0 space "modulo" space Q)≥2G P.
$] <big>
Here the $epsilon_i$ are independent, equal to each of $±1$ with probability $lambda/4$ and otherwise zero. With $S(h)=sum_i dist(h w_i/Q,bb(Z))^2$, @one-char gives
$
    P≤frac(1,Q)sum_(h mod Q) exp(-a S(h))
$
by doubling the frequencies modulo the odd order $Q$. The auxiliary factors $1-lambda sin^2 (pi h w_i/Q)$ are positive with product at least $exp(-2 pi^2 lambda S(h))$. Fix $R_0$ with $exp(a R_0/2)≥4G$, an integer $k≥16G$, then $lambda$ with $2 pi^2 lambda≤a/2$ and $2 pi^2 lambda k^2 R_0≤log 2$.

If frequencies with $S(h)>R_0$ contribute at least $P/2$ to the upper bound, the auxiliary product improves their weights by a factor at least $4G$. Otherwise $H=lr({h:S(h)≤R_0})$ has more than $P Q/2>8$ elements. Its $k$-fold sum lies in $S≤k^2 R_0$ by subadditivity of $sqrt(S)$.

This larger set contains no coset of a nontrivial subgroup once $L>2 pi^2 k^2 R_0$. On a translate of a subgroup of prime order, each coordinate nonzero modulo that prime contributes on average at least $1/(2 pi^2)$ to $S$ by the sine bound. As $0 in H$, all intermediate sums lie in the same set. Thus @doubling gives $abs(k H)≥k(abs(H)-1)+1$. Each frequency there contributes at least $1/2$ to the auxiliary sum. Dividing by $Q$ gives @big.

== A random triangular representation <representation>

Let $L_i$ be the auxiliary zero probability on the first $i$ coordinates. The Fourier factors lie in $[0,1]$, so
$
  1=L_0≥L_1≥dots≥L_N≥2G P.
$
Declare $i$ free when $L_i<(1-lambda/4)L_(i-1)$. As $L_N≥1/Q$ by the constant Fourier term, the number $r$ of free indices satisfies
$
  r≤ frac(log Q,-log(1-lambda/4))≤m/20
$
for sufficiently small $b_0$. At a nonfree index the small decrease lets us recover $w_i$ from earlier entries. By symmetry,
$
  pr(sum_(j<i) epsilon_(i j) w_j=w_i space "modulo" space Q)
  =frac(L_i-(1-lambda/2)L_(i-1),lambda/2)≥L_(i-1)/2≥G P.
$
Draw independent auxiliary coefficient rows at the nonfree indices. For a fixed free set, form an $N$ by $r$ matrix $B$ with successive identity rows at the free indices and $B_i=sum_(j<i) epsilon_(i j) B_j$ elsewhere. The first nonzero entry of $w$ is free. For fixed $w$ the independent tests above all pass with probability at least $(G P)^(N-r)$. On success $w=B g$ modulo $Q$ with $g$ the vector of free entries.

== Expose a spanning set at one prime <spanning>

If @bounded fails, reduce a witness to a smallest divisor $Q$ where failure persists. Choose a dyadic level $u≤P(w)≤2u$, so $u≥8/Q$. Write $Q=Q' p$ for a specified prime factor $p$. A hit modulo $Q$ implies a hit modulo $Q'$, so minimality gives $u≤P(w)≤P(w space "modulo" space Q')≤16/Q'$, even for $Q'=1$.

Fix $Q,u$ and the free set. Consider the event that $A$ admits such a witness. Draw $A$ and the corresponding $B$ independently. For the lower bound, select a witness using $A$ alone. By @representation the joint probability of this event and successful representation is at least $(G u)^(N-r)$ times the matrix probability.

For the upper bound keep only the existence of a represented witness with these atom bounds. Drop the selection rule and all other restrictions on $A$. Now fix $B$. The $r$ by $m$ matrix $W=B^top A^top$ has independent columns. For an actual witness $B g_*$, the vector $g_*$ annihilates them modulo $Q$.

Sum over fixed sets of $j≤r$ column positions spanning modulo $p$, allowing every rank. Fix a possible reduction $g'$ of $g_*$ modulo $Q'$ with atom for $B g'$ at most $16/Q'$. The exposed columns must pass its test, at cost at most $(16/Q')^j$. From them alone choose any lift $g$ of $g'$ modulo $Q$ annihilating them with atom for $B g$ at most $2u$. If none exists, this case is empty.

The chosen $g$ kills each remaining column modulo $Q'$ since it agrees there with $g_*$. It kills it modulo $p$ by the spanning condition. Squarefreeness makes $p,Q'$ coprime, so this one test works modulo $Q$. Drop the spanning condition and pay at most $(2u)^(m-j)$ by independence. Summing over the $(Q')^r$ reductions costs at most
$
    (Q')^r (16/Q')^j (2u)^(m-j)
      =16^j (2 Q' u)^(r-j) (2u)^(m-r) ≤32^r (2u)^(m-r)
$
since $Q' u≤16$. Even if $j<r$, each missing pivot costs only a constant factor.

Divide by $(G u)^(N-r)$ and use $1/u≤Q$. The free sets and spanning positions give at most $2^(N+m)$ choices, and the orders and levels at most $exp(b_0 m) O(m+1)$. This gives
$
   exp((2b_0+o(1))m) 2^(N+m) 32^(m/20) (2/G)^(19m/20)
   ≤ exp(-6m)
$
for $b_0<1$ and large $m$. This proves @bounded.

== From the atom to distance <metric>

It remains to count vectors too close to the integer lattice. For fixed odd $Q$ the number failing @dist is at most
$
   (exp(1)(1+sqrt(pi tau) Q))^N .
$
Indeed majorize their indicator by $exp(m-sum_i dist(2w_i/Q,bb(Z))^2/tau)$, permute residues by doubling and sum the Gaussian tails by integrals. Keep only candidates satisfying @bounded. Each costs at most $(16/Q)^m$ for all rows. Choose $tau$ small and $D$ large so that
$
   16 exp(1)(1/D+sqrt(pi tau))<exp(-9).
$
The extra coordinate $N=m+1$ and the sum over orders cost at most a constant times $exp(2b_0 m)$. Decrease $b_0$ until $2b_0<a tau$ and add the exception in @bounded. This proves @small-order. Later increases of $D,L$ in @many and @groups leave $b_0$ unchanged.

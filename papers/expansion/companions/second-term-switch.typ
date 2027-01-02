#import "second-term-common.typ": *

= Splitting the prime factors <split>

We detect divisors of $E_A$ by testing each column against a congruence. For a row $v$ modulo $q$ and an original column $Y$, put
$
  P_q (v)=pr(v Y=0 space "modulo" space q).
$
Call $v$ *primitive* if its coordinates generate $bb(Z) slash q bb(Z)$. At full row rank,
#eq[$
  q∣E_A quad <==> quad v A=0 space "modulo" space q
  quad "for some primitive" space v.
$] <primitive>
Here $v$ defines a character $x↦exp(2 pi i v x/q)$ of order $q$ on the quotient by the columns. The converse follows from the cyclic factor of order $E_A$. Call $q$ an eligible order and $v$ a witness.

Choose $D$ large enough for @remove and @new-law. If $E_A≥exp(0.66m)$ then its part on primes $p≤D$ or its part on primes $p>D$ reaches $exp(0.31m)$.

+ *Small primes.* Multiply factors with repetition until first reaching $exp(0.31m)$. The divisor $h$ obtained is at most $D exp(0.31m)$. @fixed-primes bounds this event at upper base below $exp(-C)$.
+ *Large primes.* Use a single prime above $exp(0.31m)$ if available. Otherwise the same stopping rule gives an order between $exp(0.31m)$ and $exp(0.62m)$. Write $cal(Q)$ for the union of those single primes and all integers in this interval supported on primes above $D$.

#lemma(name: "orders per matrix")[
  For any full-row-rank $m$ by $m+1$ integer matrix with entries bounded by two in magnitude, there are at most $exp(o(m))$ eligible $q in cal(Q)$ in @primitive. The same bound applies to a nonsingular square of size $m$.
] <orders>
#proof[
  Every eligible $q$ divides any fixed nonzero maximal minor by the adjugate identity. The log of its absolute value is $O(m log m)$ by Hadamard’s inequality, bounding the number of prime divisors. For $q≤exp(0.62m)$ there are at most $(1+O(m log m))^(sqrt(m))$ exponent lists on primes up to $sqrt(m)$. Only $O(m)$ larger primes divide the minor and $q$ uses $O(frac(m,log m))$ of them with repetition. By the binomial bound these multisets number $exp(O(frac(m log log m,log m)))$.
]

= Changing the columns one at a time <swap>

For $q in cal(Q)$ we replace a column by one more likely to pass a witness’s test. To reverse the change, we require the old column to lie in the span of the unchanged ones modulo $q$. Then *every* new witness also annihilates the old column.

#note[
  *Why mark the order?* Count each pair $(A,q)$ once. Counting matrices alone would require choosing the old order at every reverse step. Counting witnesses would require tracking their multiplicities. With $q$ marked, the witness can change and we pay for the orders just once in @last-est.
]

== Two inputs to the count <ingredients>

An *admissible* column law is bounded pointwise by $1+o(1)$ times a product of $m$ copies of one letter law on $lr({0,±2})$. The letter has mass $p in [0.70,0.95]$ at zero and $(1-p)/2$ at each sign. We use a fixed finite list of admissible laws, allowed to vary with $m$.

In a *mixed matrix* the columns are independent, each original or drawn from the list. Letters within a new column may be dependent. Passing to the dominating product laws costs at most $(1+o(1))^N=exp(o(m))$ in upper bounds. The parameter $p$ may vary between columns.

#lemma(name: "removing a column")[
  Given $0<epsilon<1$ there are fixed $L,D$ such that in each mixed matrix, for all large $m$, the following holds outside probability at most $exp(-2m)$.

  Suppose the matrix has full row rank and no rational column relation on at most $L$ indices. For every eligible $q in cal(Q)$, all but at most $epsilon m$ columns are *removable*, meaning that they lie in the span of the others both over the rationals and modulo $q$.
] <remove>
The removable indices may vary with $q$. The exceptional set is common to all orders. We may increase $D$ as needed. In original matrices the excluded short relations have upper base at most $1/2$ by @delete.

#lemma(name: "choosing a new law")[
  Outside probability at most $exp(-2m)$, every original matrix of full row rank has the following property. Take any $q in cal(Q)$ and witness $v$ as in @primitive. For every $u=exp(-alpha m)$ with $0≤alpha≤C$ and $u≤P_q (v)≤1.0001 u$, some law from a fixed finite admissible list gives a new column $Y'$ with
  #eq[$
    pr(v Y'=0 space "modulo" space q) ≥ exp(0.293-alpha) P_q (v),
    quad max_y pr(Y'=y) ≤ u exp(-d m)
  $] <ratio>
  with one fixed $d>0$.
] <new-law>
The first bound gives a gain on replacement. The second limits new short relations. Only the initial matrix needs this lemma since @ratio depends just on $q,v,u$ and the law.

== Charging the last original column <last>

Use @remove with $epsilon=10^(-8)$. Count marks only on matrices of full row rank without a rational column relation on at most $L$ indices. The *mass* is the expected number of eligible $q in cal(Q)$ meeting the specified conditions. By @orders an exception of probability $exp(-2m)$ costs at most $exp((-2+o(1))m)$ in mass.

Whenever at least $0.005m$ columns are still original, the mass of orders admitting a witness with $P_q (v)≤b$ is at most
#eq[$
  exp(o(m)) b + exp((-2+o(1))m).
$] <last-est>
Outside the exception in @remove, each mark admits a removable original column. Sum over its index. The retained square is nonsingular by rational removability, so it supplies at most $exp(o(m))$ orders. From this square alone choose any witness for each order with $P_q (v)≤b$, when possible. By modular removability the omitted column passes this test. Keeping only that necessary condition costs at most $b$ by independence.

Applied at the start with $b=exp(-C m)$, @last-est settles the small atoms. Cover the rest by $O(m+1)$ intervals $[u,1.0001u]$ starting at $exp(-C m)$. Fix one interval and one law from @new-law.

== Forward and reverse probabilities <reverse>

For $0≤j≤J=floor(0.995m)$ use $j$ columns of this new law and $N-j$ original columns. Let $T_j$ be the expected number of eligible $q in cal(Q)$ admitting some witness that meets the interval constraint and @ratio. Count zero unless the matrix has full row rank and no rational relation on at most $L$ columns. The positions of the new columns do not affect $T_j$.

#proposition[
  For $0≤j<J$ and sufficiently large $m$,
  #eq[$
     T_j ≤ exp(alpha-0.292) T_(j+1) + exp(-m).
  $] <rec>
] <switch>
#proof[
  Pick an original index uniformly and draw an independent replacement. Count the joint mass for which the same $q$ qualifies before and after the change and the old column was removable.

  *Forward.* Fix an old matrix and mark outside the exception of @remove. The probability of a removable choice is at least $1-10^(-8)/0.005$. Its deletion preserves rational rank. Choose a permitted witness before drawing the new column. If the column passes its test, this witness still works.

  A new relation on at most $L$ columns would put the replacement in the span of fewer than $L$ unchanged columns. Each such span contains at most $3^L$ new words by projection onto independent coordinates. The second bound in @ratio makes their total cost at most $m^(O(L)) u exp(-d m)=o(u)$. The first bound now gives joint mass at least
  $
    0.9999 exp(0.293-alpha) u (T_j-exp((-2+o(1))m)).
  $

  *Reverse.* Fix the index and expose the new matrix. For each mark choose any permitted witness. It annihilates the unchanged columns, so removability forces the old column to pass its test. The old column is still independent with the original law. Its cost is at most $1.0001u$. Averaging gives at most $1.0001u T_(j+1)$. Cancel $u$ and use $1.0001/0.9999<exp(0.001)$ to get @rec.
]

At $j=J$ at least $0.005m$ original columns remain. With $b=1.0001u$, @last-est gives $T_J≤exp((-alpha+o(1))m)$. Iterating @rec back to $T_0$ gives a decay exponent per coordinate of at least
$
  alpha+0.995(0.292-alpha)+o(1)≥0.29054+o(1)>C.
$
Since $alpha≤C<0.292$, the accumulated errors have upper base at most $exp(-1)$. Sum over the intervals and laws, adding the short relations and the exceptions in @remove and @new-law. This proves the large-prime bound in @denom subject to those two lemmas.

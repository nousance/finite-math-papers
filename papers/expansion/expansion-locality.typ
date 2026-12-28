#import "expansion-common.typ": *

= Localization with previously exposed entries <localization>

We turn to @expansion. In a matrix of rank at most $t$ with no short relation on either side, we can isolate a singular pair-free square of side $t+1$. Its probability has base below $1/2$. Testing the remaining $a+b-2$ rows and columns will bring the base below $B=2^(1-a-b)$.

To see which tests can use independence, first allow an exposed border. Consider a $(t+a) times (t+b)$ matrix with i.i.d. interior
$
 A=mat(C,F;G,X).
$
Prescribe the first $p$ rows and the first $q$ columns, each set linearly independent. The estimates are uniform over such borders of bounded size with arbitrary real entries. Write $cal(D)$ for $rk A≤t$.

In a left relation $(y,x)^top A=0$ keep the coefficients $x$ on the random rows. This projection is injective since the prescribed rows are independent. Hence a nonzero relation has a projection that we can normalize. It satisfies
$
 X^top x in "im"(F^top).
$
Project right relations onto the random columns in the same way. Let $L_s$ exclude nonzero projected left relations on at most $s$ coordinates, and $R_s$ the corresponding right relations. Both $L_0$ and $R_0$ are sure events.

#lemma(name: "two sides", number: "8")[
  For sufficiently large fixed $s$, the upper base of $pr(cal(D),L_s,R_s)$ is at most $B=2^(1-a-b)$ for arbitrary prescribed borders. With no prescribed border the upper base is *strictly* below $B$.
] <two-sides>

== A bound for all long relations

#emph[Proof.] We want to select a relation after seeing $X$ and still bound the probability of a fresh test. Fix $0<zeta<1$. There exists $s$ such that for *each* $1/2<beta<1$ the following event has upper base at most $zeta$, uniformly in a prescribed space $V$ of bounded dimension. On an i.i.d. block $X$ with both dimensions $t+O(1)$, some nonzero $x$ satisfies
#eqn("10.1")[$
   abs("supp" x)>s, quad X^top x in V, quad
   sup_z pr(⟨ x,Y ⟩=z)>beta^t,
$] <long-relations>
where $Y$ is an independent column of matching size. The choice of $s$ precedes both the dimension bounds and $beta$. The onset can depend on them.

A long relation can still be compressible. Exposing a bounded set of rows will cost a factor of upper base $c<1$ while shortening the support by at most a fixed amount.

Take $c=3/4$, choose $h$ with $c^h<zeta$ and obtain $H$ from @one-vector with exceptional base below $zeta$. For $0≤i≤h$ we prove that @long-relations with cutoff $i H$ has upper base at most $max(zeta,c^i)$ for every fixed bound on the offsets and $dim V$. The case $i=0$ is automatic.

At depth $i+1$ normalize a witness, which preserves all three tests. An incompressible witness costs base zero by @prescribed, taking $1/2+eta<beta$ to absorb the bounded shifts in length. For a compressible one use @one-vector. For each fixed set $I$ supplied by that lemma, keep its necessary event on the rows $X_I$, of upper base at most $c$. Expose those rows and enlarge $V$ by their span. Conditional on the exposed values the other rows are i.i.d. and the target has gained at most $H$ dimensions.

The remaining part of $x$ has more than $i H$ nonzero entries and maps into the enlarged target. The large atom in @long-relations is an average over $Y_I$. For some value of $Y_I$ the restricted test still has an atom above $beta^t$, possibly at a translated center. Apply induction for each realization of $X_I$ and sum over the polynomially many $I$. The resulting upper base is at most
$
    max(zeta,c max(zeta,c^i))=max(zeta,c^(i+1)).
$
This proves @long-relations with $s=h H$. The only conditioning was on the rows $X_I$.

== Two strips with a prescribed border

Use @long-relations with $zeta=B$ and $s≥2$. With a border we keep a $(t+1) times t$ block and test $a-1$ rows and $b$ columns. This gives the non-strict bound.

*Rows.* On $cal(D)∩L_s∩R_s$ extend the $p$ prescribed rows to a basis and pad to $t+1$ spanning rows. Call this restriction $W$. A left relation on $W$ extends by zero. A right relation holds on all rows by spanning. Thus $W$ inherits both exclusions. Its prescribed columns remain independent.

For a fixed row set retain only the rank bound, the exclusions and linear independence of the prescribed rows and columns on $W$. Choose a nonzero right relation using $W$ alone. Its random part is long and maps under the i.i.d. block into the span of the prescribed columns on the retained random rows. The border and the relation fix the center for each of the $a-1$ missing rows. Discard the spanning requirement before testing them. Outside the exception @long-relations, each independent hit costs at most $beta^t$.

*Columns.* To bound the required probability on $W$, keep $t$ spanning columns including the prescribed ones. The remaining $(t+1) times t$ matrix has a nonzero left relation and every such relation extends across $W$. Its random part therefore has more than $s$ nonzero entries. Interchanging sides now bounds the cost of the $b$ omitted columns by $(beta^t)^b$ outside a second exception. In both steps the union over fixed positions costs only a polynomial, by counting the omitted indices. An empty strip costs one. The upper base is at most
$
   max(B,beta^(a+b-1)).
$
Letting $beta$ decrease to $1/2$ with $s$ unchanged proves the prescribed-border assertion.

== The strict saving without a border

With no border, keep *one more column*. Choose $t+1$ spanning rows and $t+1$ spanning columns of the original array. Their common square $S$ is singular. Every left relation in $S$ extends across the omitted columns by spanning and then by zero coefficients on the omitted rows. Likewise for right relations. Hence every nonzero relation of $S$ on either side has support greater than $s$. In particular $S$ is pair-free.

By @square-gap the upper base for this square is bounded by some $gamma<1/2$. Choose $beta>1/2$ close enough that $gamma beta^(a+b-2)<B$. Apply @long-relations on both sides of $S$ with zero target and $zeta<B$, increasing $s$ if necessary. For each fixed square position, discard the two exceptional sets unconditionally. Choose one nonzero relation on each side using $S$ alone. The left one tests $b-1$ columns and the right one tests $a-1$ rows. These strips are disjoint, and the remaining corner can be ignored. Dropping all spanning conditions on fresh entries gives upper base at most
$
    max(zeta,gamma beta^(a+b-2))<B .
$
The union over square positions costs only a polynomial. This proves @two-sides.#qed

= Obtaining a bounded set with the full deficit <bounded-set>

Choose $s≥2$ as in the unbordered proof of @two-sides, large enough for the non-strict bound at $(1,1)$ as well. The defect of a row set $I$ is $abs(I)-rk M_I$ using the entire rows. Likewise a column set $J$ has defect $abs(J)-rk M^J$.

#lemma(name: "localization", number: "9")[
  Outside an event of upper base strictly below $B$, every matrix of rank at most $t$ has either a row set of size at most $a s$ with defect at least $a$, or a column set of size at most $b s$ with defect at least $b$.
] <local>

#emph[Proof.] While there is a nonzero row relation on at most $s$ labels, delete a row with nonzero coefficient. This preserves rank and all column relations. The relations used, extended by zeros, are independent since each uses a row absent from all later relations. If we reach $a$ deletions their union of supports already witnesses the row deficit. Otherwise stop when no short row relation remains. Repeat for columns. Column deletions preserve all row relations, and every column relation used extends across the deleted rows. Again $b$ deletions suffice for a witness.

If both witnesses fail, at least $t+1$ rows and $t+1$ columns remain. Choose $t+1$ spanning rows and as many spanning columns among them. The common square has no short relation on either side, since such a relation would extend by spanning to the remaining array. These rows and columns span even in the original matrix, since their common square has the original rank.

Thus all $a+b-2$ omitted strips, including those at the deleted labels, must pass the tests of the unbordered proof of @two-sides. Sum over the fixed square positions alone, discarding all deletion and spanning requirements before testing. This gives the same strict bound and proves @local.#qed

Using just the non-strict bound of @two-sides at $(1,1)$ for the square gives upper base at most $B$ without @square-gap, as needed in @converse.

*An alternative by induction on $a+b$.* Take $s$ large enough for @two-sides at every smaller pair of positive deficits as well. Suppose the rank is at most $t$ and neither bounded witness exists. With no short relations, apply @two-sides directly. Given a short row relation, we must have $a≥2$. Delete a row with nonzero coefficient. The smaller array still lacks both witnesses at deficits $(a-1,b)$. Indeed a column witness would persist in the original array, and a row witness would extend to one on at most $a s$ rows by adjoining the short support and its independent relation.

Equal tuples on the other labels of that support force equal deleted entries. Pad the tuple to $s$ inputs with zeros and extend the rule arbitrarily to the ternary grid. The deleted label, ordered input labels (using the deleted label for padding) and rule have at most $(t+a)^(s+1) 3^(3^s)$ choices. For a fixed choice, given the retained array the predicted row costs at most $p_n^(t+b)$ where $p_n$ is the largest letter mass. By induction at $(a-1,b)$ the failure probability on the smaller array has upper base strictly below $2B$. Since $p_n→1/2$, the prediction cost restores the strict bound below $B$ even after summing over the polynomially many choices. Transpose for a short column relation.

= From bounded relations to probabilities <probabilities>

It remains to identify the bounded sets in @local that contribute through base $B$ and count their union. Different equations can describe exactly the same event. On signs every equation $y=lambda x_1+(1-lambda)x_2$ with $0<lambda<1$ enforces $y=x_1=x_2$. Closure records all these relations at once.

== The list is finite up to placement

Closure is monotone, contains the original space and is idempotent. Actual kernels are closed because the observed rows or columns are grid words. The support is the set of active coordinates. Closure preserves it whenever some word is accepted. Varying an inactive coordinate alone shows that its unit vector lies in the accepted span. An occurring space accepts the observed words, and a listed space accepts some word since $h≥B>0$.

For a $d$-dimensional relation space choose normalized equations with an identity matrix on $d$ pivots. The mass is at most $2^(-d)$, hence $d≤a+b-1$ for a retained space. Equality in the mass bound holds precisely for a system of signed copies. Indeed every sign assignment on the free coordinates must then yield signs on the pivots. Flipping one free sign shows that each coefficient is zero or $±1$. Maximizing each absolute pivot value forces exactly one nonzero coefficient there.

In any one equation let $s$ count nonzero coefficients, including its pivot. Orient their signs to make all coefficients positive. The successful sign strings on these coordinates form an antichain under changing a negative to a positive sign. A random maximal chain gives their probability at most $mu_s$. This equation uses none of the other pivots, which still cost $2^(-(d-1))$. Thus
$
   B ≤ h(H) ≤ 2^(-(d-1)) mu_s,
   quad s≤ell_(a+b-d).
$
Summing the support bounds over equations proves the assertion in @expansion. The numbers $ell_j$ are finite because the central binomial fraction tends to zero. On bounded support a closed space is determined by a subset of a finite grid, so there are finitely many types. This gives a finite enumeration, possibly slow.

There are polynomially many placements. The recursion uniquely determines $w_k (H)$, possibly zero. The weights are uniformly bounded since smaller listed spaces use only the support of $H$.

== Why checking pairs suffices

A left space $H$ occurs if $H subset.eq ker M^top$. All smaller listed spaces then occur too. If every pair of occurring members has a common occurring upper bound in the list, the set of all occurring members has a greatest element whenever it is nonempty. Successively take upper bounds in the finite family. The sum of the weights at this outcome is one by the recursion at that greatest element. An empty family contributes zero.

Hence a miscount requires an occurring pair $U,V$ with $h(overline(U+V))<B$. Otherwise this closed sum, lying in the actual kernel, would give a common upper bound. Pairs use bounded support, so only finitely many accepted subsets occur up to relabelling. Fair masses below $B$ thus have a uniform strict gap. For a prescribed failing pair its one-column probability under the actual law therefore stays strictly below $B$ for all large $n$. There are only polynomially many pairs. Even multiplying by $1+sum_H abs(w_k (H))$ preserves the strict gap. Taking expectations gives the left union probability $Z(m,a,n)$ to the stated precision. Similarly the right union has probability $Z(n,b,m)$ to that precision.

Simultaneous left and right occurrences have upper base at most $2^(-a-b)=B/2$. Keep only the two disjoint strips outside their supports' common corner. Each strip has $n-O(1)$ independent trials, with pivot costs tending to at most $2^(-a)$ and $2^(-b)$ respectively.

== The unlisted matrices

Every occurrence implies rank at most $t$. In the other direction @local gives, outside its strict error, a bounded row set of defect at least $a$ or a bounded column set of defect at least $b$. Its full relation space, extended by zero, is closed and occurs. If it misses the cutoff, finiteness on bounded support again gives a strict gap, even after summing over placements.

This proves the first formula of @expansion. For rank at most $t-1$ repeat the argument at deficits $(a+1,b+1)$ with the *original* cutoff $B$. The localization error for those deficits is already strictly below $B/4$. The same incidence calculation applies, allowing an empty list. Subtracting proves the point formula.#qed

In particular at $a=b=1$ the list consists only of signed pairs. An equation of length at least three has mass at most $3/8$, and a single coordinate cannot vanish on a sign. This also recovers the formula in @finite-sum directly.

== Explicit bases for the remainders

Here are choices for the two errors in @gap. Put $z=2^(-44)$. We can take
$
   gamma=1/2 exp(-z), quad theta=1/8 exp(-z).
$
In @exclusion choose $kappa=1/4$. @primes[Section] gives $c_kappa=2z$. Letting $eta$ decrease to zero bounds the pair-free upper base by $1/2 exp(-2z)$, since all other cases have base at most $3/8$. The event in question does not depend on this slack. In @localization take $zeta<B/2$ and let $beta$ decrease to $1/2$ with $s$ fixed, as allowed by @long-relations. The unbordered estimate has upper base at most $B exp(-2z)$. The same square and strips give this bound in @bounded-set.

For general $a,b$ put $D_*=max_(1≤d≤a+b) d ell_(a+b+1-d)$. Any fair mass at least $B/2$ uses at most $D_*$ active coordinates by the support argument with cutoff $B/2$. It is a multiple of $2^(-D_*)$, as is $B$ since $D_*≥a+b$. Hence every mass in $[B/2,B)$ is at most $B-2^(-D_*)$. This applies to all failed sums and unlisted witnesses, irrespective of the support bound in @bounded-set. The actual masses on each bounded support converge to the fair masses. Opposite sides cost at most $B/2$ in upper base, and localization for the subtracted tail starts at $B/4$. Thus @expansion allows $theta=B exp(-min(z,2^(-D_*)))$.

For $a=b=2$ sharpen the last step by considering only masses at least $127 B/128$. The spaces of interest have $d≥2$. At $d=2$ each equation has length at most eight, since $mu_9=63/256<127/512$. At $d=3$ the bound is two since $mu_3=3/8<127/256$. Larger dimensions are impossible. Hence sixteen active coordinates suffice and a mass below $B$ loses at least $2^(-16)$. This proves the displayed choice for corank two. The singularity estimate follows directly from the pair-free bound and the overlaps in @exclusion.

#note[Most comparisons in the #verification-link section assert only that strict exponential savings exist. #comparison("ExpansionExplicit") proves the numerical choices and the rational rank bound of @primes. Its proofs use other intermediate steps in three places.]

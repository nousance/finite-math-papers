#import "expansion-common.typ": *

= The input about fresh rows <fresh>

The remaining question for a fixed deletion is how often a fresh row is orthogonal to a normal $x$ determined by the retained rows. We bound the atom at *every* center. The denominator argument of @arithmetic needs this because it produces an atom at an unknown value.

For a nonnegative sequence $u_n$ write $expBase(u)=limsup_(n→infinity) u_n^(1/n)$. A base strictly below $B$ gives an $O(theta^n)$ bound for some $theta<B$. Polynomial factors and fixed shifts in dimension do not affect the base. In uniform statements take the supremum at each $n$ before taking the upper limit.

A Euclidean unit vector on $N$ coordinates is compressible for $(alpha,nu)$ if it lies within distance $nu$ of a vector supported on at most $alpha N$ coordinates. Otherwise it is incompressible. Fix $0<alpha≤1/2$, $0<nu≤1$, and a positive slack $eta<1/2$.

#lemma(name: "prescribed subspace", number: "5")[
  Let $W$ have $M$ rows and $N$ columns of the inherited law, with $M,N=n+O(1)$. Fix a linear subspace $V subset.eq bb(R)^M$ of bounded dimension. Except on an event of base zero, every incompressible unit vector $x$ for which $W x in V$ satisfies
  $
    sup_(z in bb(R)) pr(⟨ x,Y ⟩=z) ≤ (1/2+eta)^N
  $
  for an independent row $Y$. The exceptional probability is uniform over prescribed $V$. It need not be the same exceptional event for all $V$.
] <prescribed>

Squares use $V=0$, the case (K) of the supplement #cited("RE")[§§13–14]. Prescribed entries in @localization require a subspace target. #comparison("ExpansionProjection") checks the case $M≤N$ with the density window fixed before the dimension gap, the bound on $dim V$ and the desired saving. For $M>N$ project the output and $V$ to the first $N$ coordinates. This only enlarges the exception. #comparison("ExpansionSteps") states @prescribed for both shapes.

== Selections made after exposure

Write $cal(A)(x)=sup_w pr(⟨x,Y⟩=w)$ for a fresh word $Y$. This is a deterministic function of the line through $x$. In particular, if a bound $cal(A)(x)≤p$ holds on the event to be counted, we can discard every candidate violating it *before* testing fresh entries.

Let $E$ be an event determined by $W$, and choose an eligible $x$ and centers $z_1,…,z_s$ using $W$ alone on $E$. The probability of $E$ together with simultaneous hits on $s$ fresh independent rows is at most
$
   xi^N + pr(E) ((1/2+eta)^N)^s
$
for any fixed $xi>0$ and sufficiently large $n$. Indeed, given $W$ the fresh tests are independent. Integrate their product over $E$, allowing probability one on the exceptional set. Independent data may fix $V$ in advance. If $V$ could depend on $W$, one could take the line through the image of the normalized all-ones vector.

== How the lattice argument accommodates a prescribed space

Following the proof of (K) based on Tikhomirov #cited("T")[Theorem B], we cover the possible $x$ at each concentration scale, then test how often $W x$ lands near $V$. We may decrease $alpha$ to at most $1/4$, enlarging the incompressible set. First make the signs equiprobable at fixed zero density. Write $cal(L)_x (r)$ for the maximum mass of a closed interval of radius $r$ under $⟨x,Y⟩$, and
$
  tau(x)=sup lr({0<r≤1:cal(L)_x (r)>L r}),
$
with zero if the set is empty. Fix $1/2<g<1/2+eta$. For a suitable constant $L$, every incompressible unit vector has $tau(x)≤nu/sqrt(N)$. For each $g^N≤r≤nu/sqrt(N)$ the level of incompressible unit vectors with $r/2≤tau(x)≤r$ has a Euclidean $4r$-net consisting of vectors of that level with cardinality
#eqn("7.1")[$
    ≤ exp(-A N)(C/r)^N.
$] <net>
Here $A$ can be chosen arbitrarily large after $L,C$ are fixed. The onset may depend on $A$.

*The threshold and the rounding.* An incompressible $x$ has more than $floor(alpha N)$ entries of magnitude greater than $nu/sqrt(N)$. Otherwise keeping just those entries would approximate $x$ within $nu$. Expose the zero positions. For $rho_n≤1/2$, except with probability $exp(-Omega(N))$, at least $alpha N/4$ of the indicated entries retain a fair sign by Hoeffding’s inequality. After conditioning on the remaining signs, an interval of radius $nu/sqrt(N)$ gives an antichain on these coordinates, as in @probabilities. Its probability is $O_alpha (N^(-1/2))$. Covering an interval of radius $r≥nu/sqrt(N)$ by at most $1+r sqrt(N)/nu$ such intervals proves the asserted upper bound on $tau$ for large fixed $L$.

For $x$ on a level put $tau=tau(x)$. A limit using the finite law and closed intervals gives $cal(L)_x (tau)≥L tau$. Round $sqrt(N)x/tau$ independently to neighboring integers with the correct means. Conditional on any word $Y$, the error in the scalar product has variance at most $N/4$. With probability at least $3/4$ the error has size at most $sqrt(N)$. Average over the words in a maximizing interval, whose rescaled radius is $sqrt(N)$. Some integer vector $y$ thus has coordinate errors at most one and concentration at radius $2sqrt(N)$ at least $3L tau/4$. Two intervals of half that radius cover it. We only need the resulting lower bound $L tau/8$ at radius $sqrt(N)$.

*The boxes.* Put $J=floor(nu/r)-1$, so $J≥1$, $r/2≥nu/(6J)$ and $J≤1/r$ for large $N$. Group the coordinates by taking the largest $s=floor(alpha N)$ absolute entries of $x$, the largest $floor(s/2)$ among those, and so on down to a singleton. Break ties by label. There are at most $2^(N+s+floor(s/2)+dots)≤4^N$ nested choices. Order the groups from the inside out, with any fixed order within each difference. In this order $abs(x_i)≤sqrt(2/i)$ for $1≤i≤N$ inside the first $s$ places, since at least $i/2$ preceding or current magnitudes are as large. Outside those places $abs(x_i)≤1/sqrt(s)$. Thus in each order
$
  abs(y_i)≤U_i=ceil(C_2 J sqrt(N/i)), quad
  abs(y_i)>J " for " i≤s,
$
for a constant $C_2≥2$ depending only on $alpha,nu$. The lower bound follows from $abs(x_i)>nu/sqrt(N)$ there. Since $N!≥(N/e)^N$, this box has at most $(K_6 J)^N$ points. Also $U_i≤N J/2$ eventually. Its first $s$ integer sets each consist of two symmetric intervals outside $[-J,J]$ with total size at least $2J$. The others are symmetric intervals of size at least $2J+1$.

*Why the lattice bound still applies with zeros.* Fix $0<epsilon,epsilon_1<1/2$ so small that $(1/2+epsilon_1)^(1-epsilon)<g$. Put $q=ceil((1-epsilon)N)$ and $u=floor(alpha q)$. For a mask with at most $alpha epsilon N/2$ zeros, retain the first $u$ visible positions among the first $s$ and the first $q-u$ visible positions among the rest. Even if all zeros lie in one group, enough entries remain since
$
  min(s-u,(N-s)-(q-u)) ≥ alpha(N-q)-1 ≥ alpha epsilon N/2
$
for large $N$, using $alpha≤1/2$. The probability of all other masks is at most $2^N rho_n^(alpha epsilon N/2)≤2^(-N)≤1/J$ once $rho_n$ is small enough.

Fix a good mask and project the box to the retained coordinates in order. Exactly the first $floor(alpha q)$ sets are split. Each projected point has the same number of preimages, at least $J^(N-q)$. Thus the projected size is at most $(K_6 J)^N/J^(N-q)≤(K_6^2 J)^q$ and the largest entry is below $q J$ since $q>N/2$. This gives admissibility in #cited("T")[#link("https://arxiv.org/pdf/1812.09016v4#page=7")[§4]]. Also $J≤g^(-N)≤(1/2+epsilon_1)^(-q)$.

Apply #cited("T")[#link("https://arxiv.org/pdf/1812.09016v4#page=8")[Corollary 4.3]] with fair bits, split fraction $alpha$, box constant $K_6^2$ and $M_0=(A+1)/(1-epsilon)$. For some $L_4≥1$ independent of $A$, at most a fraction $exp(-M_0 q)$ of projected points have bit-sum concentration at radius $sqrt(q)$ at least $L_4/J$. The same fraction bound holds in the original box by equal preimage counts. The union over good masks therefore occupies at most
$
    2^N exp(-M_0 q) ≤ exp(-(A+1-log 2)N) ≤ exp(-A N)
$
of that box. Outside the union, condition on any good mask and the remaining letters. Writing each retained sign as twice a fair bit minus one reduces the radius to $sqrt(N)/2≤sqrt(q)$. Averaging gives ternary concentration at radius $sqrt(N)$ at most $(1+L_4)/J$, including the bad masks. Taking $L≥240L_4/nu$ gives $L tau/8≥5L_4/J$, so every rounded point belongs to the union. This proves the needed case of #mono("RareZero.lattice_count"), with both the zero-density window and $L$ fixed before $A$.

*From the count to a net.* Since $norm(x-tau(x)y/sqrt(N))_2≤tau(x)$, the normalized $y$ lies within $2r$ of $x$. Select one $x'$ on the level per rounded point. Every vector rounding there lies within $4r$ of $x'$. The box count summed over the permitted orders gives @net, for example with $C=16K_6$. The real representatives satisfy $cal(L)_(x') (2r)≤2 L r$ for large $N$ because $2r>tau(x')$.

*Testing the prescribed space.* Let $d=dim V$. Discard $norm(W)_"op">K sqrt(N)$ at arbitrarily small exponential base by a quarter-net and Hoeffding's inequality. The net count is at most $9^(M+N)$, and a fixed bilinear form on unit vectors has tail at $K sqrt(N)/2$ at most $2 exp(-K^2 N/8)$. Cover the radius-$K sqrt(N)$ ball in $V$ by a net of mesh $r sqrt(N)$, of size at most $(1+2K/r)^d$. If $W x in V$ there is a pair $x',z$ from the two nets with
$
  norm(W x'-z)_2≤(4K+1)r sqrt(N).
$
For fixed $x',z$, each interval $[j,j+1)$ for $U_i=((W x')_i-z_i)/r$ has mass at most $2 L r$. Summing the Gaussian envelope over $j in bb(Z)$ gives $bb(E) exp(-U_i^2)≤C_0 L r$. Independence and Markov's inequality bound the displayed event by $exp((4K+1)^2 N)(C_0 L r)^M$. We have dropped the norm condition before testing the individual rows.

The two nets and this probability give, at any level with @net and $r≥2^(-N)$,
$
  exp(-A N) C_1^N r^(M-N-d) ≤ exp(-A N) C_1^N 2^(N(abs(M-N)+d)).
$
Thus if @net holds on the dyadic levels covering $tau>h_N≥2^(-N)$, the probability of such a kernel or prescribed-space vector has base zero. First choose $K$ for the desired error, then $A$ to absorb the bounded offsets and target dimension. There are only $O(N)$ levels. Here we take $h_N=g^N$, descending from $nu/sqrt(N)$ to the last upper endpoint at least $g^N$.

*Restoring the bias.* On the whole block the likelihood ratio has second moment
$
  (1+4(1-rho_n)delta_n^2)^(M N) ≤ exp(4M N delta_n^2)=exp(O(n)).
$
Cauchy–Schwarz preserves a base-zero exceptional probability. On one fresh row the likelihood ratio is at most $(1+2 abs(delta_n))^N$. Thus a symmetric atom at most $L g^N$ gives the required bound eventually.#qed

#note[*Source map.* In #comparison("ExpansionProjection"), #mono("Net") and #mono("Cell") use rescaled representatives and a coarser target net to obtain the same bound. #mono("Cover"), #mono("Level") and #mono("Kernel") prove the tube and dyadic estimates. #mono("Solution") transfers the law and proves the independent fresh-test bound.]

= A scalar localization estimate <scalar>

Write $X$ for an i.i.d. block of $R$ rows and $N$ columns, both $n+O(1)$. Let $V subset.eq bb(R)^N$ be fixed of bounded dimension. For a compressible $x$ with $X^top x in V$, we seek a necessary condition detectable on a bounded set of rows. The rest will stay independent for the next test.

#lemma(name: "one vector", number: "6")[
  Given $1/2<c<1$ and $zeta>0$, there are $alpha,nu>0$ and a finite integer $H$ with the following property. The event that some compressible unit $x$ satisfies $X^top x in V$ is contained in an event of upper base at most $zeta$ together with the union over $abs(I)≤H$ of events determined by the rows $X_I$ alone. Each of these has upper base at most $c$, uniformly in $I$ and prescribed $V$.

  The constants may be fixed before any fixed bound on $dim V$ or the offsets in $R,N$. The onset can depend on those bounds.
] <one-vector>

#emph[Proof.] Let $Y$ be an independent uncentered column and $p_n$ the largest entry atom. The interval estimate #cited("RE")[Lemma 2] says that for $b>0$, if
$
 pr(abs(⟨ u,Y ⟩-z)≤r)>b, quad "then" quad
 norm(u)_2≤D_b max(r,norm(u)_infinity).
$
This holds for all sufficiently large $n$ since the entries are bounded by one and have variance at least $1/2$. To see this, suppose $u≠0$ and put $R=max(r,norm(u)_infinity)$. For each entry let $phi_j$ be its characteristic function and $Y'_j$ an independent copy. For $abs(t)≤1$ we have
$
  1-abs(phi_j (t))^2 = bb(E)(1-cos(t(Y_j-Y'_j))) ≥ t^2/4.
$
Indeed $1-cos w≥w^2/4$ for $abs(w)≤2$ and $bb(E)(Y_j-Y'_j)^2≥1$. Use the nonnegative function
$
  K(v)=integral_(-1)^1 (1-abs(t)) exp(i t v) dif t
      = (sin(v/2)/(v/2))^2, quad K(0)=1.
$
It is at least $1/2$ for $abs(v)≤1$. Taking expectations at $v=(⟨u,Y⟩-z)/R$, using independence and discarding the phase from $z$, bounds the interval probability by
$
  2 integral_(-1)^1 product_j abs(phi_j (t u_j/R)) dif t
  ≤ 2 integral_(-1)^1 exp(-t^2 norm(u)_2^2/(8 R^2)) dif t
  ≤ C R/norm(u)_2.
$
This gives the claim with $D_b=C/b$. The case $u=0$ is immediate.

At a fixed small radius $r_0$ the interval probability for every unit $u$ is at most $p_n$. Take $b=1/4$ and $2r_0<1/D_b$. If the mass exceeds $b$, some coefficient has magnitude at least $1/D_b$, so conditional on every other entry at most one value can work.

Center $X$ and enlarge $V$ by the all-ones vector. Write $X_0$ for the centered block and $V_0$ for this enlarged subspace. The norm exception $norm(X_0)_"op">K sqrt(n)$ has upper base below $zeta$ for sufficiently large fixed $K$, by the same net argument as before. Centering only translates the interval tests.

== A vector close to a bounded set of entries

First suppose a set $I$ of at most $H$ coordinates satisfies $norm(x_(I^c))_2≤tau<1/2$. We choose $tau$ before specifying $H$. Put $u=x_I/norm(x_I)_2$. On the norm event there is a $z in V_0$ of norm at most $2 K sqrt(n)$ such that
$
  norm(X_(0,I)^top u-z)_2 ≤ 2K tau sqrt(n).
$
Indeed take $z=X_0^top x/norm(x_I)_2$. Approximate the unit vectors on $I$ by a mesh-$v$ net of unit vectors and the specified target ball by a mesh-$v sqrt(n)$ net. Both have bounded size for fixed $v,H$ and fixed target dimension. Existence of a pair of net points with residual norm at most $(2K tau+K v+v)sqrt(n)$ is an event on $X_I$ alone.

Let $H_2$ denote binary entropy in natural units. Choose $lambda>0$ small enough that
$
 exp(H_2 (lambda)) (1/2)^(1-lambda)<c.
$
Take $tau,v$ sufficiently small that $(2K tau+K v+v)^2<lambda r_0^2$. At most $lambda n$ columns can miss their specified intervals. For fixed net points the columns are independent. Summing over the exceptional positions gives upper base at most the displayed expression since $p_n→1/2$. There are only boundedly many pairs of net points.

== Vectors far from every bounded set

Now choose $0<b<min(zeta,1)$, then $r>0$ with $D_b r<tau$ and $H=ceil(r^(-2))$. If no $I$ of this size or smaller works for a unit $x$, the mass of $⟨x,Y⟩$ on every interval of radius $r$ is at most $b$. Otherwise condition on the entries with $abs(x_i)>r$ and choose a realization retaining probability above $b$. The scalar estimate applied to the remaining coordinates gives norm at most $D_b r$ off at most $H$ indices, a contradiction.

Cover the vectors on at most $alpha R$ coordinates of norm at most two by $nu$-nets on their respective supports. Put the far, compressible unit vectors in cells according to a covering point within $2nu$, and retain one *far* vector in each occupied cell. Every original vector is within $4nu$ of its representative. The logarithm of the number of cells divided by $n$ is at most
$
 H_2 (alpha)+alpha log(1+4/nu)+o(1).
$

Approximate the possible targets in the radius-$K sqrt(n)$ ball of $V_0$ at mesh $v' sqrt(n)$. This adds only a bounded factor. As before, the norm implies a residual at most $(4K nu+v')sqrt(n)$. Choose $lambda'>0$ small, then $nu,v'$ with $(4K nu+v')^2<lambda' r^2$, and finally $alpha$ small. The representative tests give upper base at most
$
 exp(H_2 (alpha)+alpha log(1+4/nu)+H_2 (lambda')) b^(1-lambda') < zeta.
$
Independence applies once the norm condition is dropped for the fixed test. This proves @one-vector.#qed

= Excluding nontrivial singularity <exclusion>

Call a matrix *pair-free* if it has no zero row or column and no two distinct rows or two distinct columns equal up to sign. For ternary entries this excludes exactly the left and right relations on one or two coordinates.

#lemma(name: "square gap", number: "7")[
  For square matrices of @expansion,
  $
    expBase(pr(M " singular and pair-free")) < 1/2 .
  $
] <square-gap>

== Prescribing a bounded set of independent rows

After the bounded-row test in @one-vector we still need a bound on singularity given the exposed rows. In an array with $n$ columns and $n-O(1)$ rows, at most $n$, prescribe a bounded number of arbitrary independent rows. If the others are i.i.d., row dependence has upper base at most $1/2$, uniformly in the prescribed rows #cited("RE")[Lemma 5].

On dependence, some random row lies in the span of the rest. For each fixed deletion the remaining rows have a unit right normal. A compressible one costs upper base at most $c$ for any $c>1/2$ by @one-vector on the transpose of the random part alone with zero target. Otherwise choose a unit right normal of the retained rows. By @prescribed on their random part, orthogonality of the missing row to this normal costs at most $(1/2+eta)^n$ outside a base-zero exception. Sum over indices and send the slacks to zero. The dependence event is unchanged as the compression parameters vary. This estimate uses no modular argument.

== The compressible and higher-defect cases

*Compressible normal.* Apply @one-vector on the left with $c=3/4$, $zeta<1/4$ and zero target. Fix one of its row sets $I$. If its rows are dependent in a pair-free matrix, a minimal dependence involves at least three of them. There are finitely many possible coefficient lines on the bounded set since the columns belong to a finite grid. On three selected nonzero coefficients the fair-sign probability of any scalar equality is at most $3/8$ by the antichain argument. The actual three-entry law differs by $o(1)$ in total variation. Thus this branch has upper base at most $3/8$, even after a polynomial union over supports.

If the rows on $I$ are linearly independent, keep their necessary event in @one-vector, of upper base at most $3/4$. Given these rows, singularity has upper base at most $1/2$ by the preceding estimate. Multiplication again gives $3/8$, even after summing over $I$. Transpose for the right side.

*Two missing dimensions.* Outside these cases all unit normals are incompressible. Fix $0<kappa<log 2$ and $beta=1/2+eta<exp(-kappa)$. Apply @prescribed to the square and its transpose. Off a base-zero exception,
$
   cal(A)(x)≤beta^n, quad cal(A)(z)≤beta^n
$
for every nonzero left normal $x$ and right normal $z$. At rank at most $n-2$, retain $n-2$ spanning columns. For fixed positions choose any nonzero left normal of those columns. If they span, this normal has the stated atom bound and kills both omitted columns. Keep the bound and drop spanning before testing. The cost is at most $binom(n,2) beta^(2n)$ summed over positions.

== Removing one row at a large coefficient

At rank $n-1$ delete a row at a largest $abs(x_i)$, leaving $A$. The atom bound on $x$ forces $E_A>exp(kappa(n-1))$ by @arithmetic.

Now fix $i$ in advance. Keep only rectangles $A$ of full row rank with this large exponent and $cal(A)(z)≤beta^n$. This last test uses $A$ alone since its right kernel is the line through $z$. The independent missing row must kill that line. Dropping the maximality requirement before testing, @exponent gives the bound
$
   n exp(-c_kappa (n-1)) beta^n
$
summed over all deletions. Letting $eta$ decrease to zero gives upper base at most $max(3/8,exp(-c_kappa)/2)<1/2$ including the previous cases. This proves @square-gap.#qed

== The exceptional pairs

It remains to add back the pairs. Zero rows and columns have base zero. Two nonzero proportional ternary vectors agree up to sign. Events for a specified pair on one side have probabilities $p_+^n$ and $p_-^n$ as defined in @finite-sum. At a repeated pair with opposite prescribed signs the rows must both be zero. Other distinct prescriptions on one side determine two pivot entries per column. For pairs sharing a row, condition on that row and test the other two. Their joint probability has upper base at most $1/4$, since each pivot costs at most the largest entry atom. For opposite sides keep the disjoint tests outside their common square, with the same base bound.

Summing the single-pair probabilities with these overlap bounds and @square-gap gives the singularity formula in @finite-sum, hence the first formula of @gap for fair signs.

For exact corank one we must still exclude rank at most $n-2$ with a signed pair. On a signed row pair remove a redundant row. The prescribed row costs at most $p_n^n$ with $p_n$ the largest entry atom, and the retained rows must be dependent. The prescribed-row estimate gives the other factor $1/2$ in upper base. Apply the same argument to the transpose. The pair-free part has the strict saving of @square-gap. A quarter-base bound on *all* matrices of rank at most $n-2$ follows separately from @expansion at deficits $(2,2)$, or from #cited("RE")[Theorem A].

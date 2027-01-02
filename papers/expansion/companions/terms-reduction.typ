// Shared by terms.typ and supplement.typ.
#import "../../template/article.typ": *
#let Var = math.op("Var")
#let expBase = math.op("base")
#let K = link(<kernel>)[(K)]

= A reduction to finitely many spaces <reduction>

We now justify replacing the rank probability by a finite sum. All spaces and inner products are real. Fix $d≥1$ and put $a_d=2^(-d)$ and $b_d=a_d/2$. We measure the exponential size of a sequence $z_n$ by
$
  expBase(z) = limsup_(n→infinity) abs(z_n)^(1/n).
$
Polynomial factors cannot increase the base. For a finite sum the largest base is an upper bound. The same holds for polynomially many terms with uniform estimates. A base bound alone need not give a big-O estimate at the endpoint.

Let $M$ have $m=n-j$ rows for fixed $j≥0$ and $n$ columns. Its entries are independent copies of $X$, whose law may depend on $n$. We allow
$
 pr(X=0)=rho_n, quad pr(X=±1)=(1-rho_n)(1/2±delta_n),
 quad rho_n→0, quad n delta_n^2≤T
$
for some fixed $T$. Fair signs have $rho_n=delta_n=0$. The largest atom $p_n$ tends to $1/2$. Every submatrix uses the original parameters.

A $d$-plane $H subset.eq bb(R)^m$ specifies $d$ independent row relations. They hold exactly when every column belongs to $H^perp$. Call this event a *left witness*. The active coordinates are those used by some vector in $H$. Write $h(H)$ for the probability that an independent fair sign column belongs to $H^perp$, and $h_n (H)$ for its probability under the actual law. For fixed $1/2≤theta<1$ put
$
  cal(H)_(m,d)(theta) = lr({H : dim H=d, quad h(H)> theta a_d}).
$
Fair mass selects the list. Actual mass gives the probability $h_n (H)^n$ of each witness. Count each space once, regardless of basis.

#statement("Reduction theorem", number: none)[
  For $j≥1,d≥1$ put $c=1$. For $j=0,d≥2$ put $c=2$. In either regime,
  $
    pr(rk M+d≤m)
    =c sum_(H in cal(H)_(m,d)(theta)) h_n (H)^n + R_n,
    quad expBase(R) ≤ theta a_d .
  $
  The same conclusion holds with $rk M+d=m$ and the same sum, with a possibly different remainder.
] <reduction-theorem>

== Finiteness and the choice of coordinates

First we bound the size of a listed space’s active set. In any codimension-$d$ space, the free coordinates determine the $d$ pivots, so the product probability is at most $p_n^d$. In particular $h(H)≤a_d$ for fair signs. Write the equations for $H^perp$ in pivot form $y=A x$. For a listed $H$, a fraction $2^d h(H)>1/2$ of the free sign inputs give sign outputs.

Pair inputs that differ only in one fixed coordinate. Some pair must succeed at both ends. Subtracting the two outputs shows that the corresponding column of $A$ has entries in $lr({0,±1})$. This works for every free coordinate.

= The geometry and the one analytic input <geometry>

We can repeat the argument with *any* choice of pivots. This controls how the rows of $A$ can overlap.

#lemma(name: "normalized equations", number: "1")[
  The matrix $[I_d ∣ -A]$ is totally unimodular. Each row of $A$ has odd support of size at most seven. The listed spaces have at most $8d$ active coordinates and finitely many types up to permutations.
] <normalized>

#proof[
  Choose an invertible $d times d$ column submatrix $B$ of the normalized equations. Pivoting on $B$ puts $B^(-1)$ in the original identity columns. Thus $B$ and $B^(-1)$ are both integral, so $abs(det B)=1$. A nonzero smaller minor extends to a maximal one of the same absolute value by adjoining the identity columns for the omitted rows. None can already occur, since it would be zero on the selected rows.

A successful sign input forces odd row length. For an odd number $l$ of free signs with nonzero coefficients, the probability that their signed sum is a sign equals
$
  2^(1-l) binom(l,(l-1)/2).
$
This decreases with $l$ and is $63/128$ at $l=9$. Each row must succeed more than half the time, so it uses at most seven inputs and one pivot. This gives the support bound and leaves only finitely many types.
]

This coordinate argument is related to the work of Melo and Winter #cited("MW") and Groenland and Johnston #cited("GJ")[Theorems 1 and 9 and Lemma 10] on cube sections. The strict inequality matters. For example, $y=(x_1+x_2)/2$ sends exactly half of the two-dimensional sign cube to signs.

== A small atom estimate for the next row

The finite list controls relations on few coordinates. To bound the others we separate unit vectors according to how well a sparse vector approximates them. Fix $0<alpha≤1/2$ and $0<nu≤1$. A unit vector in $bb(R)^N$ is *compressible* if its Euclidean distance from some vector on at most $alpha N$ coordinates is at most $nu$, and *incompressible* otherwise.

Let $W$ have $N=n-O(1)$ columns and between $N-O(1)$ and $N$ rows, with independent entries from the inherited law.

#statement("Kernel estimate (K)", number: none)[
  Fix $alpha,nu$ and $eta>0$. Except on an event of base zero, every incompressible unit vector $x$ in $ker W$ satisfies
  $
    sup_(z in bb(R)) pr(⟨ x,Y ⟩ = z) ≤ (1/2+eta)^N
  $
  for an independent row $Y$ with the inherited law. For a given $x$ the probability is over $Y$ alone.
] <kernel>

The next section derives #K, also checked separately in Lean. We use it with $alpha,nu$ fixed and then let $eta$ decrease. The remaining steps of the reduction use elementary finite estimates.

= Derivation of the kernel estimate <derivation>

We start from a symmetric law and change the measure twice, first on the exposed block and then on the fresh row. The symmetric estimate uses Tikhomirov’s method of inverting random linear forms #cited("T")[Theorem B and the use of thresholds].

Keep $rho$ fixed and set the bias to zero. The symmetric ternary estimate #mono("RareZero.kernel_threshold") gives the following consequence. Fix $alpha,nu$ as above and $eta>0$. There are $w>0$ and $L≥1$ such that for each fixed row deficit bound $J$ and each $xi>0$, the following holds for all sufficiently large $N$ and $0≤rho≤w$. Let $W$ have $N$ columns and between $N-J$ and $N$ rows. Outside an event of symmetric probability at most $xi^N$, every incompressible unit vector $x in ker W$ satisfies
$
  sup_(z in bb(R)) pr_0 (⟨ x,Y ⟩ =z) ≤ L (1/2+eta/2)^N
$
The exceptional set is defined by a concentration threshold depending on $L,alpha,nu,eta,rho$ and $W$, independently of $xi$. The atom bound follows from #mono("RareZero.ternary_atom_le_of_threshold_le"). In particular we choose $w,L$ before $J,xi$.

== Changing the law on the revealed block

Let $P_0$ and $P_delta$ be the symmetric and biased product laws on the block of $M≤N$ rows. The biased weight of one entry is its symmetric weight times $1+2delta X$, even at values of zero mass. For any event $E$, Cauchy–Schwarz and independence give
$
 P_delta (E)^2 &≤ P_0 (E) bb(E)_0 product_(i,j) (1+2delta X_(i j))^2 \
  &= P_0 (E) (1+4(1-rho)delta^2)^(M N) ≤ P_0 (E) e^(4 T N).
$
Since $N delta^2≤T$, choosing $xi=epsilon^2 e^(-4T)$ bounds the biased exceptional probability by $epsilon^N$. The exceptional set therefore still has base zero.

== Changing the law on one further row

For the independent row we need only the density ratio bound $(1+2 abs(delta))^N$. Off the exceptional set, the biased atom is at most
$
 L ((1+2 abs(delta))(1/2+eta/2))^N ≤ (1/2+eta)^N
$
for all sufficiently large $N$, uniformly when $N delta^2≤T$. This proves #K. The block comparison could absorb an exponential cost because the exceptional set had base zero. Applying it directly to the rank event would lose the precision we need.

#note[*Formal input.* The statement #mono("kernel_atoms") uses the actual product weights, all centers $z$, and all the kernel vectors simultaneously. It gives a positive density window before quantifying over $T$, $J$ and the desired exponential base. Its proof includes the two comparisons above. The symmetric estimate is itself proved in the accompanying Lean sources.]

= Concentration on a bounded set of coordinates <concentration>

We next handle compressible vectors. A large concentration probability forces most of their squared norm onto a bounded set of coordinates. We first prove a scalar estimate by the block and antichain method of Littlewood–Offord theory, then apply it to each direction of a kernel frame.

#lemma(name: "scalar estimate", number: "2")[
  Let the $X_i$ be independent, supported in $[-1,1]$, with variance at least $1/2$. Given $b>0$ there is a finite $D_b≥1$ such that, for $r>0$ and real $z$,
  $
    pr(abs(sum_i u_i X_i-z)≤r)>b
    quad ==> quad norm(u)_2 ≤ D_b max(r,norm(u)_infinity).
  $
] <scalar>

#proof[
  Set $h=max(r,norm(u)_infinity)$ and fix a positive integer $L$ divisible by 32. Suppose $norm(u)_2^2≥17 L h^2$. Split off $L$ disjoint blocks greedily, stopping each when its squared coefficient norm reaches $16h^2$. The overshoot is at most $h^2$.

In each block draw two independent copies of the sum and use a fresh fair coin to choose one. This preserves the joint law. The difference $Z$ of the copies is centered, with variance $v≥16h^2$. Its centered summands have absolute value at most $2h$. Expanding the fourth moment and bounding individual fourth powers by $4h^2$ times their squares gives
$
  bb(E) Z^4 ≤ 3v^2+4h^2 v ≤4v^2.
$
Cauchy–Schwarz gives $v≤4h^2+(bb(E) Z^4 pr(abs(Z)>2h))^(1/2)$. Thus a block has gap greater than $2h$ with probability at least $9/64>1/8$. The number of qualifying blocks has mean at least $L/8$ and variance at most $L/4$. By Chebyshev’s inequality the probability of fewer than $L/16$ is at most $64/L$.

Otherwise keep the coins of the first $v'=floor(L/16)$ qualifying blocks. Reveal the copies and every other variable. Selection uses just the copies, so these coins remain independent and fair. Record the subset choosing the larger value. Strictly comparable subsets give sums more than $2r$ apart, so successful subsets form an antichain. The initial segments of a random ordering hit the antichain at most once and hit any given subset of size $i$ with probability $1/binom(v',i)$. The original probability is therefore at most
$
   64/L + 2^(-v') binom(v',floor(v'/2)).
$
For $v'=2j$ the second term is $product_(i=1)^j (1-1/(2i)) ≤ (j+1)^(-1/2)$, by comparing each squared factor to $i/(i+1)$. Choose $L$ large enough that the bound is at most $b$ and take $D_b=sqrt(17L)$.
]

== A uniform estimate for frames

A frame records several relations at once. Let $Q$ be an $N times d$ real matrix with orthonormal columns. Write $v_i=Q^top e_i$ and let $Y$ have $N$ independent entries of the inherited ternary law. By convergence of the entry law we may take $n$ large enough that $Var(X)≥1/2$ and $p_n^d>b_d$.

#lemma(name: "frames", number: "3")[
  There is $r_0>0$, depending only on $d$, such that for $0<r≤r_0$,
  $
    q_r (Q,z) := pr(norm(Q^top Y-z)_2 ≤ r) ≤ p_n^d
  $
  for every center $z in bb(R)^d$. Furthermore, if $q_r (Q,z)>b_d$, there is a coordinate set $S$ of size at most $d/r^2$ such that $norm(Q_(S^c))_"F" ≤ sqrt(d) D_(b_d) r$, where the subscript F denotes Frobenius norm.
] <frames>

#proof[
  Put $D=D_(b_d)$ and suppose $q_r>b_d$. We first find $d$ coordinates whose values are determined by the others on a successful trial. For any unit direction $u$, the scalar coefficients $Q u$ have norm one. If $D r<1$, @scalar gives some $i$ with $abs(⟨u,v_i⟩)≥1/D$.

At each step take $u$ perpendicular to the vectors already chosen and select the indicated $v_i$. Each of the $d$ resulting pivots lies at distance at least $1/D$ from the preceding span. Their column matrix $B$ has $abs(det B)≥D^(-d)$ and operator norm at most one as a submatrix of $Q^top$. The product of its singular values gives $norm(B^(-1))_"op"≤D^d$.

Given the nonpivots, every successful pivot vector lies in a ball of radius $D^d r$. If $2D^d r<1$, the ball contains at most one ternary grid point. This bounds the conditional probability by $p_n^d$. A fixed small $r_0$ meets both restrictions. For $q_r≤b_d$ the bound is immediate.

To localize the frame take $S=lr({i:norm(v_i)_2>r})$. Its size is at most $d/r^2$ since $sum_i norm(v_i)_2^2=d$. Fix values on $S$ keeping conditional success above $b_d$. The remaining scalar coefficients have magnitude at most $r$. Apply @scalar in each standard direction and sum squares.
]

== Operator norm and counting costs

We will approximate frames by nearby points on a finite net. To control the resulting error, choose $K$ large enough that $norm(M)_"op">K sqrt(n)$ has any prescribed positive upper base. The mean matrix has norm at most $2 sqrt(T n)$. For deterministic unit vectors $u,v$, Hoeffding’s inequality bounds the two-sided tail of $u^top (M-bb(E) M)v$ at $x$ by $2 exp(-x^2/2)$, since the entry ranges have length two and $sum_(i,j) u_i^2 v_j^2=1$. Two Euclidean nets of mesh $1/4$ have combined size at most $81^n$. Twice the maximum on them bounds the norm. Thus for $K>2 sqrt(T)$ the probability is at most
$
  2 dot 81^n exp(-(K-2sqrt(T))^2 n/8).
$
The same estimate applies to the smaller random blocks used below. No fixed rows are included in the norm estimate.

= Bounds for compressible frames <compressible>

Logarithms are natural. Write $H(u)=-u log u-(1-u)log(1-u)$. For a fixed net point, we can tolerate a small fraction of failed tests. In $N'≤n$ independent tests with success probabilities at most $p in (0,1)$, the chance of at most $lambda n$ failures, $0<lambda<1/2$, is at most
$
 sum_(l≤lambda n) binom(N',l) p^(N'-l)
 ≤ e^(n H(lambda)) p^(N'-lambda n).
$
For the binomial sum, compare with the probabilities of zero through $floor(lambda n)$ successes in $n$ trials with success probability $lambda$.

#lemma(name: "one and two kernels", number: "4")[
  Let $N,N'=n-O(1)$ be at most $n$. Fix a deterministic class of orthonormal $N times d$ frames, before imposing compressibility. Suppose every frame in the class has $q_r (Q,0)≤p$ at a fixed $r>0$, for all sufficiently large $n$. For any $epsilon>0$ we can choose $nu$ and then $alpha$ sufficiently small that the probability of an $N times N'$ random matrix having a left kernel frame in this class with compressible columns has base at most $p+epsilon$. In the square case, the probability of compressible $d$-frames in *both* kernels has base at most $a_d^2+epsilon$.
] <kernels>

#proof[
  On each support of size $l≤alpha N$ take a $nu$-net in the radius-two ball. Disjoint half-radius balls bound its size by $(1+4/nu)^l$. Every compressible unit vector is within $2nu$ of a center. Summing over supports gives at most $e^(n v)$ cells per vector, where $v=H(alpha)+alpha log(1+4/nu)$. For each tuple of cells occupied by a frame in the class with compressible columns, choose such a frame in advance. Any two frames in the same cells differ by at most $4 sqrt(d) nu$ in Frobenius norm.

On the good norm event, if a cell contains a kernel frame, the columns projected by its representative have total squared norm at most $16d nu^2 K^2 n$. At most $lambda n$ tests exceed radius $r$ if $16d nu^2 K^2 < lambda r^2$. Drop the norm restriction to recover independence. Summing over representatives gives $e^(n(d v+H(lambda))) p^(N'-lambda n)$ plus the norm error. To achieve the desired slack, choose $K$ first, then $lambda,nu,alpha$ in that order.

For two kernels we need representatives with sparse support. Use the centers of occupied cells and take $2sqrt(d) nu<1/2$. Each center frame lies within $2 sqrt(d) nu$ of an orthonormal frame, so its least singular value exceeds $1/2$. Right multiplication by the inverse square root of its Gram matrix orthonormalizes it, at most doubling the residual norm. The support stays inside the same set of at most $d alpha N$ coordinates.

Let $I,J$ be the left and right supports. Test the left frame on columns outside $J$ and the right frame on rows outside $I$. The two strips $I times J^c$ and $I^c times J$ are disjoint. Once we drop the norm condition, the probabilities for fixed centers multiply. Use @frames at $r_0$ with any fixed $p in (a_d,1)$ close to $a_d$. Take $16 d nu^2 K^2<lambda r_0^2$. Each side has at least $(1-d alpha)N=(1-d alpha)n-O(1)$ trials, giving an upper base apart from the norm error of
$
 exp(2d v+2H(lambda)) p^(2(1-d alpha-lambda)).
$
This gives the assertion and still works for smaller $nu$ with suitably smaller $alpha$.
]

= Exposing rows and columns <exposing>

#lemma(name: "prescribed rows", number: "5")[
  Take $n-O(1)$ independent rows of length $n$ with the inherited product law and adjoin any bounded number of prescribed linearly independent rows, with total count at most $n$. The probability of linear dependence has base at most $1/2$, uniformly over the prescribed rows.
] <prescribed>

#proof[
  Some random row occurs with nonzero coefficient in any dependence, since the prescribed rows are independent. Delete a candidate. The retained rows admit a unit normal, which we choose deterministically from those rows. A deleted row in their span must be orthogonal to this normal.

Consider the random part of the retained matrix. By @frames and @kernels with $d=1$ after transposition, the event that it has a compressible unit kernel vector has base at most $1/2$ plus any prescribed slack. Otherwise our normal is incompressible. Apply #K to the random part alone. Outside the exceptional set the independent deleted row passes the test with probability at most $(1/2+eta)^n$. Sum over candidates and let the slacks decrease to zero. All bounds are uniform in the prescribed rows.
]

== The rule for adaptive choices

The normal may depend on the exposed block $W$. Let $A(W)$ be an event on that block, $u(W)$ a selected unit normal and $q(W)$ its fresh-row atom at zero. For $l$ independent unrevealed vectors $Y_i$,
$
 pr(A(W), ⟨u(W),Y_i⟩=0 " for all " i) = bb(E) [1_(A(W)) q(W)^l].
$
If a choice exists only for some $W$, include existence in $A(W)$ and define $u$ arbitrarily elsewhere. For incompressible selections, #K bounds the right side by its exceptional probability plus $pr(A(W))(1/2+eta)^(N l)$. We may sum over possible exposed locations, provided each selection uses only the exposed entries.

= Rectangular exclusion <rectangular>

Take $m=n-j$ with $j≥1$ fixed. We first bound the part of the rank event missed by every listed row relation space,
$
   rk M ≤ m-d, quad "no listed space lies in the left kernel" .
$
Here the list $cal(H)_(m,d)(theta)$ uses fair mass even for the perturbed law. The target upper base is $theta a_d$. We separate kernels containing an incompressible normal from those consisting entirely of compressible unit directions.

== An incompressible left normal

On the rank event, some $m-d$ columns span the column space, padding a basis if necessary. For each candidate set expose just those columns and select an incompressible unit left normal if one exists. If the columns span, all $j+d$ remaining columns must be orthogonal to the selection. We test this necessary condition without conditioning on spanning.

Apply #K to the transpose of the exposed block, of size $(m-d) times m$. Summing over the $binom(n,j+d)$ choices gives base at most $(1/2+eta)^(j+d)$ for every small $eta>0$, hence at most $2^(-j-d)≤b_d$.

== A bounded set of rows <head-rows>

We will use the same two cases for rectangles and squares. Let $S$ be a bounded set of $s≥d$ row indices and call the corresponding submatrix $M_S$ the *head*. If the head already loses $d$ dimensions, then
$
  pr(rk M_S ≤ s-d, " no listed left witness") " has base at most " theta a_d.
$
Indeed, the columns of $M_S$ span one of finitely many spaces $U$ generated by subsets of the ternary grid on $S$. If $dim U≤s-d$, take a $d$-plane in $U^perp$ and extend by zero outside $S$. Fair mass above $theta a_d$ for $U$ would make this plane a listed witness. Every remaining $U$ has actual mass at most $theta a_d+o(1)$ by convergence on the finite grid. All $n$ columns must lie in it. Summing over $U$ and all $S$ up to a fixed size preserves the bound.

If $rk M_S≥s-d+1$, select $s-d+1$ independent rows using only the head. Together with the rows outside $S$ they give $m-d+1≤n$ rows, necessarily dependent on the rank event. Conditional on any such head, @prescribed bounds the base of this dependence by $1/2$. Thus a head event of base at most $a_d+epsilon$, intersected with the rank event and this higher head rank, has base at most $(a_d+epsilon)/2$.

== From approximate structure to a bounded head

Suppose now that every unit left normal is compressible. On the good norm event choose an orthonormal $d$-frame $Q$ in the left kernel. We show that either a bounded head almost supports $Q$, or @kernels alone gives the required probability bound. Fix a positive slack in the final base.

Take $0<tau<1/2$. Suppose $norm(Q_(S^c))_"F"≤tau$ for some set $S$ of bounded size $s$. Since $Q_S^top Q_S ⪰ (1-tau^2) I_d$, we have $s≥d$ and the least singular value is at least $sqrt(1-tau^2)>1/2$. Orthonormalizing $Q_S$ gives a frame $P$ on $S$ with
$
  norm(P^top M_S)_"F"≤2 norm(Q_(S^c)^top M_(S^c))_"F"≤2 tau K sqrt(n).
$
To get a test using only the head, take a deterministic Frobenius $u$-net of the orthonormal $s times d$ frames on $S$. Some net point $P'$ satisfies
$
  norm((P')^top M_S)_"F"≤(2 tau+u)K sqrt(n).
$
This condition depends only on $M_S$. To make its base at most $a_d+epsilon$, embed $P'$ by zeros in the full dimension and use @frames at $r_0$. If $(2 tau+u)^2 K^2<lambda r_0^2$, all but at most $lambda n$ projections have norm at most $r_0$. The binomial bound and a finite union over the net suffice uniformly for heads up to any fixed size. Drop the norm condition and apply the two rank cases of @head-rows.

It remains to set the size limit. Choose $r≤r_0$ with $sqrt(d) D_(b_d) r<tau$ and allow up to $ceil(d/r^2)$ rows. By @frames, any frame admitting no such head satisfies $q_r (Q,0)≤b_d$. Apply @kernels to this class of frames, imposing compressibility on the columns. The remaining base is at most $b_d$ plus arbitrary slack.

#note[*Order of choices.* Choose $K$ to suppress the norm error. At the fixed radius $r_0$, choose the head-test tolerance $lambda$ and probability slack, then $tau,u$. Next fix $r$ and the head size limit. Finally choose $nu,alpha$ for frames without such a head at radius $r$ and use #K with these parameters. Each head net is chosen before observing the matrix. Its size can depend on the fixed constants and stays bounded as $n$ grows.]

The residual event is independent of the auxiliary parameters. Letting the slack tend to zero gives the claimed upper base $theta a_d$.

= Square exclusion and overlaps <square>

Now let $d≥2$ and suppose $rk M≤n-d$ with no listed witness on either side. Deleting a row leaves a rectangle with defect at least $d-1$. We use its bound at the *same* $theta$ and show how the deleted row supplies the extra factor $1/2$ in the base.

== A relation on few indices

Suppose a nonzero row relation is supported on some $T$ with $abs(T)≤8(d-1)$. Choose $i in T$ with nonzero coefficient in that relation. Delete row $i$ to form $W$. Its rank is at most $n-d=(n-1)-(d-1)$.

If $W$ has no listed left witness, its rectangular residual event has base at most $theta a_(d-1)$. Given $W$, the deleted row must lie in the span of the other rows of $T$, of dimension at most $abs(T)-1$. The pivot bound gives conditional probability at most $p_n^(n-abs(T)+1)$. The product has base at most $theta a_d$. For fixed $T,i$ this argument covers every choice of real coefficients at once.

If $W$ has a listed left witness, extend its $d-1$ relations by zero at $i$. The short relation uses $i$ and is independent of them. On the union $S$ of their supports we have $rk M_S≤abs(S)-d$ and $abs(S)≤16(d-1)$, so @head-rows applies. Sum over polynomially many supports and transpose to cover short column relations as well.

== No short relation

Fix $epsilon>0$ and choose $nu,alpha$ by the two-kernel bound in @kernels. Suppose the right kernel contains an incompressible unit vector. Since $rk M<n$, we can delete a redundant row $i$, preserving the right kernel. A listed left witness in the retained matrix $W$ would supply a relation on at most $8(d-1)$ rows. Thus $W$ is in the rectangular residual event, of base at most $theta a_(d-1)$.

For each candidate $i$, use $W$ alone to select an incompressible unit right normal when available. Outside an exception of base zero, #K gives an additional factor of base at most $1/2+eta$ for the deleted row. Sum over $i$ and transpose for the left kernel.

If neither kernel contains such a vector, both have compressible $d$-frames. Hence the whole case of no short relation, independent of $nu,alpha$, has base at most $max(theta a_(d-1)(1/2+eta),a_d^2+epsilon)$. Send $eta,epsilon$ to zero and use $a_d^2≤b_d$.

== Counting the union

Each listed witness forces the rank event and has probability $h_n (H)^n$. On one side two distinct witnesses span at least $d+1$ dimensions of relations. Their intersection has probability at most $p_n^((d+1)n)$. For opposite sides keep only the disjoint strips outside their active sets, as in @kernels. Each strip gives $n-O(1)$ independent trials, so the intersection has base at most $a_d^2$.

There are polynomially many witnesses. The first two Bonferroni bounds, together with the residual estimates, give the expansion for the tail. At defect $d+1$ the same expansion bounds the tail base by $a_(d+1)=b_d$. Subtracting this tail proves the exact-defect statement. #h(1fr)$square$

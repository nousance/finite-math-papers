#import "style.typ": *
#let author-name = "David Remahl"
#show: manuscript.with(byline: author-name, short: "Beyond singularity: the uniform exponential rate for corank tails of random sign matrices")
#let topics = ("random sign matrices", "corank", "rank deficiency", "large deviations")
#set document(keywords: topics)
#set text(size: 11.9pt)
#set par(leading: 0.66em)
#titleblock(byline: author-name, [#text(size: 20pt)[Beyond singularity: the uniform exponential rate #linebreak() for corank tails of random sign matrices]], [
  #set par(leading: .55em)
  #set text(hyphenate: false)
  For an $n times n$ matrix $S_n$ of independent fair signs, we prove #box[$"Pr"("corank"_bb(R) S_n ≥ k)=2^(-(1+o(1))n k)$] uniformly for #box[$1≤k≤n-1$]. Linh and Vu [10] proposed this rate for fixed $k$. Hunter, Kwan, Sauermann and Sawhney [1] proposed it for all $k$. For each $epsilon>0$, one cutoff $N(epsilon)$ gives #box[$(1-epsilon)n k ≤ -log_2 p ≤ n k$] for this probability $p$ whenever $n≥N(epsilon)$. The proof combines Fourier analysis with constraints from a maximal subgroup. For $m times n$ sign matrices we obtain the same exponential rate for rank exactly #box[$m-k$] and rank at most #box[$m-k$], uniformly over #box[$1≤k<m≤n$]. Lean verifies the square and rectangular sign bounds (§10).
])
#block(above: 6pt, below: 2pt)[
  #label[Keywords]#h(7pt)#text(size: 9.2pt, fill: aside, sans(topics.join(" · ")))
]

= The result
Let $S_n$ be a real $n times n$ matrix with independent entries, each uniformly distributed on $lr({-1,1})$. Define $p(n,k) = "Pr"("rank" S_n ≤ n-k)$. In 2010 Tran Vinh Linh and Van Vu [10, p. 341] proposed that $-log_2 p(n,k)=(1+o(1))n k$ for each fixed $k≥1$. Vu [11, §4] repeated this formulation. Hunter, Kwan, Sauermann and Sawhney [1, p. 2] proposed the same rate for all $k$. For signs the uniform question concerns #box[$1≤k<n$], allowing $k$ to grow with $n$.

#block(inset: (x: 12pt, y: 10pt), fill: rgb("#eff6f3"), width: 100%)[
  *Theorem 1.* For every $epsilon>0$ there is $n_0$ such that, for all $n≥n_0$ and all #box[$1≤k<n$],
  $ 2^(-n k) ≤ p(n,k) ≤ 2^(-(1-epsilon)n k). $
  Equivalently, $sup_(1≤k < n) abs((-log_2 p(n,k))/(n k)-1) arrow.r 0$ as $n arrow.r infinity$.
]

The first $k+1$ rows agree with probability $2^(-n k)$. At $k=n$ the event is empty. Via the border identity below, Theorem 1 recovers the fair-bit cases of [2] for fixed $k$ and [4] for $k=o(sqrt(log n))$. Both papers also treat biased bits. At $k=1$, [5] gives the prefactor for signs (§11).

== Reduction to bits
Let $P(n,k)$ denote the analogous tail for independent fair bits. We track rank in Williamson’s border construction [8, Proposition 11]. For a sign matrix of order $n+1$, multiply rows and columns by signs to make the first row and column positive. Given the original border, this is a fixed sign change in each interior cell, leaving independent fair signs there. Subtract the first row from every other row. The lower right block is now $-2$ times a fair binary square, and the rank is one plus its rank. Thus $p(n+1,k)=P(n,k)$. For $0<epsilon<1$, applying the binary bound with $epsilon/2$ suffices once #box[$(1-epsilon/2)n≥(1-epsilon)(n+1)$], independently of $k$.

== The two estimates
Sections 2–4 give $P(n,k)≤2^(-n k+o(n^2))$ uniformly. For each $0<epsilon<1$, §§5–9 give $P(n,k)≤2^(-(1-epsilon/2)n k)$ for large $n$ and $1≤k≤rho_* n$, where $rho_*>0$ depends only on $epsilon$. We then choose the accuracy in the first estimate to cover the remaining $k$. Unqualified logarithms are binary, $ln$ is natural and $bb(E)$ denotes expectation.
#pagebreak()
= The number of compatible completions
Let $q$ be a fixed odd prime, $B_t={0,1}^t subset.eq bb(F)_q^t$, and $V$ an invertible $t times t$ matrix over this field. A row $y$ and a column $x$ in $B_t$ are compatible when $y V x in {0,1}$.

*Lemma 2.* Given $2/q < eta < 1$ and $gamma>0$, there is a constant $C_0≥1$ depending only on $q,eta,gamma$ with the following property. If $X,Y subset.eq B_t$ are nonempty and more than an $eta$ fraction of their pairs are compatible, then
$ |X| |Y| ≤ K_t := C_0 2^((1+gamma)t). $
We prove the lemma in §§3–4. We first give the counting argument, which explains why the product of the two sizes matters.

== Rank and the remaining corner
Over $bb(F)_q$ a rank-$t$ binary matrix contains an invertible $t times t$ submatrix $U$. Fix its row and column sets. There are at most $2^(t^2)$ choices for its entries. Put $R=n-t$. The remaining data consist of $R$ adjacent binary rows and $R$ adjacent binary columns of length $t$. Each entry of the opposite corner must equal $y U^(-1) x$ by the Schur complement. This includes repeated rows and columns. The rank-zero case contributes just one matrix.

For $X subset.eq B_t$ let $X_y$ denote the columns of $X$ compatible with $y$. For nonempty $X$ and $j≥1$, at most $frac(K_t, abs(X))$ rows have $|X_y|>eta |X|$, by applying Lemma 2 to the collection of all those rows. Consequently
$ sum_(y in B_t) |X_y|^j
  ≤ K_t |X|^(j-1) + 2^t eta^j |X|^j
  ≤ (K_t+2^(2t) eta^j) |X|^(j-1). $
For the empty set the inequality holds directly. The number of ways to choose $R$ compatible columns after exposing $R$ rows is the $R$th power of the final common neighborhood size. Sum over the last row first, then the next-to-last row, and continue until the exponent is zero. Thus the number of binary squares of rank $t$ over the prime field is at most
$ binom(n,t)^2 2^(t^2) product_(j=1)^R (K_t+2^(2t) eta^j). $

== Cost of the first few rows
Take $0 < gamma < 1$, $eta=2^(-1/gamma)$, then fix a prime $q>2/eta$. For $j≥gamma t$ each factor in the product has logarithm at most $(1+gamma)t + log(C_0+1)$. The other factors cost at most $t$ additional bits each. Including pivot locations, the logarithm is bounded by
$ t^2 + R(1+gamma)t + gamma t^2 + O_gamma (n)
  ≤ n t+2 gamma n^2+O_gamma (n). $
Reduction modulo a prime cannot increase the rank of a binary matrix, by the minor criterion. Sum over $t≤n-k$, divide by $2^(n^2)$, then let $gamma$ decrease. This gives the first estimate, subject to Lemma 2.

#pagebreak()
= A restriction estimate on the cube
Fix $q$ and $0 < alpha < log q$. Put $e_q (z)=exp(2pi i z/q)$. For every sufficiently large integer $l$, simultaneously for all $t$ and $X subset.eq B_t$,
$ q^(-t) sum_(xi in bb(F)_q^t) abs(sum_(x in X) e_q (xi dot x))^(2l)
  ≤ |X|^(2l-alpha). $ <restrict>

== One coordinate
Set $h=1-alpha/(2l)$. It suffices first to show that for all $s in [0,1]$, with $zeta$ uniform on the $q$th roots of unity,
$ bb(E)_zeta abs((1-s)^h + zeta s^h)^(2l) ≤ 1. $ <scalar>
By symmetry assume $s≤1/2$. Write $A=(1-s)^h$, $B=s^h$. We can take $l≥alpha$.

*Near zero.* Choose a small positive constant $c$. For $0 < s≤c/l$ set $u=B/A$ and $v=l u$. Uniformly in this interval for large $l$,
$ v^2/(l s) ≤ 4 l s^(1-alpha/l) ≤ 4 c (l/c)^(alpha/l) ≤ 8 c. $
Choose $c$ so that $8c^2≤1$ and $16 exp(2)c≤1$. Then $v≤1$. In expanding $(1+zeta u)^l (1+overline(zeta)u)^l$, the linear terms average to zero. The absolute sum of all terms of degree at least two is bounded by
$ (1+u)^(2l)-1-2l u ≤ exp(2v)-1-2v ≤ 2 exp(2) v^2 ≤ l s. $
Multiplication by $A^(2l)=(1-s)^(2l-alpha)≤exp(-l s)$ proves @scalar. Equality holds at zero.

*Other values.* Hölder interpolation between powers $1$ and $1/2$ gives
$ (A+B)^(2l) ≤ (sqrt(1-s)+sqrt(s))^(2alpha) ≤ 2^alpha. $
For $zeta≠1$ we have
$ abs(A+zeta B)^2/(A+B)^2 = 1-(2A B(1-"Re" zeta))/(A+B)^2 ≤ 1-c_q s $
with a constant $c_q>0$, since $A≥1/2$, $B≥s$ and $A+B≤2$. For $s≥c/l$, the average in @scalar is bounded by the interpolation envelope times the fixed factor $[1+(q-1)exp(-c_q c)]/q<1$. The envelope tends to one at zero. This proves the claim up to some fixed small $s_0>0$. For $s≥s_0$ the product is at most $2^alpha [1+(q-1)exp(-c_q l s_0)]/q < 1$ eventually.

== More coordinates
We use the tensorization of [9, Lemma 18], credited there to Chang et al. The cyclic estimate @scalar supplies its one-coordinate input. Split $X$ by the final bit. Expand the $2l$th power and average over the last frequency. Only monomials whose exponents on the second half and its conjugate agree modulo $q$ remain. Taking absolute values, Hölder and induction bound each term by the corresponding monomial with inputs $|X_0|^h,|X_1|^h$. The surviving binomial coefficients are nonnegative. The resulting monomials sum to $bb(E)_zeta abs(|X_0|^h+zeta |X_1|^h)^(2l)$. For nonempty $X$ this is at most $|X|^(2l-alpha)$ by @scalar with $s=|X_1| slash |X|$. Empty sets and dimension zero are immediate. This proves @restrict.
#pagebreak()
= Two applications of the same moment estimate
Take $alpha=(log q)/(1+gamma)$ and choose $l$ as in §3. For a nonempty $D subset.eq B_t$ put
$ phi_D (xi)=bb(E)_(x∈D) e_q (xi dot x). $
@restrict reads
$ sum_xi |phi_D (xi)|^(2l) ≤ q^t |D|^(-alpha). $
The normalization by $|D|$ is important. The first use bounds the largest atom of a random sum. The second use estimates a moment on all frequencies.

== From a binary incidence to a biased character
Choose $x,y$ independently and uniformly from $X,Y$. If $"Pr"(y V x in {0,1})>eta$, expand the indicator of $lr({0,1})$ in additive characters. Its constant coefficient is $2/q$ and the sum of absolute values of all coefficients is at most 2. Some $c in bb(F)_q$ with $c≠0$ satisfies
$ abs(bb(E)_(x,y) e_q (c y V x)) ≥ lambda := (eta-2/q)/2>0. $

Let $Z$ be the sum of $l$ independent copies of $y$ minus the sum of $l$ further independent copies. For each fixed $x$, raise the modulus of the conditional mean $bb(E)_y e_q(c y V x)$ to the power $2l$, then average over $x$. Jensen's inequality gives
$ lambda^(2l) ≤ bb(E)_x abs(bb(E)_y e_q (c y V x))^(2l)
  = bb(E)_Z phi_X (c Z V). $
On the other hand, Fourier inversion and the moment estimate on $Y$ give, for every $z$,
$ "Pr"(Z=z) ≤ q^(-t) sum_xi |phi_Y (xi)|^(2l) ≤ |Y|^(-alpha). $

== Why the two sides multiply
Apply Jensen once more. Since $Z arrow.r.bar c Z V$ is a bijection on the ambient space,
$ lambda^(4l^2) ≤ bb(E)_Z |phi_X (c Z V)|^(2l)
  ≤ |Y|^(-alpha) sum_xi |phi_X (xi)|^(2l)
  ≤ q^t (|X| |Y|)^(-alpha). $
Taking the $alpha$th root and using $q^(1/alpha)=2^(1+gamma)$ proves Lemma 2 with $C_0=lambda^(-frac(4l^2,alpha))$. This completes the proportional-corank estimate.

#refnote[Approximate duality [3, Theorem 3.7] gives a substitute for Lemma 2 at $q≥4 slash eta$, sufficient for §2. We explain the reduction in §11. The proof above uses the cyclic moment estimate and allows every $eta>2/q$.]

== Why change the modulus?
For constant $k$, the first estimate permits much more error than the leading term. A different count starts with the kernel. With $k$ freely prescribed pivot coordinates and a modulus $2^J$, each nonpivot coordinate typically costs $J k$ bits. The chance that a row satisfies the prescribed equations should be close to $2^(-J k)$. If so, after paying for all $n-k$ nonpivot coordinates, the saving is $J k^2$ bits. The choice $J k approx n$ gives exactly the scale we need. The rest of the proof handles the exceptions to this heuristic.
#pagebreak()
= Lifting a kernel and choosing a block
Fix $0 < delta < 1/8$ and $0 < tau < 1/2$. Later we will take $tau$ so small that its binary entropy is below $delta$. Put
$ beta=delta/8, quad m=floor(beta n), quad J=floor((1-delta)n/k), quad a=n-k-2m. $
All subsequent estimates hold uniformly for large $n$ and $1≤k≤rho n$ with $rho$ a sufficiently small positive constant depending only on $delta,tau$. Section 9 gives simultaneous choices and sets $rho_*=rho/2$. Write $D_j=bb(Z) slash 2^j bb(Z)$ and $U=D_J^k$.

== A full family of normals
A binary matrix $M$ of rational rank at most $n-k$ has, after ordering the coordinates, a group homomorphism $V:U arrow.r D_J^n$ with
$ V(z)_i=z_i quad (1≤i≤k),quad M V(z)=0 quad (z in U). $
Indeed, clear denominators in a nonzero rational kernel vector and divide out the common power of two. At an odd entry normalize it to one modulo $2^J$. Delete this column. Rank cannot increase, so the reduced matrix still has deficiency at least $k-1$ relative to its number of columns. Repeat, reinserting zeroes at deleted coordinates. Subtract suitable multiples of the later vectors from each earlier vector to obtain identity pivot coordinates. This argument works for rectangular matrices throughout the induction. For integer matrices rank over the rationals equals real rank by the minor criterion.

Suppose $M$ has no nonzero kernel vector of weight at most $tau n$ modulo two. Every $V(z)≠0$ then has weight greater than $tau n$. Repeated doubling gives an element of order two supported within its support. Replacing the entries $0,2^(J-1)$ of that element by $0,1$ gives a nonzero kernel vector modulo two.

== Choosing the middle block after the lift
Fix an integer $L$ with $beta(L-1)>12$ and take $J≥L$. At most $2^(L k)$ elements of $U$ are killed by $2^L$. Each nonzero one has at least $tau n-k$ nonzero nonpivot entries in its lift. Choose a uniform set of $m$ nonpivot positions. With probability at least $1/2$ every such vector has at least $tau m/8$ hits.

To see this, for one vector the hit fraction among nonpivots is at least $tau/2$. If $W$ counts misses, expansion of $2^W$ by subsets of designated misses bounds its expectation by $(2-tau/2)^m$ using sampling without replacement. Hence
$ "Pr"("hits" < tau m/8) ≤ 2^(tau m/8)(1-tau/4)^m ≤ 2^(-tau m/8). $
Take $rho$ small enough that $L k+1≤tau m/8$ for all large $n$. A union bound over the low-order parameters then suffices. Choose one lift for each eligible matrix before this random choice. Within each ordered pivot placement, average over blocks independently of the matrix. Some fixed block works for at least half the assigned matrices. This costs a factor two for fixing the block and at most $n^k$ for the pivot positions. Order the nonpivot positions in three blocks of lengths $a,m,m$, with the selected block in the middle.
#pagebreak()
= Smoothing a binary sum in three blocks
Use the lengths $a,m,m$ from §5. Let $G$ be a finite abelian group killed by $2^J$, with $g=|G|≤2^(J k)$. Choose $n-k$ elements $v_i$ of $G$ independently and uniformly. For fixed $v$ let $f(z)=g "Pr"_x (sum_i x_i v_i=z)$, with the $x_i$ independent fair bits. For a complex character $chi$ of $G$ put
$ B(chi)=product_(i " middle") abs((1+chi(v_i))/2). $
*Lemma 3.* Fix $delta,tau$ as in §5. For sufficiently large $A=A(delta)$, sufficiently small $rho=rho(delta,tau,A)>0$, all large $n$ and $1≤k≤rho n$, uniformly in the above groups,
$ "Pr"_v (max_z f(z)>1+delta/2, quad B(chi)≤2^(-A k) " for all " chi≠1) ≤ 2^(-20 n k). $
Extra fixed group elements with independent fair binary coefficients are allowed. Their convolution cannot increase the maximum.

== A counting observation
Put $s=floor(m/2)$. A set of $S≥2^(s+1)$ binary vectors of common length contains at least $(S/2)^s$ ordered $s$-tuples independent modulo two. At each step at most $2^s$ points are excluded by the current span. For any such tuple the corresponding sums against independent uniform $v_i$ are independent uniform elements of $G$. The coefficient matrix has an odd-determinant square minor, invertible modulo $2^J$. Thus the map onto $G^s$ is surjective, with all fibers equally large.

For a block of length $u$, fix a target set of density $d$ in $G$ independently of this block. The expected number of independent tuples all landing there is at most $(2^u d)^s$. If at least a fraction $b$ of masks hit this set, with $2^u b≥2^(s+1)$, comparison gives probability at most $(2 d/b)^s$.

== Applying the observation twice
Write $f_0,f_1$ for the first and first-two-block densities. Set $e_0=delta/4$ and choose $C$ large. At a point with $f_0>2^(C k)$ the fiber has size greater than $2^(a+C k)/g≥2^(s+1)$ by the bounds in §9. The probability of such a point is at most $g (2^(1-C k))^s$. Otherwise both maxima are at most $2^(C k)$. On the stated spectral event, Parseval with uniform measure gives
$ bb(E)_z |f_1 (z)-1|^2 ≤ 2^(-2A k) bb(E)_z f_0 (z)^2 ≤ 2^((C-2A)k). $
Thus $D={z:f_1 (z)>1+e_0}$ has density at most $e_0^(-2) 2^((C-2A)k)$. Condition on the first two blocks. If $f(z)>1+2e_0$, more than a fraction $e_0 2^(-C k)$ of final masks must land in $z-D$. This represents at least $2^(s+1)$ masks when $rho$ is small. The second error is at most
$ g (2e_0^(-3) 2^((2C-2A) k))^s. $
Since $s≥beta n/3$ eventually and $g≤2^n$, choosing first $C$ and then $A$ large makes the sum at most $2^(-20 n k)$, including at $k=1$. For instance, take $C-1≥66 slash beta$ and $2A-2C-1-3log(1 slash e_0)≥66 slash beta$, then require $C rho≤beta slash 4$. The bounds on $rho$ in §9 ensure both mask counts. Each error is at most $2^(-21 n k)$. This proves Lemma 3.

#pagebreak()
= A maximal subgroup and the first crossing
An element $w in D_J$ has phase $e(w)=exp(2pi i w/2^J)$. Let $b(w)=|(1+e(w))/2|$. For a lift $V$ as in §5 define a forbidden set of parameters
$ F={z in U∖{0}: product_(j " middle") b(V(z)_j)>2^(-A k)}. $
Among the nonzero elements killed by $2^L$, the largest possible value of $b$ is strictly less than one, uniformly in $J≥L$. By the middle-block property, no such parameter belongs to $F$ when $rho$ is sufficiently small.

== Counting all graphs over a projected subgroup
For $P≤U$ let $g=|P|$ and $G="Hom"(P,D_J)$. A graph over $P$ retains the pivot projections. Its other coordinates are arbitrary $v_i in G$. The group $G$ has order $g$, and its characters are exactly $v arrow.r.bar e(v(z))$ with $z in P$. Both facts follow by decomposing $P$ into cyclic groups of orders dividing $2^J$. Thus there are $g^(n-k)$ graphs. Call a graph quiet if every nonzero parameter has middle product at most $2^(-A k)$.

Let $pi_0$ be the probability that one independent fair binary row annihilates the graph, meaning that its dot product with each graph vector is zero in $D_J$. This event asks for zero in the binary sum in $G$, including the $k$ fixed pivot projections. For the entire matrix the probability is $pi_0^n$. Lemma 3 bounds the fraction of graphs that are quiet but have $g pi_0>c:=1+delta/2$ by $2^(-20 n k)$.

If any quiet graph annihilated by $M$ has $g pi_0>c$, restrict to a chain from the trivial subgroup to $P$ with successive index two. The restricted graphs are still quiet and annihilated by the matrix. The normalized mass starts at one and can decrease. At each step $g$ doubles and $pi_0$ cannot increase. Hence a first crossing satisfies $c < g pi_0≤2 c$. For a given subgroup the probability of an annihilated graph at that crossing is at most
$ g^(n-k) 2^(-20n k) (2c/g)^n ≤ 2^(-20n k+2n). $
Every subgroup of $U$ is generated by at most $k$ elements, since its subgroup of elements killed by two has size at most $2^k$. There are at most $2^(J k^2)≤2^(n k)$ choices. A union over these subgroups covers the first crossing on every chain. Thus this case contributes at most $2^(-17 n k)$ per layout.

== Retaining every possible quiet direction
Choose $P$ maximal by inclusion among subgroups disjoint from $F$ and containing all elements killed by $2^L$. In cyclic coordinates of $P$,
$ P=⨁_(i=1)^k ⟨u_i⟩, quad "ord"(u_i)=2^(r_i), quad L≤r_i≤J. $
Indeed the two-torsion forces $k$ factors, and the group of points killed by $2^L$ has the full size $2^(L k)$, forcing all lengths to be at least $L$. Write $I={i:r_i < J}$, $b_0=|I|$ and $D=sum_i (J-r_i)≤b_0 J$. Then $g=2^(J k-D)$.

#pagebreak()
= The price of each deficient direction

For every $i in I$, the element $u_i$ has order less than $2^J$. Each of its ambient coordinates in $D_J^k$ is even, so there is $y_i in U$ with $2 y_i=u_i$. No such $y_i$ belongs to $P$, since $u_i$ is a cyclic basis vector of P. Adjoining $y_i$ gives a subgroup of index two over $P$. By maximality, it contains $w_i in F$. Necessarily
$ w_i in y_i+P, quad z_i:=2w_i in u_i+2P. $
The $w_i$ are parameters of the full lift. The $z_i$ are visible inside P.

== Simultaneous evaluations
Fix any such family $z_i$. Each $v in G="Hom"(P,D_J)$ is an independent choice for a nonpivot coordinate. If $v$ is uniform, then conditional on its coset modulo the subgroup killed by $2^L$, the evaluations $(v(z_i))_(i in I)$ are independent uniform elements on shifted grids of $2^L$ points.

Indeed, a homomorphism taking values in the order-$2^L$ subgroup of $D_J$ can assign arbitrary independent values there to all $u_j$, because $r_j≥L$. The coefficient matrix of the $z_i$ on the selected basis vectors is the identity modulo two and hence invertible modulo $2^L$. Uniformity follows by counting the fibers of this surjective homomorphism. No assertion of independent evaluations on the entire ambient group is needed.

== A bounded moment on every shifted grid
Put $U_0 (x)=(3+"Re" e(x))/4$ for $x in D_J$. Then $0≤U_0≤1$ and
$ b(w)^4=((1+"Re" e(w))/2)^2 ≤ (1+("Re" e(w))^2)/2 = U_0 (2w). $
There is an integer $T=T(L)>0$ such that on every shifted grid the sum of $U_0 (x)^T$ is at most two. On the unit circle a sufficiently short arc about one contains at most one of these equally spaced points. Outside it the base is uniformly less than one. This works for all $J≥L$.

Each forbidden witness gives $product_(j " middle") U_0 (v_j (z_i))≥2^(-4A k)$. Multiply all these inequalities and take the $T$th power. By the conditional grid law and independence across the $m$ middle coordinates, Markov's inequality bounds the fraction of graphs satisfying all of them by
$ 2^(4 A k T b_0) (2^(1-L))^(m b_0) ≤ 2^(-10 n b_0). $
The last step uses $beta(L-1)>12$, followed by a sufficiently small choice of $rho$. The estimate remains valid if $I$ is empty. For fixed $P$ choose a single cyclic basis before counting. There are at most $g^(b_0)$ choices of the projected witnesses. Their original lifts need never be enumerated. This moment calculation counts graphs for fixed $P$ and fixed projected witnesses. It makes no distributional assumption on the particular lift chosen from the matrix.

#pagebreak()
= Summing the bounds and deleting sparse columns
Fix $b_0$. There are at most $(J+1)^k 2^(k b_0 J)$ projected subgroups of this type. Indeed, the quotient $U slash P$ has $k$ or fewer cyclic factors, each of length at most $J$, and order $2^D$ with $D≤b_0 J$. Pad the lengths with zeros. For each ordered type any subgroup under consideration is the kernel of a homomorphism from $U$ to the chosen model of that type. There are at most $2^(k D)$ possible maps.

== The light case
Outside the first-crossing event in §7, the quiet graph has $g pi_0≤c=1+delta/2$. Fix the layout, $P$, its chosen basis and projected witnesses. Enumerate every quiet graph passing those tests with $g pi_0≤c$. The uniform draw in §8 counts such graphs. Each fixed graph has unconditional annihilation probability at most $(c/g)^n$. A union bound therefore costs at most
$ g^(b_0) g^(n-k) 2^(-10 n b_0)(c/g)^n
  = c^n g^(b_0-k) 2^(-10 n b_0). $
Here $g^(b_0)≤2^(n b_0)$, $g^(-k)≤2^(-J k^2+n b_0)$ and $2^(k b_0 J)≤2^(n b_0)$. Thus for each fixed ordering the sum over $b_0$ is at most
$ c^n (J+1)^k 2^(-J k^2) sum_(b_0=0)^k 2^(-7n b_0). $
Add the heavy case and the layout cost from §5. For large $n$ the probability of the rank event with no short kernel vector modulo two is at most
$ 4 n^k (k+1)(J+1)^k c^n 2^(-J k^2) ≤ 2^(-(1-4delta)n k). $
Indeed $J k≥(1-delta)n-k$, $log c≤delta$ and $k≤delta n$ after reducing $rho$. The remaining exponent costs $O(k log n)=o(n k)$ uniformly.

For example, with $k=1$ the full cyclic group contributes at most $c^n 2^(-J)$ per layout. Each of at most $J$ proper admissible subgroups has $b_0=1$ and contributes at most $c^n 2^(-10n)$. The crossing bound adds at most $2^(-17n)$.

== Removing the restriction
Choose $tau$ with $h_2 (tau)=-tau log tau-(1-tau)log(1-tau) < delta$. At most $2^(delta n)$ nonzero binary vectors have weight at most $tau n$, by the binomial theorem with weights $tau$ and $1-tau$. For each, select one coordinate in its support. If the vector lies in the binary kernel, the corresponding column is forced by all other columns modulo two, hence determined exactly. The probability is $2^(-n)$ independently of the submatrix obtained by deleting this column and the last row. Deleting a row and a column cannot increase rank. Thus
$ P(n,k)≤2^(-(1-4delta)n k)+2^(-(1-delta)n)P(n-1,k-1). $
For $k≤rho_* n$, $rho_*=rho/2$, the residual ratio $(k-j)/(n-j)$ never increases and $n-j≥n-k$ remains large. At depth $j≤k$ the exponent before the common loss is
$ sum_(i=0)^(j-1)(n-i)+(n-j)(k-j) = n k-j k+j(j+1)/2 ≥ n k-k^2. $
With $P(n-k,0)=1$, summation gives $(k+1)2^(-(1-4delta)(n k-k^2))$.

#pagebreak()
== One cutoff for both ranges
Fix a final sign tolerance $0<epsilon<1$. We record the choices together to exhibit their independence of $n,k$. First put $delta=epsilon/16$, choose $0<tau<1/2$ with $h_2(tau)<delta$ and fix $beta=delta/8$, $e_0=delta/4$. Take an integer $L$ with $beta(L-1)>12$ and choose $C$, then $A$, as in §6, so that
$ C-1≥66/beta, quad 2A-2C-1-3log(1 slash e_0)≥66/beta. $
Choose $T=T(L)$ from §8. Write $d_L=-log cos(pi/2^L)>0$. Fix a single $rho$ satisfying
$ 0<rho<min lr({delta, (1-delta)/(L+1), tau/2, (tau beta)/(32L), beta/(4C), (d_L tau beta)/(16A), 1/(4A T)}). $
For $k≤rho n$ the following checks hold simultaneously once $n$ is large.

*The middle block.* We have $J≥L$ and the hit fraction in §5 is at least $tau/2$. Since $m≥beta n/2$ eventually, $L k+1≤tau m/8$ and $A k≤d_L tau m/8$. At a hit, a nonzero coordinate of order at most $2^L$ has $b(w)≤cos(pi/2^L)$. Thus the low-order parameters pass the test in §7.

*Both mask counts.* With $s=floor(m/2)$, the logarithms of the two mask thresholds in §6 satisfy
$ a+C k-log g &≥ 6beta n+(C-1)k, \
   m-C k+log e_0 &≥ 3beta n/4 -1+log e_0. $
Each eventually exceeds $s+1$. Since $s≥beta n/3$ eventually, the two errors are each bounded by $2^(n-22 n k)$.

*The projected witnesses.* Using $m≥beta n-1$ and the last constraint on $rho$ gives
$ 4A k T-(L-1)m ≤ n-12n+(L-1) ≤ -10n $
eventually. This verifies the loss per direction in §8.

*Combining the estimates.* For $k≤rho_* n$ the recursion above and $log(k+1)≤k$ give a relative exponent loss at most $4delta+rho_*+1/n<epsilon/2$ eventually. Now take $gamma=epsilon rho/16$, $eta=2^(-1/gamma)$ and a fixed prime $q>2/eta$ in §2. For $k>rho_* n$ the error there, including the sum over ranks, is at most
$ 2gamma n^2+O_gamma(n) ≤ epsilon rho n^2/4 ≤ epsilon n k/2 $
for large $n$. The bit endpoint $k=n$ consists of the zero matrix. Take the maximum of the dimension cutoffs and apply the border identity in §1, increasing the cutoff once to allow the shift by one. This proves Theorem 1.
#pagebreak()
= Further consequences and formal scope

== Rectangles and exact rank
*Corollary.* Let $A$ be an $m times n$ matrix of independent fair signs with $m≤n$. For every $epsilon>0$, uniformly over $1≤k<m≤n$ with $n$ sufficiently large,
$ 2^(-n k) ≤ "Pr"("rank" A=m-k) ≤ "Pr"("rank" A≤m-k) ≤ 2^(-(1-epsilon)n k). $
For independent fair bits the bounds hold for $1≤k≤m≤n$.

Append $n-m$ independent rows. The rank increases by at most $n-m$, so the rectangular event implies the square event of Theorem 1. This also works for bits. Put $t=m-k$. When $j$ rows are independent, their span contains at most $2^j$ possible rows by projection onto $j$ independent coordinates. For $t≥1$, the first $t$ rows are therefore independent with probability at least $1-sum_(j=0)^(t-1) 2^(j-n)≥1-2^(-k)$. Require each remaining row to be the first row or its negative. For bits use the first row or zero. These two choices are distinct, giving conditional probability $2^((1-n) k)$. Since $(1-2^(-k)) 2^k≥1$, this proves the lower bound for exact rank. At $t=0$ the binary event consists of the zero matrix.

== What the Lean statements verify
The #link("https://github.com/nousance/finite-math-papers/releases/tag/corank-v1")[companion archive] (version 1) pins Lean and Mathlib 4.37.0. At its root, `Challenge.lean` states the two sign results, `Solution.lean` proves them and `comparator.json` selects both for comparison.

*Square tail.* `uniform_square` counts real sign matrices of rank at most $n-k$ and divides by $2^(n^2)$. The cutoff precedes the choice of $n,k$. The probability model in `FiniteMath/Corank/FairSigns.lean` uses one independent fair Boolean per cell. `Client.lean` in the same directory connects the two formulations and proves the uniform limit in Theorem 1.

*Rectangle.* `rectangular_exact_and_tail` gives the exact and tail bounds in the display above, including their logarithmic forms. The rectangular bit assertion is a separate deduction here. The formal argument can differ locally. For example, its restriction estimate uses arbitrary complex weights.

== Verification and earlier Lean work
Local runs checked the two statements and their axioms with Comparator and replayed the proofs using Lean, NanoDa and con-ron, with sandboxing disabled. The allowed axioms are propositional extensionality, classical choice and quotient soundness.

#link("https://github.com/google-deepmind/formal-papers-2025/blob/6ef2753ce1aa0af97ab518e696ca3cd9f6a75421/arxiv/2510.12933/Papers/arxiv_2510_12933/MainTheorem.lean#L193-L199")[Google DeepMind] formalized [1, Theorem 1.1], with an unspecified $c>0$ in $exp(-c n k)$. As of 16 December 2026, #link("https://leanprover.github.io/lean-eval-leaderboard/problems/annals_random_bernoulli_matrices/")[Lean Eval] lists nine accepted submissions for Tikhomirov’s singularity theorem [12], which includes the square sign case $k=1$. For $m<n$ and $k=1$, Xie’s #link("https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000020&version=1")[BooleanThreshold] formalization gives a #link("https://github.com/XinyuanXie-hub/BooleanThreshold/blob/20954df4139daa40da1659eaf5bbc44ab65350a7/Challenge.lean#L27-L33")[finer estimate] with a leading term and an error bound [13, Theorem 7].

*Contributions.* David Remahl directed the research. Astra 6.3 was the primary model for mathematical development, Lean formalization and drafting. Claude Fable 5.2 reviewed earlier drafts of both papers.

#pagebreak()
= Related results

For independent fair signs, Hunter, Kwan, Sauermann and Sawhney [1, Theorem 1.1] prove $exp(-c n k)$ as an upper bound for all $1≤k≤n$, with an unspecified absolute $c>0$. Polavarapu [6] obtains an analogous bound for independent real entries with maximum atom bounded by $b<1$, allowing different entry laws and a constant depending on $b$. Theorem 1 gives the conjectured coefficient $ln 2$ in the sign case for $1≤k<n$.

Song and Wang [4, p. 2, (1.3)] cite Vu [11] for the fair-bit version of the conjecture. The border reduction in §1 explains the change of law. For independent bits of fixed parameter #box[$0<p≤1/2$], Jain, Sah and Sawhney [2] give the sharp logarithmic rate for fixed $k$. Song and Wang [4, Theorem 1.1] allow $k$ to grow. For each $epsilon>0$ they give the upper bound $(1-p+epsilon)^(n k)$ for #box[$k≤c(p,epsilon)sqrt(log n)$]. Prescribing $k$ zero columns gives the lower bound $(1-p)^(n k)$. Since $c$ depends on $epsilon$, the sharp rate follows for #box[$k=o(sqrt(log n))$].

For signs, Tikhomirov [12] proved the $k=1$ exponent. Hu, Song and Wu [5, Corollary 1.2] give $p(n,1)=(2+o(1)) n^2 2^(-n)$. Gong [7, Theorem 1.1] obtains an additive error $2^(-n+C n^(1-alpha))$ in a least singular value bound, for absolute $C>0$ and $0<alpha<1$.

For $2≤m<n$, Xie [13, Theorem 7] gives the finer dependence probability $m(m-1)2^(-n)+O(2^(-n)exp(-c n))$ with absolute $c>0$, reaching the endpoint $m=n-1$ of the question of Kahn, Komlós and Szemerédi. The same estimate holds for rank exactly $m-1$ after possibly decreasing $c$. Indeed, padding by rows bounds the subtracted tail at deficiency two by $2^(-(2+o(1))n)$ from the square case. More generally, the fair-bit range of [4] already gives the corresponding rectangular logarithmic rates via the border identity, padding and the lower bound of §10. Our uniform estimate extends across deficiencies and does not determine their general multiplicative factors.

== A common proof method
The small-corank argument uses Tikhomirov’s inversion of randomness [12, pp. 3–4]. We draw constraints at random to count those with large concentration. The companion paper _Fixed corank of random matrices with finitely supported entries_ also smooths in three blocks and counts a first crossing. There the law may vary between problems, the deficiency is fixed, and typical strings and deletion on both sides permit a single chain of precisions. Here the deficiency may grow and §8 tests many directions simultaneously. Neither argument uses a theorem from the other.

== A second route to the incidence bound
For $q≥4 slash eta$ the bias in §4 is at least $1/q$, above the threshold $2/(3q^(3/2))$ in [3]. Use the nontrivial root $e_q(c)$ selected in §4. Applying the approximate-duality result of Bhowmick, Dvir and Lovett for odd primes, as stated in [3, Theorem 3.7], to $V X$ and $Y$ gives subsets of relative product size at least $2^(-O_q (t/log t))$ on which the pairing is constant. Pull back the first subset by $V^(-1)$. In the original coordinates the difference spans are orthogonal for the nondegenerate pairing, so their dimensions sum to at most $t$. Projecting each affine span onto independent coordinates bounds the product of the subset sizes by $2^t$. Hence $|X||Y|≤2^(t+O_q (t/log t))$, which fits the bound of §2 by enlarging $C_0$ for bounded dimensions.

#pagebreak()
= References
#block(inset: (left: 3pt))[
  #set text(size: 11.2pt)
  #set par(justify: false, spacing: 1em, leading: .60em)
  [1] Z. Hunter, M. Kwan, L. Sauermann and M. Sawhney. #link("https://research-explorer.ista.ac.at/download/22147/22151/2026_IMRN_Hunter.pdf#page=2")[On random matrices with large corank]. _International Mathematics Research Notices_ (2026), rnag126. See p. 2 and the #link("https://arxiv.org/pdf/2510.12933v1#page=1")[2025 preprint, p. 1].

  [2] V. Jain, A. Sah and M. Sawhney. #link("https://arxiv.org/pdf/2103.02467v1#page=1")[Rank deficiency of random matrices]. _Electronic Communications in Probability_ 27 (2022), no. 14.

  [3] Z. Hunter, A. Milojević, B. Sudakov and I. Tomon. #link("https://arxiv.org/pdf/2411.13510#page=14")[Disjoint pairs in set systems and combinatorics of low rank matrices]. Preprint arXiv:2411.13510, Theorem 3.7.

  [4] Z. Song and H. Wang. #link("https://arxiv.org/abs/2607.00495v2")[Rank deficiency of Bernoulli random matrices for growing corank]. arXiv:2607.00495v2 (16 July 2026), #link("https://arxiv.org/pdf/2607.00495v2#page=2")[(1.3)] and #link("https://arxiv.org/pdf/2607.00495v2#page=3")[Theorem 1.1].

  [5] X. Hu, Z. Song and X. Wu. #link("https://arxiv.org/pdf/2609.39463v2#page=2")[Sharp singularity asymptotics for discrete random matrices]. arXiv:2609.39463v2 (2026), Corollary 1.2.

  [6] A. R. Polavarapu. #link("https://arxiv.org/pdf/2606.25204v3#page=2")[Exponential Rank Bounds for Random Matrices]. arXiv:2606.25204v3 (2026), Theorem 1.1.

  [7] S. Gong. #link("https://arxiv.org/pdf/2612.05941v2#page=3")[The Spielman–Teng bound with the optimal exponential rate]. arXiv:2612.05941v2 (2026), Theorem 1.1.

  [8] G. M. Ziegler. #link("https://page.mi.fu-berlin.de/gmziegler/ftp/archiv/067zeroone.pdf#page=18")[Lectures on 0/1-Polytopes]. In _Polytopes — Combinatorics and Computation_, DMV Seminar 29, Birkhäuser, 2000, 1–41. See Proposition 11 (Williamson). DOI 10.1007/978-3-0348-8438-9\_1.

  [9] J. de Dios Pont, R. Greenfeld, P. Ivanisvili and J. Madrid. #link("https://arxiv.org/abs/2112.09352")[Additive energies on discrete cubes]. _Discrete Analysis_ 2023:13, #link("https://arxiv.org/pdf/2112.09352#page=12")[Lemma 18], Proposition 21 and Remark 22.

  [10] Tran Vinh Linh and Van Vu. #link("https://math.ac.vn/uploads/files/Bai1_LinhVan.pdf#page=7")[Random Matrices I: Combinatorial Problems]. _Acta Mathematica Vietnamica_ 35 (2010), 335–354. See §5, p. 341, immediately after (5.1).

  [11] V. H. Vu. #link("https://par.nsf.gov/servlets/purl/10352016#page=5")[Recent progress in combinatorial random matrix theory]. _Probability Surveys_ 18 (2021), 179–200. See §4, p. 183, after (2), the #link("https://arxiv.org/pdf/2005.02797v1#page=5")[2020 preprint, p. 5], and #link("https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2014.4/ICM2014.4.pdf#page=508")[ICM Seoul 2014, vol. IV, p. 494].

  [12] K. Tikhomirov. #link("https://doi.org/10.4007/annals.2020.191.2.6")[Singularity of random Bernoulli matrices]. _Annals of Mathematics_ 191 (2020), 593–634. See #link("https://arxiv.org/pdf/1812.09016v4#page=3")[pp. 3–4 of the preprint] for inversion of randomness.

  [13] X. Xie. #link("https://arxiv.org/pdf/2609.29756v2#page=5")[Boolean threshold functions, neuron capacity, and memory retrieval]. arXiv:2609.29756v2 (2026), Theorem 7.
]

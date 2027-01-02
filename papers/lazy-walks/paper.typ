#import "../template/article.typ": *
#let release-file = release-file.with(tag: release)
#let comparison = comparison.with(tag: release)
#show: article.with(
  title: "A sharp comparison for fair signs and lazy walks",
  display-title: [A sharp comparison for#linebreak()fair signs and lazy walks],
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  version: 2,
  keywords: ("relative anticoncentration", "lazy random walks", "equality cases"),
  msc: ("60G50", "60E15", "60C05"),
  abstract: [
    We compare an affine hit by fair signs with a lazy return on the same real vectors. Through step probability $1/8$ per direction, the sharp ratio is the larger of the pair ratio and the limit for long equal lists, raised to the rank. Above $1/8$ the ratios at nonzero targets are unbounded. We classify equality and determine when the next value at zero in rank at least two and the best value at nonzero targets cease to be attained. Biased bits add a single column as a candidate. We give the sharp range and equality cases. For fair signs we find the fixed-length optimum with unequal step probabilities past the pair crossing, through $1/8$ whenever the length is at most twice the rank.
  ],
)
#let prob = math.op("Pr")
#let avg = math.bb("E")
#let tr = math.op("tr")
#let hunter = "https://arxiv.org/pdf/2510.12933#page=2"
#let tao = "https://arxiv.org/pdf/math/0511215v2#page=13"
#let barthe = "https://arxiv.org/pdf/math/9705210#page=13"

= Introduction <intro>

#opening[
  Two walkers follow the same list of steps, possibly vectors. At each step the fair walker tosses a coin to go forwards or backwards. The lazy walker moves with probability $p$ in each direction and otherwise stays put. How large can the fair walker’s chance of hitting a chosen point be compared with the lazy walker’s chance of returning to the start?

  Take two equal steps. The fair walker returns with probability $1/2$. At $p=1/32$ the lazy walker returns with probability $451/512$, about 88%. This pair gives the largest ratio in one dimension. At $p=1/22$ it takes 734 equal steps to beat the pair among even lengths, and the supremum is approached only as the length grows. The same two examples determine the answer in every rank.
]

Let $A$ be a real matrix with $n$ columns and rank $k$, and let $b$ be any target in its codomain. Write $X$ for a vector of independent fair signs and $Y$ for a vector of independent lazy steps with probabilities $p,q,p$ at $-1,0,1$. Put
$
 q=1-2p, quad alpha=q^2+2p^2=1-4p+6p^2,
 quad M=prob(A X=b), quad Z=prob(A Y=0).
$
Let $p_*≈0.0452051$ be the unique solution of $32p alpha^2=1$ in $(0,1/8]$.

#theorem(main: true)[
  For $0<=p<=1/8$ we have
  $
    M<=gamma^k Z, quad gamma=max lr({1/(2 alpha),sqrt(8p)}).
  $
  At each fixed positive rank the supremum of $M slash Z$ over all lengths, matrices and targets is $gamma^k$, even with $b=0$.

  For #box[$0<p<=p_*$] equality holds exactly when $b=0$ and, after permuting columns and changing individual column signs, $A$ has the form
  $
    (v_1,v_1,v_2,v_2,dots,v_k,v_k,0,dots,0)
  $
  with $v_1,dots,v_k$ linearly independent. Allow any number of zero columns. For $p_*<p<=1/8$ the inequality is strict at positive rank. At rank zero equality means $b=0$. At $p=0$ equality means every choice of signs outside a column basis extends to a sign solution.
] <main>

#caveats[
  The lazy target is always zero. For $1/8<p<1/2$ the ratio is unbounded at every positive rank even at target zero. At $p=1/2$ the walks coincide, so $M=Z$ at zero, but ratios at nonzero targets are unbounded even with $Z>0$ (@sharpness).
]

== The optimal base

Each independent pair must cancel separately. A fair pair cancels with probability $1/2$, a lazy pair with probability $alpha$. Thus $M=2^(-k)$ and $Z=alpha^k$. Up to and including $p_*$ the comparison is
#eq[$ (2 alpha)^k M <= Z. $] <bound>
In this range the least nonnegative base uniform over matrices and affine targets is
#eq[$ gamma_("opt") (p) = 1/(2(1-4p+6p^2)) = 1/2+2p+5p^2+O(p^3) quad (p arrow.r 0^+). $] <optimum>
Beyond $p_*$ through $1/8$ the least base is $sqrt(8p)$. Both conclusions hold for rational subspaces and above any fixed rank cutoff, using the examples at zero.

For small positive $p$, fixing one sign instead of a pair gives the best nonzero-target ratio. A signed triple replacing two pairs gives the second ratio at zero for $k>=2$. Both give way to limits before $p_*$, at different probabilities (@gap).

== Previous work

*The comparison question.* Hunter, Kwan, Sauermann and Sawhney #cited("HKSS")[Proposition 2.1] prove $M<=gamma^k Z$ for $0<p<=1/32$, subspaces and shifts in $bb(Q)^n$, with an absolute $gamma<1$ and a lower cutoff on $k$. For $k>0$ take $d$ copies in direct sum with the target repeated. Once $d k$ reaches the cutoff, independence gives $M^d<=gamma^(d k) Z^d$. Taking $d$th roots removes the cutoff. The rational reduction below then gives their bound for real matrices. Their #link(hunter)[following remark] asks how the base depends on $p$ and suggests the limit $1/2$. Formula @optimum gives the exact base and confirms that limit. See @biased[Section] for Polavarapu’s comparison for biased bits and real inputs.

Taking absolute values in Fourier inversion loses too much for the sharp base. For $A=I_k$ the left side of #cited("HKSS")[preprint, (3.1)] is $(2 slash pi)^k$, since the mean of $abs(cos x)$ is $2 slash pi$. As $Z=q^k$, the base in that integral comparison must be at least $2 slash (pi q)$.

*The scalar comparison.* Kahn, Komlós and Szemerédi #cited("KKS")[Theorems 2–3 and §4 after (42)] used Halász’s Fourier method #cited("H75")[pp. 144–145, 148] for one integer row, including the largest shifted atom. Their mixture has $p=lambda exp(-lambda) slash 2$ per direction. For small $lambda$, choose $floor(1 slash sqrt(12lambda))$ in Theorem 2 to get a factor $O(sqrt(p))$ for sufficiently large support depending on $p$. See also Tao and Vu #cited("TV2")[§3, p. 6].

At $p=1 slash 32$ Tao and Vu #cited("TV3")[Lemma 6.2], #cited("TV")[Lemma 9.2, p. 626, $mu=1$] state $M slash Z<=1 slash 2+o(1)$ at zero if the hyperplane is spanned by sign vectors and its normal has more than $log log n$ nonzero entries. We give a version of their level-set argument #cited("TV3")[§7, (16)–(20)], #cited("TV")[pp. 629–630] uniform in the target as the support size $m$ grows. Map the rational span of the entries and target linearly to $bb(Q)$, separating distinct values among the fair sums, lazy sums and target. This avoids only finitely many hyperplanes and preserves support. Clear denominators.

For the resulting integers $a_i$ put $f(t)=product_i abs(cos(pi a_i t))$ and $g(t)=product_i (1-sin^2(pi a_i t) slash 8)$ on $bb(R) slash bb(Z)$. Writing signs as doubled bits minus one, Fourier inversion gives $M<=integral f$ and $Z=integral g$. We have $f<=g^4$ by $(1-x slash 8)^4>=1-x slash 2>=sqrt(1-x)$ for $0<=x<=1$. Also $f(t)f(t')<=g(t+t')^2$ since
$ abs(cos u cos v)<=(1+abs(cos(u+v))) slash 2 <= 1-sin^2(u+v) slash 4 <= (1-sin^2(u+v) slash 8)^2. $
By Hölder $delta=2 integral f<=2 integral_0^1 abs(cos(pi t))^m dif t=o(1)$. For $s>delta$, $lr({f>s})$ has measure at most one half. Its sum with itself lies in $lr({g>s})$ and has at least twice its measure. Indeed both level sets are finite unions of intervals. Restrict to the equally spaced grid of prime order, apply Cauchy–Davenport and pass to the limit. Integrating in $s$ above $delta$ gives $integral (f-delta)_+<=Z slash 2$. Since $min(f,delta)<=delta^(3 slash 4)f^(1 slash 4)<=delta^(3 slash 4)g$, this proves the bound. Even lists of ones give the limiting ratio $1 slash 2$. Over all lengths the sharp rank-one ratio at this $p$ is $256 slash 451$.

*The endpoint.* Tao and Vu compare largest atoms for integer weights #cited("TV")[Lemma 5.1, (3)] and for steps in torsion-free abelian groups #cited("TV4")[Definition 1.1, (9) and Lemma 3.1(iii)]. Take the real columns of $A$ as steps and $Q$ a singleton. For $0<p<=1 slash 8$ the total movement probabilities $mu=1$ and #box[$mu'=2p$] satisfy $mu'<=mu slash 4$. Thus $M<=max_t prob(A Y=t)=Z$. Each lazy step is a difference of independent Bernoulli bits of bias $u$ with $u(1-u)=p$. Cauchy–Schwarz then gives the last equality (@merging).

Liang, Yu and Yu #cited("LYYS")[Lemma 2.5 and the remark after (2.1)] bound any affine hit for independent real inputs by a return probability. They subtract independent copies and keep each difference independently with probability $1 slash 2$, setting the others to zero. For signs this gives the law of $2Y$ at $p=1 slash 8$, the largest value allowed by the pointwise comparison of Tao and Vu #cited("TV3")[#link("https://arxiv.org/pdf/math/0411095v1#page=24")[v1, §8.12]], #cited("TV2")[§3, p. 7]. For an earlier characteristic function comparison with retention at most $1 slash 4$ ($p<=1 slash 16$ for signs) see Campos, Jenssen, Michelen and Sahasrabudhe #cited("CJMSL")[Lemma V.1].

The pointwise argument already allows different probabilities. For $0<=p_i<=1 slash 8$,
$
  1-4p_i sin^2 x-abs(cos x)
  = (1-abs(cos x))^2 slash 2+(1 slash 2-4p_i) sin^2 x>=0.
$
A nonzero column gives strictness almost everywhere, so $M<Z$ at positive rank by @several-bases. In @variable we seek the sharp factor at fixed length.

*Balancing.* Barthe’s determinant objective #cited("Bar")[#link(barthe)[Proposition 6]] relates diagonal scaling to the convex hull of basis indicators. Dvir, Saraf and Wigderson #cited("DSW")[Theorem 5.4] state the rescaling theorem for weights in the relative interior of this hull. The elementary argument in @balancing uses just two bases and a fixed tolerance. In @finish-range we scale up to four bases at once.

*The largest lazy atom.* Tao and Vu #cited("TV")[proof of Lemma 5.1, #link(tao)[equation (8)]] give a zero-shift maximum for integer weights with total movement probability $mu=2p<=1/2$. For strictness apply the even-sum lemma of Juškevičius and Kurauskas #cited("JK")[#link("https://arxiv.org/pdf/1912.08770v2#page=2")[Lemma 1]] to $A U$ and $-A U'$ for independent copies as in @merging. Equality at a nonzero shift would make a finite nonempty support invariant under that shift.

For independent bits #cited("MMR")[Lemma 5.3] or more generally for independent finitely supported log-concave integer variables #cited("MM")[Theorem 3.1], one can replace nonzero real coefficients by signs without decreasing the largest atom. This gives no lower bound on the original $Z$. Replacing $(1,2)$ by signs increases $Z$ from $q^2$ to $alpha$ for $p>0$. For general iid lattice inputs the signed comparison of #cited("JK")[preprint, §5, Conjecture 1] fails. For each $m>=1$ the preprint contributed by Beauchamp #cited("Beau")[Theorem 1] gives a law on $7^m$ integers for which $(1,1,-2)$ at zero beats the best signed atom by a factor $(17 slash 16)^m$. This leaves the even-sum lemma intact.

Zaitsev #cited("Zai")[Theorem 2, (5)] keeps the vector coefficients fixed and changes the iid law. His comparison of largest atoms uses symmetric compound Poisson steps and a dimension-dependent factor. We use three-point steps and determine the sharp factor.

== Outline of the proof

*Reduction to rational matrices.* Take coordinates of the columns in a basis of their $bb(Q)$-span. The resulting rational matrix has rank $d>=k$, since the original columns are its image under a real linear map. Assume the target is reachable, as otherwise $M=0$. It too has rational coordinates in this basis. The two events are unchanged, since they test rational combinations. Thus the rational result gives $M<=gamma^d Z<=gamma^k Z$. For $gamma<1$ equality forces $d=k$, in which case the linear map is injective on the column span and preserves the whole affine fiber. At $gamma=1$ strictness for $d>0$ suffices. We take $A$ rational while proving @main.

*The elementary argument.* We first prove @bound with its equality cases through $p=1/32$. Its ingredients also give the later refinements for small step probabilities. For $0<p<=1/32$ and #box[$k>0$], assume #box[$Z<=(2 alpha)^k M$]. To shorten the list, we seek two distinct indices with
#eq[$ abs(avg [X_i X_j ∣ A X=b]) > 7/50. $] <correlated>
We call this conditional mean the correlation, without centering. After reversing one column if needed, the two signs then agree on more than 57% of hits. Impose this relation and merge the columns. If rank is preserved, the gain in fair probability outweighs the lazy cost. If rank falls, the target equations already force the tie (@merging).

To find the pair, condition two independent copies on a hit. Fixing where they agree imposes extra equations on the first copy. The parity estimate in @parity and the count in @copies bound the mean rank increase. Balancing two column bases in @balancing gives a conflicting lower bound unless @correlated holds.

*The full range.* @full-range[Section] first finds the two candidate constants from equal steps. For the upper bound, split the columns into a set containing several disjoint bases of its span and a remainder covered by independent sets in the quotient. On the first part, deleting one column at a time controls an orthogonal projection. This allows a change of variables in the Fourier integral, with an explicit one-dimensional estimate proved in @scalar-check[Appendix]. On the quotient, counting two copies again finds a pair to merge.

In the random matrix application (@application), a triple gives the first correction to the count of pairs for fixed $k>=2$. @gap[Section] compares it with all affine targets. @variable[Section] uses five disjoint bases and a reduction in the cost of certain singletons to handle unequal step probabilities. @biased[Section] adapts the change of variables and the two-copy count to biased bits and, after rescaling columns, arbitrary independent real inputs.

= A parity bound using two bases <parity>

We need a comparison retaining some columns to control the conditional signs in @copies. Write $Z_I$ for the lazy return probability on columns $I$ and assume $0<=p<=1/32$. Clearing denominators embeds the column group in an integer lattice, so it is free of rank $k$. In a basis of this group the column coordinates $a_i in bb(Z)^k$ generate $bb(Z)^k$. Their reductions $overline(a)_i$ therefore span $bb(F)_2^k$.

Choose a set $E$ indexing a basis of the reductions, then a set $F$ indexing a basis of the span $G$ of those remaining. Write $R$ for the unused indices and set
$
 r=|F|, quad ell=rk_(bb(F)_2) (overline(a)_i)_(i in R), quad d=rk_(bb(Q)) A_R.
$
Here $ell<=r<=k$ and $ell<=d$. Indeed, clearing denominators in a rational dependence and dividing out powers of two gives a relation with some odd coefficient, contradicting independence modulo two. To exchange $ell$ columns of $F$ for columns of $R$, take a residual basis $J subset.eq R$ modulo two. Extend it to a basis of $G$ using $H subset.eq F$ and put $F_0=F without H$. Thus $|J|=|F_0|=ell$. We claim
#eq[$ 2^k M <= Z_(R union F_0) <= Z_R, quad Z >= q^(k+r-ell) Z_(R union F_0). $] <fibres>

*Conditioning.* Assume $M>0$. Write $X_i=2B_i-1$ with independent fair bits. A hit means $S=sum_i a_i B_i=s$ for an integral $s$, since one solution exists. For each choice off $E$, exactly one setting on $E$ gives $S equiv s mod 2$. This event has probability $2^(-k)$ and leaves the other bits independent and fair.

Fix $theta in [0,1]^k$ and put $x_i=⟨a_i,theta⟩$, $u_i=sin^2 (pi x_i)$, $L_i=1-4p u_i$. Let $Phi$ be the conditional expectation of $exp(pi upright(i) ⟨S-s,theta⟩)$ on the parity event. The $E$ bits are determined by $sum_(i in F union R) overline(a)_i B_i in G$, so their phase is a function $g$ of this sum with $|g|=1$.

Expand $g$ in the characters $chi$ of $G$ under uniform probability measure. They form an orthonormal basis since the signs on a basis of $G$ are arbitrary and every nontrivial character averages to zero. Thus $sum_chi |hat(g)(chi)|^2=1$. Averaging the free bits yields
$
  Phi = exp(-pi upright(i)⟨s,theta⟩) sum_chi hat(g)(chi)
    product_(i in F union R) frac(1+chi(overline(a)_i)exp(pi upright(i)x_i),2).
$
#block(sticky: true)[Cauchy–Schwarz now gives]
$
 |Phi| <= (sum_chi product_(i in F union R) b_i (chi)^2)^(1/2),
 quad b_i (chi)=abs((1+chi(overline(a)_i) exp(pi upright(i)x_i))/2).
$

*Exchanging basis columns.* For $i in R without J$ pull out the bound
$
 b_i (chi) <= sqrt((1+abs(cos(pi x_i)))/2) <= sqrt(1-u_i/4) <= 1-u_i/8 <= L_i.
$
Split the remaining product on $H$ equally and apply Cauchy–Schwarz again. With $D_1=F_0$, $D_2=J$, the remaining square root is at most
$
 product_(a=1)^2 (sum_chi product_(i in H) b_i (chi)^2 product_(i in D_a) b_i (chi)^4)^(1/4).
$
Each $H union D_a$ is a basis. The two possible values of $b_i (chi)^2$ are $(1 plus.minus cos(pi x_i))/2$. Thus summing over independent signs gives one for each sum of squares and $1-u_i/2$ for each sum of fourth powers. Since $(1-u_i/2)^(1/4)<=1-u_i/8$, this gives $|Phi|<=product_(i in R union F_0)L_i$.

Integrating over the unit cube extracts the zero atom of the conditional integer vector $(S-s)/2$, since $exp(2 pi upright(i)⟨v,theta⟩)$ integrates to zero for nonzero $v in bb(Z)^k$ and one at zero. Each $L_i=q+2p cos(2 pi x_i)$ is the lazy characteristic factor. This proves the first bound of @fibres. Removing factors in $[0,1]$ increases the integral. Requiring the $k+r-ell$ omitted steps to vanish proves the last bound.

= Counting two independent copies <copies>

In @copies and @balancing assume $0<p<=1/32$, #box[$k>0$] and #box[$Z<=(2 alpha)^k M$]. Since $Z>=q^n>0$, also $M>0$. We use @fibres to control first the basis sizes, then the probability of each sign pattern on $E union F$. Put
$
  beta=-log q, quad lambda=log(alpha/q^2), quad Delta=k lambda+2d beta.
$
Logarithms are natural. By @fibres, $q^(k+r-ell)<=alpha^k$. Requiring zero steps on $E union F$ gives $q^(k+r) Z_R<=Z$. Take logs in the first and use $r<=k$ in the second to obtain
#eq[$ (k-r+ell) beta <= k lambda, quad 2^k M >= exp(-k lambda) Z_R. $] <logs>

*Conditioned signs.* Let $W$ be the $N=k+r$ signs on $E union F$ given $A X=b$. Fixing them before conditioning costs $2^(-N)$ and prescribes a target for $A_R$. Apply @fibres in the lattice of $A_R$. Its largest fair atom is at most $(2q^2)^(-d) Z_R$, since the exponent of $q$ is at most twice the rank $d$. With $h=r+d$, @logs gives
#eq[$ prob(W=w) <= frac(2^(-N) (2q^2)^(-d) Z_R,M) <= 2^(-h) exp(Delta). $] <atoms>

Quotient by the span of $R$, projecting the target too. Then $C W=c$ with full row rank $t=k-d$, since $E$ spans. Real and rational ranks agree by minors. Thus $h=N-t$ is the affine fiber dimension.

*The mask.* For an independent copy $W'$ the mask $T=diag(W_i W'_i)$ records where the two words agree. There are at most $2^(r+ell)$ masks. Adding the parity equations cancels the targets. In the bit sum modulo two, the $r$ bits on $F$ and one element of the residual span determine the $E$ bits, hence all entries of $T$ by $(2B_i-1)(2B'_i-1)=1-2(B_i ⊕ B'_i)$.

Each realized $T$ requires $C W=c$ and $C T W=c$. Measure the extra rank by
$
 m(T)=rk binom(C,C T)-t, quad kappa=avg [m(T)],
$
stacking the two row blocks. The resulting fiber has dimension $h-m(T)$, hence at most $2^(h-m(T))$ sign vectors since signs outside a column basis determine the rest. Each word fixes $W'=T W$. Independence and @atoms give
$
  prob(T=T_0) <= 2^(h-m(T_0)) (2^(-h) exp(Delta))^2 = 2^(-h-m(T_0)) exp(2 Delta)
$
for each realized $T_0$. Multiply by $2^(m(T_0))$, sum over masks and use Jensen’s inequality to get
#eq[$ 2^kappa <= avg [2^(m(T))] <= 2^(ell-d) exp(2 Delta). $] <mask>

*An upper bound.* Apply $log u<=u-1$ to $q$, $1/q$ and $alpha/q^2$. Since $q>=15/16$ and $24p<=q^2$, this gives
$
  2p<=beta<=1/q-1<=1/15, quad lambda<=frac(2p^2,q^2)<=beta/24.
$
Thus $r-ell>=frac(23k,24)$ by @logs, and $Delta<=k/360+frac(2d,15)$. If $kappa>=(r-d)/8$, then
$
 kappa+d-ell >= (r-ell) - frac(7r,8) + frac(7d,8) >= k/12+frac(7d,8),
$
since $r<=k$. Taking logs in @mask and using $log 2>=1/2$ would give $k/24+frac(7d,16)<=k/180+frac(4d,15)$, impossible for #box[$k>0$]. We conclude
#eq[$ kappa < (r-d)/8. $] <kappa>

= Balancing two bases <balancing>

For a lower bound we need two bases differing in many columns. Take a basis $B_1$ of $C$ inside $E$. The quotient in @copies lowers the rank of $F$ by at most $d$. Extend at least $r-d$ independent columns of $F$ to a basis $B_2$ of $C$. Thus $D=B_1 triangle B_2$, their symmetric difference, has $|D|>=2(r-d)>0$ by @kappa.

#lemma(name: "balancing")[
  The columns of $C$ can be individually multiplied by integer powers of two so that the orthogonal projection $P$ onto the resulting row space satisfies
#eq[$ 1/6 <= P_(j j) <= 5/6 quad (j in D). $] <diagonal>
] <balance>

#proof[
  Let $B$ be the current scaled matrix, $U=B B^top$ and $P=B^top U^(-1) B$. These formulas are valid because the scaling preserves full row rank. For either basis $I$ define
$
  d_I=det P[I,I]=frac((det B_I)^2,det U)>0.
$
Indeed the principal submatrix equals $B_I^top U^(-1) B_I$. Each entry of $P$ has magnitude at most one, so #box[$d_I<=t!$] by expansion of the determinant.

Multiply column $j in D$ by $u in {2,1/2}$. If $v$ was that column, $U$ changes to $U+(u^2-1)v v^top$. The determinant is multiplied by $1+(u^2-1)P_(j j)$, since $P_(j j)=v^top U^(-1)v$ and $det(I+x y^top)=1+y^top x$. This identity follows by multilinearity since terms selecting two columns of $x y^top$ vanish. Just one of the two basis determinants acquires the factor $u$. Thus $d_(B_1)d_(B_2)$ is multiplied by
$
  frac(u^2,(1+(u^2-1)P_(j j))^2).
$
If $P_(j j)<1/6$ choose $u=2$, and if $P_(j j)>5/6$ choose $u=1/2$. In both cases the multiplier exceeds $16/9$. The product starts positive and is bounded by $(t!)^2$. It can therefore increase by this factor only finitely often, proving @diagonal.
]

#note[The midpoint of the basis indicators has value $1/2$ on $D$. See @intro on Barthe’s determinant objective.]

*Applying the lemma.* Scaling preserves $m(T)$. Indeed, write $B=C L$ for the diagonal scaling. Since $L T=T L$, stacking $B$ and $B T$ multiplies the original stack on the right by the invertible $L$. Write $cal(H)$ for the scaled row space in $bb(R)^N$. The stacked row space is $cal(H)+T cal(H)$, so
$
 m(T)=t-dim(cal(H) inter T cal(H)) >= t-tr(P T P T).
$
Indeed $T P T$ projects onto $T cal(H)$. Choose an orthonormal basis of the intersection, extend it to $cal(H)$, then to the ambient space. The trace sums squared projection lengths for the basis of $cal(H)$, including one for each vector in the intersection.

Put $rho_(i j)=avg[W_i W_j]$. Independence of the two copies gives $avg [T_(i i)T_(j j)]=rho_(i j)^2$. Expand $tr(P T P T)=sum_(i,j)P_(i j)^2 T_(i i) T_(j j)$. Since $P=P^top=P^2$ and $tr P=t$, we obtain
$
 kappa >= sum_(i != j) P_(i j)^2 (1-rho_(i j)^2),
 quad sum_(i != j) P_(i j)^2 = sum_j P_(j j) (1-P_(j j)).
$
If every distinct pair has $|rho_(i j)|<=7/50$, @diagonal yields
$
 kappa >= (1-(7/50)^2) 5/36 |D| >= frac(abs(D),16) >= (r-d)/8,
$
contradicting @kappa. This proves @correlated. Only the linear spaces were rescaled. The conditional sign distribution stayed fixed.

= Merging a pair and characterizing equality <merging>

*Strict maximality at zero.* For any real matrix $B$ and $0<=p<=1/4$, $F(b)=prob(B Y=b)$ is strictly largest at zero. Set $u=(1-sqrt(1-4p))/2$, so $u(1-u)=p$. Then $Y$ has the law of $U-U'$ for independent copies of a vector of independent Bernoulli bits with parameter $u$. Write $f(x)=prob(B U=x)$. Thus $F(b)=sum_x f(x)f(x-b)$, giving
$
 F(0)-F(b)=1/2 sum_x (f(x)-f(x-b))^2.
$
The two sums of squares agree by translation. Sum over the finite union of the supports. Equality $F(b)=F(0)$ would make the nonempty finite support of $f$ invariant under translation by $b$, impossible for $b!=0$ by iteration.

*Induction on the number of columns.* At rank zero, including the empty matrix, #box[$Z=1$] and #box[$M=1$] exactly at zero. At $p=0$, $Z=alpha=1$ and $M<=2^(-k)$ by fixing the signs outside a column basis. Equality means every free sign pattern extends to a solution.

Let $0<p<=1/32$ and #box[$k>0$]. We need only consider #box[$Z<=(2 alpha)^k M$]. By @correlated there are distinct $i,j$ and a sign $sigma$ such that
$
 a=prob(X_i=sigma X_j ∣ A X=b)
   = frac(1+sigma avg[X_i X_j ∣ A X=b],2)
   > 57/100 > 1/(2 alpha).
$
Indeed $alpha$ decreases to $451/512$ on this interval, so $1/(2 alpha)<=256/451<57/100$. Restrict $A$ to $x_i=sigma x_j$ by merging the columns into $v=sigma A_i+A_j$. Write $A',M',Z'$ for the new matrix and probabilities at the same targets. A fair sign word lies in this hyperplane with probability $1/2$ and is uniform there given membership. Thus $M'=2a M$.

Let $F$ now be the lazy mass function for all untouched columns. Count only lazy words with $Y_i=sigma Y_j$. The three possible tied pairs have probabilities $q^2,p^2,p^2$ and contribute $0,v,-v$ to the sum. Therefore
$
 Z &>= q^2 F(0)+p^2 (F(v)+F(-v)) \
   &= alpha Z' + p q (1-3p)(2 F(0)-F(v)-F(-v)) >= alpha Z'.
$
Here $Z'=q F(0)+p(F(v)+F(-v))$. The difference term is nonnegative by strict maximality at zero and is positive whenever $v!=0$, since $p q(1-3p)>0$.

If $A'$ has rank $k$, induction gives $Z>=alpha(2 alpha)^k 2 a M>(2 alpha)^k M$, a contradiction.

Otherwise rank–nullity gives rank $k-1$ and the kernel lies inside the hyperplane. Indeed, a kernel vector outside would move any input into the hyperplane by adding a suitable multiple, preserving the image. Since $a>0$, the affine fiber meets the hyperplane, so it lies there entirely and $a=1$. Now
$
 Z>=alpha Z'>=alpha(2 alpha)^(k-1) 2 M=(2 alpha)^k M.
$
Equality forces $v=0$ and equality for $A'$. The untouched columns span a space of dimension $k-1$, so $A_i$ lies outside their span and $A_j=-sigma A_i$. The induction hypothesis on $A'$ gives target zero and the remaining independent pairs, allowing extra zero columns. @intro[Section] proved the converse. #h(1fr) $square$

= From equal steps to arbitrary matrices <full-range>

== Exactly where equal steps beat pairs <overtake>

For a single row of $n≥1$ ones, allowing sign changes and extra zeros, the supremum of the ratio is that of a pair or the limit along long even lists. We compare moments by a single crossing of weighted densities. For the corresponding argument with tail functions see the Nazarov–Podkorytov lemma in Melbourne and Roberto #cited("MR")[Lemma 1.2] and its use for Bernoulli Fourier moments by Madiman, Melbourne and Roberto #cited("MMR")[Lemma 2.2 and Theorem 2.3].

#proposition[
  For $0<p≤1/4$,
$
  sup_(n,b) frac(M,Z) = max lr({1/(2 alpha),sqrt(8p)}).
$
The first value is attained by a pair. The second is the limit for even $n$ at target zero. Every finite #box[$n>2$] gives strict inequality.
] <densities>

#proof[
  For uniform $U$ on $[0,1]$ put $C=|cos(pi U)|$, $G=1-4p sin^2 (pi U)$ and $a=1-4p$. Fourier inversion for the fair bit sum and the lazy sum gives
$
  M≤avg C^n, quad Z=avg G^n.
$
For even $n$ and $b=0$ the first comparison is equality. The densities are
$
  f_C (x)=frac(2,pi sqrt(1-x^2)), quad
  f_G (x)=frac(1,pi sqrt((1-x)(x-a))),
$
with supports $[0,1]$ and $[a,1]$ respectively. On the common interval the ratio $f_G/f_C=1/2 sqrt((1+x)/(x-a))$ decreases to $1/sqrt(8p)$. Put $D=min(2 alpha,1/sqrt(8p))$. Then $f_G-D f_C$ is nonpositive below $a$ and positive above. For #box[$n>2$],
$
  avg G^n-D avg C^n > a^(n-2) (avg G^2-D avg C^2)
     = a^(n-2)(alpha-D/2) ≥0.
$
Indeed the integrand of the difference is a product of factors $x^2 dot (x^(n-2)-a^(n-2))$ and $f_G-D f_C$ of the same sign. The second moment handles $n=2$ and $q>alpha$ handles $n=1$. Finally $avg G^n slash avg C^n → 1/sqrt(8p)$. Away from one both integrals are exponentially small compared with the contribution nearer one, where the density ratio approaches its limit.
]

*The obstruction.* The two candidates coincide when $32p(1-4p+6p^2)^2=1$. The left side increases and then decreases on $(0,1/4]$ by the sign of $1-12p+30p^2$, and ends at $9/8$. Thus there is one crossing $p_*$, with $0.0452051209056<p_*<0.0452051209057$. Every $p>p_*$ through $1/4$ violates @bound for some even length. Independent copies give violations in every positive rank.

*The first violation.* For $p_*<p<=1/4$ put $H=f_G-2 alpha f_C$ and $I_n=integral_0^1 x^n H(x) thin d x$. The density ratio decreases from infinity to $1/sqrt(8p)<2 alpha$ on $(a,1)$. Thus $H$ is positive on $(a,z)$ for some $z in (a,1)$ and negative on $(0,a)$ and $(z,1)$. If $2<n<N$ and $I_N>=0$, then $I_n>0$. Indeed, subtract from $y^((n-2)/(N-2))$ its secant line $A+B y$ through the points at $y=a^(N-2),z^(N-2)$. At $y=x^(N-2)$ the difference has the sign of $H(x)$ by strict concavity. Multiply by $x^2 H(x)$ and integrate to get $I_n>A I_2+B I_N>=0$ since $I_2=0$ and $B>0$.

The lazy return $Z=sum_j binom(n,2j) binom(2j,j)p^(2j) q^(n-2j)$ is the generalised central trinomial coefficient $T_n (q,p^2)$ of Liang, Wang and Wang #cited("LWW")[(1.2)–(1.4)]. At $p=1/22$ put $C_n=22^n Z$. For even $n$ and target zero, $M=2^(-n) binom(n,n/2)$. Taking constant terms of $(20+x+x^(-1))^n$ gives
$
  sum_(n>=0) C_n z^n
  =frac(1,1-20z) sum_(j>=0) binom(2j,j) (frac(z,1-20z))^(2j)
  =(1-40z+396z^2)^(-1 slash 2).
$
Differentiating gives the integer recurrence
$
 C_0=1, quad C_1=20, quad (n+1)C_(n+1)=20(2n+1) C_n-396 n C_(n-1).
$
For even $n>=2$ put $A_n=22^n dot 2 alpha M=201 dot 11^(n-2) binom(n,n slash 2)$. Then $22^n I_n=C_n-A_n$. Integer division gives
$
 d_n=floor(10^7 (A_n-C_n) slash C_n), quad (d_732,d_734,d_1024)=(-44,3,4879).
$
Thus $I_732>0>I_734$. The secant argument with $N=732$ covers all earlier even lengths above two, so 734 is the first even violation.

== Sharpness and failure of a finite bound <sharpness>

In @densities take direct sums of $k$ independent copies of the same example. The ratios multiply. In particular the larger candidate in @main is necessary, and for $1/8<p<=1/4$ some even list of ones gives a ratio above one at zero. For $1/4<p<1/2$ a pair already does so, since #box[$alpha-1/2=6(p-1/6)(p-1/2)<0$].

Take such a list of length $l$, choose an integer $L>l$ and concatenate $d$ copies in one row, multiplying successive copies by $1,L,dots,L^(d-1)$. For either walk a return forces the first unscaled sum to be divisible by $L$. Its absolute value is at most $l$, so it is zero. Divide by $L$ and repeat. Thus the return ratio is raised to power $d$. For a nonzero target append the coefficient $L^d$ and aim at $L^d$. The earlier steps sum to less than $L^d$ in absolute value, so a hit now requires their return and a final plus sign. The lazy return requires the final step to vanish. This multiplies the ratio by $1 slash (2q)$. Direct sums give unbounded ratios in every positive rank.

At $p=1/2$ an identity matrix and a sign target give $M>0=Z$. For an example with $Z>0$, take a row of $l$ ones followed by the coefficient $l$, with $l$ even and positive. Only two sign words give zero, whereas $binom(l,l/2)$ give target $l$. Hence $M slash Z=binom(l,l/2) slash 2$ grows without bound. Add independent pairs for higher rank.

== Two bounds from one induction <two-bounds>

It remains to prove the upper bound and equality cases in @main for $1/32<=p<=1/8$. In the rest of @full-range write
$
 S=1 slash gamma, quad s=min(2q,1 slash sqrt(8p)), quad
 tau=S slash s, quad c=s-1.
$
Thus $1<=S<=s<=15 slash 8$, $0<=c<=7 slash 8$ and $8p s^2<=1$. The factor $1 slash s$ is the larger of the ratio $1 slash (2q)$ for a single fixed sign and the limit for long equal lists. Along with $S^k M<=Z$ we prove
#eq[$
  S^k M slash Z>=tau quad ==> quad M=2^(-k).
$] <near-full>
Thus at a ratio of $1 slash (s S^(k-1))$ or more, the fair hit has maximal mass. This implication will decide which examples can attain the next values in @gap.

Again it suffices to prove the two claims for rational matrices. For real columns of rational rank $d>k$ the reduction in @intro gives $S^k M slash Z<=S^(k-d)$. Up to $p_*$ this is at most $1 slash S<tau$, since $s<=2q<4alpha^2=S^2$ there. Above $p_*$ we have $tau=1$ and strictness at positive rank in the rational comparison suffices.

For the Fourier estimate below we seek $j$ disjoint column bases. The choice balances the moment bounds in @several-bases against the count in @finish-range. Set
$
 j=cases(4 &quad p<=1 slash 20, 3 &quad 1 slash 20<p<=2 slash 25, 2 &quad p>2 slash 25).
$

== A Fourier comparison with several bases <several-bases>

Write $L$ for the real row space. Use normalised volume on the torus
$L slash (L inter pi bb(Z)^n)$, with coordinate angles $x_i$ modulo $pi$.
For a continuous $pi$-periodic function $f$ put
$ I_A (f)=integral product_i f(x_i). $
Equivalently, take integer coordinates $a_i$ for the columns after
choosing rational coordinates in their span and clearing denominators.
Then $x_i=pi ⟨a_i,theta⟩$ with $theta$ uniform on the unit $k$-torus.
The map #box[$theta arrow.r.bar x$] onto $L$ sends integer periods to periods of this torus. Its image measure is translation invariant.
Deleting a column just drops its factor.

We bound the absolute fair factor from above by a smooth positive function $h$ and the lazy factor from below by $g$. The choice of $h$ preserves the quadratic term at zero, which matters for long lists. Put
$
 h(x)=(1-10/13 sin^2 x)^(13/20), quad
 g(x)=1-frac(sin^2 x,2s^2).
$
Fourier inversion as in @densities gives
$
 M<=I_A (abs(cos)) <= I_A (h), quad
 Z=I_A (x arrow.r.bar 1-4p sin^2 x)>=I_A (g).
$
For a reachable target use fair bits as in @parity. The lazy comparison uses $8p s^2<=1$ and $g>=1 slash 2$.
The comparison with $I_A (h)$ is strict at positive rank since the tangent
bound $(1-t)^(10/13)<=1-10t slash 13$ is strict for $0<t<=1$ and a nonzero column has $sin^2 x_i>0$ almost everywhere.

#lemma[
  If the columns contain $j$ disjoint bases then $s^k I_A (h)<=Z$.
] <fourier-bases>

*Packing.* We give an exchange proof of the decomposition used by Edmonds #cited("Ed")[§2.5, proof of Theorem 5]. For any list of columns, take $j$ disjoint independent sets of maximum total size. Exchange an uncovered index with a covered one whenever independence survives. Let $H$ be the indices that can be uncovered after any number of exchanges, including zero.

By maximality, each uncovered column lies in all $j$ spans. In each representation every index with nonzero coefficient belongs to $H$, since it can be exchanged. Conversely, an exchange requires such a coefficient, so it preserves the span of the part of each set in $H$. These fixed spans contain every column ever uncovered. Hence $H$ contains $j$ disjoint bases of its span. The remaining columns split into $j$ independent sets in the quotient by that span. If the quotient rank is $r$ and there are $N$ remaining columns, the original sets together cover $j(k-r)+N$ columns. When there are no $j$ disjoint full bases this is less than $j k$, so #box[$r>0$] and $N<j r$.

*Deleting a column.* Suppose @fourier-bases fails and take a
counterexample of minimum length. Its rank is positive. Deleting one column preserves rank since $j>=2$. If deleting
some column destroys the packing of $j$ bases, apply the preceding
argument after that deletion. The original disjoint bases each need at least
$r$ columns outside the span of $H$. Consequently the deleted column
is outside it and there were exactly $j r$ outside columns. They
split into $j$ bases in the quotient.

Use rational coordinates adapted to the span of $H$ and integrate
first over the $r$ quotient angles. For each quotient basis the
angles are jointly uniform, even with the shifts from the other
angles, by surjectivity of its torus map. Hölder's inequality with
$j$ equal exponents gives
$
 I_A (h)<=I_(A_H) (h) (avg h^j)^r, quad Z>=Z_H q^(j r),
$
where $avg h^j$ is the one-angle average over a period. For the lazy bound we require all $j r$ outside steps to vanish.

*The moment estimates.* We claim $s avg h^j<q^j$.
Indeed, with $t=sin^2 x$ and $F=1-10t slash 13$, the cubic Taylor upper bound on $F^(3/5)$ gives
$
 avg h^4 <= avg [F^2 (1-6t slash 13-12t^2 slash 169-56t^3 slash 2197)]
 =frac(295467,742586)<frac(199,500).
$
For the other two moments use $h<=(1-3t slash 4)^(2/3)$ since
$log(1-r t) slash r$ decreases in #box[$r>0$] with $r t<1$. Writing
$G=1-3t slash 4$ gives
$
 avg h^3<=avg G^2=59 slash 128, quad
 avg h^2<=avg [G(1-t slash 4-t^2 slash 16)] = 575 slash 1024,
$
using the quadratic Taylor upper bound for $G^(1/3)$.
In these calculations $avg t^i=4^(-i) binom(2i,i)$ by the constant term of $sin^(2i) x$.
For $j=4$ the bound $s<=2q$ gives $s slash q^4<=2(1000 slash 927)^3$ up to $p=73 slash 2000$. At that point $32p q^2>1$, and $1 slash (sqrt(8p) q^4)$ then decreases up to $1 slash 20$. This proves the same bound throughout, with $2(1000 slash 927)^3 dot 199 slash 500<1$.

For $j=3,2$, $s slash q^j<=1 slash (sqrt(8p) q^j)$. The logarithm of the right side is convex. Substituting the two endpoints of each interval gives
$
 s slash q^3<128 slash 59 quad (j=3), quad s slash q^2<1024 slash 575 quad (j=2).
$
This proves the claim in all three cases. Now minimality on $H$ yields
$
 s^k I_A (h)<=Z_H (s avg h^j)^r <Z_H q^(j r)<=Z,
$
a contradiction.

All deletions therefore preserve the packing. Write $I_(-i)$ and $Z_(-i)$ for the integral of the $h$ factors and the lazy return after deleting $i$. Give the torus density $product_(j!=i) h(x_j) slash I_(-i)$. By minimality $s^k I_(-i)<=Z_(-i)$, whereas $s^k I_A (h)>Z$. Requiring the deleted step to vanish gives
#eq[$
 avg h(x_i)=frac(I_A (h),I_(-i))>=frac(Z,Z_(-i))>=q>=1-frac(1,4s^2).
$] <one-deletion>

== From deletions to projection diagonals <from-deletions>

Let $P$ be the orthogonal projection onto $L$, with $ell_i=P_(i i)$. We claim
#eq[$
 ell_i<=1 slash m, quad m=1+3c(13+3c) slash 8.
$] <cap>
We include the powers needed in @biased. For $10 slash 13<=rho<=1$ and $0<=c<=1$, take $F=h^rho$ and give the torus density proportional to $product_(j!=i) F(x_j)$. We prove $ell_i<=rho slash m$ whenever $avg F(x_i)>=1-rho slash (4s^2)$. By @one-deletion the case $rho=1$ suffices here.

*Varying one angle.* Suppose $ell_i>0$. The direction $v=P e_i slash ell_i$ has $v_i=1$ and $sum_(j!=i) v_j^2=1 slash ell_i-1$. For any smooth positive even $pi$-periodic factor $F$ decreasing on $[0,pi slash 2]$ with $-(log F)''<=K$, the density of $x_i$ on $[-pi slash 2,pi slash 2]$ is even and its log has second derivative at least $-B$, where
$
 B=K(1 slash ell_i-1).
$
Indeed the density at $z$ is proportional to the uniform average of $product_(j!=i) F(x_j+z v_j)$ on the entire fiber $x_i=0$. This fiber may be disconnected. Translate its normalized Haar measure by $z v$ and average over one period of $z$. The resulting measure is translation invariant on the torus, even if a period permutes the components. Its log second derivative averages those of the integrand with weights proportional to the integrand, and adds the variance of the log derivative.

The ratio of this density to $exp(-B x^2 slash 2)$ increases with $abs(x)$ by evenness and log convexity. Thus $avg F(x_i)<=E F$ by the opposite monotonicities, where $E$ is expectation under the truncated Gaussian on the same interval. Write $t=sin^2 x$, $z=sin x cos x$. Integration by parts against $z,t z,t^2 z$ gives
$
 1<=(2+B)E t-B slash 3 E t^2, quad
 3 E t<=(4+B) E t^2, quad 5 E t^2<=(6+B) E t^3.
$
Indeed $(t^j z)'=(2j+1)t^j-(2j+2)t^(j+1)$ and $z$ vanishes at both endpoints. Use $x z<=t-t^2 slash 3$ since the derivative of $(1-t slash 3)tan x-x$ is $2t^2 slash (3(1-t))$ on $[0,pi slash 2)$.

*Applying the deletion bound.* For $F=h^rho$ take $K=16rho slash 15$. Indeed for $u=t slash (1-10t slash 13)$ we have $-(log h)''=1+4u slash 13-60u^2 slash 169<=16 slash 15$. Taylor's inequality gives $1-F>=rho slash 2(t+7t^2 slash 52)$. Using $E F>=1-rho slash (4s^2)$ and the first two moment inequalities yields
$
 2s^2(4+B+21 slash 52)<=(2+B)(4+B)-B.
$
If $ell_i>rho slash m$ then $0<=B<16(m-10 slash 13) slash 15$. But left minus right is concave in $B$, positive at zero, and at this upper bound equals
$
 frac(73+c(3718-9555c+22984c^2)+8112c^4,8450)>0.
$
The quadratic in parentheses has negative discriminant. This proves @cap.

== A periodic change of variables <periodic>

Following the transport argument of Barthe #cited("Bar")[Lemma 3 of the preprint], we displace the angles separately and project back onto $L$. To get $s^k$ from the Jacobian near the origin we want to dilate there by $s$. Write
$
 d(x)=c v(x), quad v(x)=sin x cos x R(sin^2 x), quad J(x)=frac(1+d'(x),s).
$
We choose $R$ so that $v(x)=x+O(x^5)$ and $0<J<=1$. We include the two cases of @biased, where $0<rho<1$. Here $b$ denotes a scalar parameter. Put $t=sin^2 x$, $g_b=1-b t slash (2s^2)$, so $g_1=g$. We compare $F^eta$ with $g_b^eta$, using $ell_i<=eta slash m$ throughout. Write $m_0$ for the value of $m$ in @cap.

#table(
  columns: (1fr, auto, auto, auto, auto, auto),
  tcell[Case], tcell[$F$], tcell[$b$], tcell[$eta$], tcell[$m$], tcell[Required cap],
  [Fair signs], [$h$], [$1$], [$1$], [$m_0$], [$1 slash m_0$],
  [Biased, $rho>10 slash 13$], [$h$], [$1$], [$rho$], [$m_0$], [$rho slash m_0$],
  [Biased, $rho<=10 slash 13$], [$sqrt(1-rho t)$], [$rho$], [$1$], [$3 slash 2 + 3c$], [$1 slash (3 slash 2 + 3c)$],
)

*Proof of @fourier-bases, continued.* For $c=0$ the tangent bound $h<=g$ suffices. Otherwise put $V=(v(x_i))_i$ and take $y=x+c P V$.
On $L$ this map has positive definite derivative, the compression of
$diag(1+d'(x_i))$ to $L$. It is injective by integration along
segments, and onto since it is open and differs from the identity by
a bounded map, so its image is also closed. For each period $z in L inter pi bb(Z)^n$, periodicity gives $y(x+z)=y(x)+z$. The inverse obeys the same identity, so the map is a diffeomorphism of the torus. Its Jacobian satisfies
$
 log "Jac" >= sum_i ell_i log(1+d'(x_i))
 >= k log s+eta sum_i frac(log J(x_i),m).
$
For the first inequality take an orthonormal eigenbasis of the
compression and apply concavity of the logarithm to each eigenvalue
using the squared coordinates of its eigenvector. These weights sum over the eigenvectors to $ell_i$ in coordinate $i$. Since $sum_i ell_i=k$ and $log J<=0$, replacing $ell_i$ by its cap in the $log J$ terms gives a lower bound.

For $W=-log g_b$ and $a=b slash (2s^2)$, differentiation gives
$
 W''(x)=2a frac(1-(2-a)t,(1-a t)^2)<=2a=b slash s^2.
$
Put $D=(s W'(x_i) slash b)_i$. Since $⟨V,P V⟩=norm(P V)^2$, Taylor's inequality gives
$
 frac(1,b) sum_i (W(y_i)-W(x_i))
 &<= frac(c,s) ⟨D,P V⟩ + frac(c^2,2s^2) norm(P V)^2 \
 &= frac(c,s) ⟨D+V,P V⟩ - frac(c(s+1),2s^2) norm(P V)^2
 <= frac(c,2(s+1)) norm(D+V)^2.
$
Since $s W'(x) slash b=2s sin x cos x slash (2s^2-b t)$, it suffices that
#eq[$
 log frac(g_b (x),F(x))+frac(log J(x),m)
 >= frac(b c t(1-t),2(s+1)) (R(t)+frac(2s,2s^2-b t))^2.
$] <scalar-displacement>
Multiply by $eta$ and sum to get $"Jac" product_i g_b (y_i)^eta>=s^k product_i F(x_i)^eta$. Integration changes the left side to $I_A (g_b^eta)$. Strictness for $t>0$ suffices for a strict integral inequality at positive rank, since any nonzero column has $t>0$ almost everywhere.

For the first two rows @scalar-check[Appendix] gives @scalar-displacement and $0<J<=1$ throughout $0<c<=1$. In the fair case this proves $s^k I_A (h)<=I_A (g)<=Z$. The last row uses @biased-scalar[Appendix] in the smaller range derived in @biased.
#h(1fr) $square$

== Finishing the comparison <finish-range>

We prove the remaining assertions of @main and the implication @near-full together by induction on
length. Rank zero is immediate and we can drop any zero column.
Suppose $S^k M slash Z>=tau$, as otherwise both claims hold.
Apply the packing argument of @several-bases to the full list.
With $r$ the quotient rank, let $N$ be the number of outside columns.
At $r=0$ the strict Fourier bound and @fourier-bases give
#box[$S^k M slash Z<tau^k<=tau$], a contradiction. Otherwise
$r<=N<=j r$ and the outside columns split into $j$ independent sets
in the quotient.

The zero outside word gives $Z>=q^N Z_H$. A quotient return need not lift to a return of the original walk. Given a fair hit,
the probability of any one outside sign word is at most
$
 frac(2^(-N) s^(-(k-r)) Z_H,M)
 <= 2^(-(N-r)) tau^(k-1) exp(Delta),
 quad Delta=r log(s slash 2)-N log q,
$
since fixing the word costs $2^(-N)$ before conditioning and @fourier-bases applies to the prescribed target on $H$. For the second inequality we used $M>=tau q^N Z_H slash S^k$ and $S=s tau$.

Write $C$ for the quotient matrix in rational coordinates, of full row rank $r$. The outside word $W$
satisfies the projected equations $C W=b'$, so
$tau^(k-1) exp(Delta)>=1$ since there are at most $2^(N-r)$ solutions. At #box[$N=r$] both factors are at most one, so we get
$s=2q$ and $tau^(k-1)=1$. Since $S<=2alpha<2q$, this gives #box[$k=r=1$],
with a single nonzero column. Thus $M=1 slash 2$ and $S M slash Z=tau<1$.

Take $N>r$ and put $Delta_j=log(s slash (2 q^j))$. Then
$
   0<=Delta<=(N-r) frac(Delta_j,j-1)
$
by affine interpolation in $N$. At #box[$N=r$] we have $Delta<=0$ since $s<=2q$, and at $N=j r$ we have $Delta=r Delta_j$. The endpoint estimates
in @several-bases give #box[$Delta_4<=3 log(1000 slash 927)<3 dot 0.076$]
in the first range, $Delta_3<1 slash 10$ in the second and
$Delta_2<0$ in the last. Here #box[$1000 slash 927<1+0.076+0.076^2 slash 2$] and $64 slash 59<1.1$. The last range is impossible.

*Counting masks in the quotient.* Use the two independent copies and mask from @copies, now on all $N$
outside indices. There are at most $2^(N-r)$ possible masks by reducing
the bit equations modulo two in a basis of the quotient column group. Indeed the columns generate the group, so the reduced matrix has rank $r$ and the bitwise differences lie in its kernel.
For $T=diag(W_i W'_i)$ put #box[$m(T)=rk binom(C,C T)-r$].
For each mask the equations $C W=C T W=b'$ allow at most $2^(N-r-m(T))$ first words, each of which fixes the second. The preceding atom bound, squared, and summation
give #box[$avg[2^(m(T))]<=tau^(2(k-1))exp(2 Delta)<=exp(2 Delta)$] and hence
$
  kappa=avg[m(T)]<=2 Delta slash log 2.
$

Extend each independent set to a basis of $C$, allowing overlap.
We can scale the columns so the projection $P$ onto the scaled row
space has every $P_(i i)>=6 slash 25$. Indeed use the product of the
$j$ principal minors for these bases as in @balance. Scaling a violating
column by #box[$u=101 slash 100$] increases the product by a factor at least
$
 frac(u^2,(1+(u^2-1) 6 slash 25)^4)>1,
$
since it belongs to at least one basis and $j<=4$. As the product is bounded, iterating ends after finitely many scalings.
As in @balancing this leaves $m(T)$ unchanged. If all distinct conditional
correlations had magnitude at most $rho$, we would get
$
 kappa>=(1-rho^2) sum_i P_(i i)(1-P_(i i))
 >= (1-rho^2) 6/25 (N-r).
$
At $j=4$ use $rho=1 slash 4$, and at $j=3$ use $rho=2 slash 5$.
Since $log 2>=2 slash 3+2 slash 81>0.68$ by the series for $log((1+x) slash (1-x))$ at $x=1 slash 3$, the respective upper bounds for $kappa slash (N-r)$ are strictly smaller than the lower bounds,
$
 0.152 slash 0.68<0.225, quad 0.1 slash 0.68<0.2016.
$

*Merging in the original matrix.* We have found two original signs with absolute conditional correlation
above $rho$. In the respective ranges $alpha(1+rho) tau>1$.
For $p>=p_*$ this follows from $tau=1$ by substituting the right endpoints $1 slash 20$ and $2 slash 25$ into $alpha$. Below the crossing,
$alpha tau=max(alpha^2 slash q, 2 alpha^2 sqrt(8p))$.
The two derivatives have the signs of $-3+16p-18p^2$ and $1-20p+54p^2$ respectively. Up to $p_*$ the first function decreases and the second increases. Both exceed $4 slash 5$ at $p=9 slash 250$.

Merge the more likely tie in the full matrix as in @merging.
If rank stays the same then $M'>(1+rho)M$ and
$Z>=alpha Z'>=alpha S^k M'$, so $S^k M slash Z<1 slash (alpha(1+rho))<tau$.
If rank falls then $M'=2M$ and
$
 tau<=S^k M slash Z<=frac(S,2alpha) S^(k-1) M' slash Z'
 <=S^(k-1) M' slash Z'<=1.
$
Induction gives $M'=2^(-(k-1))$, proving @near-full.
Equality at one requires $S=2alpha$ and thus $p<=p_*$. It also forces $Z=alpha Z'$, so the merged column vanishes by @merging. This splits off an independent pair. Induction gives the remaining pairs and the zero target. This proves @main and @near-full subject to @scalar-displacement.
#h(1fr) $square$

= What equality predicts for a random matrix <application>

#let S = math.op("S")
Take an $m times n$ matrix of independent fair signs, $m≤n$. Fix $1≤k<m$ and condition on row deficiency exactly $k$ or at least $k$. How often do $k$ disjoint pairs of equal or opposite rows explain the deficiency? For a square we also count a matching of columns. The lazy walk tests the subspaces containing the sample. We still sample fair signs.

For a square of fair bits the probability of deficiency at least $k$ is $2^(-(1+o(1))k n)$ for fixed $k$ by Jain, Sah and Sawhney #cited("JSS")[abstract and §2.2] and for $k=o(sqrt(log n))$ by Song and Wang #cited("SW")[Theorem 1.1 and Remark 1.2]. In a sign square normalise the first row and column to ones, subtract the first row from the others and divide those rows by $-2$. The interior is a fair bit square of size $n-1$ with the same deficiency (proof of @large-order). The rate alone does not distinguish the competing explanations.

== The support test <support-test>

Let $V=ker A$ be a space of allowed columns, where $A$ has $m$ columns and rank $k$. Projection onto #box[$m-k$] independent coordinates gives at most $2^(m-k)$ sign vectors in $V$. The maximal sections are the signed versions of the disjoint supports in Melo and Winter #cited("MW")[preprint, pp. 2, 8, proof of Theorem 3.1, case 1]. Indeed each remaining coordinate must be a linear form taking values $±1$ on the full cube. Testing its square against products of two distinct signs shows that all pairwise products of distinct coefficients vanish. Thus each remaining coordinate is a signed copy.

The resulting partition has #box[$m-k$] blocks. A label $i$ is active if its coordinate vector lies outside $V$, equivalently if $A_i!=0$. A block of size $s≥2$ uses $s$ active labels for $s-1$ relations. Hence at most $2k$ labels are active, with equality exactly for pairs and singletons. These are the equality cases of @main at zero and $0<p≤p_*$. The signed equations give rational defining matrices.

The first alternative to two pairs is a signed triple. Both have fair mass $1/4$. For #box[$0<p<=p_*$] the triple has lazy mass $q^3+2p^3$, exceeding the two-pair mass $alpha^2$ by
$
   q^3+2p^3-alpha^2=2p(1-2p)(1-3p)^2.
$
At $p=0$ all maximal sign sections give equality.

== From the count to a probability <probability>

A _witness_ is a maximal sign section of codimension $k$ on a counted side. It occurs if it contains all columns, or all rows on the second side of a square. Coordinates agreeing up to sign recover its blocks, each copy requiring one relative sign. With $S$ a Stirling number of the second kind and #box[$(m)_s=m(m-1)⋯(m-s+1)$] there are
$
  N=2^k S(m,m-k) quad "witnesses per side, of which" quad
  P=(m)_(2k) slash k! quad "are matchings."
$
Divide by $k!$ for pair order. The two signs per pair cancel the two orders within it. Hu, Song and Wu use spaces with equal coordinates on each pair #cited("HSW")[after Theorem 3.1]. For squares their singularity estimate #cited("HSW")[Corollary 1.2] is $2n(n-1)2^(-n)+O_epsilon (n^(1+epsilon) 2^(-n))$ for $0<epsilon<1$. The intersection count below therefore already gives a pair on one side or the other with probability $1-O_epsilon (n^(-1+epsilon))$ conditional on singularity.

Write $D$ for $m$ minus the rank, $E$ for either conditioning event and $d$ for the number of counted sides. Let $J$ mean that $D=k$ and exactly one of all $d N$ witnesses occurs. For fixed $k$, uniformly in #box[$k<m<=n$] and all selections $L$ of witnesses,
$
  prob(J " and its witness belongs to " L ∣ E)
     = abs(L) slash (d N)+O_k (r_k^n), quad 0<r_k<1.
$
We derive this estimate of #cited("RW")[Proposition 3] from @exception[Appendix]. Both #box[$prob(D>k)$] and #box[$prob(D>=k " and no witness")$] are $O_k (eta^n)$ for some $eta<2^(-k)$. A support count suffices for #box[$n-m>=a n slash log n$] with fixed $a>2k log 2$. A moment bound for congruences handles every proper rectangle and every $k>=2$. Only square singularity needs the further argument about denominators adapted from #cited("RG")[§§4–6, 9].

Each witness has probability $2^(-k n)$. Two distinct ones on one side cost at most $2^(-(k+1)n)$ by the intersection dimension. On opposite sides, enforce column relations on $n-k$ representative rows, then prescribe the other $k$ rows. This costs $2^(-k(n-k)-k n)$. Since $N=O_k (n^(2k))$, the sum over pairs is $O_k (eta^n)$ after enlarging $eta<2^(-k)$ if needed. When $H>=2$ witnesses occur, the $H(H-1)$ ordered pairs cover the full count $H$. Thus the joint probability is $abs(L) 2^(-k n)+O_k (eta^n)$ and $prob(E)=d N 2^(-k n)+O_k (eta^n)$. Division gives $r_k=2^k eta$ since $abs(L)<=d N$ and $d N>=1$.

Consequently the conditional probability of finding no matching is
$
  1 - frac((m)_(2k), k! 2^k S(m,m-k)) + O_k (r_k^n)
    = frac(2k(k-1),3m) + O_k (m^(-2))
$
as $m→infinity$, uniformly for $n>=m$. For $k=1$ every witness is a matching. For $k>=2$ exactly one shape uses $2k-1$ active labels, a triple and $k-2$ pairs. Its signed count per side is
$
  T=4 binom(m,3) frac((m-3)_(2k-4),(k-2)!)=frac(2 (m)_(2k-1),3(k-2)!).
$
All other shapes use at most $2k-2$ labels, giving $N=P+T+O_k (m^(2k-2))$ with $P tilde.op m^(2k) slash k!$.

For a square, take $k=2$ and condition on $D>=2$. The stronger prediction following Conjecture 1.2 in the preprint of Jain, Sah and Sawhney #cited("JSS")[p. 2] would then give three rows or three columns equal up to sign with probability tending to one, since zero rows and columns are impossible. Here $N=P+T$ exactly, so the conditional probability of such a triple is $T slash N+O(r_2^n)=4 slash (3n-5)+O(r_2^n)$. Two disjoint pairs give the leading term. The numbered exponential bound allows both shapes, each costing $4^(-n)$ per witness. The paragraph after #cited("JSS")[Conjecture 1.3, p. 2] allows several groups and leaves sign changes unspecified.

The uniform choice of a signed partition already follows from #cited("RB")[#link("https://github.com/nousance/finite-math-papers/blob/2f24f5de289336da1430b8dee77b6e3e5fa1b320/papers/corank/paper.tex#L767-L775")[version 2, Theorem 12.4]]. For some absolute $c>0$ that theorem gives exponentially small total variation error for the sampling law whenever $k<=c n$, including squares. See #cited("RW")[§5] for triples competing with pairs under a changing law.

= The next values after equality <gap>
Does the triple, the leading alternative to pairs in @probability, also come closest to equality in @bound? For #box[$0<p<=p_*$] normalise the ratio to a score
$ R_A (b)=(2 alpha)^k M slash Z. $
The maximum is one. Three examples compete for the next place. Write
$
 c=alpha slash q, quad t_3=frac(alpha^2,q^3+2p^3), quad v=2 alpha sqrt(8p).
$
Replace one pair by a fixed sign for score $c$ or two pairs by a triple for $t_3$. A long even list of ones in place of a pair gives the limiting score $v$.

In a _signed block_ one coordinate is free and the others copy it with fixed choices of sign. A singleton is free. A _pin_ fixes one coordinate to $+1$ or $-1$. These describe the whole real affine space $A x=b$, so each free coordinate ranges over all real values.

#theorem[
  Let #box[$0<p<=p_*$]. We have $1>t_3>c$. Every case with $R_A (b)>=max(c,v)$ occurs in the table, allowing extra singletons.

  #table(
    columns: (1fr, auto, auto),
    align: (left, center, center),
    tcell[Constraints], tcell[Target], tcell[Score],
    [$k$ signed pairs], [$0$], [$1$],
    [One signed triple and $k-2$ signed pairs], [$0$], [$t_3$],
    [One pin and $k-1$ signed pairs], [nonzero], [$c$],
  )

  Each row gives the indicated score whenever the number of pairs is nonnegative. Keep exactly the rows with score at least $v$ to obtain all cases at or above the threshold.
] <runner>

#corollary[
  Fix #box[$0<p<=p_*$] and vary the length and matrix at a fixed rank $k$.

  For #box[$k>=1$] the supremum of $R_A (b)$ over nonzero targets is $max(c,v)$. It is attained exactly when #box[$c>=v$], by the pin with pairs.

  For $k>=2$ take target zero and exclude the independent pairs giving score one. The supremum is $max(t_3,v)$. It is attained exactly when #box[$t_3>=v$], by the triple with pairs.
] <runner-full>

#proof[
  The upper bounds and the only possibilities for attainment follow from @runner. For either lower bound take $k-1$ independent pairs and an even list of $l$ ones in the remaining direction. This gives limiting score $v$ at zero by @densities. Moving the target in that direction from zero to two multiplies the fair probability by $l slash (l+2)$ by the binomial formula, giving the same limit.
]

For $p_*<p<=1 slash 8$ and each fixed positive rank, the supremum $gamma^k$ in @main also holds over nonzero targets. Use long lists in every direction with target two in one of them. Again the supremum is unattained.

At $p=1 slash 32$ the scores $t_3$ and $c$ are about $0.942$ and $0.940$. For $k>=2$ the first correction to the exact matching count in #cited("RW")[§4] comes from the sections with score $t_3$, the second score at zero (@mean-score).

#block(sticky: true)[Both changes in @runner-full occur before $p_*$. The ratio $v slash c$ reaches one at #box[$p≈0.03634058$], and $v slash t_3$ at #box[$p≈0.03659948$]. The equations are]
$
 32p q^2=1, quad 32p (q^3+2p^3)^2=alpha^2,
$
respectively. Both ratios increase strictly on $(0,p_*]$. For the second, the logarithmic derivative is at least $1 slash (2p)-6 slash q>0$. Substitution brackets each root within $10^(-8)$ of the given value.

== Finding a pair with room to spare <strong-pair>
For $1 slash 32<=p<=p_*$, @near-full already gives $M=2^(-k)$ at our threshold, since $S=2alpha$ and $tau=max(c,v)$. For $p<=1 slash 32$ we prove this at score $c$ by strengthening the correlation in @merging. Write $R$ for the residual index set of @parity.

#lemma[
  Let #box[$0<p<=1 slash 32$], #box[$k>0$] and $R_A (b)>=c$. Unless there is just one nonzero column, there are distinct columns $i,j$ with
  $ abs(avg[X_i X_j ∣ A X=b]) > 1 slash 4. $
] <stronger>
#proof[
  We may assume $A$ rational. If the rational span had rank $d>k$, the reduction in @intro would give $R_A (b)<=1 slash (2alpha)<c$. Otherwise the same reduction preserves the conditional signs. Keep the notation of @parity to @balancing. Since $c=exp(lambda-beta)$, the assumption is $Z<=(2 alpha)^k M slash c$. In @logs the right side of the first inequality becomes $beta+(k-1)lambda$ and the lower bound on $2^k M$ becomes $c exp(-k lambda) Z_R$. Thus in @atoms and @mask we may use
  $ Delta=beta+(k-1)lambda+2d beta. $
  With $s=d-ell>=0$, $beta<=1 slash 15$, $lambda<=beta slash 24$ and $log 2>=2 slash 3$, we obtain
  $ r-ell &>= 23(k-1) slash 24, \
    kappa &<= -s+2 Delta slash log 2
      <= (1+2ell) slash 5 + (k-1) slash 120 - 3s slash 5. $
  In particular $ell<=1+(k-1) slash 24$ since $r<=k$.

Suppose all distinct correlations have magnitude at most $1 slash 4$. We can tighten @diagonal to $[1 slash 4,3 slash 4]$ by the proof of @balance. At a violation, doubling or halving multiplies the determinant product by more than $64 slash 49$. The trace estimate of @balancing now gives
  $ kappa >= frac(15,16) dot frac(3,16) dot 2(r-d)
    = frac(45,128) (r-d). $
  For $r<=d$ this just uses $kappa>=0$. For $k>=3$ the two bounds imply
  $ (k-1) slash 3 - 45s slash 128 < kappa
    <= 3 slash 5+(k-1) slash 40 - 3s slash 5, $
  which is impossible already at $k=3,s=0$. The lower bound grows faster with $k$ and decreases more slowly with $s$.

  *Rank two.* Now $r-ell>=1$. If $ell=0$, the upper bound is at most $5 slash 24-3d slash 5$, which is negative for $d>=1$ and less than $45 slash 128$ for $d=0$. Thus $ell=1,r=2$. If $d=2$, then $2 Delta<=121 slash 180<log 2$, contradicting $kappa>=0$ since $s=1$. For the strict inequality integrate $2/(1-x^2)>=2(1+x^2)$ from zero to $1 slash 3$.

It remains to treat $d=1$. The quotient matrix $C$ has one row, with a nonzero entry in each of $E,F$. With just two such entries the equation fixes the product of their signs.

Otherwise let $a>=3$ count the nonzero entries. Then $m(T)=1$ unless the $a$ corresponding diagonal signs agree. Their average has square one on agreement, so the expected square bounds its probability. Independence of the copies bounds this expectation by $1 slash a+(1-1 slash a) slash 16$. Thus $kappa>=5 slash 8$, against the upper bound $3 slash 5+1 slash 120$.

  *Rank one.* If $r=ell$, the assumption gives $Z<=2q M$. By @fibres this forces $2M=Z_(R union F_0)$. In the proof of @fibres the estimate on $abs(Phi)$ is strict on a set of positive measure if any column of $R union F_0$ is nonzero. Indeed for $u_i>0$ both $sqrt(1-u_i slash 4)$ and $(1-u_i slash 2)^(1 slash 4)$ are strictly below $1-u_i slash 8$. Here $F_0=F$, so only the basis column remains. If $r!=ell$, then $r=1,ell=0$. The upper bound on $kappa$ forces $d=0$, leaving just two nonzero columns. Their signs again have fixed product.
]

== From correlation to the three cases
#proof(of: [@runner])[
  *Maximal fair mass.* By @near-full it remains to show $M=2^(-k)$ for $p<=1 slash 32$. Induct on the number of columns under the hypothesis $R_A (b)>=c$. For rank zero a positive score requires target zero. With one nonzero column it requires a possible sign. In both cases $M=2^(-k)$. Otherwise apply @stronger and merge as in @merging. The conditional agreement probability $a$ is greater than $5 slash 8$. If rank stays the same, @main for the merged matrix gives
  $ R_A (b) <= frac(1,2a alpha) < c, $
  since $1 slash (alpha c)=q slash alpha^2<=q^(-3)<5 slash 4$. If rank falls, $a=1$, $M'=2M$ and $Z>=alpha Z'$ as before. Thus the merged score is at least the original one. By induction $M'=2^(-(k-1))$, giving the claim.

  *The real fiber.* Return to #box[$0<p<=p_*$]. Take a column basis and solve for its coordinates as affine functions of the other coordinates. Since all choices of the free signs work, each affine function has square one on the sign cube. Testing this square against each free sign and each product of two distinct free signs shows that at most one coefficient, counting the constant, is nonzero. That coefficient is $±1$. These identities hold as affine functions. They give exactly the signed blocks and pins described above.

  *The score.* The corresponding homogeneous equations for $A Y=0$ set pins to zero and preserve all signed copies. Each pin contributes $c$ to the score and each block of size $j>=2$ contributes
  $ t_j=frac(alpha^(j-1),q^j+2p^j). $
  Independence makes the score a product. Pairs contribute $t_2=1$. The triple identity in @support-test[Section] gives $t_3<1$, and $alpha q>q^3+2p^3$ gives $t_3>c$.

  It remains to exclude larger blocks and combinations of losses. Write $u=p slash q<=1 slash 20$, since $p_*<1 slash 22$. Then $c=q(1+2u^2)<1$ and
  $ t_j=c^(j-2) frac(1+2u^2,1+2u^j), quad
    q(1+2u^2)^3<1. $
  Expand using $q^(-1)=1+2u$ for the last inequality. Thus $t_3^2<c$ and $t_j<c$ for $j>=4$. Two pins or a pin with a triple also give less than $c$. This leaves the three stated cases, with the scores given by the factors. Applying the additional cutoff $v$ proves the claim. A pin excludes the origin and the other cases contain it.
]

#note[*A test without sampling.* Row reduce the augmented matrix. An inconsistent system has score zero. Otherwise check each pivot equation for a pin or a copy of a single free variable. Any other equation certifies #box[$R_A (b)<max(c,v)$]. Group copies by their free variable and count the pins. The factor formula gives the exact score for every system that passes this test. The program `walk_gap.py` carries it out for rational inputs with #box[$0<p<=1 slash 32$].]

== A conditional mean for random sign matrices <mean-score>
Take $V$ to be the column span in @application and $A$ with kernel $V$. Its score $R_A (0)$ depends only on $V$. Write $U$ for this score, taking the larger of the row and column scores in a square, and $E$ for either conditioning event in @application.

#corollary[
  For fixed $k>=2$, as $m$ grows, uniformly in $n>=m$ and #box[$0<p<=p_*$],
  $ avg[1-U ∣ E] = (1-t_3) frac(2k(k-1),3m) + O_k (m^(-2)). $
] <conditional-gap>
#proof[
  By @probability, except with conditional probability $O_k (r_k^n)$, the deficiency is exactly $k$ and just one witness occurs. By dimension it is the span on its side. Its score is one for a matching and $t_3$ for a triple with $k-2$ pairs. The latter has conditional probability
  $ T slash N + O_k (r_k^n) = frac(2k(k-1),3m) + O_k (m^(-2)). $
  All other shapes and exceptions contribute $O_k (m^(-2))$ to the mean by @probability and $0<=U<=1$.

  In a square we must also bound the increase above the unique witness’s score from taking the larger score. For $v<=t_3$, @runner already gives a score below $t_3$ on the side without a witness when $D=k$. For the whole range, condition just on the occurrence of one specified witness. Its $n-k$ representative rows (or columns) are independent uniform sign vectors. Write $F$ for the fair mass of their span. Then $avg F$ is the probability that a fresh row lies in that span, at most the dependence probability for #box[$n-k+1$] independent rows. This is $O_k (n^2 2^(-n))$ by @probability at deficiency threshold one on a proper rectangle, since $k>=2$.

  On $D=k$ the opposite score is at most $2^k F slash q^n$ by the all-zero lazy word. Since $q>=1-2p_*>1 slash 2$, its mean restricted to $D=k$ is exponentially small under this conditioning. Multiply by $2^(-k n)$, sum over the $2N$ choices and divide by $prob(E) tilde.op 2N 2^(-k n)$. The increase therefore has exponentially small conditional mean.
]

= A sharp bound with different step probabilities <variable>

For $n<2k$ the pairs in @main cannot fit. We minimise the lazy mass of signed blocks as suggested by @gap, allowing each step its own probability. This gives the optimum through $1 slash 8$ whenever $n<=2k$, and past $p_*$ at every fixed length and rank.

Keep $A,b$ and the fair signs. Lazy step $i$ has probabilities $p_i,q_i,p_i$ at $-1,0,1$, where $0<=p_i<=1 slash 8$ and $q_i=1-2p_i$. Write $Z$ for the return probability and $a=n-k$ for the kernel dimension. A block $B$ has cost
$ K(B)=product_(i in B) q_i + 2 product_(i in B) p_i. $
This is the probability of agreement on $B$ after any prescribed sign changes.

As in @gap put $v(p)=2(1-4p+6p^2)sqrt(8p)$. Put $xi_0=1 slash 8$. For integers $m>=1$ let $xi_m$ be the solution in $(p_*,1 slash 20)$ of
$ log v(xi_m) = 1 slash (9m+99). $
It exists and is unique by @overtake and $log v(1 slash 20)>1 slash 99$.

#theorem[
  Suppose at most $2k+m$ of the $p_i$ exceed $1 slash 32$, and all $p_i<=xi_m$, for some integer $m>=0$.

  For $a>0$ let $K_*$ be the least product $product_(B in cal(P)) K(B)$ over partitions $cal(P)$ of all $n$ coordinates into $a$ nonempty blocks. For $a=0$ put $K_*=product_i q_i$. Then
  $ 2^k M K_* <= Z. $
  This is sharp at every fixed length, rank and list of probabilities in these ranges. For $a>0$ equality holds precisely when $b=0$ and the kernel consists of signed copies on a minimising partition, or when the affine fiber consists of pins and $a$ signed blocks, each block containing an index with $p_i=0$. For $a=0$ equality means that a sign vector attains the target.
] <var-main>

#corollary[
  For the partition cost alone let all $p_i=p$ with $0≤p<1 slash 3$. For $a>0$ take the $a$ block sizes $j$ as equal as possible. Then
  $ K_*= product_"blocks" (q^j+2p^j). $
  For #box[$0<p<1 slash 3$] these are the only minimising sizes. If $n>=2k$ this gives $K_*=alpha^k$. If $0<n<2k$ and $p>0$ then $K_*>alpha^k$, using the convention in @var-main for $n=k$. In the range $p≤p_*$ this improves @bound.
] <fixed-length>
#proof[
  Put $s_j=q^j+2p^j$, so $s_1=1$ and $s_2=alpha$. At $p=0$ every partition has product one. For $0<p<1 slash 3$,
  #[
    #set math.equation(numbering: none)
    $ s_j s_(j+2)-s_(j+1)^2=2(q p)^j (1-3p)^2>0. $
  ]
  The ratios $s_(j+1) slash s_j$ increase strictly. Moving one unit from a larger block to a smaller one therefore reduces the cost whenever their sizes differ by at least two. For $n>=2k$ this leaves $k$ pairs and the rest singletons. For $0<a$ and $n<2k$ at least one size exceeds two, so $s_j>=alpha^(j-1)$ is strict for at least one block. The exponents sum to $n-a=k$. Finally, at $n=k>0$ we have $q-alpha=2p(1-3p)>0$.
]

*The size of the extension.* Take $m=0$ for the full range through $1 slash 8$ when $n<=2k$. With $m=53$ we cover all $p_i<=1 slash 22$ for $n<=2k+53$ since $v(1 slash 22)<1+1 slash 576$. As $m$ grows, $m(xi_m-p_*) arrow.r 1 slash (9v'(p_*))$. This order is best possible uniformly in the rank. Indeed take one row of $n$ ones with $n$ even at target zero. For a common $p>1 slash 32$ the count requires $m>=n-2$ and $K_*=alpha$. Uniformly near $p_*$,
$
 sqrt(8p) frac(Z,M)
  =1+frac(1 slash (16p)-1 slash 8,n+2)+O(n^(-2)).
$
To see this, expand $sqrt(8p) f_G slash f_C$ in @densities at one in powers of $y=1-x^2$. Its constant and linear coefficients are $1$ and $1 slash (16p)-1 slash 8$. Under density $x^n f_C slash M$ the first two moments of $y$ are $1 slash (n+2)$ and $3 slash ((n+2)(n+4))$ by the central binomial formula. Away from one both densities weighted by $x^n slash M$ have exponentially small integral. Hence $p=p_*+1 slash (4n)$ violates the inequality for large even $n$, since $v'(p_*) slash 4>1 slash (16p_*)-1 slash 8$ by the bracket in @overtake. For each large $m$ take the largest even $n<=m+2$. This gives an obstruction within $O(1 slash m)$ of $p_*$. The cutoff uniform over lengths remains $p_*$.

At the other extreme $2k+2$ large probabilities can already be too many. At $p=1 slash 8$ four equal steps at zero have ratio $256 slash 289>16 slash 19$, beating a pair. Add $k-1$ independent pairs and use @fixed-length.

At length seven and rank five, a common positive $p$ gives blocks of three and four. With different $p_i$ even the block sizes may change. At length four and rank two take $p_i slash q_i$ equal to $1 slash 30$ three times and $1 slash 30^3$ once. Grouping the first three steps and leaving the fourth alone beats every pairing, since $(1+2 slash 30^3)^2<1+2 slash 30^2$.

*Normalisation.* Write $u_i=p_i slash q_i<=1 slash 6$ and
$ W=frac(Z,product_i q_i)
   =sum_(y in {-1,0,1}^n : A y=0) product_(i : y_i != 0) u_i. $
Dividing $K_*$ likewise gives the minimum $P$ with block costs $1+2x$, where $x=product_(i in B) u_i$. For $a=0$ put $P=1$.

*Maximal sections.* If $2^k M=1$, the fiber consists of pins and $a$ signed blocks by @gap. Pins contribute one to $W$, so $W$ is the product of the normalised block costs. For $a=0$ this is one. Otherwise adding all pins to a block of cost greater than one if possible, and otherwise to any block, gives $P<=W$, strictly if there are pins and some block costs more than one. With pins equality thus requires a zero probability in every block, which gives $W=P=1$. Without pins equality means a minimising partition. Each such partition is realised by one signed copy equation per nonrepresentative, of total rank $n-a$. For $a=0$ take a sign image as target.

This already proves the conclusion whenever $P<4 slash 3$, even without the hypotheses on $m$. Indeed, unless the section is maximal, $2^k M<=3 slash 4$ by Melo and Winter #cited("MW")[preprint, Theorem 3.1]. Change signs to bits and reflect a vertex of the section to zero. This gives a linear section of dimension $a$. Empty sections and $a<=1$ are immediate. Thus $2^k M P<1<=W$ in the nonmaximal case.

== A lower cost for singletons

Fix $m$ and assume $p_i<=xi_m$. To remove the restriction on how many probabilities exceed $1 slash 32$ during induction, reduce the cost of certain singletons. Put
$
 U=1 slash 6, quad w=1 slash 30, quad B=1+2w=16 slash 15, quad D=1+2U^2=19 slash 18,
$
and use
$ C(x)=min(1+2x, B frac(1+2U x,1+2U w)). $
Only singletons with odds $x>w$ receive a reduction since $U^2<w$. In each partition use $C$ except on up to $m$ singletons, where we keep the full cost $1+2x$. Choose these exceptions to _maximise_ the product, then minimise over partitions to obtain $P_m$, again one for zero blocks. Every cost used is at most $E=C(U)=304 slash 273$, since full singleton costs require $m>0$ or $x<=w$, and $1 slash 20$ gives odds $1 slash 18$.

If at most $2k+m$ odds exceed $w$, then $P_m=P$. Indeed suppose some singleton of odds $x>w$ still receives a reduction after choosing exceptions. If some block has size at least three, move one member of odds $z$ from that block into the singleton, writing $y$ for the product of the remaining odds. Then $y<=w$. The same operation works with a pair if its remaining member has odds $y<=w$. In either case
$
 frac((1+2x z)(1+2y),1+2y z)<=B frac(1+2U x,1+2U w)=C(x)
$
by monotonicity in $z$ and $y$. The operation preserves the chosen maximising exceptions since it removes only an unchosen singleton and creates no eligible one. When all blocks have size at most two there are $k$ pairs. More than $m$ singletons have odds above $w$, so a pair must contain a member with odds at most $w$. Repeat to remove all reductions without increasing the cost.

We prove that $W<=2^k M P_m$ forces $2^k M=1$ whenever all $p_i<=xi_m$, regardless of the count above $1 slash 32$. By the maximal-section argument this also gives $W>=2^k M P_m$. Splitting a nonsingleton or forming the first block costs at most $E^2<5 slash 4$, as unchanged blocks together can only lose exceptions. Thus $2^k P_m$ increases strictly with rank and the rational reduction in @intro applies.

== Five disjoint bases

Suppose the matrix has five disjoint column bases, $k>0$. Put $I=I_A (h)$ and write $Z(t)$ for the lazy mass with common step probability $t$.

*Lowering the probabilities.* Give the torus density proportional to $product_i F_i (x_i)$ for smooth positive even factors with $-(log F_i)''<=K$, $K>0$. For $ell_i>0$ the Gaussian comparison in @from-deletions now uses $K slash ell_i$, since the density includes the $i$th factor. The increasing functions $sin^2 x$ and $sin^4 x$ of $abs(x)$ thus have expectations at least their truncated Gaussian means. The first two Gaussian moment inequalities there give
$
 avg sin^2 x_i>=frac(ell_i,K+2ell_i), quad
 avg sin^4 x_i >= frac(3 ell_i^2,K^2+5K ell_i+8ell_i^2).
$
These hold also at $ell_i=0$. For $0<t<=1 slash 8$ and $p_i<=t$, take $F_i (x)=1-4p_i sin^2 x$ with $K=8t$ by @periodic. Hence
#eq[$
 -partial_(p_i) log Z=4 avg frac(sin^2 x_i,F_i (x_i))>=frac(4ell_i,8t+2).
$] <lower-step>

*Small probabilities.* We have $Z(1 slash 32)>=2^k I$. Indeed repeat @fourier-bases with $s=2$ and five bases. The required moment bound is
$
 2 avg h^5<=2 sqrt((avg h^4)(avg h^6))
 <=2 sqrt(frac(199,500) dot frac(10643,32768))<(15 slash 16)^5,
$
using $h^6<=(1-3 sin^2 x slash 4)^4$ as in @several-bases. Thus all deletions preserve the packing in a shortest counterexample. Then @one-deletion gives the required $15 slash 16$ and @from-deletions and @periodic apply at $s=2$.

Choose $J$ indexing the $2k$ largest odds and write $R$ for its complement. For $0<=t<=min_(i in J) p_i$ put $Q=1-2t$. Replace each probability by its minimum with $t$, which cannot increase $W$. Then raising the probabilities on $R$ to $t$ cannot increase the return by the nonnegative Fourier factors. Thus
#eq[$
 W>=frac(Z(t),Q^(2k)) product_(i in R) min(1+2u_i,Q^(-1)).
$] <selected-odds>
Pair the selected entries and leave the others singletons. If $t=min_(i in J) p_i<=1 slash 32$, integrate @lower-step from $t$ to $1 slash 32$ using $sum_i ell_i=k$ and $-log Q>=2t$. Then
$ Z(t) slash Q^(2k)>=2^k I exp(k(16 slash 9 (1 slash 32-t)+4t))>=(2D)^k I. $
Hence $W>=2^k P_m I>2^k P_m M$. Take $t=min_(i in J) p_i>1 slash 32$ henceforth and put $s=min(2Q,1 slash sqrt(8t))$.

*No exceptions.* For $m=0$ use $s slash Q^2>=12 slash 7$ since $sqrt(8t)Q^2$ is maximal at $1 slash 10$. Apply @selected-odds first at $1 slash 32$ and then at $t$, using @fourier-bases for the latter. This gives
$
 W>=(2B^2)^k I product_(i in R) min(1+2u_i,B),
 quad W>=(12 slash 7)^k I product_(i in R) (1+2u_i).
$
Take their geometric mean with weights $4 slash 5,1 slash 5$. We have $(2B^2)^4 dot 12 slash 7>(2D)^5$, and
$ C(x)^5<=min(1+2x,B)^4 (1+2x). $
For $x>=w$ the log of the reduced cost is convex in $log(1+2x)$, so check just $w$ and $U$. The latter uses $(D slash (1+2U w))^5< (1+2U) slash B$. Again $W>=2^k P_m I>2^k P_m M$.

*Allowing exceptions.* Suppose $m>0$ and $M>0$. Put $D_0=1+2(xi_m slash (1-2xi_m))^2<=1+1 slash 162$, bounding the cost of each selected pair. For $t<=2 slash 45$ we have $2D_0 Q^2<=s$ since $D_0 Q<1$ and $sqrt(8t) Q^2$ increases up to $1 slash 10$. Thus @selected-odds and @fourier-bases suffice. For $t>2 slash 45$ the same monotonicity gives
$
 frac(2D_0 Q^2,s)<=v(xi_m)=exp(1 slash (9m+99)).
$

We recover this factor in two parts. Write $S$ for $J$ together with the chosen exceptions, so $|S|<=2k+m$. Put $L=sum_(i in R without S) ell_i$. In @selected-odds each singleton outside $S$ gains at least $ell_i slash 48$ in the logarithm. Indeed keeping $p_i$ instead of raising it to $t$ gains at least $5 ell_i (t-p_i) slash 3$ by @lower-step, since $t<=1 slash 20$. Also
$
 log frac(1+2u_i,C(u_i))>=5 slash 3 max(0,p_i-1 slash 32)
$
by differentiation since $2(1-U)=5 slash 3$. Add and use $5 slash 3 (2 slash 45-1 slash 32)>1 slash 48$. Hence
$
 frac(W,2^k P_m M)>=(s slash (2D_0 Q^2))^k exp(L slash 48) I slash M.
$

The other part comes from the finite length. For $0<=z<=3 slash 52$ put $h_z (x)=h(x)exp(-z sin^4 x)$, so $abs(cos x)<=h_(3 slash 52)(x)$ by expanding the logarithms in powers of $sin^2 x$. Use $F_i=h_z$ above with $K=6 slash 5$. Indeed
$ -(log h_z)''<=16 slash 15+9z slash 4<=K $
by @from-deletions and $(sin^4 x)''=12 sin^2 x-16 sin^4 x$. Sum the fourth moment bounds over $S$ and apply Cauchy–Schwarz, using $sum_(i in S) ell_i=k-L$ and $ell_i<=1$. This gives
$
 -frac(dif,dif z) log I_A (h_z)=sum_i avg sin^4 x_i
 >= frac(3(k-L)^2,T), quad T=K^2 (2k+m)+(5K+8)k.
$
Since $18k slash (52T)<1 slash 48$, integration gives
$
 log(I slash M)+L slash 48>=frac(9(k-L)^2,52T)+L slash 48
 >=frac(9k^2,52T)>frac(k,9m+99).
$
This proves $W>2^k M P_m$ also with exceptions.

== The quotient and the merge
#proof(of: [@var-main])[
  Induct on $n$ under $W<=2^k M P_m$. Rank zero is immediate. We can exclude five disjoint bases. As in the quotient argument of @biased[Section], minimise $tau=N slash r$ over quotients by the span of a sublist, with positive quotient rank $r$ and $N$ columns outside that span. Write $H$ for the remaining columns. Every subset outside has size at most $tau$ times its quotient rank by minimality, so $r$ copies of the outside list split into $N$ quotient bases by @several-bases. The same packing argument gives $tau<5$.

  Write $P_H$ for the minimum on $H$ with the same allowance of $m$ exceptions. Given a hit, every specified outside word has probability at most
  $
   frac(2^(-N) W_H,2^(k-r) P_H M)<=2^(-(N-r)) frac(P_m,P_H)
  $
  by induction on $H$ and $W_H<=W$. Here and below the subscript on $W$ restricts to the indicated sublist. At $N=r$ a hit requires one particular outside word and $P_m<=P_H$ by adding the outside entries to any block or using the zero-block convention. Any new allocation of exceptions on the unchanged blocks was already available, and $C$ is increasing. Thus equality holds throughout. Induction gives maximal fair mass on $H$ at the required target and $M=2^(-k)$.

  For $l=N-r>0$ make $min(l,r)$ pairs and $max(l-r,0)$ singletons outside, adding any unused entries to those blocks. Giving exceptions outside cannot increase the cost on $H$. Thus
  $ P_m slash P_H<=D^(min(l,r)) E^(max(l-r,0)). $
  If $3<=tau<5$, Hölder on the $N$ quotient bases bounds any quotient hit by $(avg abs(cos x)^tau)^r$ since each column occurs $r$ times. Multiply by $2^N$ to count possible words, then apply the conditional word bound. This is impossible since
  $
   2D E^(tau-2) avg abs(cos x)^tau<1.
  $
  Indeed the averages at three and five are $4 slash (3 pi)$ and $16 slash (15 pi)$, and log convexity gives the interval.

  Thus $1<tau<3$. The outside list splits into three independent sets. Since $l<2r$, the mask count in @finish-range gives
  $
    kappa <= frac(2 log(P_m slash P_H),log 2)
       <= l frac(log(D E),log 2)< l slash 4.
  $
  If all distinct conditional correlations had magnitude at most $1 slash 4$, the trace bound there would give $kappa>=(15 slash 16) dot (3 slash 10) l$. Indeed extend the three independent sets to bases and scale to projection diagonals at least $3 slash 10$, using $u=101 slash 100$ as there and $u^2>(1+(u^2-1)3 slash 10)^3$. This is a contradiction.

  Merge a pair with absolute correlation above $1 slash 4$ as in @merging, assigning the new step odds $u_i u_j$. Primes denote the smaller problem. Its kernel dimension is at most $a$, and the tied terms of $W$ give exactly $W'$. Thus
  $ W>=W'>=2^(k') M' P_m'. $
  If rank stays the same, $M'>(5 slash 4)M$ and $a'=a-1$. In a minimising partition for $P_m'$ replace the merged entry by $i$ and add $j$ as a singleton. The other blocks together cannot gain from reallocating exceptions since the merged odds are at most $U^2<w$. For $a=1$ use just one block. Thus $P_m<=E^2 P_m'<(5 slash 4)P_m'$, impossible.

  If rank falls then $M'=2M$ as in @merging and $a'=a$. Expanding the merged entry within its block preserves that cost, giving $P_m<=P_m'$ also with the zero-block convention. Thus equality holds throughout and induction gives $M=2^(-k)$. This proves @var-main by the maximal-section argument.
]

= A sharp comparison for biased bits <biased>

For fair bits two examples determine the answer. A biased bit adds a third. One independent column can hit its more likely value with probability $1-delta$ while its lazy step stays put with probability $q$.

Polavarapu #cited("Pol")[Proposition 3.1, (8) and Lemma 3.3] allows arbitrary shifts of real subspaces and independent bits with success probabilities in #box[$[delta,1-delta]$], $0<delta<=1 slash 2$. His proof permits #box[$0<p<=delta(1-delta) slash 32$] with an unspecified base below one. The direct sum in @intro removes the rank cutoff here too.

The comparison with base one through $p=delta(1-delta) slash 2$ already follows from Liang, Yu and Yu #cited("LYYS")[Lemma 2.5]. Keeping the difference of two independent bits of mean $r_i$ with probability $1 slash 2$ gives probability $p_i=r_i (1-r_i) slash 2$ in each direction. If $z_i$ is the modulus of the bit factor, the new Fourier factor is $1-4p_i sin^2 x_i=(1+z_i^2) slash 2>=z_i$, strictly almost everywhere for a nonzero column. Since $p<=p_i$, lowering $p_i$ to $p$ can only increase the return integral of @several-bases. We determine the optimal base throughout this range.

#block(breakable: false)[
#theorem[
  Let $0<delta<1 slash 2$ and let $B_i$ be independent bits with success probabilities in #box[$[delta,1-delta]$]. Write
  $
    w=1-delta, quad u=delta w, quad a=w^2+delta^2, quad
    C=max lr({w/q,a/alpha,sqrt((2p)/u)}) quad (0<=p<=u slash 2).
  $
  In this range, for real matrices $A$ of rank $k$ and arbitrary targets $b$,
  $
    prob(A B=b) <= C^k prob(A Y=0).
  $
  At each positive rank the supremum of the ratio over lengths, matrices, admissible biases and targets is $C^k$, even with $b=0$. For $u slash 2<p<=1 slash 2$ this supremum is infinite even with $b=0$ and $Z>0$.

  Equality holds exactly as follows. On each nonzero column let one bit value have probability $w$, and take $b$ to be the sum prescribed by these values. Multiply each such column by the change from the more to the less likely bit value. The resulting columns must form $k$ blocks with linearly independent representatives. Allow singletons when $C=w slash q$ and opposite pairs when $C=a slash alpha$. If both are allowed they may be mixed.
] <biased-bound>
]

*The examples.* Use bits of bias $delta$ and target zero. One column and a pair of opposite columns give the first two ratios. For $n$ columns of each sign in rank one the numerator and denominator are the averages of $(1-4u sin^2 x)^n$ and $(1-4p sin^2 x)^(2n)$ on $[-pi slash 2,pi slash 2]$. For $0<p<=1 slash 4$ their ratio tends to $sqrt(2p slash u)$. Rescale $x$ by $1 slash sqrt(n)$ and use dominated convergence with Gaussian bounds from $abs(sin x)>=2 abs(x) slash pi$. For $1 slash 4<p<=1 slash 2$ a pair gives ratio above one since $alpha<=1 slash 2<a$. Now @sharpness applies, including concatenation at $p=1 slash 2$ using pairs.

== When the maximiser changes

Write $p_L$ for the unique solution of $2p q^2=delta w^3$ up to $u slash 2$, and $q_L=1-2p_L$. Indeed $2p q^2$ increases there and $1-u>w$. Also $p_L<3 slash 40$ by $delta w^3<=27 slash 256$. A single column beats the limit below $p_L$ and loses above it. The pair overtakes the single column before this crossing exactly when
#eq[$ a slash w > q_L+(1-q_L)^2 slash (2q_L). $] <three-crossing>
Indeed $q slash alpha$ increases on this range. The limit overtakes the pair only once. As in @overtake, $sqrt(p) alpha$ first increases and can then only decrease, and at $u slash 2$ the limit wins strictly.

There is a unique threshold $delta_0 in (0.445,0.446)$ with equality in @three-crossing. For $delta<=0.44$ even $a slash w<q_L$. Substitute $a slash w>2 slash 3$ into $x^2(1-x)$, decreasing there, and use $a^2(1-2delta)>w^6$. Indeed the difference is $delta^2 ((1-2delta) w^2-delta^4)$. The parenthesis decreases to $59 slash 25^4$ at $delta=0.44$. For $delta>=0.44$ we have $q_L>0.905$ and
$
 frac(d q_L,d delta)=frac((4delta-1)w^2,q_L (3q_L-2))<1,
 quad frac(d(a slash w),d delta)=w^(-2)-2>1.
$
The right side of @three-crossing increases no faster than $q_L$. At the two bracket endpoints $q_L$ lies respectively in $(0.9076,0.9077)$ and $(0.9080,0.9081)$ by substitution, giving opposite signs.

Thus above $delta_0$ there is an intervening interval of pair maximisers. At $delta_0$ all three values coincide at the crossing. Below it the single column gives way directly to the limit, for example at $0.07195<p_L<0.07196$ for $delta=1 slash 4$. In particular $w slash q$ alone wins through $min(delta slash 16,2delta (1-2delta) slash (5w))$, since there $2p q^2<delta w^3$ and $a<w q$. This includes $p<=delta slash 16$ for $delta<=9 slash 20$.

== Choosing how many bases to use

Put $rho=4u$, $s=1 slash C$, $c=s-1$, $t=sin^2 x$ and $f(x)=sqrt(1-rho t)$. We have $1<=s<2$, $8p s^2<=rho$. As in @intro it suffices to prove the theorem for rational matrices. When $C=1$ we will have strictness at positive rank. We can take all biases equal to $delta$ after mixing endpoint biases independently and complementing bits, translating the target accordingly. An interior bias on a nonzero column precludes equality since changing its endpoint changes the required target. Fourier inversion gives $M_B=prob(A B=b)<=I_A (f)$ since $f$ is the modulus of the bit factor.

*Reducing small probabilities.* For $rho<=10 slash 13$ we need only consider $p>=p_L$. Indeed $Z slash q^k$ is nonincreasing through $1 slash 8$. To see this, for $p>0$ write $D$ for the event $A Y=0$. For any vector $v$ the conditional characteristic function of $⟨v,Y⟩$ at $2z$ is the integral of $product_i (1-4p sin^2(x_i+z v_i))$ divided by $Z$. The second derivative of the negative log of one factor in its angle is at most $8p$ as in @periodic. Differentiating twice at zero, the square of the log derivative adds a nonnegative term, so
$
 avg[⟨v,Y⟩^2 ∣ D]<=2p norm(v)^2.
$
Sum over an orthonormal basis of the kernel. Then $avg[norm(Y)^2 ∣ D]<=2p(n-k)$, which is exactly $(log (Z slash q^k))'<=0$ by differentiating the word probabilities. Use continuity at zero. This monotonicity requires no restriction on $rho$. Together with the comparison of Liang, Yu and Yu at $p=u slash 2$ it gives $M_B<=Z(u slash 2)<=((1-u) slash q)^k Z(p)$ for $p<=u slash 2$.

For $rho<=10 slash 13$ we have $delta<0.26$, so the single column alone wins at and below $p_L$ among finite candidates. For $p<=p_L$ the bound at $p_L$ gives
$
  M_B<=w^k frac(Z(p_L),q_L^k)<=w^k frac(Z(p),q^k).
$
Thus equality requires equality at $p_L$, and the singleton examples attain the bound throughout. Henceforth for $rho<=10 slash 13$ take $s=sqrt(rho slash (8p))$.

*Two cutoffs.* Let $j=2$ if $a<C q^2$ and $j=3$ otherwise. We use $l$ disjoint bases for transport and $j$ as the lower endpoint for interpolation by Hölder. The table gives the input factor $F$ (including the power $eta$ of @periodic) and where we obtain strictness for $l$ bases when $c>0$.

#table(
  columns: (1fr, auto, auto, auto, auto),
  tcell[Range], tcell[$j$], tcell[$l$], tcell[$F$], tcell[Strict step],
  [$rho<=10 slash 13$], [$2$], [$2$], [$f$], [@scalar-displacement for $b=rho$],
  [$rho>10 slash 13$, $p<=3 slash 40$], [$2$ or $3$], [$4$], [$h^rho$], [$g^rho<1-4p t$ for $t>0$],
  [$rho>10 slash 13$, $p>3 slash 40$], [$2$], [$2$], [$h^rho$], [$g^rho<1-4p t$ for $t>0$],
)
Here $f<=F$, strictly for $rho>10 slash 13$ and $t>0$, since $log(1-r t) slash r$ decreases. At $c=0$ the tangent bound alone will be strict. We need
#eq[$ j<=l, quad s avg f^j < q^j, quad s avg F^l < q^l. $] <biased-moments>

For $delta<=0.44$ we have $a<w q_L$, so $a<C q^2$ through $p_L$. It holds thereafter by log concavity of $q^2 sqrt(8p)$ and $(1-u)^2>a$ at the other endpoint. For $delta>=0.44$ the same reasoning gives $a<C q^2$ from $p=0.0475$ on, since $a sqrt(rho)=(1-rho slash 2)sqrt(rho)$ decreases here and the inequality holds at $delta=0.44$, $p=0.0475$. Thus $j=3$ requires $delta>0.44$ and $q>0.905$. In this case
$
 avg f^3<=sqrt(a(a^2+2u^2))<0.44<q^3 a slash alpha<=q^3 slash s
$
by Cauchy–Schwarz and substitution at $delta=0.44$ for the upper bound and $q=0.905$, $a=1 slash 2$ for the lower. This proves the first two claims since $avg f^2=a$.

For $F=h^rho$, the first four moments of $h$ are bounded above by $0.725,0.555,0.461,0.398$, respectively. For the first two use the quadratic Taylor bound for $(1-10t slash 13)^(13/20)$ and the quartic bound for $(1-10t slash 13)^(3/10)$ multiplied by $1-10t slash 13$. For the last two see @several-bases. Linear interpolation in the exponent gives
$
 avg F^2<=0.555+0.34(1-rho), quad
 avg F^4<=L=0.398+0.252(1-rho).
$
After multiplication by $sqrt(rho)$ the right sides are below $0.559$ and $0.403$ respectively by differentiation. For $l=2$ compare the first with $q^2 sqrt(8p)$ at $3 slash 40$ and $1 slash 8$, using log concavity between them. For $l=4$ compare the second with $q^4 sqrt(8p)$ at $3 slash 40$. At and below $p_L$ use
$
 L<w q_L^3<=w q^3.
$
Indeed $w L^2>(L+delta w^4)^3$. To check this put $X=1+z$, $delta=(1+2z) slash (4X)$ and $A=398X^2+63$ so $L=A slash (1000X^2)$. Multiplying the difference by $128000^3 X^15$ gives
$
  524288000 (3+2z) A^2 X^10 - (128 A X^3 +125(1+2z)(3+2z)^4)^3.
$
Of its sixteen coefficients the smallest is $231315439616$ at degree fifteen. Thus $x=(L slash w)^(1/3)>2 slash 3$ satisfies $x^2(1-x)>delta w^3$. This proves the claim and log concavity again covers the interval from $p_L$ to $3 slash 40$.

== The Fourier estimate for biased bits

If there are $l$ disjoint bases, we claim $s^k I_A (f)< Z$ for positive rank. Prove the stronger comparison with $F$ by taking a shortest counterexample. As in @several-bases a deletion destroying the packing gives a quotient of $l$ bases, impossible by @biased-moments and minimality on the remaining span. Thus every deletion preserves the packing. For each $i$ use the probability density proportional to $product_(j!=i) F(x_j)$. Under it,
$
 avg F(x_i)=I_A (F) slash I_(-i)>=Z slash Z_(-i)>=q>=1-rho slash (4s^2).
$

At $c=0$ we have $F(x)<1-rho t slash 2<=1-4p t$ for $t>0$. Take $c>0$. If $F=h^rho$ then @from-deletions gives $ell_i<=rho slash m$. The second row of @periodic gives $s^k I_A (F)<=I_A (g^rho)<Z$ since $g^rho<1-rho t slash (2s^2)<=1-4p t$ for $t>0$.

*The smaller biases.* Now $F=f$, $rho<=10 slash 13$ and $w s<=q=1-u slash s^2$. This forces $c$ to be small even compared with $rho$. Indeed $w c<=delta^2+u c(s+1) slash s^2<=delta^2+2u c$, whence
$
 c<=frac(delta^2,w(1-2delta))<=frac(u^2,(1-3u)^2)<2 slash 9.
$
For the middle bound, $w^3(1-2delta)-(1-3u)^2=delta(1-6delta+11delta^2-7delta^3)>0$ since the cubic decreases and stays positive through $0.26$. For the last use $u<=5 slash 26$.

Apply the Gaussian comparison of @from-deletions with $K=rho+rho^2 slash 10$. Indeed $-(log f)''=rho(1-(2-rho)t) slash (1-rho t)^2$, bounded by $rho$ through $rho=2 slash 3$ and thereafter by $(2-rho)^2 slash (8(1-rho))<=16rho slash 15<=K$. For $ell_i>0$ use $1-f>=rho slash 2 (t+rho t^2 slash 4+rho^2 t^3 slash 8)$ and the three Gaussian moment inequalities. Since $E f>=1-rho slash (4s^2)$,
$
 2s^2(4+B+3rho slash 4+15rho^2 slash (8(6+B))) <= (2+B)(4+B)-B.
$
This implies $ell_i<=1 slash (3 slash 2+3c)$. Otherwise $B<K(1 slash 2+3c)<1$ since $K<=140 slash 169$. Subtracting $2(4+B)$ gives
$
 16c+3rho slash 2+15rho^2 slash 28
 <=3B+B^2<3K slash 2+K^2 slash 4+14c
 <=3rho slash 2+rho^2 slash 2+14c,
$
a contradiction. Here $9K+3K^2+9c K^2<14$ since $K<1$ and $c<2 slash 9$.
With this diagonal bound the variant of @scalar-displacement in @biased-scalar gives $s^k I_A (f)<Z$.

== Quotients and equality

Induct on length for @biased-bound, dropping zero columns. Rank zero is immediate. A column outside the span of the others forces its bit and its lazy step, so splits off with factor at most $w slash q$. Equality here requires $C=w slash q$ and the more likely bit. With no such column we show that equality forces an opposite pair and requires $j=3$. Assume $M_B>=C^k Z$.

Quotient by a span of columns so that the number $N$ of columns outside it divided by the positive quotient rank $r$ is as small as possible. Put $tau=N slash r$ and let $H$ be all columns in the span. Every subset of the quotient columns has size at most $tau$ times its rank, since otherwise quotienting further decreases $tau$. Thus $r$ copies of the quotient list split into $N$ bases. Indeed the packing argument of @several-bases with $N$ sets cannot leave any uncovered columns by the size condition. The original list has $l$ disjoint bases if $tau>=l$, also by that argument. This is excluded by the Fourier estimate.

If $j<=tau<l$, factor the quotient Fourier majorant into $N$ products, one per basis with factors $f^(1 slash r)$ since each column occurs $r$ times. Hölder with exponent $N$ bounds the quotient hit probability by
$
 (avg f^tau)^r<C^r q^N
$
by @biased-moments and log convexity. For every quotient hit the remaining target costs at most $C^(k-r) Z_H$ by induction, whereas $Z>=q^N Z_H$, a contradiction.

If $tau<j=2$ the quotient splits into two independent sets by the size condition. Extend one to a basis using the other. The $h_0=N-r$ leftover columns are independent. Their bits prescribe all basis bits, injectively on some $h_0$ coordinates by an invertible minor. These prescriptions give a partial matching between two $h_0$-bit cubes. By Cauchy–Schwarz its weight is at most $a^(h_0)$, the squared Euclidean norm of either mass function. This bounds the quotient hit probability by $w^(r-h_0) a^(h_0)< C^r q^N$, again impossible. Here $N>r$ since no column lies outside the span of the others.

*Counting weighted masks.* It remains that $tau<j=3$. Condition on the full hit and write $W$ for the $N$ outside bits converted to signs. For any complement $I$ of a quotient basis, specifying $W_I$ costs at most its original probability multiplied by $q^(-(N-r))$. Indeed deleting $I$ preserves rank, so induction bounds the hit with those bits prescribed, and the lazy cost of setting their steps to zero is $q^(N-r)$.

Use the mask $T$ from @finish-range with an independent copy and the same excess rank $m(T)$. Its two sign classes have ranks $r_+,r_-$ with $m(T)=r_++r_--r$ by adding and subtracting the stacked rows. For each mask choose the basis first spanning the agreement class, then extending through the disagreement class. Its disagreement columns extend to a basis of that class using $m(T)$ further columns in $I$. The signed sum on the disagreement class vanishes by subtraction. Hence the bits on these further columns are prescribed by the other bits in $I$.

For the two copies the original mass per free coordinate sums to $a$ on agreement or $2u<=a$ on disagreement. Each prescribed disagreement costs $u<=a slash 2$. Applying the conditional bound twice gives
$
 prob(T=T_0)<=(a slash q^2)^(N-r) 2^(-m(T_0)).
$
There are at most $2^(N-r)$ masks by @finish-range. Multiply by $2^(m(T_0))$, sum and apply Jensen as in @copies to obtain
$
 avg[m(T)]<=(N-r) log(2a slash q^2) slash log 2<5 slash 16 (N-r),
$
since $j=3$ gives $delta>11 slash 25$ and $q>181 slash 200$ by @biased-moments. Indeed
$
 frac(2a,q^2)<frac(2(14^2+11^2) dot 8^2,181^2)<frac(31,25),
 quad (31 slash 25)^4<19 slash 8, quad (19 slash 8)^4<2^5.
$

As in @balancing the projection diagonals can all be made arbitrarily close to $1 slash tau$. Use the product of minors of the $N$ bases above. Each column occurs $r$ times, so scaling by $v$ multiplies the product by $v^(2r) slash (1+(v^2-1)P_(i i))^N$. For either violation of a fixed tolerance about $r slash N$ a fixed $v$ sufficiently close to one on the appropriate side gives uniform growth. Thus if all distinct correlations had magnitude at most $1 slash 4$, the trace bound would give $avg[m(T)]>=15(N-r) slash (16tau)>5(N-r) slash 16$ since $1<tau<3$, a contradiction.

*The forced pair.* Some signed tie therefore holds on more than $5 slash 8$ of the hits. Deleting both columns must lower rank, since otherwise the same deletion argument bounds this fraction by $a slash q^2<5 slash 8$. The rank drops by one. Modulo the untouched span both columns are nonzero. A unique allowed bit pair would cost at most $w^2<C q^2$, impossible by induction on the untouched columns. Each bit determines the other, so exactly two pairs are allowed and they differ in both positions. Both satisfy the tie.

Write $F_0$ for the untouched lazy mass at zero and $F_v$ for its mass at the difference $v$ between the two allowed contributions. The only lazy returns in the quotient use two zeros or the signed difference of the two bit pairs. Thus $Z=q^2 F_0+2p^2 F_v$. The two bit masses are either $w^2,delta^2$ or $u,u$. From them subtract $delta(w,delta)$, leaving a single mass at most $a-delta$. Apply induction to the first part with merged column $v$ and to the leftover part with no merged column. Since $v$ belongs to the untouched span, this gives
$
 M_B <= C^(k-1) (a F_0-2delta p(F_0-F_v)) <= C^k Z,
$
since $C Z$ minus the parenthesis is $(C alpha-a)F_0+2p(delta-C p)(F_0-F_v)>=0$ by @merging and $C p<=u slash 2<delta$. Equality requires $C alpha=a$, bit masses $w^2,delta^2$ and $v=0$ by strict maximality. Here $p>0$ since $a<w$. This splits off an independent opposite pair. Induction gives exactly the stated blocks and target, which conversely attain equality. #h(1fr) $square$

== Independent real inputs

For independent vectors in a real separable Hilbert space with prescribed atom caps, Kurauskas #cited("Kur")[Theorem 1.1 and Corollary 1.2] bounds the largest atom of the sum by that of a signed sum of minimum-variance integer laws for those caps, up to a factor tending to one as the latter variance grows. Here we keep the column directions.

Under the atom cap $1-delta$, Polavarapu #cited("Pol")[Lemma 2.6 and Proposition 4.1, (20)] uses a lower bound $delta slash 2$ on the two bit probabilities and averages over nonzero differences of support points. Taking the largest return probability over these differences gives one choice of scales for all targets. The decomposition below retains the full lower bound $delta$, so we can use the sharp base of @biased-bound.

#corollary[
  Take $A,delta,p,C$ as in the bound of @biased-bound and independent real variables $T_i$ with all atoms at most $w$. For each $i$ let $d_i$ range over nonzero differences of points in the support of $T_i$. Choose a list $(d_1,dots,d_n)$ maximising the lazy return probability on the right. Then simultaneously for all targets $b$,
  $
    prob(A T=b) <= C^k prob(sum_i d_i A_i Y_i=0).
  $
  For equality every input on a nonzero column must have an atom of mass $w$ and $b$ must be the resulting sum. Use the same independent blocks and allowed types as in @biased-bound. In each pair both inputs must be two-point laws and the columns multiplied by the changes from the heavier to the lighter points must be opposite. These conditions suffice.
] <real-law>

#proof[
  Represent each input as a choice from a random pair of distinct points with both conditional probabilities in $[delta,1-delta]$. If it has an atom of mass $z>=1 slash 2$, pair that point with a sample conditional on avoiding it, choosing the atom with probability $z$. Otherwise use the fair Bernoulli decomposition of Aizenman, Germinet, Klein and Warzel #cited("AGKW")[Theorem 2.1, (2.3)–(2.5)]. Take the quantiles at $U$ and $U+1 slash 2$ for $U$ uniform on $(0,1 slash 2)$, and choose fairly. They are distinct since equality would give an atom of mass at least $1 slash 2$, and the chosen quantile level is uniform on $(0,1)$.

  Sample the pairs independently of each other and of $Y$. Given the pairs, translate by the sum from the first points and apply @biased-bound to $Delta_i A_i$ with $Delta_i$ the difference in pair $i$. Rank is unchanged. Averaging gives
  $
    prob(A T=b) <= C^k prob(sum_i Delta_i A_i Y_i=0).
  $
  This average is at most the stated maximum. The maximum exists even for infinite supports, since the zero event ranges over subsets of the finite step space. Equality requires the bit criterion almost surely, so the atom of mass $w$ is necessary. The blocks are fixed by parallelism of nonzero columns. On a pair the two independent scaled steps must be opposite almost surely, forcing both to be constant and hence both inputs to have two points. Conversely the lazy return then factors over the blocks for any choices of differences, giving equality. Two-point laws on $0,1$ show sharpness.
]

#show: appendices

= Rank losses missed by the count <exception>

For @probability we need to bound two events. Take $K=k$ or $k+1$ and require $D>=K$. At $K=k$ also require no witness. Put $theta=2^(-k)$. We show that each event has probability $O_k (eta^n)$ for some $eta<theta$. We may assume $m>K$ since the rank is positive.

Fix a large integer $s>=2$. If $K$ independent relations hold on a set of at most $K s$ rows, span the observed columns restricted to those rows. There are finitely many such spans up to placement, with codimension at least $K$. Their fair masses are at most $2^(-K)$ by projection. Equality at $theta$ would give $K=k$ and a witness by @support-test, extending by free coordinates. Thus the masses are strictly below $theta$. Raising them to the $n$th power and summing over polynomially many placements gives the desired bound. In a square do the same for columns.

In the remaining case there is a row relation minimal under inclusion of supports and _long_, meaning its support exceeds $s$. Indeed every relation is a sum of support-minimal ones, by subtracting a multiple of a smaller relation to cancel one entry. If all minimal ones were short, $K$ independent ones would use at most $K s$ rows. The same holds for columns of a square.

== An elementary estimate for wide rectangles

We adapt the support count of Komlós for squares recorded in #cited("KKS")[§3.1, (13)]. A minimal relation on $l$ rows forces rank $l-1$ there, since two independent relations could cancel a coordinate. For each choice of rows, expose $l-1$ proposed spanning columns on them. If these determine a relation of full support up to scale, test it on the remaining columns. Each test succeeds with probability at most $b_l=2^(-l) binom(l,floor(l/2))$. Flip signs to make the coefficients positive. The solutions form an antichain. A uniform maximal chain meets at most one and visits each subset with probability at least $1 slash binom(l,floor(l slash 2))$. Summing over choices costs at most
$
  sum_(l=s+1)^m binom(m,l) binom(n,l-1) b_l^(n-l+1).
$
Here $b_l=O(l^(-1/2))$, for example by the product $b_(2j)=product_(i=1)^j (1-1 slash (2i))<=1 slash sqrt(j+1)$ and $b_(2j-1)=b_(2j)$. For $l<=n slash 2$ choose $s$ so large that $4 sqrt(b_l)<theta slash 2$ and bound the binomial product by $4^n$.

For $l>n slash 2$ put $g=n-l+1$. If #box[$n-m>=a n slash log n$] with fixed $a>2k log 2$, the summand is at most
$
  ((e n slash g)^2 O(n^(-1/2)))^g <= exp((-a slash 2+o(1))n),
$
since $binom(m,l)<=binom(n,g-1)<=binom(n,g)$ and $n slash g<=log n slash a$. This completes the wide case.

== Testing a fresh sign vector

For a square at target zero, Kahn, Komlós and Szemerédi #cited("KKS")[§4, Corollary 2] give the following conclusion for some $beta<1$ depending on $xi$. Here we may prescribe any $1 slash 2<beta<1$ and test all targets. We prove the needed case of #cited("RG")[§10, (10.1)] for fair signs by counting residues. A large atom forces a detectable increase in concentration at some power of three. We stop before the concentration can grow too large to test on independent rows.

#lemma(name: "fresh sign test")[
  Let $W$ be an $M times N$ independent fair sign block, $M,N=t+O(1)$, and $Y$ an independent fair sign vector of length $N$. Fix $1 slash 2<beta<1$ and $xi>0$. For some fixed $s$, except with probability at most $xi^t$ for large $t$, every rational $x$ in $ker W$ of support greater than $s$ satisfies
  $ max_z prob(x^top Y=z) <= beta^t. $
] <fresh-test>

#proof[
  Allow $W x in V$ for any prescribed subspace of dimension at most $d$. For each integer $r>=0$ we give a cutoff $s$ making the exceptional probability have upper base at most $2^(-r)$, meaning the limsup of its $t$th root, uniformly in $V$. Take $2^(-r)<xi$. The case $r=0$ is immediate. For the induction step scale $x$ to a primitive integer vector.

  *The moment.* Put $Q=3^a$ and
  $
    g_a (w,z)=Q prob(w^top Y equiv z mod Q), quad D_a=g_a-g_(a-1), quad g_0=1.
  $
  For even $h$ and $Q>h!$, take $w$ uniform modulo $Q$. At each fixed residue $z$,
  $
    avg_w |D_a (w,z)|^h <= C_h sum_(j=1)^h Q^j min(2^(-j),b_h)^N.
  $
  Indeed, character orthogonality gives $D_a$ as the sum of $avg_Y exp(2 pi upright(i) u(w^top Y-z) slash Q)$ over units $u$ modulo $Q$. Multiples of three cancel. Expand the power using $h$ independent copies of $Y$ as rows of $B$. Averaging over $w$ leaves only tuples of units satisfying $u^top B equiv 0 mod Q$. Discard the phases from $z$.

  At rank $h-j$ fix the $j$ coefficients off a row basis. A nonsingular minor of that basis, of determinant $Delta$, determines the remaining coefficients after multiplication by $Delta$, giving at most $abs(Delta)^h Q^j$ tuples. If any row were outside the span of the others, its coefficient multiplied by $Delta$ would vanish modulo $Q$, since all replacement determinants at this row vanish. This is impossible for a unit since $0<abs(Delta)<=h!<Q$. Hence some rational dependence uses every row, by taking a generic linear combination. The columns of $B$ thus lie in one of finitely many spans of sign vectors in dimension $h$, of codimension $j$ and with a full-support normal. Projection and the antichain bound give the two bounds on its mass.

  *Finding a level.* Let $A$ be least with $3^A>=3 beta^(-t)$. For $h!<Q<=3^A<9 beta^(-t)$ the upper base of the moment is at most
  $
    B_h=max_(1<=j<=h) beta^(-j) min(2^(-j),b_h) arrow.r 0 quad (h arrow.r infinity).
  $
  Indeed large $j$ give at most $(2 beta)^(-j)$, and $b_h$ tends to zero. Fix even $h>=4$ so large that $6 beta^(-1-d-abs(N-M)) B_h<2^(-r)$ throughout the allowed offsets.

  Write $m_a=max_z g_a (x,z)$. Take $R=3^b<=h!<3R$ and choose $H$ with $R cos^H (pi slash R)<=1 slash 2$. If more than $H$ entries of $x$ are units modulo three, then $m_b<=3 slash 2$. In every nonconstant Fourier term they contribute factors of modulus $abs(cos(2 pi u x_i slash R))<=cos(pi slash R)$ since $R$ is odd. An exact atom above $beta^t$ gives $m_A>3$. Take the first $b<a<=A$ with $m_a>3 slash 2+a slash (2A)$ and a maximizing residue $z$. By reduction modulo $3^(a-1)$,
  $
    h!<Q<=3^A, quad D_a (x,z)>=m_a-m_(a-1)>1 slash (2A), quad m_a<=3m_(a-1)<=6.
  $

  *Counting the tests.* For fixed $a,z$ the fraction of $w$ with $D_a (w,z)>1 slash (2A)$ is at most $(2A)^h$ times the moment, with upper base at most $B_h$ since $A=O(t)$. If $max_y g_a (w,y)<=6$, each fixed output $W w$ modulo $Q$ costs at most $(6 slash Q)^M$. There are at most $Q^d$ allowed outputs since the lattice $V inter bb(Z)^M$ has rank at most $d$. Multiplying by $Q^N$ possible inputs and $Q$ centers and summing the levels gives upper base at most $6 beta^(-1-d-abs(N-M)) B_h$ for fixed offsets.

  *Few units.* Otherwise expose the columns indexed by the nonempty set $I$ of at most $H$ units. For fixed $I$ and fixed nonzero residues there, their combination must lie in the reduced lattice modulo three. This costs at most $3^d 2^(-M)$ by fixing all but one column. Enlarge $V$ by the exposed span and remove these coordinates of $x$. The remaining vector maps into this enlarged space and still has an atom above $beta^t$ at some center, by conditioning on $Y_I$. Apply induction at $r-1$ with dimension bound $d+H$ and the shifted offsets, taking $s$ at least $H$ plus the resulting cutoff. The polynomially many choices of $I$ and residues leave upper base at most $2^(-r)$.
]

== Omitted rows and columns

We adapt #cited("RR")[§3]. Choose $0<xi<theta$ and $beta>1 slash 2$ close enough to $1 slash 2$ that $beta^(k+1)<theta$ and, if $k>=2$, $beta^(2k-1)<theta$. Increase the fixed $s$ to cover the uses of @fresh-test below. We may choose rational relations throughout, by elimination over the rationals.

In a block with $t+O_k (1)$ rows and $t+j$ columns, for fixed $j>=1$, the probability of rank at most $t$ and a long left relation is at most
$
  binom(t+j,j)(xi^t+beta^(j t)).
$
Indeed some $t$ columns span. For each fixed choice expose just those columns. Select a long left relation there if possible. When they span, any such choice must hold on the rest. Apply @fresh-test to the transpose of the exposed block, dropping the spanning condition before testing these $j$ independent columns.

If $m<n$, pad to $n-1$ rows with independent signs. The rank is still at most $t=n-1-K$ and a long relation extends by zeros. Apply the bound with $j=K+1$.

In a square with $K>=2$ put $t=n-K$. Choose $t+1$ spanning rows containing the support of a long minimal relation. This is possible since those rows have rank one less than their number. For any fixed choice, the resulting block has a long left relation and rank at most $t$, costing the preceding bound with $j=K$. It also has a long right relation. Apply @fresh-test to this block and select a long right relation from it alone. When the chosen rows span, it holds on the other $K-1$ rows. Drop the spanning requirement before testing those rows independently. Thus the total probability is at most
$
  binom(n,K-1) (xi^t+beta^((K-1)t) binom(n,K) (xi^t+beta^(K t))).
$
Since $beta^(2K-1)<theta$, this suffices. Only the square with $K=k=1$ remains. With $j=1$ the same column test already bounds square singularity by $O(delta^n)$ for every $delta>1 slash 2$, taking $beta<delta$ and adding back short relations at cost $O_s (n^s 2^(-n))$. We need a strict saving below $1 slash 2$ when there is no equal or opposite pair on either side.

== A denominator test for fair bits

#let dist = math.op("dist")
Only the square case $K=k=1$ needs this step. We specialize the argument of #cited("RG")[§§4–6]. Passing to bits removes the parity restriction. Call $v$ primitive modulo $q$ if its entries generate $bb(Z) slash q bb(Z)$.

#lemma[
  For an $m times (m+1)$ independent fair bit matrix $B$, the probability that $v^top B equiv 0 mod q$ for some $q>=2^(m slash 3)$ and primitive $v$ is exponentially small in $m$.
] <large-order>

#proof[
  First allow $ell=m$ or $m+1$ columns. Full row rank over the rationals fails with exponentially small probability. Indeed normalize a sign square of side $m+1$ by row and column signs to have first row and column all ones. Conditional on the original border the interior still has independent fair signs. Subtract the first row and divide the other rows by $-2$ to obtain a fair bit square in the interior, with rank one below that of the original square.

  *A coarse bound.* For a fresh bit column $Y$ write $P=P_q (v)=prob(v^top Y equiv 0 mod q)$. For some small $c>0$ we claim that outside exponentially small probability every primitive annihilator satisfies
  #eq[$ P<=max(2 slash q,exp(-c m)). $] <bit-atom>
  We may exclude annihilators of order at least two on any bounded number of coordinates. On a support of size $l$ the rows have a nonsingular minor by full rank. Its determinant is divisible by $q$ by the adjugate identity and primitivity. Thus $q<=l!$, leaving polynomially many choices, each costing at most $2^(-ell)$ by a nonzero coordinate.

  *A more frequent return.* Write $s(h)=sum_i dist(h v_i slash q,bb(Z))^2$. Let $L$ be the zero mass modulo $q$ on replacing the bits by independent steps with probability $epsilon$ per sign and otherwise zero. Fourier inversion gives
  $
    P<=1/q sum_(h mod q) exp(-2s(h)), quad
    L>=1/q sum_(h mod q) exp(-8 pi^2 epsilon s(h)).
  $
  Indeed the bit factor has modulus $abs(cos(pi x))<=exp(-2 dist(x,bb(Z))^2)$. For the lazy factor $1-4 epsilon sin^2(pi x)$ use $log(1-u)>=-2u$ for $0<=u<=1 slash 2$. Take $0<epsilon<1 slash 8$ so small that $8 pi^2 epsilon dot 4 dot 48^2<=log 2$.

  If $P>2 slash q$, then $L>=4P$. If the terms with $s(h)>4$ in the first bound contribute at least $P slash 2$, the second gives $L>=exp(4)P slash 2$. Otherwise $H=lr({h:s(h)<=4})$ has size above $q P slash 2>1$. On its 48-fold sumset $s<=4 dot 48^2$ by the triangle inequality. This sumset contains no nontrivial subgroup. Indeed averaging $sin^2(pi h v_i slash q)$ over a subgroup of order $d$ gives $1 slash 2$ whenever $v_i$ is nonzero modulo $d$. Thus at most $2 pi^2 dot 4 dot 48^2$ entries survive, contradicting the bounded-support exclusion modulo $d$.

  Hence $abs(48H)>=16 abs(H)$. For $0<=j<=45$ take $x in (j+2)H without (j+1)H$, since stabilization would give a subgroup. Then $x+H$ misses $j H$ by symmetry and both lie in $(j+3)H$. Iterate from $0 H=lr({0})$. Each lazy summand on $48H$ is at least $1 slash 2$ before division by $q$, proving $L>=4P$.

  *Reproducing the coefficients.* Suppose @bit-atom fails. Write $L_i$ for the lazy zero mass through index $i$. Nonnegative Fourier factors give $1=L_0>=dots>=L_m>=4P$. Mark $i$ free if $L_i<(1-epsilon)L_(i-1)$. Their number $r$ satisfies
  $
    1<=r<=lambda m, quad lambda=c slash (-log(1-epsilon)).
  $
  The first nonzero entry is free. At each nonfree index the preceding lazy sum equals $v_i$ modulo $q$ with probability
  $ (L_i-(1-2epsilon)L_(i-1)) slash (2epsilon)>=L_(i-1) slash 2>=2P $
  by symmetry. For a fixed free set form a random integer $m times r$ matrix $Z$. Its free rows are the identity in order. Each other row is a sum of preceding rows with independent fresh lazy coefficients. Thus for fixed $v$, with probability at least $(2P)^(m-r)$ we have $v equiv Z g mod q$ for its free entries $g$. Indeed independent successful tests on the original coefficients imply this success inductively. Each column’s absolute sum at most doubles at each addition after its first one, so entries are bounded by $2^m$.

  *Counting the representations.* Choose the least offending $q$ and write $q=d p^a$ with $p$ prime, $a>=1$, $p∤d$. Reduction modulo $d$ has atom at most $2 slash d$ by minimality since its atom is at least $P>exp(-c m)$. Hence $d<=2 exp(c m)$, allowing also $d=1$. Group by free set and $u<=P<3u slash 2$ in $O(m)$ geometric levels. For each group choose one witness per eligible matrix before drawing $Z$. The joint probability of eligibility and representation is at least $(2u)^(m-r)$ times that of eligibility.

  Conversely fix $Z$. The matrix $C=Z^top B$ has rank $r$ by the identity rows and full rank of $B$. On representation $g$ is primitive since it generates the entries of $v$. Thus $g^top C equiv 0 mod q$ forces $q$ to divide every maximal minor by the adjugate identity.

  *Why one lift suffices.* Among nonzero maximal minors choose columns $I$ minimizing the exponent $nu$ of $p$ in $Delta=det C_I$. Write $E$ for the adjugate of $C_I$. For every column $C_j$ the entries of $E C_j$ are replacement determinants, all divisible by $p^nu$. Hence
  $
    (Delta slash p^nu) C_j = C_I (E C_j slash p^nu).
  $
  The left multiplier is a unit modulo $p^a$. So any $g'$ agreeing with $g$ modulo $d$ and killing $C_I$ modulo $q$ kills all of $C$ modulo $q$. Indeed it does so modulo $p^a$ by this identity and modulo $d$ by agreement.

  Now sum over fixed $I,d$ and reductions of $g$ modulo $d$ with $P_d (Z g)<=2 slash d$. Testing the $r$ columns in $I$ costs at most $d^r (2 slash d)^r=2^r$ including the choices of reduction. Expose these columns alone. For $Delta!=0$ there are only $O(m^2)$ prime powers dividing $Delta$ since $abs(Delta)<=r!(m 2^m)^r$.

  For each such $p^a$ coprime to $d$ choose any lift $g'$ killing $C_I$ modulo $d p^a$ with $P_(d p^a) (Z g')<3u slash 2$, if one exists. The witness provides one for its prime power. The choice uses only exposed data. Minimality of $nu$ implies every remaining column must pass this test. Drop the minimality condition before testing them independently, at cost at most $(3u slash 2)^(ell-r)$ with $u<=P<=1 slash 2$.

  Dividing by the representation probability and summing gives at most
  $
    m^(O(1)) exp(c m) sum_(1<=r<=lambda m)
       binom(m,r) binom(ell,r) 2^r (3 slash 4)^(m-r).
  $
  By $binom(ell,r)<=(e ell slash r)^r$ the log of this bound divided by $m$ is at most
  $
    log(3 slash 4)+c+2 lambda log(2e slash lambda)+lambda log(8 slash 3)+o(1).
  $
  This is negative for small fixed $c$ and large $m$, since $lambda arrow.r 0$ with $c$. This proves @bit-atom.

  *Two exceptional events.* Now $ell=m+1$. Decrease $c$ so $3 exp(8c)<4$ and $exp(c m)<2^(m slash 3)$. A primitive annihilator reduces to one at every divisor of its order. Thus an order in @large-order forces at least one of the following events.
  - There is a primitive annihilator of order in $[exp(c m slash 2),exp(c m)]$.
  - The rectangle loses row rank modulo some prime $p>exp(c m slash 2)$.

  Indeed if every prime factor is small, multiply them with multiplicity up to the first crossing of $exp(c m slash 2)$. We bound the two events separately.

  *Moderate orders.* For $3<=d<=exp(c m)$, the average of $cos^4(pi j slash d)$ over residues $j$ is $3 slash 8$. Thus the probability that some primitive annihilator $w$ of such order with $P_d (w)<=2 slash d$ has $product_i abs(cos(pi w_i slash d))>exp(-2c m)$ is at most
  $
    sum_(3<=d<=exp(c m)) (2 slash d)^(m+1) d^m exp(8c m) (3 slash 8)^m.
  $
  Indeed count candidates by the fourth moment, then test the columns. This is exponentially small. At order two the product vanishes. For every primitive annihilator of order $2<=q<=exp(c m)$ each nonzero frequency $h$ reduces to an annihilator of order $d=q slash gcd(h,q)$ by dividing $h v$ by $gcd(h,q)$. Thus off the exceptions, @bit-atom and Fourier inversion give $P_q (v)<=(1+exp(-c m)) slash q$.

  Counting just candidates with this last bound, the expected number annihilating $B$ is $O(m)$ by summing $q^m ((1+exp(-c m)) slash q)^(m+1)$. One of order $q>=exp(c m slash 2)$ gives at least $sqrt(q slash 2)$ distinct unit multiples with the same atom, by the product formula for Euler’s totient. Markov’s inequality therefore excludes the interval $[exp(c m slash 2),exp(c m)]$ up to exponentially small probability.

  *Large primes.* Grow the leading squares from size $floor(m slash 2)$ to $m$. Charge rational rank failure or failure of @bit-atom on any square or transpose to the exceptional probability. Given just the old square satisfying its bounds, only $O(m log m)$ primes divide its determinant. For each such $p>exp(c m slash 2)$ a nonzero left normal modulo $p$ tests the next column and a right normal tests the next row. Each hit costs at most $max(2 slash p,exp(-c floor(m slash 2)))$ by @bit-atom. Sum over steps and primes.

  If both tests miss, the new column lies outside the old column span and the new row already lies outside the old row span on its old coordinates. Rank therefore increases by two regardless of the corner entry. Thus positive corank drops by one and zero corank can grow to at most one. The initial corank is at most the number of steps left, so the final one is at most one at every such prime. The last independent column repairs it by the same test.

  This excludes the second event and proves @large-order.
]

== Square singularity without a pair

We finish the fair-sign case of #cited("RG")[Lemma 7]. Short minimal relations on either side now have at least three entries and cost at most a polynomial times $(3 slash 8)^n$ by the antichain bound. Increase $s$ for the following tests. Rank at most $n-2$ was handled with $K=2$.

At rank $n-1$ take a primitive integer left normal $x$. By @fresh-test on the transpose with $beta=1 slash sqrt(2)$ and $xi<1 slash 2$, off the exception every atom costs at most $2^(-n slash 2)$. Delete a row at a largest coefficient of magnitude $h$. There are at most $2n h+1$ scalar products with sign columns, so $2n h+1>=2^(n slash 2)$.

The retained rectangle has a primitive left annihilator modulo $h$, by dropping that entry from $x$. Normalize its first row and column as in @large-order, adjusting coefficient signs too. The coefficients sum to zero modulo $h$ by the first column. Thus after subtracting the first row we can drop its coefficient without losing primitivity. Division by $-2$ gives a bit rectangle of size $(n-2) times (n-1)$ with a primitive annihilator modulo $h slash gcd(2,h)>=2^((n-2) slash 3)$ for large $n$.

For each deletion fixed in advance the bits are independent and fair, so this necessary event on the retained rows alone costs $O(rho^n)$ for some $rho<1$ by @large-order. Those rows determine the same long right normal as the full square, since the deleted coefficient was nonzero. Take $beta>1 slash 2$ so close that $rho beta<1 slash 2$. Apply @fresh-test anew to the retained rows with $xi<1 slash 2$. Dropping the maximality requirement before testing the independent missing row gives a total bound $O(n (xi^n+(rho beta)^n))$ besides the earlier exceptions. This proves the required strict saving. #h(1fr) $square$

= Arithmetic for the periodic change of variables <scalar-check>

Set $t=sin^2 x$, $s=1+c$, $L=1-lambda t$, $G=2s^2-b t$ and
$
 F=L^(b slash (2lambda)), quad g_b=1-frac(b t,2s^2), quad
 D=log frac(g_b,F)-frac(b c t(1-t),2(s+1)) (R+frac(2s,G))^2.
$
For $d(x)=c sin x cos x R(t)$ the derivative of $x+d(x)$ is
$
 U=s J=1+c((1-2t)R+2t(1-t)R'),
$
with primes denoting differentiation in $t$. We need $U<=s$ and $U exp(m D)>=s$. These imply $U>0$.

*Choosing the displacement.* Dilation by $s$ at zero requires $R(0)=1$ for $c>0$. Then $U(0)=s$ and $D(0)=D'(0)=0$ by $s^2-1=c(s+1)$. The two inequalities force $U'(0)=0$, or $R'(0)=2 slash 3$. Equivalently $d(x)=c x+O(x^5)$. At $t=1$ we need $c R(1)<1$. We choose the higher terms so that $U exp(m D)$ increases between these endpoints.

Use the basis $B_k^i (t)=t^k (1-t)^(i-k)$ for $0<=k<=i$. The two choices below give $U<=s$ directly.

- For $0<=c<=1$ take $b=1$, $lambda=10 slash 13$ and $m$ from @cap. Put
  $
   R=1+2t slash 3+t^2 slash 2+(5-31c)t^3 slash 10+(23c-9)t^4 slash 10.
  $
  Then $30(s-U)=c t^2 sum_(k=0)^3 a_k B_k^3 (t)$ with
  $ (a_0,a_1,a_2,a_3)=(5,651c,348-63c,83-24c). $
- For $c=y^2$, $0<y<=1 slash 2$ take $lambda=b=r=4y slash (1+3y)$ and $m=3 slash 2+3c$. Put
  $
   R=1+2t slash 3+r t^2 slash 2, quad
   s-U=c t^2(8 slash 3-5r slash 2+3r t).
  $

*One derivative test.* Put $T=t(1-t)(G R+2s)^2$. Since $(T slash G^2)'=(G T'+2b T) slash G^3$,
$
 t Q &= 2(s+1)L G^3 (U'+m U D') \
     &= 2(s+1)L G^3 U'+m b U((s+1)(G-2L)G^2-c L(G T'+2b T)).
$
The factor $t$ cancels by the two vanishing derivatives. It suffices to show $Q>0$, since then $U exp(m D)>s$ for $t>0$.

*Checking both polynomials.* In the first case put $P=Q$, $v=c$, $h=1$. In the second put $P=H^8 Q slash y^2$, $H=1+3y$, $v=y$, $h=1 slash 2$. Indeed $b,R,U,L,G$ have denominator $H$ and $T$ has denominator $H^4$. The factor $y^2$ comes from $c$ in $U'$ and the last term, and from $b(G-2L)$ in the middle term. Before multiplication by $W$, the bidegrees of $P$ are at most $(17,13)$ and $(11,24)$, respectively.

In the first case some basis coefficients of $P$ are negative. Use the positive multiplier $W=sum_(k=0)^10 w_k B_k^10 (t)$ with
$
 (w_0,w_2,w_4,w_6,w_8,w_10)=(1,17,144,144,17,1),
$
and all odd entries zero. In the second take $W=1$. Expand
$
 W P=sum_(k=0)^i sum_(l=0)^j C_(k l) B_k^i (t) B_l^j (v slash h).
$
Positive coefficients suffice even at the endpoints, since the basis functions never all vanish.

#table(
  columns: (1fr, auto, auto, auto, auto),
  tcell[$P$], tcell[$(i,j)$], tcell[$min C_(k l)$], tcell[$min_(k>=0,l>=1) C_(k l) slash C_(k 0)$], tcell[Ratio attained at],
  [$Q$], [$(27,13)$], [$14 slash 13$], [$223495 slash 140406$], [$(3,13)$],
  [$H^8 Q slash y^2$], [$(11,24)$], [$64 slash 3$], [$27$], [$(0,1)$],
)

To reproduce the table, form $P$ by the displayed formula for $t Q$ and ordinary polynomial multiplication. If $P$ has bidegree $(d,j)$, start with $h^f [t^e v^f] P$ and apply the following rule along each axis. For a list $a_0,dots,a_n$ run through $u=1,dots,n$. At step $u$, for $k=u,dots,1$ in descending order add $a_(k-1)$ to $a_k$. This gives the basis coefficients since
$ t^e=sum_(k=e)^d binom(d-e,k-e) B_k^d (t) $
and only the last $d-e$ steps affect the original entry at $e$. Finally convolve in the first index with the coefficients of $W$, since $B_k^d B_l^n=B_(k+l)^(d+n)$. The factors $13 dot 8 dot 30^3$ and $9 dot 2^24$, respectively, clear denominators.

For a check, the two values of $P(t,0)$ are $14(2-t)^2 slash 13$ and $64 slash 3$. For the latter, the coefficients of $y^2$ in $U'$ and $b(G-2L)$ are $-16t slash 3$ and $16t$, giving $-512 slash 3+192=64 slash 3$. The ratios use $(C_(3,13),C_(3,0))=(223495 slash 39,46802 slash 13)$ and $(C_(0,1),C_(0,0))=(576,64 slash 3)$. This proves @scalar-displacement in both cases. #h(1fr) $square$

== Displacement for biased bits with $rho<=10 slash 13$ <biased-scalar>

The second case gives the bound at $b=r$ throughout $0<y<=1 slash 2$. For the last row of @periodic take $s=sqrt(rho slash (8p))$, $c=s-1>0$, $y=sqrt(c)$ and $r=4y slash (1+3y)$. By @biased, $y<=u slash (1-3u)<=5 slash 11$, so $r<=4u=rho$. Keep $R$ and $m$ from the second case above and increase $lambda=b$ from $r$ to $rho$. Then $U$ is unchanged.

Fix $t>0$. As a function of $b$, $D$ extends to zero with $D(0)=0$. It is convex on $[0,rho]$. Indeed $G>=2s^2 L$, $G>=2s^2(1-t)$, $G>=s^2$ and $R<=5 slash 2$, so
$
 frac(G^2,t^2) partial_b^2 D
 &= frac(G^2,2L^2)-1-frac(4c s^2(1-t),(s+1)G) (2s R+frac(6s^2,G)-1) \
 &>= 2s^4-1-10c >= 1-2c>0.
$
Here the factor multiplying the parentheses is at most $2c slash (s+1)$, and the parentheses are at most $5(s+1)$. Consequently $D(rho)>=(rho slash r)D(r)>=D(r)>-(log J) slash m$, since $J<=1$. At $b=rho$ we have $F=f$ and $g_b=1-4p t$, as required. #h(1fr) $square$

#verification[
#lean-intro

*Checked in Lean.*
- #comparison("LazyWalk", public: true) has 17 statements. They give @bound for $0<=p<=1 slash 32$ and the equality cases of @main for $0<p<=1 slash 32$, for rational and real matrices and for vectors over extension fields of the rationals. In this range they also give the least base for every minimum rank and @correlated for rational matrices.
- #comparison("WalkRange") has 8 for real matrices and targets and $0<=p<=1 slash 8$. They give the bound of @main, also with the rank of the columns over $bb(Q)$ as exponent, and $gamma^k$ as the least upper bound at every rank, even for target zero. They locate $p_*$ and give the equality cases for $0<p<=p_*$, strictness beyond it and the case of rank zero.
- #comparison("WalkBase", public: true) has 11 on rational matrices. They give the equality criterion at $p=0$ in @main, the values $2^(-k)$ and $alpha^k$ for $k$ pairs and the expansion @optimum with an explicit error. Through $p=1 slash 32$ they give optimality for any set of ranks containing a positive one, even for target zero or rational subspaces.
- #comparison("Shift", public: true) has 4. They give the strict maximum at zero in @merging for rational matrices and the sharp cutoff $p=1 slash 4$ for maximality at zero.
- #comparison("PairEnergy", public: true) has 4. They give the balancing lemma with real factors, the lower bounds on $kappa$ in @balancing and an example attaining the last bound.
- #comparison("WalkBalance", public: true) has 1. It is @balance, with integer powers of two.
- #comparison("WalkCrossing", public: true) has 11 on @overtake. They give @densities, the equation for $p_*$ and its solution, violations of @bound in every positive rank for $p_*<p<=1 slash 4$ and both examples at $p=1 slash 22$. For equal steps and $0<p<=1 slash 4$ they show that @bound holds exactly when $p<=p_*$.
- #comparison("WalkDensity", public: true) has 7 on the densities and moment comparisons in @densities.
- #comparison("WalkDisplacement", public: true) proves the scalar bounds $0<J≤1$ and $D+(log J)/m≥0$, with equality in the second exactly at $t=0$. In @scalar-check[Appendix] it covers $0≤c≤1$. In @biased-scalar[Appendix] it covers $0<y≤1/2$ at $b=r$ and $0<y≤5/11$ throughout $r≤b≤10/13$ with $lambda=b$. Its proof checks the two arrays of coefficients in Lean.
- #comparison("WalkMatrix", public: true) has 8 on the signed partition in @support-test, the numbers of relations and active labels, a rational defining matrix, the block masses and the triple against two pairs.
- #comparison("WalkGap", public: true) has 6 for rational matrices. For $0<p<=1 slash 32$, where $v<c$, they give @runner with threshold $c$, the order $1>t_3>c$, the three scores and @stronger.
- #comparison("WalkVariable", public: true) has 13 statements. They give the bound, sharpness and all equality cases of @var-main for rational matrices with $0≤p_i≤1 slash 32$, including pins and signed blocks when some probabilities vanish. They also give attainment for $a>0$ and the partition cost, minimising sizes and length comparisons in @fixed-length throughout $0≤p<1 slash 3$. The wider range is for the costs alone.
- #comparison("ExpansionConditionalMean", public: true) has 3 on @conditional-gap. They give the dependence of the score on the kernel alone and positivity of both conditioning events. For each $k>=2$ one error constant works for all $k<m<=n$, $0<p<=1 slash 32$ and both events. The comparison is in Paper 4’s folder and counts here.

*Counted elsewhere.* For @application, #cited("RW") reports #comparison("ExpansionEquality") on the counts, equality at $p=0$ and the criterion by active labels for $0<p<=1 slash 32$. It also reports #comparison("ExpansionConditioning") on the witness distribution, the conditional probability in @probability and its limit. For the estimates proved in @exception[Appendix], #cited("RG") reports #comparison("ExpansionSquare", public: true) for Lemma 7 and #comparison("ExpansionSteps", public: true) for (10.1) in greater generality.

*Proved only on paper.* The comparisons do not cover @near-full, @fourier-bases or the passage from the scalar estimate to the change of variables in the integral. There is no comparison for @sharpness above $1 slash 8$, including the endpoint $p=1 slash 2$.

The extensions of @runner and @conditional-gap above $1 slash 32$ through $p_*$, the suprema and attainment in @runner-full and the entire range of @var-main above $1 slash 32$ have written proofs only. The same holds for @biased-bound and @real-law, including the transitions between maximisers and the use of the scalar estimate under the integral. For real matrices the extension criterion at $p=0$, @runner, @stronger and @var-main have no separate comparison. In @exception[Appendix] the wide-rectangle count, the moment proof of @fresh-test and the fair-bit argument for @large-order have no separate comparisons.

Earlier work and the following steps have no separate comparison statement.
- the formulas @fibres to @kappa in @parity and @copies,
- in @balancing, the inequality $|D|>=2(r-d)$ and the trace bound for $m(T)$,
- in @merging, the formula for $F(0)-F(b)$ and the induction that merges two columns,
- in @overtake, the sum for $Z$ and the short arguments for $n=1$ and $n=2$,
- in @strong-pair, the two bounds on $kappa$,
- in @variable, the examples and asymptotic estimate after @fixed-length, the reduced costs, the five-base comparison and the quotient estimates.
The Lean proof of #comparison("LazyWalk", public: true) has its own versions of the steps in @parity to @merging. Through $1 slash 32$ #comparison("WalkRange") uses the correlated pair from that proof. Beyond, its Fourier estimate is different.

*Differences.*
- #comparison("Shift", public: true), #comparison("WalkCrossing", public: true) and the rational matrix statements of #comparison("LazyWalk", public: true) take rational targets. Neither walk on rational columns can hit a nonrational target. #comparison("WalkBase", public: true), #comparison("WalkDensity", public: true), #comparison("WalkGap", public: true) and #comparison("WalkVariable", public: true) allow real targets. The real matrix versions in #comparison("LazyWalk", public: true) use real rank and independence.
- Above $1 slash 32$ the proof of #comparison("WalkRange") changes the Fourier factors along a path of quadratics in $sin^2 x$, using integration by parts on the torus in place of a change of variables. Bennett, Carbery, Christ and Tao #cited("BCCT") use monotonicity along heat flow for related inequalities. Up to $1 slash 10$ it packs three bases and bounds the projection diagonals by two more integrations by parts. Beyond $1 slash 10$ it needs neither.
- The Lean version of @correlated also assumes $M>0$. This follows from $0<Z<=(2 alpha)^k M$.
- In #comparison("PairEnergy", public: true) the factors are positive real numbers, and the diagonal entries come as close to $1/2$ as one likes. Its last bound therefore has $1/4$ in place of $5/36$.
- #comparison("WalkCrossing", public: true) allows nonzero coefficients of any common size. Its proof uses a substitution in the two Fourier integrals and an integer recurrence at $p=1 slash 22$.
- #comparison("WalkMatrix", public: true) and #comparison("ExpansionConditionalMean", public: true) work with real subspaces. In a square with $D=k$ and one witness, the Lean proof of @conditional-gap bounds the opposite score by $c$. For the longer interval we average that score given the occurrence of a specified witness.

*Computed.* The multiplier in @scalar-check[Appendix] gives 392 positive coefficients in the proof of @scalar-displacement. For biased bits @biased[Section] and @biased-scalar[Appendix] add two one-variable checks and a bivariate check with 300 positive coefficients. The Python script `check_lazy_transport.py` uses Horner’s rule to compute the same coefficients and verify positivity using only the standard library. It also checks the brackets for $q_L$ at the two endpoints of the interval for $delta_0$ and for $p_L$ at $delta=1 slash 4$. Rational substitutions verify the three fair-sign crossing brackets.

The program #release-file("papers/lazy-walks/first_violation.py")[`first_violation.py`] finds the length 734 in @overtake by exact arithmetic. #comparison("WalkCrossing", public: true) proves it. For $0<p<=1 slash 32$ tests compare `walk_gap.py` with direct counts for @runner. Separately, `check_walk_gap.py` enumerates subspaces spanned by binary points through seven coordinates. At seven it tests $6 thin 046$ representatives of $10 thin 923 thin 230$ subspaces under coordinate permutations. Substituting $1 slash p=32+t$ gives exact polynomial checks of the three equalities and certifies the strict alternative by nonnegative coefficients and a positive constant term for $t>=0$. See the program notes for coverage.

For $p_i<=1 slash 32$ the program `block_bound.py` constructs minimising partitions for @var-main. Its tests check small instances.

#lean-checks(statements: 96, "LazyWalk", "WalkRange", "WalkBase", "Shift", "PairEnergy", "WalkBalance", "WalkCrossing", "WalkDensity", "WalkDisplacement", "WalkMatrix", "WalkGap", "WalkVariable", "ExpansionConditionalMean")
]

#ai-disclosure(
  read: 26, of: 96,
  written: [The parts of @runner, @conditional-gap and @var-main above $1 slash 32$, the suprema and attainment in @runner-full, @sharpness above $1 slash 8$ and the results on biased bits in @biased-bound and @real-law have written proofs only. For @main Lean uses another proof above $1 slash 32$ and does not check @near-full. For equality at $p=0$ in @main and for @runner and @var-main Lean treats rational matrices only.],
)

#references()

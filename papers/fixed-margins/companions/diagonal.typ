#import "../../template/article.typ": *
#let tr = math.op("tr")
#let per = math.op("per")
#let inj = math.op("inj")
#show: article.with(
  title: "Forbidding loops in a dense regular digraph",
  short: "Forbidding loops in a regular digraph",
  category: "Probability and combinatorics",
  series: "Companion to Paper 8",
  issued: datetime(year: 2027, month: 1, day: 1),
  version: 1,
  status: "published",
  keywords: ("regular digraphs", "binary matrices", "fixed margins", "permanents", "rank"),
  msc: ("05C80", "15B52", "15A15", "05C70"),
  abstract: [
    In a uniform regular digraph on $n$ vertices with degree fraction bounded away from zero and one, forbidding loops changes the singularity probability by a factor $1+O(n^(-3 slash 2))$. More generally we estimate the effect of prescribing a common symbol on a diagonal of a regular rectangular table. For events invariant under column permutations the estimate depends on the logarithm of the event probability. For comparable dimensions we identify the first relative correction at fixed positive deficiency. The correction comes from overlaps of rows or columns. The theorem here restricts the event only for deficiency one in a square. We give examples at both extremes and a permanent expansion to every fixed order.
  ],
)

= Introduction <intro>

#opening[
  Take two uniform digraph models, one allowing loops and one forbidding them. In both, every vertex has in-degree and out-degree $n slash 2$. If loops are allowed, forbidding them amounts to conditioning the adjacency matrix on a rare event. How much does that change the chance that the matrix is singular? By Corollary 6.2 of the square companion the relative increase is asymptotic to $1 slash (2n^2)$, even though the probability of having no loops is about $e^(1 slash 2) 2^(-n)$. The distinction between ranks matters. At the same density, forbidding loops _increases_ the probability of rank two by a factor asymptotic to $sqrt(pi n slash (2e))$. On six vertices the singularity probability rises from 92.73% to 93.26%, while the probability of rank two nearly doubles. We will see both effects by counting where a diagonal can go.
]

Choose a uniform binary $m times n$ matrix $H$ with row sums $delta n$ and column sums $delta m$. Assume $m<=n$, both sums integral, and $eta<=delta<=1-eta$ for a fixed $eta>0$. Let $Z$ require a one in each of $m$ fixed positions, one per row in distinct columns. To forbid loops in a square adjacency matrix take $H$ to be its complement and use the ordinary diagonal. For digraph degree $d_0$ this gives $delta=1-d_0 slash n$ and $a=d_0 slash (n-d_0)$. Unless stated otherwise, $F$ is a nonempty event invariant under all column permutations. Write
$ L=-log pr(F), quad M(F)=frac(pr(F|Z),pr(F)), quad a=frac(1-delta,delta), quad v=frac(a m,n). $
Logarithms are natural. All limits are as $n arrow.r infinity$.

#theorem(main: true)[
  If $L=o(n^2)$, uniformly over the indicated margins and events,
  #eq[$ M(F)=1+O_eta (frac(m sqrt(1+L), n^3)+frac(L,n^3)+frac(L^2,n^4)). $] <transfer>
  For every such table model, without a restriction on $L$,
  #eq[$ M(F)>=1-frac(v^2,4n)-O_eta (m slash n^3). $] <floor>
] <main>

#caveats[
  The bounds give no numerical cutoff. The first allows events much rarer than a single repeated row, but need not give a relative equivalent for a rank loss proportional to $n$. The second limits how much a probability can _decrease_. Even in a square the increase can be unbounded.
]

== Consequences for rank <ranks>

Write $D=m-rk H$ over the reals. Complementation preserves rank. Both matrices have rank one on constants and are negatives of each other on the zero-sum subspace, which maps to the zero-sum subspace.

#corollary[
  If $m arrow.r infinity$ and $1<=k=o(n)$ is attainable, either event $D=k$ or $D>=k$ has
  $ M(F)=1+O_eta (frac(m sqrt(k), n^(5 slash 2))+frac(k^2,n^2)). $
  In particular, allowing or forbidding loops gives the same singularity probability to relative error $O_eta (n^(-3 slash 2))$.
] <cor-rank>
#proof[
  Theorem 1.1 of Paper 8 gives $L=O_eta (n k)$. Apply @main.
]

At fixed $k$ and $m slash n$ bounded below, Theorem 14.1 of Paper 8 determines the leading factor for rectangles with $m<n$ and for squares with $k>=2$. A prescribed diagonal leaves each equivalent unchanged by @transfer, since $L=O(n)$. When the loss comes from row or column pairs we can go further and compute the first change in the probability.

*The exception at $m=n$, $k=1$.* For this finer comparison we restrict to singularity with some minor of order $n-2$ of $H-delta J$ vanishing, where $J$ is all ones. This event is invariant under column permutations. The next theorem also holds with the alternative restriction $S_tau$ of Paper 8. The row or column space of $H-delta J$ must then contain a nonzero vector in ${-1,0,1}^n$ with support at most $tau n$. The error may depend on $tau$, fixed as in Theorem 14.1 there. The estimate in @cor-rank covers singularity from all causes.

#theorem[
  Fix a positive integer $k$ and $lambda>0$, with $lambda n<=m<=n$. Take $F$ to be $D=k$ or $D>=k$. Only when $m=n$ and $k=1$, intersect $F$ with one of the two events just described. Then
  #eq[$ M(F)=1+frac(k a^2,2 n^2)+o_(eta,lambda,k) (n^(-2)). $] <relative>
] <exact-ranks>

The denominator in @relative is the actual probability with no prescribed diagonal. Replacing it by its leading asymptotic from Paper 8 would lose the precision of this comparison.

*When is the restriction unnecessary?* Corollary 6.2 and Appendix A of _What makes a dense random regular digraph singular?_ apply @exact-ranks to remove the restriction in a range including $1/6<=delta<=5/6$. We can also use the wider range of Paper 8, Theorem A.1. Put $s=delta(1-delta)$ and $H_0=-delta log delta-(1-delta)log(1-delta)$. For a sufficiently large $C_eta$, it suffices that some $0<t<3sqrt(2)$ satisfy
$ H_0-3s log 3<=t s (log 3) sqrt((log n) slash n), quad
  n^(3-t^2 slash 6)>=C_eta (log n)^(3 slash 2). $

Take $F$ to be $D=1$ or $D>=1$ in a square. Let $E$ be the part of $F$ on which every centered minor of order $n-2$ is nonzero. No table in $E$ has a linked pair for $n>=4$, since the two centered rows or columns of a link are proportional. The no-link bound in that theorem gives $pr(E)<=2e^(-n H_0)$ under the displayed conditions, while $pr(F)$ has order $n^(5 slash 2)e^(-n H_0)$. Thus $pr(E)=o(n^(-2)) pr(F)$.

Also $pr(E|Z)=o(n^(-2)) pr(F)$. Indeed, if $pr(E)>=e^(-2n)$ then @transfer gives $M(E)=1+o(1)$ since $E$ is column-invariant. Otherwise the polynomial bound after @two gives $pr(E|Z)<=n^(O_eta (1)) e^(-2n)$, which suffices since $H_0<=log 2$. Applying @exact-ranks to $F inter E^c$ now gives @relative for $F$.

If $m=o(n)$, then $L<=m n log 2$ gives $M(F)=1+O_eta ((m slash n)^2)$ for every $F$. Column invariance matters. At half density with $m<=n slash 2$, the event that the first $m$ columns are identical is possible and invariant under row permutations. A prescribed one in each row among those columns is impossible.

== Relation to Paper 8 and previous work <literature>

Paper 8, _The singularity probability of dense random regular digraphs_, uses column permutations and permanent bounds to preserve the exponent. This companion asks for the probability ratio. The general comparison is independent of the rank estimates in Paper 8. We use those estimates for @cor-rank, @exact-ranks and one example.

McCullagh #cited("McC") gave the determinantal approximation to a doubly stochastic permanent and studied its corrections. Divoux and Wang #cited("DW")[Proposition 3.1] gave a uniform proof of the leading equivalent under entry and spectral bounds, using a Gaussian representation. Manners reported joint work with Zhu #cited("MZ") on the number of perfect matchings in dense regular bipartite graphs.

Pouly #cited("Pou")[Theorem 8.1] gives a permanent expansion to every fixed order. His Corollary 10.2 gives the first correction in the dense stochastic case and credits Mejia for that case. Our derivation in @expansion tracks the number of nonconstant rows. We then use the binary entries and fixed margins to identify which terms cancel in the ratio of conditional and unconditional means.

Ilinca and Kahn #cited("IK")[after Conjecture 3.1] record the upper bound for matchings saturating one side of a biregular graph. We give its entropy proof and equality discussion in @extremes. For square regular tables, Sheng #cited("Sheng")[Part I, (1)–(2)] relates near-minimal permanent to the fourth moment of the singular values of the centered normalized table. In @minimum-result we compare the permanent with its mean and retain terms of order $1 slash n$.

== Outline <outline>

Counting column permutations turns the ratio into a comparison of two mean injection counts (@mean). The terms fixed by the margins cancel. Pairing rows controls the first remaining term, the spread of row intersections, even after conditioning (@fluct). This proves @transfer. We prove @floor in @extremes and give examples requiring each error term in @examples. For @exact-ranks, @fixed compares two tables that differ on few entries and then prices the effect of prescribing a few rows. The longer deterministic arguments are separate. @expansion gives the permanent formula and @endpoint handles matrices close to splitting into disconnected blocks.


= Permute the columns first <mean>

For a fixed table $H$ let $R(H)$ be the probability that a uniform column permutation gives $Z$, divided by $delta^m$. With $(n)_m=n(n-1) dots (n-m+1)$ we have
#eq[$ R(H)=frac(inj(H),(n)_m delta^m), quad
  M(F)=frac(bb(E)[R(H)|F],bb(E) R(H)). $] <permute>
Here $inj(H)$ counts the injections choosing a one in each row. The second identity follows by permuting before testing for $Z$. This operation preserves both the uniform law and $F$.

== The statistic that varies <spread>

Write $W=H-delta J$ and $T=W slash (delta n)$. The squared singular values of $T$ sum to $v$. For $j>=1$ put $tau_(2j)=tr((T T^top)^j)$, so $tau_2=v$. We will use
$ Y=tr((W W^top)^2), quad tau_4=frac(Y,(delta n)^4), quad Delta=tau_4-frac(v^2,m-1). $

Why subtract this particular quantity? Write $d=delta n$, $e_0=delta m$, and $c_(i j)$ for the number of columns in which rows $i,j$ both have ones. Subtract from $T T^top$ the matrix $v(I-J slash m) slash (m-1)$ and take the squared Frobenius norm. Since the diagonal entries cancel and the line sums vanish, we get
#eq[$ Delta=frac(1,(delta n)^4) sum_(i!=j) (c_(i j)-frac(d(e_0-1),m-1))^2. $] <intersections>
The sum runs over ordered pairs. Thus $Delta$ measures the variation in intersection sizes about their prescribed mean.

#theorem[
  For $L=o(n^2)$,
  #eq[$ M(F)=1+frac(1,4)(bb(E)[Delta | F]-frac(v^2,n))
        +O_eta (frac(m,n^3)+frac(L^3,n^6)). $] <signed>
  The probability of the diagonal itself satisfies
  #eq[$ log frac(pr(Z),delta^m)=frac(v,2)+frac((a-1)v,6n)+frac(a v,4 n(m-1))+O_eta (m slash n^3). $] <unrestricted>
] <response>

The second formula retains a term that matters when $m$ is small. For $m=2$ we have $delta=1/2$ and $pr(Z) slash delta^2=n slash (n-1)$ exactly. The right side of @unrestricted gives $1 slash n+1 slash (2n^2)+O(n^(-3))$.

== The two estimates <inputs>

#lemma[
  Fix $rho<1$. For any table with $norm(T)_"op"<=rho$, put
  $ G=det(I-T T^top)^(-1 slash 2), quad b=frac(v,2)-frac(v(2+a+3v),12n). $
  Then
  #eq[$ log R(H)=b+log G-frac(v,2)+O_(eta,rho) (frac(m,n^3)+frac(tau_4,n)). $] <cycle-log>
  In particular $log G=v slash 2+tau_4 slash 4+O_rho (tau_6)$, with a nonnegative remainder.
] <det-form>

This is the binary case of the expansion proved in @expansion. The constant term in @cycle-log depends only on the margins. The next lemma concerns the random part. Use $s=delta(1-delta)$ and $s_0=1-2s$.

#lemma[
  For $u>=1$, except on a set of probability at most $C e^(-u)$, all singular values in decreasing order satisfy
  #eq[$ sigma_i (W)^2 <= C(n+u slash i) quad (1<=i<=m). $] <sing-values>
  With
  $ Y_0=frac(m^2 n^2 s^2 + m^2 n s(m s-s_0),m-1), $
  conditioning on _any_ event $F$ of probability $e^(-L)$ gives
  #eq[$ bb(E)[abs(Y-Y_0)|F]<=C(m n sqrt(1+L)+L(n+L)). $] <fourth>
] <concentration>

We prove @concentration in @fluct. The leading term $Y_0$ is chosen to make the comparison by row pairs exact. It need not equal $bb(E) Y$.

== From the estimates to the ratio <division>

#proof(of: [@response and @transfer])[
  In @sing-values take $u=C_eta (n+L)$ large enough that the exception, even conditional on $F$, has probability at most $e^(-2n) eta^m$. On the remaining set $norm(T)_"op"=o(1)$ and, for $j=2,3$,
  $ tau_(2j)<=C_eta (frac(m,n^j)+frac(L^j,n^(2j))). $
  Indeed sum the $j$th powers of @sing-values after dividing by $(delta n)^2$, using $sum_(i>=1) i^(-j)<infinity$. In @det-form we can take $rho=1/2$. Exponentiating gives
  $ e^(-b) R(H)=1+tau_4 slash 4+O_eta (m slash n^3+L^3 slash n^6), $
  since $tau_4^2$, $tau_4 slash n$ and $tau_6$ are each of the indicated order or smaller. For the middle term split at $L=n$. On the exceptional set use $R(H)<=eta^(-m)$ and $tau_4<=v^2$. Thus this same estimate holds after taking conditional expectations.

  With no conditioning, @fourth and direct substitution give
  $ bb(E) tau_4=frac(Y_0,(delta n)^4)+O_eta (m slash n^3)
     =frac(v^2,m-1)+frac(v^2,n)+O_eta (m slash n^3). $
  Taking the logarithm of the mean gives @unrestricted. Dividing the conditional mean by this mean in @permute gives @signed. The product errors are absorbed by the same bounds as for $tau_4^2$.

  Finally @fourth gives
  $ abs(bb(E)[Delta | F]-v^2 slash n)
     <= C_eta (frac(m sqrt(1+L),n^3)+frac(L(n+L),n^4)). $
  Since $L=o(n^2)$, this and @signed prove @transfer.
]

= Fluctuations with both margins fixed <fluct>

The entries in a row are dependent. For our purpose the useful independence appears after grouping the rows into pairs. Condition on the vector sum of the two rows in each pair and on all unpaired rows. The column sums are then automatic. The splits of different pairs are independent. In each pair the difference is zero at positions where the rows agree. On the remaining positions it is a uniform balanced sign vector, since the two row sums agree.

We will use this observation twice. Pair all available rows to control linear forms. Then keep some rows unpaired to measure the squared inner products of the differences with them.

== Linear forms and singular values <linear>

For any fixed real $m times n$ matrix $B$, with Frobenius inner product and norm,
#eq[$ bb(E) exp(t ⟨B,W⟩)<=exp(2t^2 norm(B)_F^2) quad (t in bb(R)). $] <mgf>
Indeed sum $⟨B_i-B_j,W_i-W_j⟩$ over a uniform pairing of the rows, leaving one unpaired if $m$ is odd. Summed over _all_ unordered pairs the expression gives $m ⟨B,W⟩$ because the columns of $W$ sum to zero. A given pair is selected with probability $1 slash (m-1)$ for even $m$, $1 slash m$ for odd $m$. Thus the original inner product is the pairing average times a factor at most one.

For a fixed pairing use the conditional law above. Generate a balanced sign vector by pairing the positions uniformly and giving each pair opposite signs in an independent fair orientation. With $b=B_i-B_j$, the moment generating function for one row pair is at most $exp(t^2 norm(b)^2)$ by $cosh x<=e^(x^2 slash 2)$ and $sum (b_u-b_v)^2<=2 norm(b)^2$ over disjoint pairs. Now $sum norm(B_i-B_j)^2<=2 norm(B)_F^2$ over the row pairs. Multiply and apply Jensen’s inequality to the pairing average to get @mgf.

The square root of $sum_(i<=r) sigma_i (W)^2$ is the supremum of $⟨U V,W⟩$ for $U$ of shape $m times r$ with $norm(U)_"op"<=1$ and $V$ of shape $r times n$ with $norm(V)_F<=1$. For fixed $U$ the supremum over $V$ is $norm(U^top W)_F$. Projecting onto the first $r$ left singular vectors attains the maximum. Take a $1 slash 4$-net in each unit ball in its own norm. Volume comparison using disjoint balls of radius $1 slash 8$ gives at most $9^(r(m+n))$ pairs. Replacing one factor at a time loses at most half the supremum in total. By @mgf, the probability that this supremum exceeds $y$ is at most
$ 2 dot 9^(r(m+n)) e^(-y^2 slash 32). $
Take $y^2=C(r n+u)$ and sum over $r$. Since $r sigma_r (W)^2$ is at most the sum of the first $r$ squares, this proves @sing-values.

== A fourth moment from three rows <triples>

Set $A=W W^top$. For distinct $i,j,k$ with $i<j$ put
$ T_(i j k)=(A_(i k)-A_(j k))^2, quad
  D_(i j k)=sum_(l in I_(i j)) W_(k l)^2, quad
  I_(i j)={l:H_(i l)!=H_(j l)}. $
The first term is the squared inner product with row $k$. The second is the diagonal part of the same quadratic form in the signs on $I_(i j)$. Their difference satisfies the exact identity
#eq[$ sum_(i<j) sum_(k in.not {i,j}) (T_(i j k)-D_(i j k))=(m-1)(Y-Y_0). $] <triple-id>
Indeed summing the first term with all $k$ allowed gives $m Y$, by the zero line sums. Removing $k=i,j$ subtracts
$ 2 sum_(i<j) (n s-A_(i j))^2=m^2 n^2 s^2+Y, $
since the diagonal of $A$ is $n s$. Each column has $m^2 s$ discordant pairs, and the sum over the remaining rows of squared entries in that column is $m s-s_0$. This gives the second term of $Y_0$.

For $m=2$ the left side of @triple-id vanishes. Otherwise choose $r=floor(m slash 3)$ disjoint row pairs uniformly and take the remaining rows as a set $K$. Let $S$ sum $T_(i j k)-D_(i j k)$ over these pairs and $k in K$. Each triple is retained with probability
$ frac(r,binom(m,2)) frac(m-2r,m-2). $
By @triple-id, $abs(Y-Y_0)<=C bb(E)_"pairs" abs(S)$ for an absolute $C$.

== The two random choices in a row difference <quadratic>

Fix the row pairs. Condition as at the start of @fluct under the _original_ law, before imposing $F$. Write $A_0=W_K^top W_K$ for the Gram matrix of the columns restricted to $K$. The contribution of pair $i,j$ is
$ d^top A_0 d - sum_(l in I_(i j)) (A_0)_(l l), quad d=(W_i-W_j)^top. $
Generate $d$ by pairing the positions in $I_(i j)$ and then choosing independent signs. We account for these two choices separately.

*Orientations.* Fix the pairings of positions. For each row pair form $U$ with one column $e_l-e_(l')$ per paired position set $l,l'$. With $B$ block diagonal with blocks $U^top A_0 U$, the sum of the quadratic terms is $epsilon^top B epsilon$ for a vector of independent fair signs. Since $norm(U)_"op"<=sqrt(2)$,
$ norm(B)_F^2<=4r norm(A_0)_F^2<=4m Y, quad
  norm(B)_"op"<=2 norm(W_K)_"op"^2. $
The first inequality involving $Y$ uses the principal submatrix of $W W^top$ on $K$. By the Hanson–Wright inequality #cited("RV")[Theorem 1.1], except with probability $2e^(-u)$ for $u>=1$,
$ abs(epsilon^top B epsilon-tr B)<=C (sqrt(m Y u)+u norm(W)_"op"^2). $
We apply the inequality first with the fixed proxies $4r norm(A_0)_F^2$ and $2 norm(W_K)_"op"^2$, then enlarge the bounds pointwise.

*Pairings of positions.* The trace minus the sum of the diagonal parts is $-2 sum (A_0)_(l l')$ over the chosen position pairs. For a nonempty position set $I=I_(i j)$ the expected contribution equals
$ frac(sum_(l in I) (A_0)_(l l)-bold(1)_I^top A_0 bold(1)_I,abs(I)-1). $
Its absolute value is at most $4 norm(A_0)_"op"$. The contribution is zero for empty $I$. Reveal one partner at a time. Two possible choices can be coupled by switching two pairs, changing the sum with its factor $-2$ by at most $8m$, since each entry has magnitude at most $m$. There are at most $m n$ steps. The bounded-differences martingale inequality gives a deviation at most $C m sqrt(m n u)<=C m n sqrt(u)$ except with probability $2e^(-u)$.

*Conditioning on $F$.* Combining the last two estimates and @sing-values at $i=1$, we have, except with probability $C e^(-u)$ under the original law,
$ abs(S)<=C(sqrt(m Y u)+m n sqrt(u)+(u+m)(n+u)). $
For any fixed $epsilon>0$ we may bound the right side by
$ epsilon abs(Y-Y_0)+C_epsilon (m n sqrt(u)+u(n+u)), $
using $Y_0<=C m n^2$ and $u>=1$. After imposing $F$ the failure probability is at most $C e^(L-u)$. Take $u=1+L+j$ for $j=0,1,dots$ and sum the tail bounds. The geometric weights on the successive thresholds give
$ bb(E)[abs(S)|F]<=epsilon bb(E)[abs(Y-Y_0)|F]+C'_epsilon (m n sqrt(1+L)+L(n+L)). $
Average over the choices of row pairs. Use @triple-id as above, take $epsilon$ small enough to absorb the first term and obtain @fourth. This completes the proof of @concentration. #h(1fr)$square$

= The two extremes <extremes>

A very rare class can favor diagonals. To see by how much, fix one table and range over its column permutations. Any bound for that orbit passes to invariant events by averaging. Disjoint blocks attain the upper bound when they exist. Equal intersections attain the lower bound to first order along a family of examples.

== Coincident or disjoint rows <maximum>

#proposition[
  For every regular table,
  #eq[$ inj(H)<=((d)_(e_0))^(1 slash delta), quad d=delta n, quad e_0=delta m. $] <upper>
  Equality holds precisely for disjoint complete bipartite blocks of $e_0$ rows and $d$ columns each, after permutation. In particular equality requires $1 slash delta$ integral.
] <ik>
#proof[
  We give the biregular case recorded by Ilinca and Kahn #cited("IK")[p. 9], following Radhakrishnan’s entropy argument #cited("Rad"). A successful injection exists by Hall’s theorem, since $d>=e_0$. Choose one uniformly. Expose its values in a uniform random order of the rows. By the entropy chain rule, $log inj(H)$ is at most the sum of the expected logarithms of the numbers of available neighbors at exposure.

  For a fixed injection let $k_i$ count the neighbors of row $i$ among all matched columns. The number available when we reach $i$ is uniform on $d-k_i+1,dots,d$. Its expected logarithm is $g(k_i)$, where
  $ g(k)=frac(1,k) sum_(j=0)^(k-1) log(d-j). $
  This function is discretely concave. Indeed $g(k+1)-g(k)$ is half the weighted average of the successive differences $log(d-j)-log(d-j+1)$ for $1<=j<=k$, with weights $j$. The differences decrease. The mean of the $k_i$ is $e_0$ since every matched column has this degree. By concavity the sum is at most $m g(e_0)$, giving @upper.

  Equality requires uniform choice from all available neighbors at every step of every order. If two rows share $c>0$ neighbors, fix one such neighbor. Its probability of being assigned to the second row, revealing that row first, is $1 slash d$. Revealing the other row first gives instead
  $ frac(1,d)(frac(c-1,d-1)+frac(d-c,d)) $
  when $d>1$. Equality forces $c=d$, also immediate for $d=1$. Thus neighborhoods coincide or are disjoint. Conversely the blocks described in the statement attain the product.
]

When $q=1 slash delta$ is integral, these are precisely the rank-$q$ tables. Indeed the operator norm of $H$ is $sqrt(d e_0)$ by Cauchy–Schwarz and the line sums. Its squared Frobenius norm is $q d e_0$. Rank $q$ forces every nonzero singular value to equal the operator norm, so $H H^top H=d e_0 H$. A pair of rows sharing a one must then have identical neighborhoods, since a path of length three can only join adjacent vertices.

For squares one can also recover the bound for rank $q$ from Lavi #cited("Lav")[Theorem 1.1]. Among stochastic matrices of rank at most $q$ with $q$ dividing $n$, the largest permanent is $(d! slash d^d)^q$ for $d=n slash q$, attained exactly by $q$ uniform blocks up to row and column permutations. Apply this to $H slash d$.

Consequently, at half density in a square the most favorable event is rank two. For every such table a uniform column permutation succeeds with probability $1 slash binom(n,n slash 2)$. By @unrestricted and Stirling’s formula,
#eq[$ M({rk H=2}) tilde.op sqrt(pi n slash (2e)). $] <two>
More generally @upper and @unrestricted give an upper bound polynomial in $n$ at every density. For example, dividing $((d)_(e_0))^(1 slash delta)$ by $(n)_m delta^m$ and using Stirling’s formula gives $O_eta ((n slash (n-m+1))^(a slash 2))$.

== Nearly equal intersections <minimum>

#proposition[
  For all regular tables, uniformly as $n$ grows,
  #eq[$ log frac(R(H),bb(E) R(H))>=-frac(v^2,4n)
    +(1 slash 4-C_eta slash n) Delta-C_eta frac(m,n^3). $] <lbdet>
  Thus @floor holds for every invariant event.
] <minimum-result>
#proof[
  Suppose first that $norm(T)_"op"<=rho<1$ for fixed $rho$. In @cycle-log keep the lower bound $log G>=v slash 2+tau_4 slash 4$. Use $tau_4=Delta+v^2 slash (m-1)$ and $v^2 slash (n(m-1))=O_eta (m slash n^3)$. Subtract @unrestricted to obtain @lbdet with a constant depending on $eta,rho$.

  For the remaining tables we use @near-one. Append $n-m$ zero rows to $T$ to make $P+T$ doubly stochastic with $P=J slash n$. Its entries are at most $1 slash (eta n)$. By @padding the normalized permanent equals $R(H)$. By @near-one we can make this greater than any fixed bound by taking $rho$ close enough to one and then $n$ large, whenever $norm(T)_"op">rho$. The right side of @lbdet is bounded above in terms of $eta$ alone since $Delta<=tau_4<=v^2$. So is $bb(E) R(H)$ by @unrestricted. This proves @lbdet with a single choice of $rho$ depending on $eta$. Now use $Delta>=0$, exponentiate and average on $F$.
]

#corollary[
  Fix $0<epsilon<1$ and suppose $m slash n$ is bounded below. For any nonempty invariant event imposing
$ rk H-1<=(1-epsilon) frac((m-1)n,m-1+n), $
the multiplier is at least $1+c slash n$ for large $n$, with $c>0$ depending only on $eta,epsilon$ and the aspect bound.
] <small-rank>
#proof[
  We have $rk T=rk H-1$ and $tau_4>=v^2 slash (rk H-1)$ by Cauchy–Schwarz. Consequently $Delta>=v^2 slash ((1-epsilon)n)$. Apply @lbdet.
]

In a square the sufficient threshold in @small-rank approaches half the order as $epsilon$ decreases.

*Sharpness of the decrease.* Let $m=2^l-1$, and index both sides of a square by the nonzero binary vectors of length $l$. Put a one exactly when their dot product is one modulo two. Repeat every column the same number of times to reach width $n$, any multiple of $m$. For $l>=2$ the density is $(m+1) slash (2m)$. Two different rows have exactly $n(m+1) slash (4m)$ ones in common by independence of the two linear equations. Thus $Delta=0$, all $m-1$ nonzero squared singular values of $T$ equal $v slash (m-1)$, and $tau_6=O(m slash n^3)$. On this column orbit @cycle-log and @unrestricted give
$ M(F)=1-frac(v^2,4n)+O(m slash n^3). $
As $m$ grows the error is smaller than the decrease, including when $m slash n$ tends to zero.

= How the error depends on rarity <examples>

Each of the three terms in @transfer is needed for a uniform bound over aspect ratios. We start with the square example. The examples for very wide rectangles use only a fixed-dimensional limit taken separately at each height.

== Repeated rows in a square <rare>

Let $m=n$ and $delta=1/2$. Take even $t arrow.r infinity$, $t=o(n)$. Require the first $t slash 2$ rows to coincide and the next $t slash 2$ to be their complements. This event has $L tilde.op t n log 2$. Indeed, it forces $D>=t-1$ by centering and using the all-ones relation, so Theorem 1.1 of Paper 8 gives one direction. For the other, each choice of the first row leaves a regular $(n-t) times n$ table. Lemma 9.1 of Paper 8 bounds the count of all squares by the count of those rectangles times $binom(n,n slash 2)^t$.

Under this condition the common row is uniform and independent of the remaining rectangle. Meeting the first $t$ diagonal requirements has probability $binom(n-t,(n-t) slash 2) slash binom(n,n slash 2)$. Dividing that probability by $2^(-t)$ and taking logarithms gives
$ sum_(j=0)^(t slash 2-1) log frac(n-2j,n-2j-1)
  =frac(t,2n)+frac(t^2,4n^2)+O(t slash n^2+t^3 slash n^3). $
For the remaining rows use @unrestricted at heights $n-t$ and $n$. Their normalized log probabilities differ by $-t slash (2n)+O(n^(-2))$. Thus
$ M(F)=1+(1+o(1))frac(t^2,4n^2). $
Taking, for instance, $t$ of order $sqrt(n)$ makes $L^2 slash n^4$ dominant, with this same order of increase.

== Varying row intersections in a wide rectangle <wide>

Use even $m>=4$ at half density. First fix $m$ and let $n$ grow through multiples of $N=binom(m,m slash 2)$. For a balanced sign column $x$ of length $m$, let
$ X(x)_(i j)=x_i x_j+1 slash (m-1) quad (i<j), quad
  U=frac(1,sqrt(n)) sum_"columns" X(x), $
where the columns are those of $2H-J$. Write $D_0=m(m-3) slash 2$ and $gamma=m(m-2) slash ((m-1)(m-3))$. We claim
#eq[$ frac(8(Y-Y_0),gamma n)=frac(norm(U)^2,gamma)-D_0
      quad limits(arrow.r)^("law") quad chi_(D_0)^2-D_0. $] <chisq>

*The covariance.* Regard $X(x)$ as edge weights on the complete graph with $m$ vertices. They sum to zero at every vertex. This space has dimension $D_0$, since $z_i+z_j=0$ on every edge forces every $z_i=0$. For a uniform balanced column the mean is zero by symmetry. The covariance entries depend only on whether two edges coincide, meet once or are disjoint. For a vector in this space the sums of weights on the last two classes at edge $e$ are $-2z_e$ and $z_e$. Thus the covariance acts by a scalar. Its trace is $binom(m,2)(1-(m-1)^(-2))=gamma D_0$.

*The column counts.* Write the multiplicity of each balanced column $x$ as $n slash N+h_x$. The probability of a count vector is proportional to $product_x 1 slash (n slash N+h_x)!$ on the feasible lattice $sum_x h_x=0$, $sum_x x h_x=0$. By Stirling’s formula the weight relative to zero is $exp(-N norm(h)^2 slash (2n)+o(1))$ uniformly on bounded sets of $h slash sqrt(n)$. For all feasible $h$ it is at most $exp(-norm(h)^2 slash (2n))$ by discrete convexity of $log(j!)-j^2 slash (2n)$ on $0,dots,n$. Indeed the interior second difference is $log(1+1 slash j)-1 slash n>=0$.

The lattice spans the real constraint space because the equations have integer coefficients. Gaussian domination therefore permits Riemann sums on that space. The limit of $h slash sqrt(n)$ is the centered Gaussian of covariance $I slash N$ there. Each coefficient vector $(X(x)_(i j))_x$ already lies in this space by symmetry under negation and zero mean. Thus $U$ tends to the centered Gaussian with covariance $gamma I$ on the edge space. Off the diagonal $(W W^top)_(i j)=-n slash (4(m-1))+sqrt(n) U_(i j) slash 4$. Squaring and summing gives the identity and the limit in @chisq.

*Choosing the event.* Now let $m$ grow. Take $l=m$ or $l=m^3$, put $u=m sqrt(l)+l$ and require the statistic on the left of @chisq to lie in $[u,2u]$. Choose $n$ sufficiently large for each $m$ that this event has probability within a factor two of its limiting value, and $n>=m^6$. No limit uniform in $m$ is used.

The limiting probability is $exp(-Theta(l))$. Indeed the chi-square Chernoff exponent at $x=D_0+u$ is
$ I(x)=(x-D_0-D_0 log(x slash D_0)) slash 2=Theta(u^2 slash (D_0+u))=Theta(l). $
For the reverse bound the density at $y>=x$ is comparable to $sqrt(D_0) e^(-I(y)) slash y$ by Stirling. Integrate from $x$ to $x+x slash sqrt(D_0)$, which is below $D_0+2u$ for large $m$ and has $I(y)=O(l)$ throughout.

Hence $L=Theta(l)$. By @signed and the identity for $Y_0$ in @division,
$ M(F)-1=frac(4,n^4) bb(E)[Y-Y_0|F]+O(m slash n^3+L^3 slash n^6)=Theta(u slash n^3). $
At $l=m$ the first term in @transfer dominates. At $l=m^3$ the second dominates. Both examples have a positive change of the indicated order.

= The correction for a fixed loss of rank <fixed>

Throughout this section $lambda n<=m<=n$ for fixed $lambda>0$ and $k$ is fixed. An equal pair contributes $2n^2 s^2$ to $Y$ through its two ordered cross terms. Its signal in @signed has order $n^(-2)$, the size of the error there for comparable dimensions and $L=O(n)$. The point of comparing _two_ tables will be to cancel the common part of that error.

We use the following fact about prescribing $h$ rows, where $h$ is fixed. Write $U_1,dots,U_h$ for the centered versions of the given rows, each originally of weight $delta n$, and $bb(E)_U$ for expectation under uniform completion. We continue to use a uniform column permutation when evaluating $R$. A particular prescription by itself need not be permutation invariant.

#lemma[
  Uniformly in $U$,
  #eq[$ frac(bb(E)_U R,bb(E) R)=1+frac(1,4 delta^4 n^4) sum_(i!=j) ⟨U_i,U_j⟩^2+o(n^(-2)). $] <prescribed>
] <given-rows>

== Why the pairs determine the correction <combine>

#proof(of: [@exact-ranks, assuming @given-rows])[
  Put $W_*=R slash (bb(E) R)-1$. Invariance of $F$ gives
  $ pr(F | Z)-pr(F)=bb(E)[W_* bold(1)_F] $
  by @permute. The pointwise bound after @upper and @unrestricted make $abs(W_*)$ at most polynomial in $n$. We can now split the expectation over arbitrary prescriptions, even ones that depend on column labels.

  A link is equality of two rows, or complementation when $delta=1 slash 2$. By Lemma 14.2 of Paper 8 we may restrict to forests of $k$ row links for $m<n$. In a square use row or column forests, restricting to the stated event only when $k=1$. Conversely each forest forces $D>=k$ by removing leaves. At $D=1$ a link implies both restrictions for large $n$ by the argument after Theorem 14.1 of Paper 8. The omitted probability and the tail at $k+1$ are exponentially smaller than $A_k$, the matching expression of Theorem 14.1 there. For the tail use Theorem 1.1 there with $epsilon<1 slash (k+1)$.

  For a fixed matching of $k$ disjoint row links, take $h=2k$ in @prescribed. The two centered rows in each pair have inner product of magnitude $n s$, with $s=delta(1-delta)$. Between pairs the expected square is $O(n)$. Indeed under independent rows of fixed weight the representatives are independent uniform rows. Formula (16) of Paper 8 changes the conditional density by a bounded factor for fixed $h$. Thus the sum over ordered pairs contributes $2k n^2 s^2+O(n)$ in expectation. This gives the term $k a^2 slash (2n^2)$.

  *Why retain the other forests?* In §14.2 of Paper 8 each forest is counted once by its signed partition into components. Those outside matchings have total probability $O(A_k slash m)$. Their relative mass can exceed $n^(-2)$, but by @prescribed each conditional mean of $W_*$ is $O(n^(-2))$. They therefore contribute only $O(A_k slash (m n^2))$ to the _difference_ in probabilities.

  In a square $R$ is unchanged by transposition, so the column calculation is identical. The intersection bounds in the same section cover distinct signed partitions on one side and simultaneous row and column prescriptions. Their sums are exponentially smaller than $A_k$, even after the polynomial cost of the diagonal condition.

  Write $S$ for the sum of the probabilities of the signed matchings on the applicable sides. We have shown
  $ bb(E)[W_* bold(1)_F]=(frac(k a^2,2n^2)+o(n^(-2))) S+O(A_k slash (m n^2))+o(A_k slash n^2). $
  Since $S=(1+o(1)) pr(F)$ and $A_k=O(pr(F))$, division proves @relative.
]

== Comparing two permanents <two-tables>

For the next computation we use the expansion in @expansion through order two. If $T,tilde(T)$ come from two regular binary tables with the same parameters and both have operator norm at most $K slash sqrt(n)$ for fixed $K$, put $epsilon=norm(T-tilde(T))_F$. Write $Delta_0$ for the difference between corresponding quantities. We claim
#eq[$ Delta_0 R=frac(e^(v slash 2),4) Delta_0 tau_4 +O_K (epsilon slash n^2+n^(-3)). $] <comparison>

The factor $epsilon$ in the error is essential. With a coupling for which $bb(E) epsilon=o(1)$, this estimate will isolate the coefficient of $n^(-2)$. The following bounds hold on $abs(z)<=2$ for all sufficiently large $n$, so Cauchy’s inequality also gives the required derivatives at one. Use the notation $G(z),Q,B(z),R_j (z)$ of @expansion.

*Cycles.* Telescoping the $2j$ factors in a trace gives
$ abs(Delta_0 tau_(2j))<=2j epsilon sqrt(v) (K slash sqrt(n))^(2j-2). $
Use Frobenius norms on the changed factor and one other, operator norms on the rest. Thus
$ G(z)=e^(z^2 v slash 2) (1+z^4 tau_4 slash 4)+O(n^(-2)), $
and the difference of the remainders is $O(epsilon slash n^2)$ by the logarithmic trace series. In particular $Delta_0 G=O(epsilon slash n)$.

*First correction.* Each entry of $B(z)$ is $O(1 slash n)$ and $norm(Delta_0 B(z))_F=O(epsilon)$. In the diagonal vector $beta(z)$ the leading term $beta_0=-z^2 diag(Q^2)$ is fixed and $Q beta_0=0$. The remaining even powers give
$ norm(beta(z)-beta_0)_infinity=O(n^(-2)), quad norm(Delta_0 beta(z))_1=O(epsilon slash n). $
For the first bound use two endpoint row norms and operator norms in between. For the second, telescope as for the trace. The sum of absolute diagonal entries is bounded by the trace norm. The sum of diagonal squares thus changes by $O(epsilon slash n^2)$. Replacing $beta(z)$ by $beta(z)-beta_0$ in $beta(z)^top B(z)beta(z)$ does not change it, so this term is $O(n^(-7 slash 2))$.

A diagonal block of $B(z)$ has Frobenius norm $O(n^(-1 slash 2))$ and its difference has norm $O(epsilon slash sqrt(n))$. Thus the sum of its entrywise cubes changes by $O(epsilon slash n^2)$ using the entry bound. The upper off-diagonal block is $z T+E$ with $norm(E)_F=O(1 slash n)$. The sum of the cubes of the entries of $T$ is fixed. As in @binary,
$ sum_(i,j) T_(i j)^2 E_(i j)=frac(a-1,n) tr(T^top E). $
The trace changes by $O(epsilon slash n)$ by its series in $tau_(2j)$ starting at $j=2$. Terms with two or more factors of $E$ are $O(n^(-3))$. This proves $R_1=O(1 slash n)$ and $Delta_0 R_1=O(epsilon slash n^2+n^(-3))$.

*Second correction.* Each term in $R_2$ sums over $r$ vertex labels a product of $r+2$ entries of $B(z)$ for fixed $r$. Its size is $O(n^(-2))$. Telescope over the factors. A changed nonloop edge costs $sum_(i,j) abs(Delta_0 B(z)_(i j))=O(n epsilon)$, with $O(n^(r-2))$ choices of the other labels and $r+1$ factors of order $1 slash n$. A changed loop costs $O(n^(-2))$ per label since the leading diagonal is fixed. Thus $Delta_0 R_2=O(epsilon slash n^2+n^(-3))$. Substitution in @all-orders with $l=2$ proves @comparison.

== Coupling the tables <coupling>

Write $M_0=m-h$, let $X$ consist of the remaining centered rows and put $r=X^top bold(1)=-sum_i U_i^top$. Each component is bounded by $h$. The row-pairing proof of @mgf applies to $X-bold(1) r^top slash M_0$. The sum over all pair differences subtracts exactly this column mean. The mean and the prescribed rows have operator norm $O_h (sqrt(n))$. Thus by the same net argument, for any fixed $A>0$ we can take $K$ so that the norm condition of @comparison fails with probability at most $e^(-A n)$ under either law.

Couple each table to the same independent Bernoulli table of density $delta$. Both laws arise by conditioning this product measure on events of probability at least $exp(-O(n log n))$ by Lemma 3.1 of Paper 8, since the residual column deviations are bounded. Use a common independent uniform number at each position and threshold at the conditional probability of a one given the preceding entries. The expected Hamming distance to the independent table is the sum of the expected absolute differences of these probabilities from $delta$. Their expected squared differences sum to $O(n log n)$ by the chain rule for relative entropy. Indeed the total relative entropy is minus the log probability of the conditioning event, and binary relative entropy bounds twice the squared difference by its second derivative. Cauchy–Schwarz gives $o(n^2)$ expected mismatches. Thus $bb(E) epsilon=o(1)$ for the two coupled regular tables.

Apply @comparison, taking $A>2+log(1 slash eta)$ to absorb the crude bound $R<=eta^(-m)$ on the exception. This gives
#eq[$ bb(E)_U R-bb(E)R=frac(e^(v slash 2),4delta^4 n^4) (bb(E)_U Y-bb(E)Y)+o(n^(-2)). $] <coupled>

== Which intersections change? <conditional-fourth>

#proof(of: [@given-rows])[
  *A bounded number of rows.* For $t<=3$ specified residual rows, let $V$ be their centered sum. Divide formula (16) of Paper 8 at $h+t$ by the formula at $h$. The density of these rows relative to independent uniform rows of weight $delta n$ is
  $ (1+o(1))exp(frac(t n-s^(-1)(norm(V)^2+2⟨V,sum_i U_i⟩),2m)). $
  It is uniformly bounded and tends to one in mean square under the product row law. Indeed the cross inner products have mean zero and variance $n^2 s^2 slash (n-1)$ there, even with one row prescribed. Thus tests with bounded second moment under that law change in expectation by $o(1)$.

  In particular $bb(E)_U ⟨U_i,X_j⟩^2=n s^2+o(n)$. Use the squared inner product divided by $n$ as test. A sum over $b$ coordinates of one centered uniform row has fourth moment $O(b^2)$. Its exponential moment is bounded by that of $b$ independent centered bits by Maclaurin’s inequality applied to the exponential weights. Integrate the resulting subgaussian tail. This also handles the next test.

  *Three residual rows.* Use the terms $T_(i j k),D_(i j k)$ of @triples now formed from $X$. Before applying the row comparison, average over the split of rows $i,j$ given their sum and the other rows. Write $I=I_(i j)$, $b=abs(I)$. The conditional expectation of $T_(i j k)-D_(i j k)$ is zero for $b=0$ and otherwise equals
  $ frac(sum_(l in I) X_(k l)^2-(sum_(l in I) X_(k l))^2,b-1), $
  by the balanced signs on $I$. This test has bounded second moment under the product row law by the fourth-moment bound, since $b>=2$ when nonzero. Its product-law mean given $I$ is $b s slash (n-1)$ by the variance of sampling without replacement. Since $bb(E) b=2 n s$ under that law, the comparison gives
  $ bb(E)_U (T_(i j k)-D_(i j k))=2 n s^2 slash (n-1)+o(1). $

  *Summing.* Write $Y_X=tr((X X^top)^2)$. The two sums over residual triples are
  $ sum T_(i j k)=(M_0-1)Y_X-M_0^2 n^2 s^2-norm(X r)^2+2 n s norm(r)^2, $
  $ sum D_(i j k)=sum_l (delta M_0+r_l)((1-delta)M_0-r_l)
                  (M_0 s+(1-2delta)r_l-s_0). $
  The first identity follows as in @triple-id with column totals $r$. In the second, sum the squared entries over the remaining rows of each column. Since $sum_l r_l=0$, the second expression is $M_0^2 n s(M_0 s-s_0)+O_h (M_0 n)$. The operator bound in @coupling gives $bb(E)_U norm(X r)^2=O_h (n^2)$. Taking the difference, summing the three-row estimate over $binom(M_0,2)(M_0-2)$ triples and dividing by $M_0-1$ gives
  $ bb(E)_U Y_X=Y_0 (M_0)+M_0^2 s^2+o(n^2), $
  where $Y_0 (u)$ denotes $Y_0$ at height $u$. Apply the same calculation at $h=0$ for $bb(E)Y$.

  Now $Y_0 (m)-Y_0 (M_0)=h(n^2+2m n)s^2+O(n)$. Restoring the prescribed rows adds $h n^2 s^2$ on the diagonal of the squared-entry sum and $2h M_0 n s^2+o(n^2)$ across the two groups by the first test. These cancel the change through order $n^2$. Only the ordered pairs of distinct prescribed rows remain,
  $ bb(E)_U Y-bb(E)Y=sum_(i!=j) ⟨U_i,U_j⟩^2+o(n^2). $
  Apply @coupled and $bb(E)R=e^(v slash 2)(1+O(1 slash n))$ from @unrestricted. This proves @prescribed and completes the proof of @exact-ranks.
]

#show: appendices

= A permanent expansion with an error after each order <expansion>

Here we justify @det-form. The expansion applies to real matrices with either sign of entry. The factor $m slash n$ in the error will matter when most of the rows are constant.

Put $P=J slash n$. For a real $n times n$ matrix $T$ with zero line sums write
$ cal(P)(z)=frac(n^n,n!) per(P+z T), quad G(z)=det(I-z^2 T T^top)^(-1 slash 2), $
taking the branch with $G(0)=1$. In the application append $n-m$ zero rows to $T=(H-delta J) slash (delta n)$. Each successful injection extends to $(n-m)!$ permutations, so
#eq[$ cal(P)(1)=frac(n^n (n-m)!,n!) (delta n)^(-m) n^(-(n-m)) inj(H)=R(H). $] <padding>

Assume at most $m$ rows of $T$ are nonzero, $abs(T_(i j))<=K slash n$ and $norm(T)_"op"<=rho$ for fixed $K>0$ and $0<rho<1$. Constants in this appendix can depend on $K,rho$. Set
$ Q=mat(0,T;T^top,0), quad B(z)=z Q(I+z Q)^(-1), quad B=B(1), quad beta_i=B_(i i). $

#theorem[
  Uniformly over these matrices,
  #eq[$ frac(cal(P)(1),G(1))=1+frac(G''(1),2n G(1))-frac(3,4) sum_i beta_i^2
     +frac(1,3) sum_(i,j) B_(i j)^3+frac(1,2)beta^top B beta+O(m slash n^3). $] <first-corr>
  The cubes in the double sum are entrywise. More generally @all-orders gives an error $O_l (m slash n^(l+2))$ after order $l$ for every fixed integer $l>=0$.
] <perm-result>

*Comparison with Pouly.* For fixed $q>=1$, Pouly #cited("Pou")[Theorem 8.1, pp. 15–16] allows a complex matrix $T$ with zero line sums, a fixed gap below one in operator norm and a bounded moment
$ n^(-2) sum_(i,j) abs(n T_(i j))^(6(q+1)). $
Our entry bound makes this moment at most $K^(6(q+1))$. The error there is $O_q (n^(-q-1))$ through order $q$, giving the precision of @all-orders when $m$ is comparable to $n$. The factor $m slash n$ for smaller $m$ can also be obtained by taking $q=l+1$ there. We give the details after @all-orders.

For the first correction compare #cited("Pou")[§10.1, (10.3)–(10.4)]. In the notation of that section our matrix $B$ has blocks $mat(-H,R;R^top,-K)$. Its diagonal is the concatenation of $-u$ and $-v$. Thus the sum of cubes counts the entries of $R$ twice, and the quadratic term is $u^top R v-(u^top H u+v^top K v) slash 2$. The other correction there is $G''(1) slash (2n G(1))$. In the dense stochastic case these terms are $O(1 slash n)$, so passing from the logarithm to the ratio costs $O(n^(-2))$.

There are two issues in passing from a coefficient formula to a uniform estimate. The degree can grow with $n$, and a graph with a fixed excess of edges over vertices can contain arbitrarily long chains. A Gaussian estimate handles large degrees. At smaller degrees we sum whole chains before taking absolute values.

== Large degrees <high>

Fix $lambda>1$ with $lambda rho<1$. We claim that
$ max_(abs(z)<=lambda) abs(cal(P)(z))<=exp(C sqrt(m)). $
Write a singular value decomposition $T=U diag(s_i) V^top$ omitting zero singular values. The column spaces on both sides are orthogonal to $u=bold(1) slash sqrt(n)$. For independent standard circular complex Gaussians $g_0,g_1,dots$, normalized to have second absolute moment one, put
$ x=u g_0+sqrt(lambda) U diag(sqrt(s_i)) g, quad
  y=u g_0+frac(overline(z),sqrt(lambda)) V diag(sqrt(s_i)) g, $
where $g$ omits $g_0$. Then $bb(E) x y^*=P+z T$ and $bb(E) product_i x_i overline(y_i)=per(P+z T)$. The latter identity follows by expansion. Equal powers $j$ of a Gaussian and its conjugate give $j!$, counting the bijections between their occurrences. Unequal powers give zero.

Both squared norms are at most $abs(g_0)^2+lambda sum_i s_i abs(g_i)^2$. Apply the arithmetic-geometric mean inequality to the two products of absolute values, then expand by the multinomial theorem. This gives
$ abs(cal(P)(z))<=frac(1,n!) bb(E) (abs(g_0)^2+lambda sum_i s_i abs(g_i)^2)^n
     <=product_i (1-lambda s_i)^(-1). $
The logarithm is $O(sum_i s_i)=O(sqrt(m))$ by Cauchy–Schwarz since $sum_i s_i^2<=K^2 m slash n$. By Cauchy’s coefficient bound the absolute sum of the coefficients at degrees $k>epsilon n$ is exponentially small for any fixed $epsilon>0$.

== What the coefficients count <graphs>

For $0<=k<=n$, choosing the $k$ entries contributed by $T$ gives
$ [z^k]cal(P)(z)=frac(n^k,(n)_k) frac(1,k!) sum_(i,j)^"distinct" product_(l=1)^k T_(i_l j_l), $
where each of the lists $i,j$ has distinct entries. For one list its distinctness indicator is the sum of the signs of permutations fixing the list. A transposition of equal entries pairs opposite signs whenever there is a repetition.

Expand the two indicators. Each pair of permutations of the $k$ labels gives a bipartite multigraph. A cycle of the first permutation is a row vertex, a cycle of the second a column vertex. Edge $l$ joins the cycles containing $l$. Each vertex has a cyclic order of its incident edges. Its index is summed over freely, so distinct vertices may have equal indices. This gives independent sums over components. The sign of the term is $(-1)^("number of vertices")$. The zero line sums kill every graph with a vertex of degree one.

*Components of degree two.* Such a component is an alternating cycle, possibly a doubled edge. On $2l$ specified labels there are $(2l)! slash (2l)$ permutation pairs forming one cycle. List the labels by following first the row pairing, then the column pairing, alternately. There are $2l$ choices of start for each pair. Its sign is positive and its summed weight is $tr((T T^top)^l)$. Taking an unordered set of these components and dividing by the factorial of the label count gives the series
$ exp(sum_(l>=1) frac(z^(2l),2l) tr((T T^top)^l))=G(z). $
Indeed the multinomial choices of labels cancel the factorials, leaving the factorials of the component multiplicities in the denominator.

*All other components.* Remove those cycles. For the residual graph let $j$ be edges minus vertices. Suppress each chain of degree-two vertices, keeping the two ends as separate incidences even when they meet the same vertex. This preserves $j$. If $h$ vertices and $p$ paths remain then $p=h+j$, $2p>=3h$. A direct edge counts as a path of length one. Thus $1<=h<=2j$ and $p<=3j$ whenever the residual graph is nonempty.

For given endpoints $i,i'$ the factor for a path of length $l$, after summing its internal indices, is $(-1)^(l-1) z^l (Q^l)_(i i')$. Indices $1,dots,n$ stand for rows, the others for columns. The zero blocks of $Q$ enforce the correct parity. Summing over all positive lengths gives $B(z)_(i i')$. There is no need to fix the lengths separately.

Here is the resulting finite rule. Set $R_0(z)=1$. For $j>=1$ and each $h=1,dots,2j$ take $p=h+j$.
+ Number the $2p$ path ends. Choose a permutation $pi$ of them with exactly $h$ cycles in total, each of length at least three, and a perfect matching $mu$ of the ends.
+ Give each cycle an index in $1,dots,2n$. Write $i(u)$ for the index of the cycle containing end $u$. For each pair $u,w$ of $mu$ insert the factor $B(z)_(i(u) i(w))$.
+ Sum the products over all indices, permutations and matchings. Multiply by $(-1)^h slash (2p)!$ and sum over $h$ to obtain $R_j (z)$.

To check the normalization, orient each path from its lower-numbered end. For total length $r$, the $r!$ assignments of edge labels to successive path positions cancel the factor $1 slash r!$. A labelled residual graph has exactly $(2p)!$ numberings of its ends because an end is specified by an incident edge label and its side. This also counts paths returning to their starting vertex. Conversely, expanding a matched path restores its internal degree-two vertices as transpositions. The end cycles give the remaining cyclic orders and the indices of $Q$ determine the two sides. Choosing which labels lie in the removed cycles separates the two factorials. Thus
#eq[$ [z^k]cal(P)(z)=frac(n^k,(n)_k) [z^k] (G(z) sum_(j=0)^k R_j (z)). $] <formal>
Only a finite sum is used at each degree.

For $j=1$ a single vertex of degree four gives $-3! dot 3 slash 4! =-3 slash 4$ times $sum_i B(z)_(i i)^2$. For two vertices of degree three the permutation count divided by $6!$ is $1 slash 18$. Six matchings join the two vertices three times. The other nine join them once and have a loop at each vertex. This gives the two positive coefficients $1 slash 3,1 slash 2$ in @first-corr.

== Summing with a uniform error <sum-proof>

Use $norm(f)_lambda=sum_k abs([z^k]f) lambda^k$, with $lambda$ as in @high. It is submultiplicative. The cycle series has nonnegative coefficients and $norm(G-1)_lambda=O(m slash n)$, by $tr((T T^top)^l)<=rho^(2l-2) K^2 m slash n$.

For a path of length at least two, bound the vectors at both ends by $K slash sqrt(n)$ in Euclidean norm and each intervening matrix by $rho$ in operator norm. This gives
$ abs((Q^l)_(i i'))<=K^2 rho^(l-2) slash n. $
Together with the length-one bound, each path series has norm at most $C slash n$. With both ends column indices the path has length at least two and the endpoint norms are at most $K sqrt(m) slash n$, giving an extra factor $m slash n$. If a vertex is on the row side it already has at most $m$ possible indices with nonzero contribution. Thus in either case, summing the indices costs at most
$ (m slash n) 2^h n^h (C slash n)^p. $

The number of permutations in the rule is at most $2^(2p) (2p)! slash h!$, by cutting a list into cycles and forgetting their order. There are $(2p)! slash (2^p p!)$ matchings. After division by $(2p)!$ use
$ frac((2p)!,p! h!)<=4^p frac(p!,h!)<=4^p p^j. $
Summing over $h$ and using $p<=3j$ gives
#eq[$ norm(R_j)_lambda<=(m slash n)(C j slash n)^j quad (j>=1). $] <excess>

For $k>=0$ let $H_i (k)=[x^i] product_(t=0)^(k-1)(1-t x)^(-1)$. These are polynomials in $k$ of degree at most $2i$ by the recurrence $H_i (k+1)-H_i (k)=k H_(i-1) (k+1)$ for $i>=1$ and $H_0=1$. In particular $H_1(k)=k(k-1) slash 2$. Put $D=z frac(dif,dif z)$, so $D z^k=k z^k$. For fixed $l>=0$ our expansion is
#eq[$ cal(P)(1)=sum_(i+j<=l) n^(-i) (H_i (D)(G R_j))(1)
      +O_l (frac(m,n^(l+2))). $] <all-orders>

In Pouly’s formula the polynomials $p_i$ are $H_i$ and the terms $Z_D (z) B_j (z)$ correspond to $G(z) R_j (z)$, with the matrix called $D$ there equal to $T$. The cycles give the determinant factor and the remaining graphs have excess $j$ as in @formal. For $i+j=l+1$ and $j>=1$, @excess bounds each term after applying the fixed differential operator by $O_l (n^(-i) (m slash n) n^(-j))$, since $lambda>1$. When $j=0$, $H_i (0)=0$ and the bound on $G-1$ gives the same saving. The remainder in Pouly’s theorem at order $l+1$ is already $O_l (n^(-l-2))$, sufficient for $m>=1$. For $m=0$ the normalized permanent is identically one.

We now finish the direct proof. The bound in @excess grows for large $j$. We never sum the full series of values $R_j (1)$. In @formal the coefficient at degree $k$ uses only $j<=k$. Choose $epsilon$ small with $epsilon C<1 slash 2$ in @excess and $mu=1 slash (1-epsilon)<lambda$. For $k<=epsilon n$, the prefactor $n^k slash (n)_k$ in @formal is at most $mu^k$. By @excess terms with $j>l$ cost at most
$ O(m slash n) sum_(l<j<=epsilon n) (C j slash n)^j=O_l (m slash n^(l+2)). $
Indeed keeping the first $l+1$ factors leaves a summable weight $j^(l+1) 2^(-(j-l-1))$ after the common factor $O_l (n^(-l-1))$.

For $j<=l$ expand the prefactor through order $l-j$ in $1 slash n$. With $d=l-j+1$ the remainder is at most
$ n^(-d) H_d (k) frac(n^k,(n)_k)<=mu^k (k^2 slash n)^d. $
To see this, split the first $l-j+1$ factors off each nondecreasing monomial in the complete homogeneous sum defining a coefficient. This gives $H_(a+b) (k)<=H_a (k) H_b (k)$, and $H_a (k)<=k^(2a)$ for $a>0$. Now sum against the coefficients of $G R_j$. All fixed powers of $k$ are absorbed by $(mu slash lambda)^k$. For $j=0$ the constant term has no remainder, so use $norm(G-1)_lambda$. For $j>=1$ use @excess. Each total error is $O_l (m slash n^(l+2))$. Extending these finitely many series beyond $epsilon n$ costs exponentially little, as does the true tail by @high. This proves @all-orders.

Taking $l=1$, we have $H_1 (D) G(1)=G''(1) slash 2$, where the operator acts before evaluation. The computation of $R_1$ after @formal now proves @first-corr. #h(1fr)$square$

== What cancels for binary tables <binary>

#proof(of: [@det-form])[
  We return to the padded matrix in @padding. Let $A=T T^top$, $C=T^top T$. Their nonzero diagonal entries are $a slash n$ in the $m$ active rows and $v slash n$ in the $n$ columns, respectively. Both have trace $v$. We use the block decomposition
  $ B=mat(-A(I-A)^(-1), X; X^top,-C(I-C)^(-1)), quad X=T(I-C)^(-1). $
  Every entry of $B$ is $O(1 slash n)$ by the path estimate. Write $beta$ for its diagonal vector.

  *Diagonal terms.* Replace $beta$ by the negative diagonals of $A,C$ concatenated. The error in the sum of absolute differences is $O(tau_4)$ since $tr(A^2(I-A)^(-1))<=tau_4 slash (1-rho^2)$ and likewise for $C$. The replacement vector belongs to the kernel of $Q$ by the zero sums and the padding. Thus
  $ sum_i beta_i^2=frac(a v+v^2,n)+O(tau_4 slash n), quad
    beta^top B beta=O(tau_4 slash n). $
  The squared norm of the error is $O(tau_4 slash n)$ by the entry and sum bounds. This gives the second estimate since $B$ has bounded operator norm.

  *Cubic terms.* The two diagonal blocks have squared Frobenius norms $O(tau_4)$, so their entrywise cubes total $O(tau_4 slash n)$ in absolute value. Write $X=T+E$. Then $norm(E)_F^2=O(tau_6)$ and $⟨T,E⟩=O(tau_4)$. On active rows the two possible entries satisfy
  $ T_(i j)^2=frac(a-1,n) T_(i j)+frac(a,n^2). $
  As $E$ has zero line sums and zero padded rows, $sum T_(i j)^2 E_(i j)=O(tau_4 slash n)$. Terms with two or more factors of $E$ obey the same bound. Also $sum T_(i j)^3=(a-1)v slash n$. Hence
  $ sum_(i,j) B_(i j)^3=frac(2(a-1)v,n)+O(tau_4 slash n). $

  *Cycle terms.* Taking logarithms of the determinant gives
  $ log G(z)=sum_(l>=1) frac(z^(2l),2l) tau_(2l). $
  This gives the last assertion of @det-form. Differentiating twice yields $G''(1) slash G(1)=v+v^2+O(tau_4)$. Substituting in @first-corr, the terms retained beyond $log G(1)$ sum to
  $ frac(v+v^2,2n)-frac(3(a v+v^2),4n)+frac(2(a-1)v,3n)
       =-frac(v(2+a+3v),12n). $
  Taking the logarithm costs only $O(m^2 slash n^4)$ beyond the linear term, since the full correction is $O(m slash n^2)$. This proves @cycle-log.
]

= When the spectral norm approaches one <endpoint>

The expansion just proved assumes a fixed gap below one. We need a lower bound in the complementary range. A large second singular value gives a split of the columns into two nearly isolated groups. We will count permutations that use the right number of columns in each group before imposing that they use each column exactly once.

#lemma[
  Let $C$ be a nonnegative doubly stochastic matrix of order $n>=2$ with entries at most $K slash n$. Write $rho=norm(C-P)_"op"$ for $P=J slash n$. There is $c_K>0$ such that
  #eq[$ frac(n^n per(C),n!)>=frac(c_K,sqrt(1-rho^2+1 slash n)). $] <boundary>
] <near-one>

We use Gurvits’s coefficient bound #cited("Gur")[Corollary 2.5]. For a homogeneous stable polynomial $f$ of degree $k$ in $k$ variables with nonnegative coefficients, the coefficient of $x_1 dots x_k$ is at least
$ frac(k!,k^k) inf_(x>0) frac(f(x),product_j x_j). $
Stability here means nonvanishing when all variables have positive imaginary part. Products of nonzero linear forms with nonnegative coefficients have this property. It is preserved up to the zero polynomial by differentiation and specialization to real constants, by Gauss–Lucas and passage to limits. In particular the bound applied to $product_i (C x)_i$ gives the ordinary van der Waerden bound since weighted arithmetic-geometric means give $product_i (C x)_i>=product_j x_j$.

#proof(of: [@near-one])[
  *Finding a split.* The ordinary bound suffices for $rho^2<1/2$. Otherwise take a real vector $f$ of sum zero with $C^top C f=rho^2 f$ and $sum_j f_j^2=n$. Since the entries of $C^top C$ are at most $K slash n$ and its rows sum to one, $abs(f_j)<=M=2sqrt(K)$. Thus $sum_j abs(f_j)>=n slash M$. Each of the sets $f_j>=1 slash (4M)$ and $f_j<=-1 slash (4M)$ has at least $n slash (4M^2)$ entries, by summing positive and negative parts.

  Fit more than $2K$ disjoint intervals of width $4r$, with $r>0$ depending only on $K$, between these two thresholds. One interval, centered at $t$, contains fewer than $n slash (2K)$ entries. Let $S={j:f_j>t}$, $s=abs(S)$ and $p_i=sum_(j in S) C_(i j)$. We have $min(s,n-s)>=n slash (4M^2)$. Each row of $C$ gives mass at least $1 slash 4$ beyond one end of the interval. Comparing those values of $f$ to the values on the other side of $t$ shows that its variance under this row is at least $r^2 p_i (1-p_i)$, using half the mean squared difference of two independent samples. Hence
  $ V:=sum_i p_i (1-p_i)<=r^(-2) (n-norm(C f)^2)=r^(-2) n(1-rho^2). $

  *Prescribing a group total.* For positive $x$ put
  $ f_x (z)=product_i (z sum_(j in S) C_(i j) x_j + sum_(j in.not S) C_(i j) x_j). $
  Choose $z>0$ so the tilted row probabilities $q_i$, given by the first summand including $z$ divided by the whole factor, sum to $s$. Such a choice exists by continuity and $sum_i p_i=s$. Rows of mass zero or one on $S$ are fixed. If all rows are fixed take $z=1$. Define $E=log(f_x (z) slash (z^s product_j x_j))>=0$ by the weighted arithmetic-geometric mean inequality.

  Let $N$ be the sum of independent Bernoulli variables with means $q_i$. Its variance $U$ is at most $2E+4V$. Indeed, in each row halve the terms belonging to the side of smaller original mass, breaking ties arbitrarily, and write $b_i$ for its tilted mass before halving. Applying the same arithmetic-geometric mean inequality to the modified factors gives
  $ e^E product_i (1-b_i slash 2)>=2^(-sum_i min(p_i,1-p_i)). $
  Taking logarithms and using $min(p_i,1-p_i)<=2p_i (1-p_i)$ gives $U<=sum_i b_i<=2E+4V$.

  We have $pr(N=s)>=c slash sqrt(1+U)$ for an absolute $c>0$. To see this, the probability mass function is log-concave with interval support by Newton’s inequalities for the real-rooted generating polynomial. Jensen applied to its linearly interpolated logarithm at the mean gives $log pr(N=s)>=-"entropy"(N)$. Compare the law with the probability weights proportional to $exp(-abs(j-s) slash sqrt(1+U))$ on the integers. Nonnegativity of relative entropy and Cauchy–Schwarz bound the entropy by $1+log(1+2 sqrt(1+U))$. This proves the claim, including the deterministic case.

  Consequently for every positive $x$,
  $ frac([z^s]f_x (z),product_j x_j)= e^E pr(N=s)
       >=frac(c e^E,sqrt(1+2E+4V))>=frac(c',sqrt(1+V)). $

  *Recovering individual columns.* Fix the variables outside $S$. As a polynomial in the $s$ remaining variables the selected part is stable. Indeed insert a common multiplier $w$ on the outside variables in the original product, keeping their fixed values positive. The product is stable in $w$ and the inside variables. Extracting the coefficient of $w^(n-s)$ by differentiation at zero gives exactly the selected part.

  Apply Gurvits’s bound in the $s$ inside variables. The coefficient containing them all once is the same as in the original product. As a polynomial of the outside variables this coefficient is again stable by extraction from the original product. Applying the bound a second time gives
  $ per(C)>=frac(c',sqrt(1+V)) frac(s!,s^s) frac((n-s)!,(n-s)^(n-s)). $
  Divide by $n! slash n^n$ and use Stirling’s formula. The result is at least a constant times $sqrt(s(n-s) slash (n(1+V)))$. The estimates on $s$ and $V$ prove @boundary.
]

#verification[
  #lean-intro

  *Checked in Lean.* #comparison("DiagonalUpper") proves the bound @upper with its case of equality, and that equality needs an integer $1 slash delta$. #comparison("DiagonalIdentities") proves @permute, the identities for the singular values in @spread, @intersections and @triple-id. #comparison("DiagonalRank") proves the two statements on rank after @ik: block tables are the tables of rank $1 slash delta$, and the probability for rank two in a square at half density.

  #comparison("DiagonalMoment") proves @mgf. #comparison("DiagonalFourth") proves @concentration. Its second part assumes the Hanson–Wright inequality #cited("RV")[Theorem 1.1] for fair signs, as a hypothesis named `HansonWrightStatement`. #comparison("DiagonalBoundary") proves @near-one. The bound of Gurvits that it needs is proved inside. #comparison("DiagonalPadding") proves @padding. #comparison("DiagonalExpansion") proves the first correction @first-corr with its error $O(m slash n^3)$, and #comparison("DiagonalOrders") proves @all-orders for every fixed $l$. #comparison("DiagonalFormal") proves @formal with $R_j$ given by the rule before it, and #comparison("DiagonalRule") proves @excess and the computation of $R_1$. These four are proved without a hypothesis.

  #comparison("DiagonalLog") proves @det-form, without a hypothesis. #comparison("DiagonalResponse") proves @response, #comparison("DiagonalMain") proves @main, #comparison("DiagonalMinimum") proves @minimum-result and @small-rank, #comparison("DiagonalDeficiency") proves @cor-rank with the statement on loops, and #comparison("DiagonalTwo") proves @two. These five assume `HansonWrightStatement` and nothing else. In them $L=o(n^2)$ becomes $L<=kappa n^2$ for a constant $kappa$ that depends on $eta$, and $k=o(n)$ becomes $k<=kappa n$.

  *A fixed loss of rank.* #comparison("DiagonalFixed") proves @exact-ranks in all its cases. It assumes `HansonWrightStatement` and the enumeration of Canfield, Greenhill and McKay for nearly equal line sums, as the hypothesis `DenseEnumeration` of Paper 8. #comparison("DiagonalGivenRows") proves @given-rows. #comparison("DiagonalDensity") and #comparison("DiagonalConditional") prove the steps in @conditional-fourth. All three assume `DenseEnumeration` alone.

  *Examples.* #comparison("DiagonalSharp") proves the statements on the sharpness of the decrease in @minimum. #comparison("DiagonalRepeated") and #comparison("DiagonalCommonRow") prove those of @rare on $L$, on the first requirements, on the common row and on $M(F)$. The displayed sum of logarithms has no statement in Lean. #comparison("DiagonalChiSquare") proves @chisq. #comparison("DiagonalWideRare") proves the rest of @wide, with the choice of the event, and #comparison("DiagonalWideDensity") the facts on the density used there. The changes of probability in these examples assume `HansonWrightStatement`.

  #lean-checks(statements: 72, "DiagonalUpper", "DiagonalIdentities", "DiagonalRank", "DiagonalMoment", "DiagonalFourth", "DiagonalBoundary", "DiagonalPadding", "DiagonalExpansion", "DiagonalLog", "DiagonalResponse", "DiagonalMain", "DiagonalMinimum", "DiagonalDeficiency", "DiagonalTwo", "DiagonalFixed", "DiagonalGivenRows", "DiagonalDensity", "DiagonalConditional", "DiagonalSharp", "DiagonalRepeated", "DiagonalCommonRow", "DiagonalChiSquare", "DiagonalOrders", "DiagonalFormal", "DiagonalRule", "DiagonalWideRare", "DiagonalWideDensity")

  *Written proofs.* The extension after @exact-ranks to the wider band of Paper 8 uses its written Theorem A.1. Every numbered result here is in Lean. Displays inside the proofs, such as @comparison and @coupled, have no statement of their own.

  *Differences.* The Lean proof of @first-corr replaces the pairs of permutations by a recursion for the moments of a formal Gaussian. The one of @formal obtains the matching from the formula of Wick and the permutation from the signs of the indicators. The lower bound on the limiting probability in @wide comes from tilting and Chernoff bounds on both sides, not from integrating the density. The rank applications use the estimates in Paper 8. The bounds on quadratic forms and stable polynomials use #cited("RV") and #cited("Gur").

  *Finite checks.* The program `diagonal.py` enumerates column orbits and counts supported injections. For six vertices of degree three it finds 275,600 singular tables out of 297,200, and 7,060 out of 7,570 with loops forbidden. The rank-two counts are 200 and 10 respectively. The tests in `test_diagonal.py` compare direct enumeration with the orbit counts and check @intersections, @triple-id and equality in @upper. The tests in `test_permanent.py` compare coefficients with direct placement counts, including every possible excess through degree nine in a rank-one example. No asymptotic assertion depends on a computation.
]

#ai-disclosure()

#references()

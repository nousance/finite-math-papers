#import "../template/article.typ": *
#let release-file = release-file.with(tag: release)
#let comparison = comparison.with(tag: release)

#let rank = math.op("rank")
#let aff = math.op("aff")
#let dir = math.op("dir")
#let codim = math.op("codim")
#let spn = math.op("span")
#let cost = math.op("cost")
#let Cov = math.op("Cov")
#let Var = math.op("Var")
#let row = math.op("row")
#let col = math.op("col")
#let dist = math.op("dist")
#let question = statement.with("Question")

#show: article.with(
  title: "Low-rank symmetric 0/1 matrices: the exponential count",
  short: "Low-rank symmetric matrices",
  category: "Random matrices · Paper 11",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  version: 4,
  number-equations: true,
  keywords: ("symmetric rank", "random graphs", "rational naming", "matroid intersection", "Meshulam's theorem"),
  msc: ("15B52", "05A16", "60B20", "15A03", "11B30"),
  abstract: [
    Two families give the leading exponent for labelled graphs with real adjacency rank at most $t$. In one, every edge lies inside a set of $t$ vertices. In the other, every edge meets a set of $floor(t/2)$ vertices. We prove that the logarithm of the count in bits is $max(t^2/2,n t/2-t^2/8)+O(frac(n t,log_2 (t+2)))$ uniformly for $2≤t≤n$, also for exact rank and with a free diagonal. A strict saving for pivots at intermediate levels of the column bound separates two typical structures even where the exponents agree. Near $t/n=4/5$ a test on the rank of a large principal block gives both parts of the count to the same accuracy. With $t$ fixed across successive orders, the odds of passing this test increase by a factor $2^(t/2+O(t slash log t))$ per added vertex near the crossing. At fixed order, using a recent entropy bound, we control the switch outside a band of $O(n^(1/3) (log_2 n)^(4/3))$ ranks about the first reversal of the odds. We also treat fixed Bernoulli bias.
  ],
)

= Introduction <intro>

#opening[
  How many graphs on 100 labelled vertices have adjacency rank at most 60? Isolating 40 vertices leaves 1,770 possible edges. Alternatively, allow every edge meeting the first 30 vertices and forbid the rest. This gives 2,535 independent choices of bits. The last 70 rows are supported on just 30 columns, so the total rank is at most 60. Raise the rank bound to 90 and the first construction wins, with 4,005 free edges against 3,465. Could other graphs collectively outnumber both families on the exponential scale? We prove that the larger family already gives the leading exponent as the rank grows.
]

Write $N(n,diamond t)$ for the number of symmetric binary $n times n$ matrices of rank $diamond t$ with free diagonal, and $N_0$ for the count with zero diagonal (simple graphs). Here $diamond in {=,≤}$ and rank is over $QQ$, equivalently $RR$. Logarithms are natural unless a base is shown. Put $T_t=log_2 (t+2)$. For $k=n-t$ write
$ F_0(n,t)=t^2/2, quad F_1(n,t)=n t/2-t^2/8=3t^2/8+k t/2, $
$ F(n,t)=max(F_0(n,t),F_1(n,t)). $ <formula>

#theorem(name: "binary count", main: true)[
  Uniformly for integers $2≤t≤n$ and $diamond in {=,≤}$,
  $ log_2 N(n,diamond t)=F(n,t)+O(n t/T_t), $
  with an absolute implicit constant. The same holds for $N_0$. Thus the error is $o(n t)$ uniformly for $n≥t→infinity$. For cumulative rank the estimate $F(n,t)+o(n^2)$ also holds uniformly for $0≤t≤n$. The two positive-rank branches meet at $t=4n/5$.
] <main>

#caveats[
  The finite examples count only the two families. We give an admissible exponent $beta=1/5000$ in @qr-rectangle. The implicit constants and the size threshold remain unevaluated. A small error in the exponent can mean a large factor in the count. The bounds on transition width in @adjacent and @width-rank leave the general location and mixture at the crossing open. The strongest fair-weight width bound uses a preprint, as specified in @fixed-density.
]

For a uniform graph or a uniform symmetric binary matrix, @main gives $-log_2 pr(rk≤n-k)=min(n k-k^2/2,(n+k)^2/8)+o(n^2)$. In particular, losing a tenth of the rank costs $0.095n^2+o(n^2)$ bits. The diagonal changes the number of independent bits by $n$, absorbed by this error. @exact-lower treats ranks zero and one separately.

== How many bits specify the graph?

On 100 vertices set the rank bound at 80. In @edge-choices the second family gives up $binom(40,2)=780$ choices among vertices 41–80 and gains $40 dot 20=800$ between the first 40 and the last 20. The exact totals differ by 20 bits. The formula gives $F_0=F_1=3200$.

#include "symmetric-rank-choices.typ"

*What must we record?* Fix the exact rank $s$. Choose $s$ vertices whose principal block $U$ is nonsingular, the _pivot_. Record their labels, $U$ and the columns $Z$ of connections to the remaining vertices. Together these determine the whole matrix. Between two exterior vertices with columns $x,y$ the entry must be $x^T U^(-1)y$ by @schur. This is also a test on which columns we may record together.

Call two columns _compatible_ when that value is binary. Each new column can restrict all later choices. Only a few choices can discard nearly all the remaining candidates at once. Frequent compatibility gives two large sets of columns with a constant pairing between the sets. Their differences span spaces orthogonal under $U^(-1)$.

Group pivots by a level $j$ defined using these orthogonal spaces. It bounds the bits per column that compatible lists can carry on average, up to lower-order errors. A pair witnessing the level need not supply arbitrary lists, and a list must still pass the diagonal tests to give a completion. Here $0≤j≤s/2$, $m_s (j)=min(j,s/2-j)$ and $c>0$. Up to lower-order errors, the bounds in bits are

#align(center)[
  #table(columns: (130pt,185pt,92pt),align: (left,center,center),
    tcell[What is counted], tcell[Upper exponent], tcell[Where proved],
    [Exterior columns], [$j(n-s)$], [@sharp-lists],
    [Pivots at level $j$], [$s^2/2-j s/4-c s m_s (j)$], [@sharp-level-cost],
    [Both together], [$s^2/2+j(n-5s/4)-c s m_s (j)$], [@sharp-sum],
  )
]

*Why $4/5$?* In the linear part of the bound each step up in $j$ gains $n-s$ bits for the columns and loses $s/4$ bits for the pivot. At $n=100$, $s=80$ this is 20 for 20. At level 40 the two leading terms are $2400+800$, at level zero $3200+0$. These are terms in an upper bound. The finite constructions above use $3180$ and $3160$ free bits respectively. In general these terms balance at $s=4n/5$. The endpoints then give the same exponent, but the midpoint loses $c s^2/4$ bits. The strict saving pays for describing the two spaces with enough precision for the error in @main. What remains separates the typical structures.

*Where do we save bits on the pivot?* At a positive level each set has at least $2^j$ columns and hence at least $j$ independent differences. Fix $d$ independent directions on each side, where $d$ is the smaller of the two dimensions. Orthogonality lets us save at least $d s/4$ bits on the pivot. The extra saving is hardest near $d=s/4$. Here specifying only $floor(s/5)$ directions on each side gives a *stronger* bound (@sharp-penalty).

The spaces themselves cost bits. We replace each by a _name_ from a short list, allowing a few extra directions since each raises the pairing rank by at most one. We can charge the smaller of the dimension and the deficiency (dimension minus logarithmic size). Near $j=s/2$ orthogonality forces both deficiencies to be small. Near $j=0$ we keep the dimensions comparable, so the saving from the smaller one pays for both names.

#block(breakable: false)[
*What happens where the branches meet?* Test whether some $n-floor(t/2)$ vertices induce a block of rank at most $n/10$. For $t/n$ in a fixed neighborhood of $4/5$, the logarithmic count passing the test is $F_1(n,t)+O(n^2/T_t)$, and that failing it is $F_0(n,t)+O(n^2/T_t)$. Both estimates hold even for the less frequent outcome (@sharp-odds). Thus the change of dominance lies within $O(n slash log_2 n)$ ranks of $4n/5$.

*How fast do the counts switch?* Hold $t$ fixed and add one vertex. Near the crossing, the log count of matrices failing the test changes by only $O(t/T_t)$ bits. The count passing it gains $t/2+O(t/T_t)$ bits. So at most one integer order here can give each part a share above $2^(-t/5)$. In @adjacent we prove this by deleting and extending matrices in each part. Holding $n$ fixed, @width-rank controls the odds outside a band of $O(n^(1-beta))$ ranks at fair weights, without assuming monotonicity at each step. With the entropy estimate of #cited("Bla")[Theorem 1.5], this band narrows to $O(n^(1/3) T_n^(4/3))$ ranks about the first reversal of the odds. The location of that reversal relative to $4n/5$ is less precise. At unequal weights we can say more. For a zero diagonal and fixed $0<p<1/2$, @parity-graph gives a multiplicative estimate on the small principal rank side. Odd exact ranks there are exponentially less likely than the cumulative event.

At exact rank $t$ in this neighborhood the test separates two ways to complete a nonsingular principal block of order $t$. Typically, conditional on passing the test, there are $2^(t(n-t)/2+O(n^2/T_t))$ ways to complete the block at rank $t$. Conditional on failing, there are at most $2^(O(n^2/T_t))$. The conclusions hold for every choice of block in the sampled matrix. @sharp-structures also treats cumulative ranks and fixed Bernoulli bias. @sharp-tails-theorem shows how the cost of an unusually large minimum block rank changes with the bias.
]

== Previous work <previous>

*Dimension versus count.* Meshulam’s dimension bound #cited("Mes")[Theorem 1] already has both branches up to $O(n)$, as @meshulam explains. For even $t=2a>0$ the first dimension is at least the second exactly when $5a≥2n-1$ #cited("dSP")[Remark 1.2]. The point of @main is that all binary matrices under the rank bound together have the same leading exponent as the larger linear construction.

For general real $n times n$ matrices of rank at most $t$, Flanders’ bound #cited("Flan") on the dimension of a linear space is $n t$, as recalled by de Seguins Pazzis #cited("dSP")[preprint, Theorem 1.1]. See #cited("RB") and #cited("RF") for nonsymmetric counts. At fixed rank, Kupavskii and Weltge’s product bound #cited("KW") controls the numbers of distinct rows and columns.

*Small ranks.* For fixed $t>=2$, Akbari, Cameron and Khosrovshahi #cited("ACK")[Propositions 1–2 and Corollary 4] express $N_0 (n,=t)$ as a Stirling-number sum asymptotic to $c_t m_t^n$, where $m_t$ is the maximum number of distinct adjacency rows at rank $t$. Ghorbani #cited("Gho")[Theorem 3 and §4.2] determines the maximum for nonzero rows. Adding one for the isolates gives $m_t=2^(t/2+1)-1$ for even $t$ and $5 dot 2^((t-3)/2)-1$ for odd $t$.

For either diagonal convention merge equal rows, keeping one index per class. The corresponding columns coincide, so distinct classes remain distinct and rank is preserved. Kotlov and Lovász #cited("KL") for graphs and Haemers and Peeters #cited("HP")[Theorem 2.1] for symmetric binary matrices bound the number of classes at rank at most $t$ by $m=O(2^(t/2))$, allowing one zero row. Store the reduced matrix by its pivot rows (@rankfact) in $m t+O(m+log_2 n)$ bits, including the pivot positions. Assigning the labels costs at most $n log_2 m$ more. The resulting upper bound of $n t/2+O(n+t 2^(t/2))$ bits and @exact-lower give the leading term $n t/2$ whenever $t->infinity$ and $2^(t/2)=o(n)$. For $2<=t<=2log_2 n-2log_2 log_2 n$ they give $n t/2+O(n)$ for exact and cumulative ranks.

*Random symmetric matrices.* Costello, Tao and Vu #cited("CTV") proved nonsingularity with high probability for random symmetric bits. For symmetric matrices of fair signs, Campos, Jenssen, Michelen and Sahasrabudhe #cited("CJMS") proved exponentially small singularity probability. For independent signs on and above the diagonal, positive with fixed probability $0<p<1$, two unrefereed OpenAI manuscripts state the singularity probability $(p^2+(1-p)^2+o(1))^n$ #cited("OAI")[Theorem 1.1, $p=1/2$] #cited("OAIb")[Theorem 1.1, $p≠1/2$]. Given the first row of signs, the normalized bits in @sign-identities are independent on and above the diagonal with probabilities in ${p,1-p}$ #cited("OAIb")[§1.2].

For @pivot-nullity we adapt the principal block argument of #cited("OAI")[Lemma 2.3] and #cited("OAIb")[equation (3.1)] to a fixed diagonal and sum over all principal submatrices.

Han #cited("Han")[preprint v2, Theorems 1.1 and 1.3] bounds $pr(rank<=n-k)$ by $e^(-c' n k)$ for $1<=k<=c sqrt(n)$ with i.i.d. centred unit-variance subgaussian entries on and above the diagonal. For $G(n,p)$ with fixed $0<p<1$ the range starts at $k=C_p$, with $C_(1/2)=1$. Liang, Yu and Yu #cited("LYYS")[Theorem 1.1] give $2 e^(-c_beta n k)$ for all $1<=k<=n$. They allow independent real entries above the diagonal, each with largest atom at most $beta<1$, and an independent diagonal vector. Their example of $k$ specified zero rows costs $n k-k(k+1)/2$ bits in the fair hollow model. @main identifies the coefficient at linear corank and the switch at $k=n/5$. For $t$ comparable to $n$, its error is $o(n k)$ when $k T_n/n -> infinity$.

*Independent entries.* For i.i.d. fair signs, Hunter, Kwan, Sauermann and Sawhney #cited("HKSS")[Theorem 1.1 and the preceding discussion in §1] give the upper bound $e^(-c n k)$ for all $1<=k<=n$ and discuss the conjectural rate $(1/2+o(1))^(n k)$ for $k<n$. For i.i.d. Bernoulli bits of fixed parameter $0<p<=1/2$, Song and Wang #cited("SW")[Theorem 1.1 and Remark 1.2] obtain $(1-p+o(1))^(n k)$ for $k=o(sqrt(log n))$. With $epsilon>0$ fixed their upper bound $(1-p+epsilon)^(n k)$ holds up to $c(p,epsilon)sqrt(log n)$.

*Tools.* The quantitative rational proof and the fixed-prime proof both choose coordinates by matroid intersection. For this step we give a direct basis exchange argument in @structure. See Edmonds #cited("EdM")[Theorem (69) in the reprint] for the general theorem. Both proofs also use the polynomial Balog–Szemerédi–Gowers theorem as stated by Reiher and Schoen #cited("RSc"), Petridis’s argument #cited("Pet"), the bounded-torsion Freiman–Ruzsa theorem, and a bound on biased pairings. The finite-prime proof also uses a Fejér kernel and a two-sets inequality of Littlewood–Offord type #cited("RF"). We prove the latter directly.

For fixed density and a sufficiently large prime, @weighted also follows from approximate duality as stated by Hunter, Milojević, Sudakov and Tomon #cited("HMST")[Theorem 3.7]. The binary result of Ben-Sasson, Lovett and Ron-Zewi #cited("BLR") and the extension to general primes by Bhowmick, Dvir and Lovett #cited("BDL") assumed polynomial Freiman–Ruzsa. The bounded-torsion theorem of Gowers, Green, Manners and Tao #cited("GGMT") now supplies this input.

Doron and Goodman #cited("DG") announced rapid mixing under addition for spread sets in $FF_2^n$. Blackthorn #cited("Bla")[#link("https://hexagonmath.org/pdf/2612.03597v1")[§1.3]] credits them with using quotient entropies and dense cosets to control bias by mixing. The December preprint of Doron and Goodman #cited("DGLE")[Corollary 7.66 and §8] proves collision growth for finite abelian groups of bounded exponent and applies mixing to approximate duality. Blackthorn’s Theorems 1.2 and 1.5 sharpen the two-sets and mixing bounds, as explained after @weighted and @qr-character. We use Blackthorn’s Theorem 1.5 in @marked-rectangle. Tracking the same rows across successive digits and charging parity failures to the increase in marked density give a loss of $O(sqrt(s) log_2 s)$ bits per side at fixed density. Published inputs suffice for a positive exponent. For the numerical choice in @qr-rectangle we use the covering bound of Liao #cited("Liao")[Theorem 2]. Our improvement in the counting error comes from the choice of levels and names.

*Naming.* The low-height cover of #cited("OAI") also gives quantitative universal naming. At the same loss in subset size, our catalogue uses fewer bits and allows more excess dimension (@name-comparison). It has logarithmic size $O(s^2 omega_s)$ with $omega_s=sqrt(frac(log_2 (2 T_s),T_s))$. For the sharper counting error, one list bound charges the smaller of dimension and deficiency.

We make no priority claim for the probability estimates, the structural results or the cost of retaining every point in @thm-C.

== Outline

Read @exact-lower for the constructions and @pivots for the reduction. At fair weights put $b=2$, so logarithmic weights count bits. The upper bound needs two estimates, stated together in @qr-count. Here is how the proofs fit together.

#align(center)[
  #set par(justify: false)
  #table(columns: (120pt, 288pt),align: (left,left),
    tcell[What to bound], tcell[Steps in the proof],
    [Pairs of possible columns], [Growth of sums in @mixing and the digit argument in @exact-rectangles give @qr-rectangle. This turns many compatible pairs into two orthogonal direction spaces.],
    [All outside columns], [Use @qr-rectangle and @qr-peeling to find pairs with comparable dimensions. @sharp-lists bounds the lists at level $j$.],
    [The pivot], [For fixed spaces use @thm-G and @sharp-penalty. @weighted-incidence bounds the choices left in the encoding. @sharp-deficiency pays for specifying the spaces.],
    [The full matrix], [@sharp-level-cost finishes the pivot estimate. Combine it with @sharp-lists in @sharp-sum and maximize at the two endpoints.],
  )
]

The proof of @main ends in @qr-levels, with the #link(<rational-order>)[order of the parameter choices] collected there. @biased-section supplies probability bounds. To see why the two endpoints give different typical matrices, follow @sharp-structures and @sharp-odds through @sharp-bases to the principal block argument in @block-proof. @branch-saving and @sharp-tails quantify departures from those structures.

Three further questions can be read separately. @alphabet-section and @grid-proof change the alphabet. @naming asks how much it costs to cover every cube point and when a rational name works modulo many primes. @mod-counting, @route and @deduction count with borders modulo one sufficiently large prime fixed in advance, allowing the pivot to become singular. For fair bits this also gives the leading term of @main with error $o(n t)$, without a rate.

// ---------------------------------------------------------------- 2
= Lower bound and the link with linear spaces <lower-section>

#proposition(name: "lower bound")[
  $log_2 N(n, <= t) >= log_2 N_0 (n, <= t) >= max(t^2 slash 2, 3 t^2 slash 8 + k t slash 2) - O(n)$.
] <lower>

#proof[
  _A free principal block._ Take all graphs on a fixed set of $t$ vertices, with the other $n - t$ vertices isolated. Their adjacency matrices have rank at most $t$, and there are $2^(binom(t, 2)) = 2^(t^2 slash 2 - O(n))$ of them.

  _Zero block._ Let $a = floor(t slash 2)$. Take all graphs in which the last $n - a$ vertices form an independent set, with arbitrary edges at the first $a$ vertices. The last $n - a$ rows of the adjacency matrix vanish outside the first $a$ columns, so they span at most $a$ dimensions, and the rank is at most $2a <= t$. There are $2^(binom(a, 2) + a(n - a))$ such graphs, and $binom(a,2) + a(n-a) = n t slash 2 - t^2 slash 8 + O(n) = 3 t^2 slash 8 + k t slash 2 + O(n)$.

  Both families have zero diagonal, so they bound $N_0$ and hence $N$.
]

We use Meshulam’s bound #cited("Mes")[Theorem 1] over $RR$. De Seguins Pazzis #cited("dSP")[preprint, Theorem 1.2, pp. 3–4] credits Loewy and Radwan #cited("LR") with the classification of the equality cases for $0<t<n$.

#proposition(name: "linear spaces of bounded rank")[
  For $0≤2a≤n$, a linear space of real symmetric $n times n$ matrices whose members all have rank at most $2a$ has dimension at most $max(binom(2a+1, 2), binom(a+1,2) + a(n-a))$. The two standard constructions are all matrices supported on a $2a times 2a$ principal block and all matrices vanishing on an $(n-a) times (n-a)$ principal block. They have the two displayed dimensions, respectively, and the larger attains the bound.
] <meshulam>

With $t = 2a$ the two terms are $t^2 slash 2 + O(t)$ and $t n slash 2 - t^2 slash 8 + O(t) = 3 t^2 slash 8 + k t slash 2 + O(t)$, as in @formula. They coincide at $5a=2n-1$ #cited("dSP")[Remark 1.2]. For $2≤2a<n$, de Seguins Pazzis #cited("dSPL")[Theorem 1.3] also proves that above a second dimension threshold every such linear space is contained, up to congruence, in one of these two spaces. Congruence need not preserve binary entries. The graphs in @lower give binary points of the two standard spaces. Could one cover the whole rank class by few such spaces?

#lemma(name: "linear containers")[
  Let $cal(L)$ be a family of affine subspaces of real symmetric $n times n$ matrices, and suppose every symmetric 0/1 matrix of rank at most $t$ lies in a member of $cal(L)$. Then $log_2 N(n, <= t) <= log_2 |cal(L)| + max_(L in cal(L)) dim L$. If the members of $cal(L)$ consist of matrices of rank at most $t'$, the last term is at most Meshulam's bound for rank $t'$ #cited("dSP")[Theorems 1.2, 1.4].
] <containers>

#proof[
  An affine subspace of dimension $f$ projects injectively onto some $f$ coordinates, so it contains at most $2^f$ points with 0/1 coordinates. For $t' < n$ apply #cited("dSP")[Theorem 1.4]. At $t' = n$ the ambient dimension gives the bound.
]

The all-matrix covering question remains open (@q-containers). In the low-rank phase, @block-section gives such containers for almost all matrices. The count itself does not require a covering theorem.

== Exact ranks and the scale of the lower error <exact-lower-section>

It is enough to construct hollow matrices. They also count in the free-diagonal model. At even rank the two constructions need different invertibility tests. At odd rank a small extra block takes care of parity.

#proposition(name: "exact-rank lower bounds")[
  For every $2 <= t <= n$,
  $ F(n,t)-C_0 n <= log_2 N_0 (n,=t) <= log_2 N(n,=t) $
for an absolute constant $C_0$. Both models have exactly one matrix of rank zero. Hollow rank one is impossible, while $N(n,=1)=2^n-1$.
] <exact-lower>

#proof[
  First let $t=2a$. Starting with the empty matrix, extend an invertible hollow matrix over $FF_2$ by two vertices. Choose all their edges to the old vertices freely. The inverse of an invertible alternating matrix is alternating: writing $x=U y$ gives $x^T U^(-1)x=y^T U y=0$. The two-by-two Schur complement therefore has zero diagonal, and exactly one choice of the final edge makes its off-diagonal entry one. Induction supplies $2^(binom(t,2)-t/2)$ hollow matrices invertible over $FF_2$, hence over $QQ$. Pad them with isolated vertices to obtain the first exponent $t^2/2-O(n)$.

  For the second exponent take $mat(A,B;B^T,0)$, where $A$ is an arbitrary hollow symmetric matrix of order $a$ and $B$ is $a times(n-a)$ with full row rank modulo two. The equation $B^T x=0$ forces $x=0$ over $QQ$, so the full kernel has dimension $n-2a$. The number of choices of $B$ is $product_(j=0)^(a-1)(2^(n-a)-2^j)$, at least a fixed positive fraction of $2^(a(n-a))$, since $n-a>=a$ and $product_(ell>=1)(1-2^(-ell))>0$. Thus the logarithmic count is $binom(a,2)+a(n-a)+O(1)=n t/2-t^2/8-O(n)$.

  For odd $t>=3$, use either even-rank construction with parameters $(n-3,t-3)$ and add an isolated triangle. Its determinant is two, so its rational rank is three. Each branch of $F$ changes by at most $3n$ in this step. For $t=3$ the even part is the zero matrix of order $n-3$. Finally, a nonzero hollow matrix has a nonsingular principal two-by-two block, so cannot have rank one. A free-diagonal binary rank-one matrix has a diagonal one; its corresponding column $v$ determines it as $v v^T$. The nonzero binary columns give exactly $2^n-1$ possibilities.
]

// ---------------------------------------------------------------- 3

= Pivots and the cost of completions <pivots>

== Pivots

#lemma(name: "rank factorisation")[
  Let $B$ be a matrix over a field, $I$ a set of rows spanning its row space and $J$ a set of columns spanning its column space, with $|I| = |J| = rank B$. Then $Pi = B[I, J]$ is invertible and $B = B[:, J] thin Pi^(-1) B[I, :]$.
] <rankfact>

#proof[
  Write $B = X B[I, :]$ and $B = B[:, J] Y$. Then $B[I, :] = B[I, J] Y$, so $B = X B[I, J] Y$ and $rank B[I, J] >= rank B = |I|$. Restricting $B = X B[I, :]$ to the columns $J$ gives $B[:, J] = X Pi$, so $X = B[:, J] Pi^(-1)$.
]

In a symmetric matrix $M$ of rank $s$ over any field, choose $s$ rows $I$ forming a basis. The same indices give a column basis. Thus @rankfact makes $U=M[I,I]$ invertible and gives $M=M[:,I]U^(-1)M[I,:]$. After a simultaneous permutation,
$ M = mat(U, Z; Z^T, Z^T U^(-1) Z), quad Z = (z_1, dots, z_R), quad R = n - s. $ <schur>
Call $U$ the _pivot_. For graphs, Akbari, Cameron and Khosrovshahi #cited("ACK")[equation (1) and algorithm, pp. 4–6] already use this factorization with $Z=U X$, testing the diagonal and pairwise entries of $X^T U X$ to enumerate reduced graphs. We count ordered completions with repetitions and group pivots by the number of choices they leave.

Call $x,y in {0,1}^s$ _compatible_ if $x^T U^(-1)y in {0,1}$ over $QQ$. Let $T(U,R)$ count ordered lists of $R$ cube points with $z_i,z_j$ compatible whenever $i<j$. We drop the diagonal tests for an upper bound. Since $I,U,Z$ determine $M$ when the remaining indices are taken in increasing order,
$ N(n, "rank" = s) <= binom(n, s) sum_U T(U, n - s), $ <pivot-sum>
the sum over symmetric 0/1 matrices $U$ of size $s$ invertible over $QQ$, with free diagonal. The same bound holds for $N_0$, a subset.

#note[*Rank two.* In a hollow matrix choose an edge as pivot, so $U=U^(-1)=mat(0,1;1,0)$. A new column $(x,y)^T$ satisfies $2x y=0$ by the diagonal test. The choices $00,10,01$ are pairwise compatible, giving $3^(n-2)$ completions. The graph is complete bipartite on its nonisolated vertices, and every such graph with an edge has rank two. Assign each vertex to one of two nonempty sides or to the isolates and divide by two for exchanging sides. Thus $N_0 (n,=2)=(3^n-2^(n+1)+1)/2$. The slope at rank two is $log_2 3$. The relative error in @main vanishes for growing rank.]

== Counting and weighting the same choices <binary-weights>

We prove the upper bound for the ordinary count and for biased probabilities together. Fix $0<p<1$ and let
$ q=max(p,1-p), quad b=1/q, quad w(0)=(1-p)/q, quad w(1)=p/q. $
Every weight is at most one and the two weights sum to $b$. Let $W$ denote the sum of product weights on a family, counting labels when present. For a symmetric matrix use only the strict upper entries. For fair bits $b=2$ and $W$ is cardinality. Write $L(x)=log_b x$, taking $L(0)=-infinity$. In weighted counts we measure logarithms of weights and list sizes in base $b$ unless a base is shown. Constants for these weights may depend on $p$.

Let $A$ have independent Bernoulli $p$ entries above the diagonal, reflected symmetrically. Take the diagonal either zero or independently Bernoulli $p$. With $M=binom(n,2)$, the probability of an event $cal(E)$ is $q^M W(cal(E))$ for a zero diagonal and at most this quantity for a free diagonal, where each allowed diagonal counts once.

If binary words lie in an affine space of dimension $d$ over any field, their total weight is at most $b^d$. Indeed, project injectively to $d$ coordinates, discard all other factors (at most one), and sum over the entire projected cube. This remains valid when a nonempty set has total weight less than one.

== Counting by level <levels>

Charging $s/2$ bits per column and $s^2/2$ per pivot would give a leading term of $n s/2$. This exceeds $F(n,s)$ by $min((n-s)s/2,s^2/8)$. In the zero-block construction at even rank $s$ every invertible principal $s$-block includes all $s/2$ vertices outside the independent set. Its remaining principal half vanishes, saving $s^2/8$ bits. The level below measures how much of this saving to expect.

Think of $j_p (U)$ as the common supply of bits per column in two large sets. The inverse of $U$ must pair their difference spaces to zero. We want the dimensions within a factor two, so the saving from the smaller space can pay for naming both. We also require the points to resist concentration in lower-dimensional flats. We quantify this last requirement in @qr-intrinsic and define the level in @sharp-levels. For the deduction of @main only the next two bounds matter.

#theorem(name: "pivots and their compatible lists")[
  For all sufficiently large $s$ one can assign each rationally invertible symmetric binary pivot $U$ of order $s$ an integer level $j=j_p (U)$ in $[0,s/2]$ such that
  + for every $R≥0$ the total weight of compatible lists of $R$ columns has logarithm at most
    $ R j+O((s+R)s/T_s), $
  + the total weight of pivots at any level $j$ has logarithm at most
    $ s^2/2-j s/4-c_1 s m_s (j)+O(s^2/T_s), quad m_s (j)=min(j,s/2-j), $
    with $c_1=1/100$. This second bound holds also if we use the fair level $j_(1/2)(U)$ and keep the weights at $p$.
] <qr-count>

#proof(of: [@main assuming @qr-count])[
  Put $R=n-s$ and use $j=j_p (U)$ in both bounds. A completion in @schur has weight at most the pivot weight times the list weight, since every determined entry has weight at most one. The index choices in @pivot-sum cost $O(n)$ in the logarithm. Thus the weight of rank-$s$ matrices having a pivot at level $j$ has logarithm at most
  $ s^2/2+j(n-5s/4)-c_1 s m_s (j)+O(n s/T_s). $ <sharp-sum>
  This bounds even the sum over all such pivot positions. At $j=0$ the first two terms give $F_0(n,s)$, all the bits in the pivot. At $j=s/2$ they give $F_1(n,s)$, with $(n-s)s/2$ bits outside. Linear interpolation bounds them by $F(n,s)$. For bounded $s$ the pivot and its rows cost $O(n)$ directly. Both $F(n,s)$ and $s/T_s$ increase with $s$. Summing over levels and ranks therefore gives
  $ W(rk A≤t)≤b^(F(n,t)+O_p (n t/T_t)). $ <binary-weight-bound>

  At $p=1/2$ this is the upper bound in @main for both rank relations, and @exact-lower gives the reverse bound. Since $t/T_t≤n/T_n$ the error is uniformly $o(n^2)$. Ranks zero and one are covered by @exact-lower.
]

Return to $U$ and $Z$ in @edge-choices. Many choices for $Z$ impose restrictions on $U$. How many bits can we omit from $U$? First we answer for two prescribed spaces. Then we find such spaces and count their possible descriptions.

// ---------------------------------------------------------------- 4

= Encoding a pivot with two fixed borders <counting>

Suppose $U$ is invertible and its inverse pairs two fixed $d$-spaces with rank at most $r$. Bordering $U$ by bases of these spaces gives a matrix of rank at most $s+r$ by Schur complementation. We show how to save $d s/4$ bits on $U$ and a further $frac(s m_s (d),50)$ in @sharp-penalty, allowing $r s/2$ for residual rank. The only further input will be a bound on lists of binary words subject to pairwise tests. We prove this bound over $QQ$ in @qr-pivot.

Work over any field $FF$. Let $s >= 1$, $0 <= d <= s slash 2$, and let $Lambda_1, Lambda_2 in FF^(s times d)$ have rank $d$. For a symmetric $s times s$ matrix $U$ with entries in ${0,1}$ (free diagonal) put
$ B = B(U) = mat(U, Lambda_2; Lambda_1^T, 0) in FF^((s+d) times (s+d)), quad kappa = kappa(U) = s + d - rank_FF B. $ <bordered>
The last $d$ rows are the _border rows_ $beta_1$, the last $d$ columns the _border columns_ $beta_2$. For a matrix $X$ and index sets $I, J$, $X[I, J]$ is the submatrix and $X[I] = X[I, :]$.

== The structure lemma

To preserve the rank in @bordered, which $kappa$ rows and $kappa$ columns can we omit? We want their indices to coincide so that symmetry lets us describe each omitted row and column together. The two kernels tell us which omissions are possible.

_Kernels._ The left kernel of $B$ consists of $(v,mu) in FF^s times FF^d$ with $v^T U+mu^T Lambda_1^T=0$ and $v^T Lambda_2=0$. Since $Lambda_1$ has rank $d$, $v=0$ forces $mu=0$. The projection onto $v$ is therefore injective with image
$ L_2 = { v in FF^s : v^T Lambda_2 = 0, thick v^T U in row(Lambda_1^T) }, quad dim L_2 = kappa. $
In the same way the right kernel projects injectively onto $L_1 = { w : Lambda_1^T w = 0, thick U w in col Lambda_2 }$, of dimension $kappa$. A block matrix $mat(X, Y; Z, 0)$ has rank at least $rank Y + rank Z$, so $rank B >= 2d$ and $0 <= kappa <= s - d$. If $U$ is invertible then $rank B >= s$ and $kappa <= d$.

_Coordinate choices._ For $i=1,2$, let $M_i$ be the matroid on $[s]$ of coordinate functionals restricted to $L_i$. Thus $X$ is independent if $L_i -> FF^X$ is onto. A basis of $M_2$ gives rows we can omit and one of $M_1$ gives columns.

In the next lemma $T''$ consists of indices omitted on both sides. Each basis still needs $delta$ indices. The point of the partition $A,A^c$ is that the extra rows $Delta_2$ can be recovered using only the remaining rows on their side and the border. The extra columns $Delta_1$ obey the complementary restriction. This will save the whole block between the two sets.

#lemma(name: "structure lemma")[
  Let $kappa - delta$ be the largest size of a common independent set of $M_1$ and $M_2$. There are $A subset.eq [s]$, $T'' subset.eq [s]$, $Delta_2 subset.eq A without T''$ and $Delta_1 subset.eq A^c without T''$ with $|T''| = kappa - delta$ and $|Delta_1| = |Delta_2| = delta$ such that, writing
  $ T_i = T'' union Delta_i, quad A^circle.small = A without T_2, quad A^(c circle.small) = A^c without T_1, \
    G_0 = A^circle.small union A^(c circle.small), quad G_1 = G_0 union Delta_1 = [s] without T_2, quad G_2 = G_0 union Delta_2 = [s] without T_1, $
  + $T_2$ is a basis of $M_2$, $T_1$ is a basis of $M_1$, and $|G_0| = s - kappa - delta >= 0$;
  + for $c in Delta_2$ there are $alpha_c in FF^(A^circle.small)$ and $beta_c in FF^d$ with $U[c] = alpha_c^T U[A^circle.small] + beta_c^T Lambda_1^T$ and $Lambda_2[c] = alpha_c^T Lambda_2[A^circle.small]$;
  + for $c' in Delta_1$ there are $alpha'_(c') in FF^(A^(c circle.small))$ and $beta'_(c') in FF^d$ with $U[:, c'] = U[:, A^(c circle.small)] alpha'_(c') + Lambda_2 beta'_(c')$ and $Lambda_1[c'] = alpha'^T_(c') Lambda_1[A^(c circle.small)]$;
  + $Pi = B[G_1 union beta_1, G_2 union beta_2]$ is invertible of size $s + d - kappa = rank B$, and $B = B[:, G_2 union beta_2] thin Pi^(-1) B[G_1 union beta_1, :]$.
] <structure>

#proof[
  Take a largest common independent set $T''$ and extend it to bases $T_i$ of $M_i$. Their intersection equals $T''$ by maximality. The differences $Delta_i=T_i without T''$ therefore have size $delta$ each and leave $s-kappa-delta$ indices outside both bases, giving (1).

  For $c in T_i$ let $v_(i,c) in L_i$ have entry one at $c$ and zero at the other indices of $T_i$. Such a vector exists and is unique since $T_i$ is a basis. For $x$ outside $T_i$, the entry $v_(i,c)[x]$ is the coefficient of coordinate $c$ when coordinate $x$ is expanded in the basis. If this entry is nonzero we can exchange $c$ for $x$.

  Consider only exchanges removing an index in $Delta_i$. Neither basis can take an index from the opposite difference. Nor can both bases take the same outside index. In either case the new bases would have all of $T''$ and one more index in common.

  Take $A$ to consist of $Delta_2$ and all outside indices that the second basis can take in this way. For $c in Delta_2$ we have $supp v_(2,c) subset.eq {c} union A^circle.small$. Lift this vector to $(v_(2,c),mu_c)$ in the left kernel of $B$. Solving for row $c$ gives (2) with $alpha_c=-v_(2,c)[A^circle.small]$ and $beta_c=-mu_c$. For $c' in Delta_1$ the exchanges give $supp v_(1,c') subset.eq {c'} union A^(c circle.small)$. The right kernel now gives (3).

  For every $c in T_2$ the vector $v_(2,c)$ shows that row $c$ of $B$ is a combination of the rows $[s] without T_2 = G_1$ and the border rows. So the rows $G_1 union beta_1$ span the row space, and there are $s - kappa + d = rank B$ of them. Likewise the columns $G_2 union beta_2$ span the column space. @rankfact gives (4).
]

The recoveries used only the kernels of $B$, so they also apply when $kappa>d$.

== Encoding the pivot

A _label for the entire pivot_ is $lambda = (A, T'', Delta_1, Delta_2)$ with $T'', Delta_1, Delta_2$ pairwise disjoint, $Delta_2 subset.eq A$, $Delta_1 subset.eq A^c$ and $|Delta_1| = |Delta_2| =: delta$. Each index lies in one of six classes ($A inter T''$, $A^c inter T''$, $Delta_2$, $Delta_1$, and the rest of $A$ or of $A^c$), so there are at most $6^s$ labels. For a label put $kappa = |T''| + delta$, define $T_i, A^circle.small, A^(c circle.small), G_0, G_1, G_2$ as in @structure, and put $g_0 = |G_0| = s - kappa - delta$, $R = kappa - delta$, $p_0 = s - kappa + d$ and
$ e = e(lambda) = rank Lambda_1[A^circle.small] + rank Lambda_2[A^(c circle.small)] <= min(2d, g_0). $
Let $cal(U)(lambda)$ be the set of symmetric 0/1 matrices $U$ with $kappa(U) = kappa$ for which (2), (3) and (4) of @structure hold with this label. By @structure every $U$ lies in some $cal(U)(lambda)$, and the parameters satisfy $0 <= delta <= kappa <= s - d$ and $delta <= s - kappa$.

With both borders and $lambda$ fixed, first recover the principal block of $U$ outside $T''$. This determines $Pi$ and the affine maps below. The $R=|T''|$ words $x_c in {0,1}^(g_0)$, one per $c in T''$, describe the rest of $U$. The test on two words is
$ y_c (x_c)^T Pi^(-1) z_(c') (x_(c')) in {0,1}, $
with $y_c,z_c$ injective affine maps into $FF^(p_0)$. We use only the tests from earlier to later indices in a fixed order.

#theorem(name: "encoding")[
  Fix a label $lambda$ with $cal(U)(lambda)!=emptyset$. Suppose that for each first block arising from this family, the number of lists of $R$ words passing these tests is at most $2^(R p_0/2+E_0)$. Then
  $ log_2 |cal(U)(lambda)| <= s^2/2-S+g_0/2+delta+E_0, $
  $ 2 S = kappa(s-d)+delta(s-kappa+d-delta-2e). $ <S-formula>
] <thm-G>

#proof[
  First recover the submatrix $Pi$ of @structure. The remaining choices will form the list in the statement. Fix $U in cal(U)(lambda)$.

  (i) _Common indices retained._ Store the symmetric block $U[G_0,G_0]$ in $g_0 (g_0+1)/2$ bits.

  (ii-a) _Rows omitted on one side._ For $c in Delta_2$, (2) gives $U[c,G_0]=alpha_c^T U[A^circle.small,G_0]+beta_c^T Lambda_1[G_0]^T$ with $alpha_c^T Lambda_2[A^circle.small]=Lambda_2[c]$. The constraint on $alpha_c$ leaves $|A^circle.small|-rank Lambda_2[A^circle.small]$ dimensions. The $beta_c$ term adds at most $rank Lambda_1[G_0]$. Thus (i) and $lambda$ fix an affine space of dimension at most $f_2:=|A^circle.small|-rank Lambda_2[A^circle.small]+rank Lambda_1[G_0]$ containing the row. Projection onto independent coordinates leaves at most $2^(f_2)$ binary possibilities.

  (ii-b) _Columns omitted on one side._ For $c' in Delta_1$, by (3) in the same way $U[G_0, c']$ has at most $2^(f_1)$ values, $f_1 := |A^(c circle.small)| - rank Lambda_1[A^(c circle.small)] + rank Lambda_2[G_0]$. Since $rank Lambda_i [G_0] <= rank Lambda_i [A^circle.small] + rank Lambda_i [A^(c circle.small)]$, $f_1 + f_2 <= g_0 + e$.

  (ii-c) Store the two symmetric blocks $U[Delta_2,Delta_2]$ and $U[Delta_1,Delta_1]$ in $delta(delta+1)$ bits.

  (ii-d) _Recover the cross block for free._ Order the basis rows and columns as
  $
    R_0=(G_0,Delta_1,beta_1), quad C_0=(G_0,Delta_2,beta_2).
  $
  The only unknown block in $Pi=B[R_0,C_0]$ is between $Delta_1$ and $Delta_2$. Consider the two coefficient matrices
  $
    P_2=B[Delta_2,C_0]Pi^(-1), quad P_1=Pi^(-1)B[R_0,Delta_1].
  $
  Both can be found before that block is known. By @structure(2), $P_2$ uses only the rows $A^circle.small union beta_1$ of $Pi$. These rows are known and independent, so expressing the known $B[Delta_2,C_0]$ in them fixes $P_2$. Likewise @structure(3) uses only the known independent columns $A^(c circle.small) union beta_2$ to express $B[R_0,Delta_1]$, fixing $P_1$. Now $U[Delta_2,Delta_1]=P_2 B[R_0,Delta_1]$ by @structure(4). Transpose to complete $Pi$.

  (iii) _Indices omitted on both sides._ For $i in T''$ record $x=x_i=U[G_0,i]$ and put $lambda_j=Lambda_j [i,:]^T$. The two basis restrictions are
  $
    y_i (x)=B[i,C_0]^T=vec(x,P_2 vec(x,0,lambda_1),lambda_2), quad
    z_i (x)=B[R_0,i]=vec(x,P_1^T vec(x,0,lambda_2),lambda_1).
  $ <qr-affine-maps>
  Indeed $P_2$ recovers $U[Delta_2,i]$ from the basis rows, ignoring the $delta$ entries on $Delta_1$, here filled with zeros. Similarly $P_1$ recovers $U[i,Delta_1]$ from the basis columns, ignoring $Delta_2$. Symmetry gives the reversed entries. Both affine maps copy $x$ into their first $g_0$ coordinates, so are injective. Their augmented matrices ($[A thin c]$ for $x ↦ A x+c$) have rank at least $g_0$.

  This recovers all entries joining $T''$ to its complement. Finally @structure(4) gives $U[i,j]=y_i (x_i)^T Pi^(-1) z_j (x_j)$ for $i,j in T''$. Thus the recorded data determine $U$, and the list passes the required tests even though we ignore its diagonal and reverse tests. For $R=0$ use the single empty list.

  _Count._ The first blocks cost at most $g_0 (g_0+1)/2+delta(g_0+e)+delta(delta+1)$ bits. Add $R p_0/2+E_0$ for the list. The quadratic part is
  $ E = underbrace(g_0^2/2+delta(g_0+e)+delta^2, "first block")+underbrace(frac((kappa-delta)(s-kappa+d),2), "words"). $
  Since $g_0+delta=s-kappa$, we get
  $ 2E=(s-kappa)^2+delta^2+2delta e+(kappa-delta)(s-kappa+d)=s^2-2S. $
]

The same calculation bounds product weights. In (i)–(ii-c) and the words of (iii) we charge disjoint upper entries, reversing by symmetry where needed. Determined entries cost nothing since their weights are at most one. By @binary-weights the affine spaces in (ii-a,b) cost at most $f_2,f_1$ in base $b$. Thus if the logarithmic list weight is at most $R p_0/2+E_0$, the total logarithmic weight at this label is at most
$ s^2/2-S+E_0+O_p (s), $
allowing for all diagonals.

== The scalar inequality

#lemma(name: "scalar inequality")[
  Let $s, d, kappa, delta, e$ be real numbers with $0 <= d <= s slash 2$, $0 <= kappa <= s - d$, $0 <= delta <= min(kappa, s - kappa)$ and $0 <= e <= min(2d, s - kappa - delta)$. Then
  $ 2S := kappa(s - d) + delta(s - kappa + d - delta - 2e) >= d s slash 2 - s dot max(d - kappa, 0). $
  In particular $2S >= d s slash 2$ whenever $kappa >= d$, and $2S >= d s slash 2 - r s$ whenever $r >= 0$ and $kappa >= d - r$.
] <scalar>

#proof[
  Take $r≥max(d-kappa,0)$ and put $h=kappa+r$, $g=s-kappa-delta$. For $d≤s/4$ write $2S=(kappa-delta)(s-d)+delta(s+g-2e)$. The smaller coefficient $c=min(s-d,s+g-2e)$ satisfies $s≥c≥s-2d≥2d$ since $e≤min(g,2d)$. Thus, using $delta≤kappa$, $h≥d$ and $g≥s-2h$,
  $ 2S+r s≥h c≥d(c+2(h-d))≥d min(s-d,2s-6d)≥d s/2. $

  For $d≥s/4$ put $y=s/2-d$ and use $e≤g$. Completing the square gives
  $
    2S &≥d(s-d)+delta(delta-2y)+(kappa-d)(s-d+delta) \
       &≥d s/2+(d-y)y-r s.
  $
  Indeed if $kappa<d$ then $delta≤d$, and $d-y≥0$ in this range.
]

The restriction $delta<=kappa$ matters. For $0<d<s/4$ set $kappa=d$, $delta=s-3d>kappa$ and $e=2d$. All the other bounds hold but $2S-d s/2=d(4d-s)/2<0$.

Take $kappa=d$. Then $2S=d min(s-d,2s-6d)$ for $(delta,e)=(0,0)$ if $d≤s/5$ and $(d,2d)$ if $s/5<d≤s/4$. For $d≥s/4$, $(delta,e)=(y,s/2)$ gives $2S=d s/2+(d-y)y$. Thus @scalar is tight at $d=s/2$ (any allowed $e$) and $d=s/4$. In @sharp-penalty we bypass the latter case by shortening the borders. For $kappa>d$ (possible only when $U$ is singular over $FF$) we need no allowance in $r$.

Combining @thm-G and @scalar, a uniform list error $E_0$ costs just $E_0+O(s)$ beyond $s^2/2-d s/4+r s/2$ for all pivots of bordered rank at most $s+r$. This includes the $6^s$ labels and uses $kappa>=d-r$. For the rational count we will prove $E_0=O(s^2/T_s)$ for bases with controlled minors as in @qr-pivot-section.

#remark[
  Over $QQ$, consider the coordinate subspace on the last $s/2$ indices for even $s$. Every invertible symmetric pivot with a zero first principal half and an invertible cross block has inverse zero on the last half, by solving the block equations. The cross block can be any binary matrix invertible modulo two, a positive fraction by the product in @exact-lower, and the other diagonal block is unrestricted. This gives $2^(3s^2/8+O(s))$ choices. Thus at $d=s/2$ the leading saving $d s/4$ cannot be increased.
]

== A strict saving for two prescribed borders <sharp-borders>

A bordered matrix contains the matrices formed with shorter borders as submatrices. Thus we can use @S-formula at a more favorable length, even if the pivot is singular. This choice depends only on $s,d$.

#lemma(name: "strict saving in the interior")[
  In @bordered over any field suppose $rank B≤s+r$, $r≥0$. Keep the first $a$ columns of each border, where $a=floor(s/5)$ if $s/5<d<3s/10$ and $a=d$ otherwise. For every realized label of the resulting encoding,
  $
     S≥d s/4-r s/2+frac(s m_s (d),50)-s/2.
  $
  With a uniform list error $E_0$ as in @thm-G, the total logarithmic count is therefore at most
  $ s^2/2-d s/4+r s/2-frac(s m_s (d),50)+E_0+O(s), $
  also for the weighted version in base $b$ with the corresponding list error and $O_p (s)$.
] <sharp-penalty>

#proof[
  When $a=d$, the proof of @scalar gives, with $y=s/2-d$,
  $
    2S+r s-d s/2≥cases(
      d y &"if" d≤s/5,
      (d-y)y &"if" d≥3s/10
    )≥frac(s m_s (d),10).
  $

  In the remaining interval shorten both borders to $a=floor(s/5)$. They stay independent and the bordered rank stays at most $s+r$. By the first bound at length $a$,
  $
    S+r s/2≥a(s-a)/2≥2s^2/25-s/2≥d s/4+frac(s m_s (d),50)-s/2,
  $
  since $d≤3s/10$ and $m_s (d)≤s/4$.

  Apply @thm-G at the chosen length and sum over the $6^s$ labels. There is no cost for choosing subspaces.
]

// ---------------------------------------------------------------- 5

= Spread laws and growth of sums <mixing>

The list tests in @thm-G lead to a pairing with a frequent value. Over $FF_p$, frequency above $1/p$ biases some nontrivial character $e_p (a z)$, where $e_p (z)=exp(2 pi i z slash p)$. We show that on spread sets such bias forces low rank. @exact-rectangles will handle smaller frequencies.

== Spread sets and laws

A law $mu$ on a finite $FF_p$-space is _$K$-spread_ ($K≥1$) if each affine subspace of codimension $c$ in the affine span of its support has mass at most $2^(-c/K)$. We apply this definition to the image law of a uniform point of a finite nonempty labelled set. For $Y subset.eq ZZ^t$ reduced modulo $p$, write $D_(Y,p)=spn_(FF_p)(Y-Y)$ for its direction and $d_(Y,p)$ for the dimension. If $Y subset.eq {0,1}^t$ then $|Y|≤2^(d_(Y,p))$ by coordinate projection.

#block(breakable: false)[
  #lemma(name: "peeling")[
    Let $I$ be a finite nonempty set, $K>=1$ and $P$ a finite set of primes. For $p in P$ label $I$ by a map $ell_p$ into a finite abelian $p$-group $V_p$. For nonempty $J subset.eq I$ let $H_p (J)$ be the subgroup generated by differences of its labels and put $a_p (J)=log_p |H_p (J)|$.

    There is a nonempty $I' subset.eq I$ with
    $ log_2 frac(|I|,|I'|) <= sum_(p in P) frac(a_p (I)-a_p (I'),K) <= sum_(p in P) frac(log_p |V_p|, K) $
    such that, for each $p$, the labels translated into $H=H_p (I')$ are $K$-spread in $H slash p H$. For $V_p=FF_p^(r_p)$ this says simply that $I'$ is $K$-spread for every $p$, with $a_p (J)=dim aff ell_p (J)$ and loss at most $sum_p r_p slash K$.
  ] <peeling>
]

#proof[
  Starting with $J=I$, subtract a current label so the images span $H_p (J) slash p H_p (J)$ affinely. At any prime where spread fails, restrict to a violating flat of codimension $j$. This costs fewer than $j/K$ bits and confines differences to a subgroup of index $p^j$. Recompute the subgroups. The integer $sum_p a_p (J)$ drops by at least $j$, proving termination and the bound.
]

== Collision growth

Write $m X$ for a sum of $m$ independent copies. The collision entropy $H_2(mu)=-log_2 norm(mu)_2^2$ uses counting measure. It is minus the base-two logarithm of the coincidence probability of two independent draws and cannot decrease under convolution with a law, by $norm(f*g)_2≤norm(f)_1 norm(g)_2$. Put $E(A)=norm(1_A*1_A)_2^2$. We use the following bounds.

- *Polynomial Balog–Szemerédi–Gowers* #cited("RSc")[Theorems 1.1 and 1.2]. There are absolute constants $0<c_"BSG"≤1≤C_"BSG"$ such that if $R≥1$ and a finite nonempty subset $A$ of an abelian group has $E(A) >= |A|^3 slash R$, then some $A' subset.eq A$ has $|A'| >= c_"BSG" |A| slash R$ and $|A' - A'| <= C_"BSG" R^4 |A'|$.
- *Bounded-torsion Freiman–Ruzsa* #cited("GGMT")[Theorem 1.1]. If $A'$ is a finite nonempty subset of an abelian group of exponent $p$ with $|A'+A'|≤M |A'|$, then at most $(2M)^(F_p)$ translates of a subgroup of size at most $|A'|$ cover it, with $F_p=O(p^3)$. At $p=2$ take $F_2=9$ by #cited("Liao")[Theorem 2], which gives $2M^9$.

By Petridis’s argument #cited("Pet")[preprint, Proposition 2.1], $|j A'|≤R_0^j|A'|$ for every positive integer $j$ if $|A'-A'|≤R_0 |A'|$. Minimize $rho=frac(|Z-A'|,|Z|)$ over nonempty $Z subset.eq A'$. Then $|Z-A'+C|≤rho |Z+C|$ for finite $C$ by adjoining translates $Z+c$ one at a time and using minimality on the overlap. Iterating gives $|j A'|≤|Z-j A'|≤rho^j |Z|$.

#lemma(name: "slow growth gives a heavy coset")[
  There is $C_p$, depending only on the prime $p$, such that the following holds. Let $mu$ be a probability law on a finite $FF_p$-vector space with $H_2 (mu) >= h - D$ and $H_2 (mu * mu) <= h + eta$, where $h, D, eta >= 0$, and put $L = D + eta + 8$. Then some coset of a subspace of size at most $2^(h + 3L)$ has $mu$-mass at least $2^(-C_p L)$.
] <slow>

#proof[
  We prove the stronger size bound $2^(h+L)$. First reset $h=H_2(mu)$, $D=0$ and $eta=H_2(mu*mu)-h$. This cannot increase either $L$ or $h+L$, since the latter becomes $H_2(mu*mu)+8$.

  Keep the atoms $A$ of mass between $2^(-h-L)$ and $2^(-h+L/2)$ in $nu=mu 1_A$. The heavier tail has mass at most $2^(h-L/2)norm(mu)_2^2=2^(-L/2)$ and the lighter tail has squared norm at most $2^(-h-L)$. Convolve the first tail using its $ell^1$ norm and the second using its $ell^2$ norm. Expanding the difference as $(mu-nu)*(mu+nu)$ gives
  $ norm(mu*mu-nu*nu)_2≤4 dot 2^(-(h+L)/2)=1/4 dot 2^(-(h+eta)/2). $
  Hence $2^(-h-eta-2)≤norm(nu*nu)_2^2≤2^(-4h+2L) E(A)$, so $E(A)≥2^(3h-3L)$. As $E(A)≤|A|^3$ and $|A|≤2^(h+L)$, we have $|A|≥2^(h-L)$ and $E(A)≥2^(-6L)|A|^3$.

  Polynomial BSG with $R=2^(6L)$ supplies $A' subset.eq A$ of size at least $c_"BSG" 2^(h-7L)$ with difference ratio at most $R_0=C_"BSG" 2^(24L)$. Thus in *any* finite abelian group
  $ mu(A')≥c_"BSG" 2^(-8L), quad |j A'|≤R_0^j |A'|≤R_0^j 2^(h+L). $

  In exponent $p$ take $M=R_0^2$ in the covering theorem. At two we can take $M=R_0$ since $A'+A'=A'-A'$. Divide the mass by the number of translates. Some coset has mass at least $2^(-a_p L-B_p)$, where
  #[
    #set math.equation(numbering: none)
    $ a_2=8+24 dot 9=224, quad a_p=8+48 F_p space (p>2), quad B_p=log_2 frac((2 C_"BSG"^2)^(F_p),c_"BSG"). $
  ]
  Since $L≥8$, $C_p=a_p+B_p/8$ works. Keeping $B_p$ separate will remove the unknown constants from the next proof.

]

#proposition(name: "collision growth")[
  Let $p$ be a prime, $K >= 1$ and $0 < theta < 1$. There is a power of two $m <= (2K slash theta)^(O_p (1))$ such that for every $d$ and every $K$-spread law $X$ on $FF_p^d$ with $aff X = FF_p^d$,
  $ H_2 (m X) >= (1 - theta) d log_2 p - 8m. $
] <collision>

#proof[
  We prove the bound without the loss $8m$. Track a common slope $u$ such that
  $ H_2(Q S)≥u log_2|Q|, quad S=m X, $
  for *all* dimensions, full-span $K$-spread laws and linear quotients $Q$. Here $Q S$ is the image law. At $m=1$ take $u=1/(K log_2 p)$, since the largest quotient atom bounds the collision probability.

  Fix one choice and put $n=log_2 |Q|$, $h=H_2(Q S)$ and $D=H_2(Q(2 S))-h$. We will show that the gain $D$ is at least $u(n-h)/J$, where $J=2a_p+1$. To see why the bound is uniform, take $N$ independent copies in direct product. Such products retain full span and $K$-spread. The codimensions of the projection of a flat to the first factor and of a nonempty fibre in the second add to its codimension.

  The product of the image laws has collision entropy $N h$ with gain $N D$ under doubling. Take $L_N=N D+8$. By the proof of @slow, quotienting further by a subspace of log size at most $N h+L_N$ gives an atom of mass at least $2^(-a_p L_N-B_p)$. This quotient can mix the copies, which is why we track every quotient. Its collision probability is at least the square of the mass. Thus
  $ u(N(n-h)-L_N)≤2a_p L_N+2B_p. $
  Divide by $N$ and let $N→infinity$. Then $u(n-h)≤(2a_p+u)D≤J D$ as claimed.

  Since $h≥u n$, the new slope is $u'=u+u(1-u)/J$. The ratio $(1-u)/u$ shrinks by the factor $(J-u)/(J+1-u)≤J/(J+1)$, with slope one already final. As $(1+1/J)^J≥2$, it suffices to double $ceil(J log_2(frac(K log_2 p,theta)))$ times to reach slope at least $1-theta$. In particular, for $p=2$ and $theta=1/8$ we have $J=449$ and can take $m≤2(8K)^449$.

]

#lemma(name: "biased pairing has low rank")[
  Let $p$ be a prime, $K >= 1$ and $0 < gamma <= 1$, and let $m = m(p, K, 1 slash 4)$ be as in @collision. Let $u, v$ be independent random vectors in finite $FF_p$-spaces $E_1, E_2$ whose laws are $K$-spread in their affine spans $u_0 + D_1$ and $v_0 + D_2$, and let $b : E_1 times E_2 -> FF_p$ be bilinear. If $|bb(E) e_p (b(u, v))| >= gamma$, then the rank $rho$ of $b$ on $D_1 times D_2$ satisfies $rho <= 4(8m + m^2 log_2 (1 slash gamma)) slash log_2 p$, and the matrix $(b(u, v))$, $u$ and $v$ running over the supports, has rank at most $rho + 2$.
] <pairing>

#proof[
  We give the Fourier step for any finite abelian group $G$ paired with its dual by $chi$. Allow factors of modulus at most one on the independent samples with labels $X,Y$. For $|bb(E) f chi(X,Y)g|≥gamma$ with such factors $f,g$,
  $ gamma^(m^2)≤|G|^(1/2)2^(-(H_2 (m X)+H_2 (m Y))/2). $
  Indeed, condition on the second sample, take absolute values and use Jensen to raise to power $m$. Expanding the inner expectation to that power replaces $X$ by a sum of $m$ labels and its factor by the product of their factors. Align the phase by a new factor on the second sample and repeat with roles exchanged. Now apply the character matrix, of operator norm $|G|^(1/2)$ by orthogonality, to measures bounded in modulus by the two sum laws.

  Translate $u,v$ into $D_1,D_2$, absorbing the affine terms into the factors. Quotient by the radicals to obtain a perfect pairing on spaces of dimension $rho$. Both laws still span affinely and are $K$-spread since surjections preserve codimension under pullback. By @collision in its stronger form $gamma^(m^2)≤p^(-rho/4)$. Restoring the affine terms adds at most two to the matrix rank.
]

== Sums in a lattice <lattice-sums>

For naming we need many distinct integer sums. In @collision the cost is polynomial in $1/theta$, so we can let $theta$ tend to zero.

#block(breakable: false)[
  #lemma(name: "sumsets modulo p")[
    Let $p$ be prime, $K>=1$ and $0<theta<1$. There exists $m_0<=(2K/theta)^(O_p (1))$ with the following property. Suppose a finite nonempty set $Y$ maps to an $FF_p$-space and its image law is $K$-spread with affine dimension $d$. For every integer $m>=m_0$, sums of $m$ images take at least $p^((1-theta)d)$ distinct values.
  ] <sumsets>
]

#proof[
  After translation into the direction, take $m_0$ from @collision with gap $theta$. Use the estimate without additive error, monotonicity under convolution and $|supp mu|≥2^(H_2 (mu))$ by Cauchy–Schwarz.
]

For a lattice $L$, let $Y$ consist of labels in $L$, allowing repetitions. Suppose their images in some quotient of $L slash p L$ satisfy @sumsets with affine dimension $d$. Choose one actual sum of $m_0$ labels per reached image. On these representatives the map
$ (r_0,dots,r_(j-1))|->sum_(i=0)^(j-1)p^i r_i $
is injective. Apply the quotient map to an equality in $L$. All terms after the first vanish, so the first images agree and hence so do their chosen representatives. Cancel them, divide by $p$ in the torsion-free lattice and repeat. The expansion uses $m_0 (p^j-1)/(p-1)$ summands. Taking the largest $j$ for which this is at most $m$ gives $m<m_0 p^(j+1)$. Add a fixed point as often as necessary. The integer sumset satisfies
$ log_2|m Y|>=(1-theta)d(log_2 m-log_2 (p m_0)) quad (m>=m_0). $ <lattice-growth>

// ---------------------------------------------------------------- 6

= From frequent values to exact rectangles <exact-rectangles>

A lower bound below $1/p$ on the frequency of a value is consistent with a uniform law modulo $p$. Yet the list count needs densities as small as an inverse power of $s$. Increasing the prime loses control of the constants in @collision. We instead increase the modulus through powers of one prime. This will let us force a rational table to vanish, one digit at a time.

== Mixing in groups of prime-power exponent <qr-pgroup-section>

The next lemma pays only a polynomial in the modulus. It invokes bounded-torsion Freiman–Ruzsa through @collision at the fixed prime.

#lemma(name: "prime-power collision mixing")[
  Let $G$ be a finite abelian group of exponent dividing $p^k$. Suppose the law of $X mod p G$ is $K$-spread and has affine span $G slash p G$. For fixed $0<theta<1$ there is a common power of two $m$, independent of the cyclic multiplicities of $G$, such that
  $ m<=(2K)^(C_(p,theta))p^(C_(p,theta)k), quad H_2 (m X)>=(1-theta)log_2|G|-k(2K)^(C_(p,theta)). $
  Here $m X$ sums independent copies and $p dot X$ multiplies one sample by $p$.
] <qr-pgroup>

#proof[
  For a law $S$ on a finite abelian group $H$ put $h=H_2(S)$, $D=H_2(2 S)-h$, $pi:H→H slash p H$. Take $A'$ from the proof of @slow with $L=D+8$. Representatives of $pi A'$ give disjoint translates of $p dot A'$ inside $(p+1)A'$. Thus
  $ log_2 (|pi A'| dot |p dot A'|)≤h+(1+24(p+1))L+O_p (1). $
  Each image $f(A')$ has size at least $pr(S in A')^2 2^(H_2(f(S)))$ by Cauchy–Schwarz. On multiplying the two lower bounds, the fourth power of the mass costs at most $4 dot 8L+O(1)$ bits. In the resulting entropy inequality apply the same argument to $N$ copies in direct product. The quantities $D,h$ and both image entropies scale by $N$. Divide by $N$ and let $N→infinity$ to get
  $ H_2(pi S)+H_2(p dot S)≤h+J_p D, quad J_p=1+24(p+1)+4 dot 8. $ <qr-one-convolution>

  Put $G_j=p^(k-j)G$, $X_j=p^(k-j) dot X$, $V_j=log_2|G_j|$ for $0≤j≤k$. The maps from $G slash p G$ onto $G_j slash p G_j$ preserve spread and full affine span. By @collision without additive error and monotonicity, one power of two $m_0≤(2K/theta)^(O_p (1))$ works for every $j≥1$ and $m≥m_0$, giving
  $ H_2 (m X_j mod p G_j)≥(1-theta/2)(V_j-V_(j-1)). $
  Write $E_(m,j)=(1-theta/2)V_j-H_2 (m X_j)$. Since $p dot X_j=X_(j-1)$, @qr-one-convolution with $c=1/J_p$ gives
  $ E_(2m,j)≤(1-c)E_(m,j)+c E_(m,j-1). $
  Let $E_m=max_(0≤j≤k) 2^(-j) E_(m,j)≥0$, using $E_(m,0)=0$. On multiplying by $2^(-j)$ the two terms on the right contribute at most $(1-c)E_m$ and $(c/2)E_m$. Thus $E_m$ contracts by a factor $1-c/2$ at each doubling. From $E_(m_0)≤V_k$, take $ceil((k+log_2(2/theta))/(-log_2(1-c/2)))$ doublings. Then $E_(m,k)≤2^k E_m≤theta V_k/2$, which proves the bound even without the additive loss.
]

#corollary(name: "character bias")[
  There is a constant $C>=1$, depending only on fixed $p$, such that the following holds. Let $q=p^k$ and let independent laws on a finite abelian group $G$ of exponent dividing $q$ and its character group $hat(G)$ have $K$-spread reductions with full affine span in $G slash p G$ and $hat(G) slash p hat(G)$, respectively. If their character pairing, allowing factors of modulus at most one on the original row and column sample spaces, has bias at least $gamma>0$, then
  $ log_2|G|<=4((2K)^(2C)q^(2C)log_2 (1/gamma)+k(2K)^C). $

  At $p=2$ we also have $log_2 |G|≤C_0 K^898 q^420 log_2 (1/gamma)$ for an absolute $C_0$.
] <qr-character>

#proof[
  Use the Fourier step of @pairing with the common $m$ in @qr-pgroup at $theta=1/4$. Its proof gives $gamma^(m^2)≤|G|^(-1/4)$, which suffices. For a nonperfect bicharacter first quotient by both radicals. Each quotient embeds into the dual of the other, so the pairing becomes perfect. Surjections preserve spread and full affine span modulo $p$.

  For the second estimate take $m_0≤2(8K)^449$ as in @collision. Here $J_2=105$ in @qr-one-convolution. Thus $210(k+3)$ further doublings suffice for $theta=1/4$ since $1-1/210≤2^(-1/210)$. We obtain $m≤2(8K)^449 2^(210(k+3))=O(K^449 q^210)$. Squaring $m$ gives the two exponents.
]

#remark[
  For $q=p^k≥2$ and any quotient $H$ of $G$, the image $X_H$ has each atom of mass at most $2^(-d/K)$ for $d=dim(H slash p H)$. Since the $d$ cyclic factors give $|H|≤q^d$, $H_2 (X_H)≥(log_2|H|)/(K log_2 q)$. Put $s=K log_2 q$ and $v=log_2 |G|$.

  For $v>0$, $0<theta<1$ and fixed $q$, Doron and Goodman #cited("DGLE")[Corollary 7.66, p. 100] already give collision entropy at least $(1-theta)v$ in $(2s/theta)^(O_q (1))$ copies. Take their scale $r=theta v$, entropy threshold $r/s$ and error $g=r/s$. The deficit is then at most $(r-r/s)+g=r$. The quotient estimate above gives the required spread, and the bound on the number of doublings is $O_q (log_2 (2s/theta))$. If $r/s$ is too small, take independent direct products first. The spread bound modulo $p$ persists by projecting each affine flat onto one factor and bounding the parallel fibres in the others, since the codimensions add. Collision entropy scales by the number of factors. The signs of the independent summands do not affect it, by Parseval.

  Blackthorn’s minimum of $log_2 |ker(G→H)|+s H_2 (X_H)$ over quotients equals $log_2 |G|$. By #cited("Bla")[Theorem 1.5], $q^(O(1))s log_2 (2/theta)$ copies suffice for collision entropy at least $(1-theta)log_2|G|$. This gives linear dependence on $K$, logarithmic on $1/theta$ and an absolute exponent on $q$. For the corresponding count of large Fourier coefficients, even with a common complex weight of modulus at most one, see #cited("Bla")[Lemma 8.2, pp. 13–14].
]

== An exact rational rectangle <qr-rectangle-section>

If many column pairs are compatible, at least half of these pairs have the same value. Subtract it from the pairing table and mark the resulting zeros. The goal is a product on which every entry vanishes over $QQ$. For a reduced fraction $a/b$ with $b>0$ put $H(a/b)=max(|a|,b)$. The height bound below applies to every minor.

#block(breakable: false)[
  #theorem(name: "rational rectangle at polynomial density")[
    Take $beta=1/5000$. For each fixed $A≥1$ the following holds for all sufficiently large $s$. Let $C$ be a rational matrix on finite nonempty index sets $X,Y$, allowing repeated labels, with
    $ rank_QQ C<=A s, quad H(det C[I,J])<=(s+2)^(A s) " whenever " |I|=|J|. $
    Mark any subset of its rational zeros of density at least $delta>=s^(-beta)$ among all entries. Some $X' subset.eq X$, $Y' subset.eq Y$ satisfy $C=0$ throughout $X' times Y'$, with marked density at least $delta/2$ there and
    $ log_2 (frac(|X|, |X'|)),log_2 (frac(|Y|, |Y'|))<=O_A (s^(1-beta)). $
  ] <qr-rectangle>
]

The example of Singer and Sudan #cited("SS")[Theorem 1.8 and §4] forces $beta<1 slash 2$. Their dot-product table in dimension $d$ has integer entries of size $O(d)$, with zeros of density $Omega(1/sqrt(d))$. Taking $s$ a sufficiently large fixed multiple of $d$ gives the minor bound by Hadamard’s inequality and a density of zeros at least $s^(-1 slash 2)$. Yet every zero rectangle has relative area $O(2^(-d)/sqrt(d))$.

Marking the original zeros keeps track of how much density survives successive restrictions. The following sampling argument handles tests of small rank.

#lemma(name: "few generators")[
  Let $X,Y$ be finite nonempty sets of rows and columns. Column labels lie in a vector space of dimension at most $r$ or a finite abelian $p$-group generated by at most $r$ elements. Each row tests a linear map in the vector case or a group homomorphism in the group case. Mark some of the vanishing tests, with density at least $a>0$ in $X times Y$. For $0<epsilon<a/3$ and $m=ceil(2r/epsilon)$ one can retain row and column fractions at least
  $ epsilon(a-epsilon)^m/2, quad a-2epsilon, $ <qr-marked-fractions>
  respectively, so that every test vanishes on the product and its marked density remains at least $a-2epsilon$.
] <fewgen>

#proof[
  In any list at most $r$ labels are indispensable to its span or generated subgroup. Indeed, a subgroup $H$ of the given $G$ satisfies $|H slash p H|=|H[p]|≤|G[p]|≤p^r$. A sublist giving a basis modulo $p H$ generates $H$, since $H=H_0+p H$ iterates to $H=H_0+p^j H=H_0$ for large $j$.

  Sample $m$ independent uniform columns. At least an $epsilon$ fraction of rows have marked degree at least $a-epsilon$. For any such row all draws are marked neighbours with probability at least $(a-epsilon)^m$. Conditionally they are independent uniform neighbours. The expected fraction of these neighbours outside the generated span or subgroup is the probability that one further draw is indispensable. By exchangeability it is at most $r/(m+1)≤epsilon/2$. Thus with conditional probability at least $1/2$, the fraction missed is at most $epsilon$.

  Some sample thus works for the row fraction in @qr-marked-fractions. Keep these rows and all columns in the generated span or subgroup. Every retained row vanishes there and keeps at least $(1-epsilon)(a-epsilon)≥a-2epsilon$ times the original column count in marks.
]

We use two operations on a rational table $C$ of rank $r$ with some zeros marked. Both also apply to the unbounded integer labels in @common-rectangle. Fix a prime $p$, write $R=ZZ_((p))$ for the rationals integral at $p$, and put $v=v_p$ with $v(0)=infinity$. Assume the current marked density is $a≥delta/2>0$ with $delta≤1$.

#lemma(name: "truncation of large denominators")[
  Suppose every nonzero minor has valuation at least $-M$, $M≥0$. For any integer $L≥1$ and $0<epsilon<delta/6$, one can restrict to a rectangle with $p^L C$ integral at $p$ and marked density at least $a-2epsilon$, losing on each side at most
  $ O(log_2 (1/epsilon)+(1+M/(L epsilon))log_2 (4/delta)) $
  bits.
] <truncation>

#proof[
  Choosing a nonzero entry of smallest valuation in each Schur complement gives
  $ C(x,y)=sum_(i=1)^r p^(a_i)u_i (x)w_i (y), quad a_1≤dots≤a_r, quad u_i,w_i in R, quad sum_(a_i<0)(-a_i)≤M. $ <qr-local-factor>
  If the current pivot is $z=B(x_0,y_0)$ of valuation $a_i$, subtract $frac(B(x,y_0)B(x_0,y),z)$. The factors $frac(B(x,y_0),z)$ and $frac(B(x_0,y),p^(a_i))$ belong to $R$, the residual entries have valuation at least $a_i$, and the rank falls by one. The determinant on an initial list of original pivot rows and columns is the product of their pivots. Use the minor bound on the list ending at the last negative valuation.

  Modulo $R$ only terms with $a_i < -L$ contribute to $p^L C$. Use the residues of $w_i$ in the product of the cyclic groups $ZZ slash p^(-L-a_i) ZZ$ at those indices as column labels. The row tests into $QQ/R$ are well-defined on these residues and vanish at marked pairs. At most $M/L$ generators are needed, so @fewgen gives the claim.
]

#lemma(name: "one digit")[
  Suppose $C$ is integral at $p$. Take $K≥1$, $0<b<delta/12$ and an integer $k≥1$ with $q=p^k>3/delta$. Put $gamma=(q delta/3-1)/(q-1)$ and let $D$ be the right side of either applicable bound in @qr-character. One can restrict to a rectangle with $C$ in $p R$ and marked density at least $a-4b$, losing on each side at most
  $
     k r/K+O(log_2 (1/b)+((D+2)/b)log_2 (4/delta))
  $
  bits. For $k=1$ one may use $D=(2K)^(O_(p,delta)(1))$ from @pairing alone.
] <digit>

#proof[
  By @qr-local-factor the entries modulo $q$ have the form $u_x dot w_y$ in $(ZZ slash q ZZ)^r$. On each side remove pieces given by @peeling until at most a fraction $b$ remains. Each piece contains at least a fraction $b 2^(-k r/K)$ of its original side. The omitted pairs have mass at most $2b$, so some pair of pieces has marked density at least $a-2b≥delta/3$. By Fourier inversion, the sum of the $q-1$ nonconstant character averages is at least $q delta/3-1$. Some frequency $j≠0 mod q$ has bias at least $gamma$.

  Fix labels $u_0,w_0$ in these pieces. Use $u_x-u_0,w_y-w_0$ in the difference subgroups. This introduces only row and column phases in the character average. Quotient the two subgroups by the radicals of $j u dot w mod q$. The reductions span affinely and remain spread, so @qr-character bounds each quotient order by $2^D$.

  Even if $j$ is a nonunit, $v_p (j)<k$, so $j z=0 mod q$ implies $z=0 mod p$. Thus the map $u ↦ (u dot (w_y-w_0) mod p)_y$ kills the first radical. Its image has at most $2^D$ elements and dimension at most $D/(log_2 p)≤D$. Evaluating at $u_x-u_0$ gives the translated table modulo $p$. Restoring the row and column terms adds at most two to its rank. For $k=1$ we can use @pairing directly.

  Apply @fewgen at $epsilon=b$ in this rank factorization over $FF_p$. Since $a-3b≥delta/4$, the row fraction within the piece is at least $(b/2)(delta/4)^(ceil(2(D+2)/b))$ and the column fraction is at least $a-4b≥delta/6$. Multiplication by the piece fractions gives the stated cost.
]

#proof(of: [@qr-rectangle])[
  *Choose the precision once.* Fix $p=2$ and $beta=1/5000$. For the given $s,delta$ put
  $ L=ceil(s^(3beta)), quad K=s^(5beta), quad b=delta/(64L), quad H=log_2(s+2). $
  A nonzero minor is a ratio of integers of magnitude at most $2^(A s H)$. Its valuation therefore lies in $[-M,M]$, where $M=A s H/(log_2 p)$. Apply @truncation with $epsilon=delta/16$. This makes $p^L C$ integral at a cost per side of
  $ O((1+M/(L delta))log_2 (2/delta)). $ <qr-end-cost>

  *One digit.* Take the least power $q=2^k≥6/delta$. Then $q<12/delta$, $k=O(H)$ and $q delta/3-1≥q delta/6$, so $gamma≥delta/6$. Use the second estimate in @qr-character. Since $delta^(-1)≤s^beta$,
  #[
    #set math.equation(numbering: none)
    $ D+2=O(K^898 q^420 H)=O(s^(4910 beta)H), quad 4910=5 dot 898+420. $
  ]
  In @digit this costs $O_A (s H/K)$ bits to find spread pieces and $O((D+2)H/b)$ bits to make the reduced table zero. The rank never exceeds $A s$ and $log_2(1/b)=O(H)$.

  *Iterate and return to the rationals.* After $i$ steps the retained entries satisfy $p^(L-i) C in R$. Indeed @digit puts this multiple in $p R$ at the next step, so we may divide by $p$. Original marks survive rescaling since they were rational zeros. After $2L$ steps $C$ has entries in $p^L R$. A nonzero minor of the remaining rank $h$ has valuation at least $L h$ and at most $M$. Thus $h≤M/L$. Apply @fewgen to a rational rank factorization with $epsilon=delta/16$.

  #block(breakable: false)[
    The bit costs below are upper bounds up to constant factors.
    #align(center)[
      #table(columns: (96pt, 215pt, 88pt), align: (left,center,center),
        tcell[Restriction], tcell[Bits per side], tcell[Density lost],
        [Truncation], [$(1+M/(L delta))H$], [$delta/8$],
        [All $2L$ digits], [$L(s H/K+(D+2) b^(-1) H)$], [$8L b=delta/8$],
        [Exact zeros], [$(1+h/delta)H$], [$delta/8$],
      )
    ]
  ]

  The marked density is at least $3delta/4$ through the digit steps and $5delta/8$ at the end. In the first and last rows, $M/(L delta)=O_A (s^(1-2beta)H)$. In the middle row $L/K=O(s^(-2beta))$ and $L/b=64L^2/delta=O(s^(7beta))$. Adding the three rows gives
  $ O_A (s^(1-2beta)H^2+s^(4917beta)H^2)=O_A (s^(1-beta)). $

  Indeed $4917beta≤1-2beta$ and $H^2=o(s^beta)$. The last row leaves more than the required density $delta/2$.
]

For the pivot application $C(x,y)=x^T U^(-1)y-c$, with invertible binary $U$, binary labels $x,y$, and $c in {0,1}$, the hypotheses follow from
$ det mat(U,Q;P^T,c bold(1)bold(1)^T)=(-1)^r det U det C[I,J], $ <qr-bordered-height>
where $P,Q$ collect the selected $r$ labels. A nonzero minor has $r<=s+1$, and Hadamard bounds numerator and denominator by $(s+2)^(O(s))$. Only rational invertibility is used. On the exact rectangle, double differencing gives $D_(X')^T U^(-1)D_(Y')=0$ over $QQ$.

== A sharper rectangle when the density is fixed <fixed-density>

We give a second argument for the digits. It uses Blackthorn's mixing theorem #cited("Bla")[Theorem 1.5, p. 3]. The proof of @qr-rectangle above and the proof of @main are independent of this input.

#theorem(name: "keeping the marked zeros")[
  #set math.equation(numbering: none)
  Under the rank and minor bounds of @qr-rectangle, let the marked density be at least $delta$ with $0<delta≤1$. We can keep a rectangle of rational zeros with marked density at least $delta/2$ and bit loss on each side at most
  $ O_A (delta^(-C_1) sqrt(s) log_2(s+2)) $
  for an absolute constant $C_1$. Here $s≥1$ and there is no lower cutoff on $delta$.
] <marked-rectangle>

#proof[
  #set math.equation(numbering: none)
  There are two costs that we pay across all digits. On the row side we keep a module inside the span of the *original* rows. Each expensive restriction reduces this module. On the column side we group tests by their characters on the current rows. A character far from constant can cost many bits to specify. In this case moving to the next digit increases the density of marks.

  Use $p=2$, $R=ZZ_((2))$, $M=A s log_2 (s+2)$ and $K=sqrt(s)$. Set $L=ceil(K)$ and $b=delta/(64L)$. As before apply @truncation at $epsilon=delta/16$, then for $i=-L,dots,L-1$ make the integral table $2^(-i)C$ even. The final rational table has rank at most $M/L$ since an invertible minor of order $h$ then has valuation between $h L$ and $M$. Apply @fewgen to a rank factorization at the same $epsilon$. The two end operations each cost $O_A (delta^(-2) sqrt(s) log_2(s+2))$ bits per side and lose at most $delta/8$ of marked density. Each digit below loses at most $2b$, so the current density $a$ is always at least $delta/2$.

  *Choosing rows.* Fix the least $q=2^k≥12/delta$. At digit $i$, label a surviving row by its entries in $2^(-i)C$ on the current columns, reduced modulo $q$. For a row set $P$ let $H(P)$ be the group generated by its labels. This is the image of the $R$-module $Lambda(P)$ generated by the unscaled rows on all original columns. Reduction after scaling is well-defined on the current columns by integrality. Thus $ell(H(P))≤k r$, where $ell(H)=log_2|H|$ and $r≤A s$ is the original rank.

  Write $X_i$ for the row set at the start of the digit. Start with all remaining rows. For the uniform label law on the current piece with group $H$, if some proper subgroup $B$ has mass greater than $2^(-l/(k K))$ for $l=ell(H)-ell(B)$, restrict to it. Each step decreases $ell(H)$ by at least $l$. When no such step applies, remove that piece and restart on the remainder until at most a fraction $b$ of the rows remain. By averaging some finished piece $P$ has marked density at least $a-b$. It has row fraction at least
  $ b 2^(-lambda_i/(k K)), quad lambda_i=ell(H(X_i))-ell(H(P)). $
  Indeed even the last piece starts with more than a fraction $b$ of $X_i$, and all groups along its extraction are nested.

  *Why the row costs add up.* We claim $sum_i lambda_i≤2M+k r$. Follow the nested sets of rows actually retained, including other row restrictions between the choices of pieces. For a step from $U$ to $V subset.eq U$ let the rational rank drop by $h$. Set aside $h$ actual rows of $U$ independent modulo the span of $V$ to make up the rank. At a piece selection these rows can restore at most $k h$ bits of image order modulo $q$. Thus the log index in $Lambda(U)$ of $Lambda(V)$ extended by these rows is at least $lambda_i-k h$. For other restrictions use just nonnegativity.

  Use the rows set aside only in computing indices. If $D$ is the set of earlier ones and $D'$ those just chosen, the rational span of $D$ meets the span of $U$ only at zero. Thus
  $ [Lambda(U union D):Lambda(V union D' union D)]=[Lambda(U):Lambda(V union D')]. $
  The modules on the left are nested through the whole procedure and have full original rank. Project onto a fixed set of $r$ columns independent on the initial row space. A basis of each module can be chosen among its generating rows. Indeed choose a nonzero projected determinant of least valuation. Cramer's rule puts every coefficient in $R$. The log index between two such modules is the increase in the valuation of their basis determinants, by diagonal reduction over $R$ (a factor $2^j$ gives index $2^j$). The first and last determinants are original minors and their valuations lie in $[-M,M]$. Summing the indices in logarithms and using $sum h≤r$ proves the claim. Rank zero needs no restriction.

  *Choosing columns.* Let $H=H(P)$ and let $Z$ be the label of a uniform row of $P$. In a quotient of $H$ of log order $v$, each atom has mass at most $2^(-(v-k)/(k K))$. Indeed adjoining a coset representative to the subgroup increases its log order by at most $k$. Apply the stopping rule to this larger subgroup, with the trivial bound if it is all of $H$. Collision entropy is at least minus the log of the largest atom. Thus the minimum in #cited("Bla")[Theorem 1.5] for one law at parameter $k K$ is at least $ell(H)-k$. Since this minimum is at most $ell(H)$, tolerance $1/(2+ell(H))$ costs at most one bit. For independent copies take
  $ m=ceil(q^(C_0) k K log_2(C_0 (2+k r))), quad H_2 (Z_1+dots+Z_m)≥ell(H)-k-1 $
  with $C_0$ the absolute constant in the cited bound. This one $m$ works for every digit. By Parseval for the sum of $m$ independent copies,
  $ sum_(chi in hat(H)) abs(bb(E) chi(Z))^(2m) ≤ 2^(k+1). $

  Omit for now columns whose marked density on $P$ is less than $delta/4$. For any other column $y$ let $t$ be the fraction of odd tests on $P$. For each such $y$ choose a frequency $j in {1,dots,q-1}$ and a character $chi(z)=exp(2pi iota j z_y/q)$ on $H$, where $iota^2=-1$. Write $u=abs(bb(E) chi(Z))$.
  + If $t≤1/4$, take $j=q/2$, giving $u=1-2t$.
  + Otherwise $pr(Z_y=0)≥delta/4$ since marked entries are zero. By Fourier inversion some nonzero $j$ gives $u≥(q delta/4-1)/(q-1)≥delta/8$.

  Hence $-log_2 u=O(t log_2(8/delta))$ in both cases. Group the columns by $(j,chi)$. In a group the parity vector on $P$ is common since $j(z_y-z_(y'))=0 mod q$ forces the difference even. In particular $t$ is common. Discard groups of column fraction less than
  $ b u^(2m) slash (q 2^(k+1)), $
  measured against all current columns. By the sum above they cost at most $b$ in total. Some remaining group has density at least $a-2b$ on $P$. Otherwise, since the omitted columns have density below $delta/4≤a-2b$, the average would be less than $a-b$.

  *Paying for the characters.* Keep this group and just the $1-t$ fraction of $P$ on which the common parity is zero. All its marks survive. The next density is at least
  $ (a-2b)/(1-t) ≥ a-2b+delta t/4. $
  In particular the row fraction $1-t$ is at least $a-2b≥delta/4$. Since density never exceeds one, summing the gains gives $sum_i t_i≤4/delta+1/4$, where $t_i$ is the chosen fraction at digit $i$.

  Put $J=log_2((s+2)/delta)$. The total row loss is $O(L J+(2M+k r)/(k K))$ bits. The column loss is $O(L J+m log_2(8/delta) sum_i t_i)$ bits. Since $q<24/delta$ and $r≤A s$, both bounds fit the assertion on increasing the absolute exponent. The final marked density is at least $delta-delta/4-4L b>delta/2$.
]

// ---------------------------------------------------------------- 7
= Counting pivots from compatible columns <qr-route>

The rectangle in @weighted-incidence serves two lists. Inside @thm-G we fix the borders, label and first block. Projection bounds the weight of heavy choices for the next word in @list-recurrence. We need no description of the rectangle. Outside the pivot in @schur we fix $U$ and use rectangles to compare the column choices with its level. We pay for two names from @qr-intrinsic–@sharp-affine once when summing over pivots.

== Controlling the minors of the tests <qr-pivot-section>

In @qr-bordered-height we controlled the table for the exterior columns. The tests inside @thm-G also involve recovery coefficients.

Call a rational matrix controlled, with parameter $s$, if one integer $1<=D<=(s+2)^(O(s))$ serves for every square minor $v$, including the empty minor, with
$ D v in ZZ, quad |D v|<=(s+2)^(O(s)). $ <qr-controlled>
This property holds for integer matrices with polynomially bounded entries and one dimension $O(s)$ by Hadamard. It survives a bounded number of the following operations with uniform constants.

- Take submatrices or transpose. For concatenations and products with common dimension $O(s)$ use the product denominator. Laplace expansion and Cauchy–Binet give at most $2^(O(s))$ terms.
- For an invertible $P$ of order $O(s)$ use $|D det P|$ for $P^(-1)$ by complementary minors.
- Add a bounded integer $c$ to every entry at rank $O(s)$. Each minor changes by $c$ times its cofactor sum, since two constant columns give zero. Only orders up to the original rank plus one matter.

Hence a kernel in $QQ^s$ defined by polynomially bounded integer equations has a controlled basis. For independent defining rows $H$ solve on nonsingular columns $I$ using $-H_I^(-1)H_(I^c)$ and append the free identity block. With no equations use the identity. Initial segments remain controlled.

== Weighted incidence and lists <weighted-lists>

Use $p,W,b,L$ from @binary-weights, $T=T_s$ and $beta$ from @qr-rectangle. Throughout take $s$ sufficiently large for the fixed parameters, including any fixed height exponent.

For nonempty $X,Y subset.eq [s] times {0,1}^g$, $g≤s$, test $(i,x) in X$, $(j,x') in Y$ by $y_i (x)^T Pi^(-1)z_j (x') in {0,1}$. The affine maps $y_i,z_j:QQ^g→QQ^(b_0)$ have linear parts of rank $g$, where $b_0≤2s$, and $Pi$ is invertible. Their augmented coefficients and $Pi$ are controlled. Put $eta=s^(-beta/2)$.

At weighted acceptance density at least $eta$, split each side by label and Hamming weight into at most $s(s+1)$ classes. Pairs of density at most $eta/2$ account for at most $eta/2$ of the product weight in successes. Thus some denser pair retains at least a fraction $eta/(2s^2 (s+1)^2)$ on each side. Within it weights are constant and one value has density at least $eta/4≥s^(-beta)$.

Subtract this value. For fixed labels the table is a product through $Pi^(-1)$ and the augmented maps, with a constant shift. Thus it has rank $O(s)$ and controlled minors by @qr-pivot-section. By @qr-rectangle we get a constant rectangle losing $O_p (s^(1-beta)+log_2 s)$ in each original log weight. Double differencing gives orthogonal image directions under $Pi^(-1)$. By injectivity the retained sets of words have dimensions summing to at most $b_0$. Projecting them and restoring both losses gives
$ L(W(X)W(Y))≤b_0+O_p (s^(1-beta)+log_2 s). $ <weighted-incidence>

*A greedy bound for weighted lists.* Suppose each earlier choice must accept all later choices. Start with candidates of total weight at most $N≥1$ and keep only those accepted so far. At each step the allowed choices may be further restricted, for example to a prescribed label. Fix $0<eta<1$. When the current candidate weight is $w>1$, call a choice _heavy_ if it accepts more than $eta w$ in weight, and _light_ otherwise. Suppose all allowed choices have total weight at most $G≥1$, and the heavy ones at most $H≥1$. Then
$ W("lists of length" R)≤(2H)^R G^(1+frac(log_2 N,log_2 (1/eta))). $ <list-recurrence>

#proof[
  Stop when $w≤1$, since the remaining lists then weigh at most one by induction. Before stopping, each light choice multiplies $w$ by at most $eta$, so there are at most $1+log_2 N slash log_2 (1/eta)$ such choices. For each heavy or light pattern, padded with heavy symbols after stopping, sum along the tree of choices using $H$ per heavy step and $G$ per light step. There are at most $2^R$ patterns.
]

For the labelled cubes apply @weighted-incidence to $Y times X$, where $X$ is the current set and $Y$ its heavy choices. Put $Y$ first since it is these choices that accept later ones. When $Y≠emptyset$ this bounds $W(Y)^2≤W(X)W(Y)$. In @list-recurrence take $G=N=s b^s$. The exponent of $G$ is $O_p (s/T)$, so for $R≤s$ the log weight is at most
$ R b_0/2+O_p (s^2/T). $ <weighted-list>

This supplies the list estimate in @thm-G even with residual rank on the borders.

#proposition(name: "two fixed rational borders")[
  Fix a common exponent in the control bounds. Uniformly for $r≥0$ and all controlled bases $Lambda_1,Lambda_2$ for two rational $d$-spaces in $QQ^s$, $d≤s/2$. The total weight of rationally invertible symmetric binary pivots $U$ with $rk(Lambda_1^T U^(-1)Lambda_2)≤r$ is at most
  $ b^(s^2/2-d s/4-frac(s m_s (d),50)+r s/2+O_p (s^2/T)). $ <weighted-pivot>
] <qr-pivot>

#proof[
  Schur complementation gives $rank B≤s+r$. Use the border length $a$ in @sharp-penalty. The initial segments stay controlled, and $a-r≤kappa≤a$ for the shortened matrix. In @thm-G the matrix $Pi$ and both submatrices used to form $P_1,P_2$ are controlled by @qr-pivot-section. Thus so are the augmented maps in @qr-affine-maps, uniformly over first blocks admitting a completion. Apply @weighted-list with $g=g_0$, $R=kappa-delta$ and $b_0=p_0=s-kappa+a≤2s$. This supplies $E_0=O_p (s^2/T)$ in @sharp-penalty, which applies @scalar at length $a$ and includes the sum over labels.
]

== Intrinsic spread and the cost of a name <qr-intrinsic>

A _name_ for $D_P$ is a space containing it with a controlled basis, from a list fixed before seeing $U$. Each extra direction may raise the pairing rank by one, costing $s/2$ in @weighted-pivot. We first restrict the points slightly to control this excess.

Reduce inside the difference lattice to keep its dimension. For nonempty $X subset.eq {0,1}^s$ let $L_X=spn_ZZ (X-X)$, $D_X=spn_QQ (X-X)$, $d_X=dim D_X$, and $Delta_X$ the covolume of $L_X$, one for the zero lattice. At $ell=3$, $L_X slash ell L_X$ has dimension $d_X$ even if its map to $FF_ell^s$ has a kernel.

#lemma(name: "intrinsic peeling")[
  For $K>=1$ there is nonempty $Y subset.eq X$ such that, for every anchor $y_0 in Y$, the uniform law of $y-y_0$ on $L_Y slash ell L_Y$ is $K$-spread and
  $ log_2 (frac(|X|, |Y|))<=(d_X log_2 (ell sqrt(s))-log_2 Delta_X)/(K log_2 ell). $
] <qr-peeling>

#proof[
  Track $Phi(X)=d_X log_2(ell sqrt(s))-log_2 Delta_X$. An integral Gram determinant gives $Delta_X≥1$. Conversely $d_X$ independent differences of length at most $sqrt(s)$ generate a sublattice of covolume at most $s^(d_X/2)$. Thus $Phi(X)≥0$.

  If spread fails, restrict to the points $X'$ over a violating affine flat of codimension $c$. The cost is less than $c/K$ bits. The image of $L_(X')$ in $L_X slash ell L_X$ lies in the direction of that flat. There are two ways a restriction can reduce this image.

  + *Dimension.* Put $h=d_X-d_(X')$. Extend a basis of $L_(X')$ by $h$ actual differences of $X$ to generate a full-rank sublattice $L''$ of $L_X$. Each appended vector increases the volume by a factor at most $sqrt(s)$.
  + *Index.* Those $h$ vectors restore at most $h$ dimensions modulo $ell$. Hence the index $I=[L_X:L'']$ is at least $ell^(max(c-h,0))$, by passing to the further quotient by $ell L_X$.

  The covolume of $L''$ is $I Delta_X$, so
  $ ell^(max(c-h,0))Delta_X ≤ I Delta_X ≤ s^(h/2)Delta_(X'). $
  In particular $log_2(Delta_(X')/Delta_X)≥log_2 I-(h/2)log_2 s$. The term involving $log_2 s$ cancels when we subtract potentials, giving
  #[
    #set math.equation(numbering: none)
    $ Phi(X)-Phi(X')≥h log_2 ell+log_2 I≥c log_2 ell. $
  ]
  Recompute the lattice at each step. Every step lowers $Phi$ by at least $log_2 ell$, and costs less than the drop divided by $K log_2 ell$. This proves termination and the bound. Changing anchors translates the quotient law.

  A rational affine subspace of codimension $c$ in $aff Y$ likewise has mass at most $2^(-c/K)$. Differences inside it generate a lattice of rank at most $d_Y-c$, so their images span at most that dimension.

]

We say $Y$ is _intrinsically $K$-spread_ if its quotient law in @qr-peeling is $K$-spread. At $K_0=ceil(T^2)$ the loss is $O(s/T)$ bits. We will use $K_1=ceil(T^3)$, with loss $O(s/T^2)$ bits, affordable even at $O(T)$ successive stages.

For nonempty $P subset.eq {0,1}^s$ put $d=dim D_P$ and $z=d-L(W(P))≥0$, its _deficiency_. Near the top level orthogonality forces both deficiencies to be small. Near level zero we may have little to spend even on a set with large deficiency, so the same bound must work with $d$ in place of $z$.

#lemma(name: "cost relative to dimension and deficiency")[
  Let $P$ be intrinsically $K_1$-spread. For every $epsilon>0$, all sufficiently large $s$ and every integer $Z≥min(d,z)$, a list depending only on $s,p,epsilon,Z$ has logarithmic size at most
  $ epsilon Z s+O_epsilon (s^2/T) $
  and contains a controlled space covering $D_P$ with excess at most $epsilon Z$. One may measure list size in any fixed base greater than one, allowing the list and constants to depend on that base.
] <sharp-deficiency>

We first pay in proportion to dimension. To switch to deficiency, @sharp-affine will project to a small image while adding few directions on pulling back.

== Many sums force short equations <qr-box-section>

We will recover every short equation from a small sample. To bound the excess, first count sums. For intrinsically $K$-spread $Y$ with $K in {K_0,K_1}$ the anchored differences generate $L_Y$. Apply @lattice-growth inside this lattice with $p=3$, $theta=1/T_s$ and $m=s$. Since $m_0=T_s^(O(1))$ in @sumsets, translation gives, for $d=d_Y$,
$ log_2|s Y|>=d log_2 s-O(s log_2 (2T_s)). $ <qr-growth>

For any nonempty cube set $Y$ write $d=d_Y$. For integer $B>=2$ put
$ cal(D)_B={1-B,dots,B-1}^s, quad C_B=spn_QQ (cal(D)_B inter D_Y^perp), quad u_B=s-d-dim C_B. $
Thus $S_B=C_B^perp$ contains $D_Y$ with excess $u_B$.

#lemma(name: "box inequality")[
  For every positive integer $m$, $B^(u_B)|m Y|<=binom(s,d)(m+d)^d$.
] <qr-box>

#proof[
  For a matrix $A$ whose columns form a basis of $L_Y$, write $v_i$ for its rows and put $a_I=|det A_I|$ for $|I|=d$ and $a_*=max_I a_I$. Assume $d>0$, the other case being immediate.

  Project onto coordinates attaining $a_*$. This preserves sums injectively in a lattice translate of covolume $a_*$. Take $d$ independent projected differences with column matrix $W$. In each of the $frac(|det W|,a_*)$ cosets modulo $W ZZ^d$, translates of $W[0,1)^d$ by the sums are disjoint. Their bounding box has widths at most $m+d$ by the row sums of absolute values of $W$. Thus $a_*|m Y|≤(m+d)^d$.

  Now map the $B^s$ words $h in {0,dots,B-1}^s$ to $h^T A$. Each fibre lies in a translate of $C_B$, hence has size at most $B^(s-d-u_B)$ by projection. For an upper bound on the image size, fix $I$ with $a_I>0$. Within each of the $a_I$ cosets in $ZZ^d$ modulo the rows indexed by $I$, adjoin their half-open fundamental parallelepiped to each image. These disjoint translates have volume $a_I$ each and lie in $sum_i [0,B] v_i$, of volume $B^d sum_J a_J$. Indeed each successive segment increases volume by its length times the projected volume perpendicular to it, giving the determinant sum by induction. Thus
  $ B^(d+u_B)≤|{h^T A:h in {0,dots,B-1}^s}|≤B^d sum_J a_J≤B^d binom(s,d) a_* . $
  Combine the two bounds.
]

The remaining cost is to distinguish true equations from those failing on very few points.

== Exact equations from a short sample <qr-sampling-section>

Take $Y$ intrinsically $K$-spread, $K in {K_0,K_1}$. Fix $y_0 in Y$ and write $X=y-y_0$ for uniform $y in Y$. Equations with the same restriction to $L_Y$ agree on every sample.

#lemma(name: "heavy exact restrictions")[
  With $beta$ from @qr-rectangle, for every fixed $A>0$ the distinct homomorphisms $f:L_Y->ZZ$ satisfying
  $ max_(x in Y-y_0)|f(x)|<=s^A, quad pr(f(X)=0)>=delta:=s^(-beta) $
  number at most $2^(O_A (s/T^10))$. The zero homomorphism is allowed. The value bound is on actual anchored differences, not coordinates in a lattice basis.
] <qr-prefix>

#proof[
  Form the table $f(x)$ on these tests and the anchored differences. It is finite since the differences generate $L_Y$ and values are bounded integers. Its rank is at most $d_Y$ and Hadamard bounds minor heights by $(s+2)^((A+1)s)$. Mark all zeros.

  By @qr-rectangle some zero rectangle loses at most $l=O_A (s^(1-beta))$ bits per side. Its columns span a space of codimension $c≤K l$ in $D_Y$ by @qr-peeling. Extend to a spanning set by $c$ original columns. Each retained row is determined by its values there, by rational linearity. Thus the original log count is at most
  $ l+c log_2 (2s^A+1)=O_A (s^(1-beta)T^4)=O_A (s/T^10). $
]

#lemma(name: "sample recovery")[
  Let $cal(D) subset.eq ZZ^s$ be a fixed nonempty dictionary with coordinate magnitudes at most $s^(A-1)$ for fixed $A>=1$. For sufficiently large $s$, some ordered sample of
  $ m=ceil(max((log_2|cal(D)|+2)/(beta log_2 s),s/T^6)) $
  points $y_1,dots,y_m in Y$ recovers every dictionary equation exactly.
  $ {h in cal(D):h dot (y_i-y_0)=0 " for all " i}=cal(D) inter D_Y^perp. $
] <qr-recovery>

#proof[
  A false equation cuts a proper subspace of $D_Y$, so its zero probability is at most $2^(-1/K)$ by @qr-peeling. For $m$ independent samples, count equations with $pr(h dot X=0)<delta$ individually and the $N$ other distinct false restrictions once each. The failure probability is at most
  $ |cal(D)|delta^m+N 2^(-m/K). $ <sample-failure>
  At $delta=s^(-beta)$ the first term is at most $1/4$. Since $|h dot X|≤s^A$, @qr-prefix gives $N≤2^(O_A (s/T^10))$, while $m/K≥s/(2T^9)$. The base-two logarithm of the second term is therefore at most $O_A (s/T^10)-s/(2T^9)≤-2$ for large $s$. With probability at least $1/2$ no false equation survives. True equations always survive.
]

== A single sample bound for linear images <sharp-images>

Write $omega_s=sqrt(frac(log_2(2T),T))$. Let $pi$ be an integral linear map into at most $s$ coordinates whose values on the cube have magnitude at most two, for instance the identity. To keep the sample short we test equations on few coordinates. A small projection already witnesses any large excess.

#lemma(name: "short samples for linear images")[
  Let $P subset.eq {0,1}^s$ be nonempty and intrinsically $K_1$-spread. Write $D=pi D_P$, $l=dim D$. For $omega_s≤alpha≤1$ and sufficiently large $s$ there is a list depending only on $pi,l,s,alpha$ of at most
  $ 2^(O(s(alpha l+s/T))) $
  spaces, one of which contains $D$ with excess
  $ O(l frac(log_2 (2T),alpha log_2 s)). $
  Each is defined by integer equations with coefficients of magnitude at most $s$, and the inverse images under $pi$ have controlled bases as in @qr-pivot-section.

  In particular for fixed $b>1$ and every $epsilon>0$, one may have excess at most $epsilon l$ and logarithmic list size in base $b$ at most $epsilon l s+O_(epsilon,b)(s^2/T)$.
] <sharp-sample>

#proof[
  At $l=0$ take the zero space. Otherwise use all equations of support at most $2l$ with integer coefficients of magnitude below $B=ceil(s^alpha)$. Let $C$ span those vanishing on $D$, and $e=dim C^perp-l$.

  *Excess.* Project $pi P$ onto $m=l+min(l,e)$ coordinates independent modulo $C$, obtaining $Y$ of affine dimension $a≤l$. No nonzero equation with coefficients of magnitude below $B$ vanishes on $Y-Y$, since padding it with zeros would give a dependence modulo $C$.

  The difference lattice of $P$ maps onto that of $Y$, hence so do their quotients modulo three. The pushed-forward law remains spread with full affine span there. As in @qr-growth, @lattice-growth gives $log_2|s Y|≥a log_2 s-O(a log_2(2T))$, regardless of multiplicities. The proof of @qr-box gives $B^(m-a)|s Y|≤binom(m,a)(4(s+a))^a$, since sums and the parallelepiped add coordinate widths at most $4s$ and $4a$. Thus
  $ min(l,e) alpha log_2 s≤(m-a)log_2 B≤O(l log_2 (2T)). $ <qr-small-excess>
  This bounds $min(l,e)$ by $o(l)$ uniformly for $alpha≥omega_s$, hence bounds $e$ itself.

  *List size.* Pull back the equations by $pi^T$. There are at most $2^s dot (2B)^(2l)$, with coefficients bounded by $2s B$ since coordinate vectors are binary. Thus @qr-recovery needs $O(alpha l+s/T)$ samples. Enumerate all binary anchors and samples of that length. Output the common kernel of the original equations passed by the projected differences. One output is $C^perp$, and inverse images are defined by the pulled-back equations. For the final assertion take $alpha$ a sufficiently small positive constant.
]

== A set using nearly all its dimensions <sharp-affine>

For a set of small deficiency, write the dependent coordinates as an affine function of the independent ones. We will approximate the linear part in rank by a _signed coordinate matrix_. Each column of such a matrix is zero or a signed unit vector.

*Adding two cubes.* Let $X,Y$ be independent invertible affine images over $QQ$ of uniform binary words of length $v$. For any set $S$ of $2^v$ points,
$
  pr(X+Y in S) ≤ (3/4)^(v/2).
$
The difference of two bits has masses $1/4,1/2,1/4$ with squared sum $3/8$. Thus the difference laws from independent copies of $X$ and of $Y$ each have squared norm $(3/8)^v$. Their inner product is the collision probability of $X+Y$. Apply Cauchy–Schwarz here and on $S$.

#lemma(name: "an affine map on many binary inputs")[
  Let $x$ be a binary row of length $d$. If $x B+c$ is binary on at least $2^(d-z)$ inputs, $z≥0$, there is a signed coordinate matrix $P$ with $rk(B-P)≤46z$. The coefficients may be arbitrary rationals.
] <block-affine>

#proof[
  Maximize $m≥0$ such that two disjoint sets of $m$ rows give invertible minors on the *same* $m$ columns $C$. Freezing the other inputs leaves a sum of two cubes on $C$. Hence $2^(-z)≤(3/4)^(m/2)$ and $m≤2z/(log_2 (4/3))≤5z$.

  For each remaining column, subtract combinations of $C$ killing the first or the second chosen row set separately. Outside the chosen $2m$ rows, one of these two residuals has support at most one. Otherwise pick distinct rows witnessing nonzero entries in the respective residuals. Adjoining these rows and the new column enlarges both minors by nonzero Schur complements. Use a sparse residual for each column, zero on $C$, and erase the $2m$ chosen rows. The result $P_0$ satisfies $rk(B-P_0)≤m+2m$.

  On successful inputs $x B+c-x P_0$ has at most four values per coordinate, hence at most $4^(3m)$ values by projection. Any coefficient $lambda ∉ {0,1,-1}$ in row $i$ of $P_0$ makes this difference determine $x_i$ since ${0,1}$ and ${-lambda,1-lambda}$ are disjoint. For $l$ such rows, $2^(d-z)≤4^(3m) 2^(d-l)$. Erasing them gives the desired matrix at rank distance at most $3m+l≤9m+z≤46z$.
]

*Unequal weights.* Let $p≠1/2$, let $x$ have independent Bernoulli $p$ coordinates and give an output $x B+c$ its product weight, zero unless binary. Then
$
  bb(E) w(x B+c)≤gamma^(rk B), quad
  gamma=sqrt((p^2+(1-p)^2)/max(p,1-p))<1 .
$ <sharp-contraction>
Keep $a=rk B$ independent output coordinates. Every output atom on these has probability at most $b^(-a)$ by exposing all but $a$ independent input positions. The squared weights sum to $(b^2(p^2+(1-p)^2))^a$. Apply Cauchy–Schwarz, using the largest atom to bound the sum of squared masses.

*A projection controlled by deficiency.* Let $P$ be any nonempty cube set, $d=dim D_P$ and $z=d-L(W(P))$. Choose $d$ independent input coordinates $x$ on its affine hull and write the remaining coordinates as $y=x B+c$. At fair weights @block-affine gives a signed coordinate matrix $J$ with $R=B-J$ of rank at most $46z$. At unequal weights take $J=0$, since @sharp-contraction gives $b^(-z)≤gamma^(rk B)$. Thus $rk R=O_p (z)$ in either case. The residual $y-x J$ takes values in ${-1,0,1,2}$ on $P$.

For an even integer $h≥2$ minimize $|D_0|+h rk R[A,:]$ over $A subset.eq [d]$, with $D_0=[d] without A$. Write $a=rk R[A,:]$. Then
$
  |D_0|≤h rk R, quad b^(-z)≤(4mu_h)^a, quad
  mu_h=integral_0^1 |1-p+p exp(2 pi i t)|^h dif t .
$ <deficiency-projection>

#proof[
  Compare with $A=[d]$ for the first bound. By minimality deleting $j$ rows from $R[A,:]$ drops its rank by at most $j/h$, so it has $h$ disjoint row bases by Edmonds’ theorem #cited("Ed")[Theorem 2, p. 74]. For fixed $x_(D_0)$ and independent Bernoulli $p$ inputs on $A$, each atom of the residual on $a$ independent output coordinates has probability at most $mu_h^a$.

  Indeed each row basis remains a basis on these coordinates. Clear denominators and use Fourier inversion on the unit torus. Discard all but the disjoint bases in the modulus of the Fourier integrand and apply Hölder. Each basis gives a surjective integer map of the torus preserving uniform measure, so the integral for the $h$th power of that basis factor is $mu_h^a$. There are at most $4^a$ successful values and the input probability of the words in $P$ is at least $W(P)b^(-d)$. This proves the second bound.
]

The map $pi(x,y)=(x_(D_0),y-x J)$ is onto, with kernel of dimension $d-|D_0|$. On $D_P$ its image has dimension $l=|D_0|+a$, since fixing $x_(D_0)$ leaves precisely the row space of $R[A,:]$ in the residual. Thus $pi^(-1)(pi D_P)$ contains $D_P$ with excess $a$. No spread was needed to this point.

#proof(of: [@sharp-deficiency])[
  Choose even $h$ with $4mu_h≤b^(-2/epsilon)$ by dominated convergence. If $z≤d$ the preceding map has $a≤epsilon z/2$ by @deficiency-projection and $l=O_epsilon (z)$. Otherwise use the identity, $a=0$, $l=d$. Thus
  $ l≤C_epsilon Z, quad dim pi^(-1)(pi D_P)≤d+epsilon Z/2. $
  For each such map and $0≤l≤min(rk pi,C_epsilon Z)$ use @sharp-sample in the chosen base with tolerance $epsilon/(2C_epsilon)$. Its inverse images add at most $epsilon Z/2$ dimensions for the successful name, at list cost $epsilon Z s/2+O_epsilon (s^2/T)$. Listing coordinate choices, $D_0$, $J$ and $l$ costs only $O(s log_2 s)$ more.
]

== Lists with comparable dimensions <sharp-levels>

Here is the precise level described in @levels. Consider nonempty intrinsically $K_1$-spread sets $P,Q subset.eq {0,1}^s$ such that
$
  0<dim D_P≤2 dim D_Q, quad 0<dim D_Q≤2 dim D_P, quad
  D_P^T U^(-1) D_Q=0 .
$
Here the last condition says that the inverse pairs every direction on one side to zero against every direction on the other. Put
$
  h_* = max({0} union {min(L(W(P)),L(W(Q))) : P,Q " as above"}), quad
  j_p (U)=floor(h_*).
$
Projection and orthogonality give $h_*≤s/2$. To get comparable dimensions from @weighted-incidence, work at an upper dimension bound $d$. If either side of the resulting rectangle has dimension at most $d/2$, we can count that subset at the next stage.

*The example on 100 vertices again.* Take fair weights and a pivot of the second kind in @edge-choices. Write $U=mat(A,B;B^T,0)$ with blocks of order 40. Invertibility forces $B$ invertible. Solving $U (u,v)^T=(x,0)^T$ gives $u=0$, so the first 40 coordinates pair to zero with themselves under $U^(-1)$. Take $P=Q$ to be the full binary cube on those coordinates, zero elsewhere. Each set has dimension and log weight 40. It is intrinsically spread, since projection onto $40-c$ independent coordinates distinguishes the words in any flat of codimension $c$. Thus $j=h_*=40$. In this family each of the 20 exterior columns can independently use the first 40 coordinates, with the other 40 fixed to zero. The number of choices for just one column can be larger. For $A=0$, $B=I$ the hollow test on $(x,y)$ is $2x^T y=0$, giving $3^40$ choices when the other columns vanish. The coordinate space itself names both directions with zero excess.

#lemma(name: "comparable dimensions suffice")[
  The total weight of compatible lists of $R$ columns for $U$ has logarithm at most
  $ R h_*+O((s+R)s/T). $
] <sharp-lists>

#proof[
  Drop tests between groups of at most $s$ positions. In a group of $m≤s$ allow each position its own candidate set of affine dimension at most $d$. We bound the list weight by $b^(m h_*) C_d$. Take $C_0=1$ since singletons weigh at most one.

  At $d≥1$ put $f=floor(d/2)$. Call the $k$ positions of dimension above $f$ active, recomputing after every restriction. Let $X$ be their disjoint union, labelled by position, and $w=W(X)≤s b^d$. Use the square root of the incidence threshold for a single choice so the test on pairs below uses @weighted-incidence at its stated density. Put
  $ eta=s^(-beta/4), quad a=C s/T^2, quad rho=b^(-a), quad
    P(w)=max(1,w)^lambda, quad lambda=frac(log_2(1+s b^s),log_2(1/eta))≥1. $
  The factor $b^(k a)$ allows one intrinsic peeling per active position at this dimension scale. The factor $P(w)$ pays for splitting the possible lists as $X$ shrinks. For large fixed $C$ we claim the bound
  $ b^(m h_*) C_f b^(k a) P(w). $ <sharp-recurrence>
  This gives $C_d=C_f b^(s a) P(s b^d)$. Assuming the dimension-$f$ bound, induct on $|X|$ simultaneously for all $m≤s$. Empty sets give zero weight. If $w≤b^(h_*+a)$, sum independently over active positions and use the dimension-$f$ bound on the rest. Otherwise $1/w<rho≤eta<1/2$. Dropping an active position saves a factor $rho$, and shrinking $w$ to at most $theta w$ multiplies $P$ by at most $max(eta,theta)^lambda$.

  *Dense case.* Above compatibility density $eta^2=s^(-beta/2)$ on $X times X$, use the rectangle from @weighted-incidence with identity maps and $Pi=U$, then @qr-peeling at $K_1$. Each side has a single label and Hamming weight, so the combined log weight loss per side is $O_p (s^(1-beta)+log_2 s+s/T^2)<a$. If both dimensions exceeded $f$, these sets would witness $h_*≥L(w)-a$, a contradiction. Thus some position has a subset of weight at least $rho w$ and dimension at most $f$. Split according as the position uses this subset or avoids it. The first branch deactivates the position and the second discards the subset. The first branch saves a factor $rho$. In the second, $w$ falls by at least the fraction $rho$, and $1-rho≥eta$. Their fractions of @sharp-recurrence sum to at most $rho+(1-rho)^lambda≤1$.

  *Sparse case.* By averaging, candidates accepting more than $eta w$ weigh at most $eta w$ together. Either restrict every active set to these candidates or fix and remove one other choice, including its position, and restrict the remaining active positions to its neighbours. Summing over fixed choices costs at most $w$. In both branches active weight falls to at most $eta w$, so the combined fraction is at most $(1+w)eta^lambda≤1$ since $w≤s b^s$. All recursive branches decrease $|X|$.

  Over $d=s,floor(s/2),dots,1$ there are $O(T)$ stages with $sum_d d≤2s$. Here $lambda=O_p (s/T)$, $a=O_p (s/T^2)$, and the $O(T)$ copies of $L(s)$ contribute $O_p (T^2)=O_p (s)$ inside the sum. Hence
  $ L(C_s)=sum_d (s a+lambda(d+L(s)))=O_p (s^2/T). $
  Multiply over at most $1+R/s$ groups.
]

== Counting pivots at each level <qr-levels>

#lemma(name: "weight at a fixed level")[
  Fix $p' in {p,1/2}$. At level $j_(p') (U)=j$ the total pivot weight at $p$ has logarithm in base $b$ at most
  $ s^2/2-j s/4-c_1 s m_s (j)+O(s^2/T) $
  with $c_1=1/100$.
] <sharp-level-cost>

#proof[
  Count all pivots for $j=0$. For $j>0$ take a witnessing pair $P,Q$ in @sharp-levels at $p'$. Let $d$ be the smaller dimension. Both weights at $p'$ are at least $(b')^j$ for $b'=1/max(p',1-p')$, so $j≤d$ by projection. Both dimensions are at most $2d$ and their sum is at most $s$. Thus $d≤s/2$ and each deficiency is at most $s-2j$. We can use the same integer $Z=min(2d,s-2j)$ in @sharp-deficiency for both sets. It satisfies
  #[
    #set math.equation(numbering: none)
    $ m_s (j)≤Z/2=min(d,s/2-j)≤d-j+m_s (d). $
  ]

  Take $epsilon=1/600$. For each $j,d$ fix the list and a controlled basis of each name before seeing $U$. Use the first $d$ vectors of each basis, discarding shorter names. Each of the two names supplied for $P,Q$ has excess at most $epsilon Z$. Hence its border has dimension at most $epsilon Z$ modulo the corresponding direction space. To estimate rank only, take bases starting with the two intersections. The pairing vanishes on their product. At most $epsilon Z$ further rows and $epsilon Z$ further columns contribute, so @weighted-pivot applies to the original controlled borders with $r=2epsilon Z$. For fixed $d$ we sum only over name pairs.

  Measure both list sizes directly in base $b$, even for the fair level. Relative to $s^2/2-j s/4$, the saving is at least
  $
    underbrace(frac((d-j)s,4)+frac(s m_s (d),50), "fixed borders")
    -underbrace(frac(r s,2), "residual rank")
    -underbrace(2epsilon Z s, "two names")
    ≥ (1/100-3epsilon)Z s≥frac(s m_s (j),100),
  $
  up to $O_p (s^2/T)$ including the sum over $d$. The first inequality uses $d-j+m_s (d)≥Z/2$.
]

#block(breakable: false)[
  *Order of choices for the rational count.* <rational-order>
  The same constants must serve every pivot of a given order, even when the pair witnessing the level depends on the pivot. Here is the order for @qr-count.

  + *Mixing.* Use prime two in @qr-rectangle and fix $beta=1/5000$ there and in @qr-prefix, before choosing a height bound. The separate lattice argument in @qr-growth uses prime three.
  + *Space allowed for the two names.* For level bias $p' in {p,1/2}$ put $b'=1/max(p',1-p')$. Take $epsilon=1/600$. In @deficiency-projection at $p'$ choose even $h_0$ with $4mu_(h_0)≤(b')^(-2/epsilon)$. This fixes $C_epsilon$ in @sharp-deficiency. Take $alpha$ small enough for @sharp-sample in base $b$ at tolerance $epsilon/(2 C_epsilon)$.
  + *Height and list costs.* In @qr-recovery use $A=4$, since $2s B≤s^3$ for $B≤s$, $s≥2$. The bounded number of operations in @qr-pivot-section gives a common height exponent for all the pairing tests. In @sharp-lists take $C$ larger than the constant for @qr-peeling in base $b$. The incidence loss is $o_p (s/T^2)$.
  + *Order and density.* Now take $s$ sufficiently large and $T=T_s$. Use $K_1=ceil(T^3)$ in @qr-peeling, $theta=1/T$ in @lattice-growth and $s^(-beta/2)$ in @weighted-incidence. Only the local choices in the proof of @qr-rectangle depend on the actual density.
  + *Before choosing $U$,* prepare the lists in @sharp-deficiency for all integers $0≤Z≤s$, with a controlled basis for each name. *After choosing $U$,* a witnessing pair at level $j>0$ selects $d$ and $Z=min(2d,s-2j)$. Use the first $d$ vectors of the chosen bases, shortened if required by @sharp-penalty.
]

#proof(of: [@qr-count])[
  Since $h_*<j_p (U)+1$, @sharp-lists gives the first bound. Apply @sharp-level-cost at $p'=p$ for the second and at $p'=1/2$ for the last assertion.
]

This completes @main. In @edge-choices the two ways of choosing edges gave the lower bound. We now know why no intermediate allocation of bits between $U$ and $Z$ can improve its leading term. We trace the savings through one example before asking how often each structure occurs.

=== Following the cost through both borders <border-example>

#[
  #set math.equation(numbering: none)
  *A pivot where both strips and the word list occur.* Use fair weights. Take $s=10u$ with $u$ even. Let $U$ interchange the ends of $5u$ disjoint edges. On the first ends take coordinate cubes $P,Q$ of dimension $s/4$ meeting in $u$ coordinates. Number those common coordinates first, then the private coordinates of each cube. Use increasing coordinate order for every coordinate basis.

  Each cube is intrinsically spread by projection. The inverse $U^(-1)=U$ pairs them to zero. In @deficiency-projection we have $J=0$, zero residual and $D_0=emptyset$. Projection forgets the free coordinates and the inverse image of zero names each direction exactly. Shorten both bases to $a=2u$. The projected left and right kernels in @structure are supported on the mates of the two prefixes. Take the common mates as $T''$, the two private sets as $Delta_2,Delta_1$ and $A=Delta_2$. Then $kappa=2u$, $R=delta=u$, $g_0=7u$, $e=2u$ and $p_0=10u$.

  In @thm-G the two strip bounds are $f_2=2u$, $f_1=7u$. The cross block is zero. Each actual word on $G_0$ is a unit vector at the mate of its index and the mutual tests vanish. The quadratic costs for the common block, strips, two squares and words are
  $ ((49/2)+9+1+5) u^2=79u^2/2. $
  This checks the encoding. We cannot charge just $s/4$ per exterior column. The two smaller cubes do not maximize the level, since the whole cube on the first ends witnesses $j=s/2$.

  *How much do all shortened cases cost at the crossing?* Return to an arbitrary pivot with a maximizing pair at $j>0$ and $s/5<d<3s/10$. Thus $a=floor(s/5)$. Use $epsilon=1/600$, $Z=min(2d,s-2j)$. On a side of dimension $v$ the kernel in @deficiency-projection has dimension $v-|D_0|$ and the image on differences has dimension $|D_0|+a'$ with $a'≤epsilon Z/2$. Pullback therefore adds just $a'$ directions before sampling. Sampling adds at most $epsilon Z/2$ more. Both lists together cost at most $2epsilon Z s+O(s^2/T_s)$ bits. The prescribed prefixes still have dimension at most $epsilon Z$ each modulo the true directions. The pairing has rank at most $2epsilon Z$, giving $a-2epsilon Z≤kappa≤a$ by Schur complementation.

  Use the four charges above, now bounding the strips by $delta(g_0+e)$. The $6^s$ labels cost $O(s)$ bits. For the last charge @qr-affine-maps keeps all $g_0$ coordinates in each map. At a heavy step fix labels, weights and one value as in @weighted-lists. The retained density is at least $s^(-beta)$, so the two ends and all digits in @qr-rectangle cost $O(s^(1-beta))$ bits on each side. Double differences and projection give $p_0/2+O(s^(1-beta))$ per heavy word. The $O(s/T_s)$ light steps cost $O(s)$ each. The total list charge is therefore $R p_0/2+O(s^2/T_s)$, also for $R=0$.

  In @S-formula with $d$ replaced by $a$ the coefficient of $delta$ is at least $s-5a≥0$ since $e≤2a$ and $delta≤kappa≤a$. Thus $2S≥(a-2epsilon Z)(s-a)$. After charging the two names and using @sharp-lists for the exterior columns, the saving below $s^2/2+j(n-5s/4)$ is at least
  $ 2s^2/25-j s/4-3epsilon Z s≥(2/25-3/40-3/1000)s^2=s^2/500 $
  up to $O(n s/T_s)$, since $j≤d$ and $Z≤2d$.

  At $n=5t/4$ the two leading counts agree. For every $s≤t$ and $j≤s/2$,
  $ F(n,t)-(s^2/2+j(n-5s/4))
    =(t-s)((t+s)/2-5j/4)≥3(t^2-s^2)/16. $
  Adding the saving $s^2/500$ gives at least $t^2/500$. Since $s/T_s$ increases and summing over positions, dimensions, ranks and levels costs $O(n)$ bits, all shortened cases together cost at most
  $ F(n,t)-t^2/500+O(n t/T_t). $
  This leaves the competition between the two endpoints open.
]

// ---------------------------------------------------------------- 8
= Biased symmetric Bernoulli matrices <biased-section>

Use the Bernoulli model in @binary-weights and fix $0<p<1$. For either $diamond in {=,≤}$ put
$ q=max(p,1-p), quad M=binom(n,2), quad I_p (n,t)=-log_2 pr_p (rank A diamond t). $

#theorem(name: "biased exponential rate")[
  For both rank relations and either diagonal convention, uniformly for $n>=t$ as $t->infinity$,
  $ I_p (n,t)=log_2 (1/q)(M-F(n,t))+o_p (n^2). $
More precisely, for $2<=t<=n$ the lower bound on $I_p$ has error $O_p (n t/T_t)$, while the reverse error is $O_p (n)$ if $p<=1/2$ or the diagonal is free, and $O_p (n sqrt(t)+n^2/sqrt(t))$ in the dense hollow case. For fixed $t/n->rho in(0,1)$ the limiting exponent per $n^2$ is
  $ log_2 (1/q) min((1-rho^2)/2,(1-rho/2)^2/2). $
Its two branches meet at $rho=4/5$ for every fixed $p$.
] <biased-rate>

The lower bound on $I_p$ follows for both rank relations from @binary-weight-bound by multiplying by $q^M$. We prove the reverse bound by attaining exact rank in each construction.

*From cumulative to exact rank.* For a free diagonal and $0≤t≤n$,
#block[
  #set math.equation(numbering: none)
  $ (1-q)^n pr_p (rk A≤t)≤pr_p (rk A=t). $
]
Here is a short extension of the flip argument in #cited("OAI")[Lemma 2.4]. Fix all off-diagonal entries. If one diagonal gives rank at most $t$, some diagonal gives rank exactly $t$. Indeed, below rank $t$ choose a nonzero kernel vector $v$ and a coordinate $i$ with $v_i≠0$. Flip bit $i$ on the diagonal, adding $c e_i e_i^T$ with $c≠0$. For any new kernel vector $x$, multiplication by $v^T$ gives $c v_i x_i=0$. The new kernel is exactly the old one cut by $x_i=0$. Thus each step raises rank by one.

The diagonal attaining $t$ has conditional probability at least $(1-q)^n$. Averaging proves the inequality. In fact over any field, allow an arbitrary finite law of the off-diagonal entries. Given these entries let the diagonal positions be independent, each with two distinct possible values, both of probability at least $d_i≥0$. The same proof gives the factor $product_i d_i$ in place of $(1-q)^n$. For a fixed diagonal, including a graph’s zero diagonal, we need another argument.

*The last two ranks.* For either diagonal convention and $2≤t≤n$,
$
  pr_p (rk A≤t-2 thin | thin rk A≤t)≤n/(n-t+2) q^(n-t+1).
$
Indeed a matrix of rank at most $t-2$ has at least $n-t+2$ vertices removable without changing rank by @schur. For each fixed vertex, given a remaining matrix of rank $s≤t-2$, every filling has rank at most $t$. Preserving $s$ requires the new column above its diagonal to belong to a fixed $s$-space, with probability at most $q^(n-1-s)$. Sum over vertices.

For a free diagonal each matrix of rank $t-1$ admits at least $n-t+1$ flips to rank $t$ by the kernel argument above. A rank-$t$ matrix has at most $t$ reverse flips, since their coordinate vectors must lie in its image. Each forward flip multiplies the probability by at least $(1-q)/q$. Thus
$ pr_p (rk A=t)≥frac((1-q)(n-t+1),q t) pr_p (rk A=t-1). $
Thus with a free diagonal, exact rank carries a fraction of the cumulative probability bounded below on compact subintervals of $0<t/n<1$.

== Lower probability constructions

Two exposure estimates let us attain exact rank with probability bounded below after fixing the required entries.

#lemma(number: "E", name: "attaining the available rank")[
  Let $q<1$ bound the largest atom of each independent new entry.
  + Start with a fixed symmetric matrix of nullity $d$. Adjoin $a<=d$ vertices one at a time. The new off-diagonal entries are independent. The new diagonal entries may be prescribed. With probability at least $product_(j=1)^a (1-q^(d-j+1))$, the rank increases by $2a$.
  + A symmetric matrix with independent upper entries including the diagonal is nonsingular with probability bounded below in terms of $q$ alone. For a hollow symmetric Bernoulli matrix $V$ of order at least two this conclusion holds both for $V$ and for $V-lambda J$ with any real $lambda>1$, uniformly in the order and in $lambda$.
] <expose-rank>

#proof[
  If the current nullity is $d>0$, the probability that the next column above its diagonal lies in the old column space is at most $q^d$. Project that space injectively onto a set of coordinates and expose them first. The other $d$ entries are prescribed. A column outside the space increases the rank by two, since the new column and then the new row each increase it by one. This proves the first assertion. The product is at least $product_(j>=1)(1-q^j)>0$.

  For the second assertion let $D>=1$ satisfy $q^D<=1/6$. Write $d'$ for the next nullity. Always $d'<=d+1$. For $d>=D$ the conditional mean of $2^(d')$ is at most $(1/2+3q^d/2)2^d<=3 dot 2^d/4$. For $d<D$ it is at most $2^D$. Starting at an invertible block, iteration gives $bb(E) 2^d<=4 dot 2^D$ at every subsequent step.

  At nullity zero a random diagonal keeps the matrix invertible with probability at least $1-q$ by the scalar Schur complement. In the hollow cases start at order two. If the off-diagonal entry is one, the determinant is $-1$ for $V$ and $2lambda-1$ for the shift. The probability of this first step is bounded below since $p>=1-q$. An invertible prefix $U$ of order at least two has a nondiagonal inverse. For $V$ this follows from the zero diagonal, and in the shifted case all off-diagonal entries are nonzero. In the Schur complement the coefficient on the product of two fresh bits $i,j$ is $-2(U^(-1))_(i j)$. Choose it nonzero. After fixing the other bits at least one of the four assignments keeps the matrix invertible, by taking the mixed difference. Its probability is at least $(1-q)^2$.

  Reserve the last $D+3$ steps. At their start the nullity is at most $D+3$ with probability at least $1/2$ by the moment bound. If fewer steps are available, start at the initial invertible block. At every reserved step require a decrease of nullity while positive and continued invertibility otherwise. Each conditional probability is at least $(1-q)^2$, proving the claim.
]

*Zero at least as likely as one.* For $p<=1/2$ force any free diagonal to zero at cost $O_p (n)$. Leave a $t$-vertex graph free and forbid all other edges. By @expose-rank it is invertible with probability bounded below in terms of $p$. This gives $binom(t,2)$ free edges.

For the second branch let $a$ hubs have all incident edges free. At even rank put $a=t/2$ and zeros elsewhere. At odd rank put $a=(t-3)/2$ and prescribe just one triangle elsewhere, costing a constant extra factor. The prescribed block has rank $t-2a$ and nullity at least $a$. Apply @expose-rank. The $binom(a,2)+a(n-a)$ free edges give the second branch within $O(n)$.

*Ones more likely, free diagonal.* Leave a block of order $t-1$ free, with ones elsewhere. Merge identical complementary rows and columns and take the Schur complement of the remaining one. The free block minus $J$ has independent upper entries including the diagonal, so @expose-rank gives rank $t-1$ with probability bounded below.

Alternatively put $h=1$ for odd $t$, $h=2$ for even $t$, and use $(t-h)/2$ hubs. Prescribe $J$ on the complement, changing one diagonal entry to zero for $h=2$. This block has rank $h$, so @expose-rank again gives exact rank with probability bounded below. Both branches lose $O_p (n)$ bits.

*Ones are more likely and the diagonal is zero.* Take $2<=h<=t$. On the first branch leave the induced graph on $a=t-h$ vertices free, join them completely to all others, and prescribe a balanced complete $h$-partite graph on the remaining $m=n-a$ vertices. Merging the vertices in each part gives a principal block $J_h-I_h$ of rank $h$. Its Schur complement on the free vertices is
#block[
  #set math.equation(numbering: none)
  $ V-frac(h,h-1)J_a . $
]
Apply @expose-rank, with the empty and one-vertex cases nonsingular directly. On the second branch take $h$ of the same parity as $t$, $a=(t-h)/2$ hubs and the same prescription on the other vertices. Add the hubs by @expose-rank. Both events attain rank $t$ with a conditional probability bounded below uniformly in $n,t,h$ for fixed $p$.

The free edge counts are $f=binom(a,2)$ and $f=binom(a,2)+a(n-a)$ respectively. The number $z$ of forced absent edges satisfies $z=sum_i binom(m_i,2)<=m^2/(2h)$ for balanced part sizes $m_i$. Before requiring exact rank the probability is $p^(M-f-z)(1-p)^z$. Choose the branch attaining $F$ and $h=sqrt(t)+O(1)$ with the required parity. Thus for either rank relation,
$ I_p (n,t)<=log_2 (1/p)(M-F(n,t))+O_p (n sqrt(t)+n^2/sqrt(t)). $
The error divided by $n^2$ tends to zero uniformly for $n>=t->infinity$. Choosing $h=sqrt(n)+O(1)$ instead gives error $O_p (n^(3/2))$ for $t>=sqrt(n)$. Together with the upper bound on cumulative mass this proves @biased-rate.

#remark[
  There is a secondary estimate for $p>1/2$ in the hollow model for $2<=t<=n$ with either rank relation, also at $t=1$ for cumulative rank.
  $ I_p (n,t)=M log_2 (1/p)+(n^2/(2t))log_2 (p/(1-p))+O_p (n t). $
  For $t≥2$, Akbari, Cameron and Khosrovshahi #cited("ACK")[Proposition 17] already identify the balanced complete $t$-partite graph as an edge maximizer at rank $t$. We give a degree argument that will also control the row counts in @unequal-sharp. A graph of rank at most $t$ has no $(t+1)$-clique. Its complement therefore has independence number at most $t$. If the complement has degrees $d_i$ and $z$ edges, a random ordering gives an independent set of expected size $sum_i (1+d_i)^(-1)>=n^2/(n+2z)$, so $z>=n^2/(2t)-n/2$. Each allowed graph has probability at most $p^M ((1-p)/p)^z$, and recording a principal pivot and its cross entries gives at most $2^(O(n t))$ graphs. In the other direction, one balanced complete $t$-partite graph has at most $t/8$ additional missing edges beyond that bound and has rank $t$ when $t>=2$. This determines the secondary term for $t=o(sqrt(n))$. Its coefficient at $t asymp sqrt(n)$ remains open.

  In particular at $t=floor(n^(1/3))$ the excess over $log_2 (1/p)(M-F(n,t))$ has order $n^(5/3)$, whereas $n t$ has order $n^(4/3)$. This explains the different errors in @biased-rate. For a single upper bound one may take the reverse error to be $O_p (n^(3/2)+n^2/t)$ throughout. Use this remark for $t≤sqrt(n)$, where $F(n,t)≤n t≤n^(3/2)$, and the choice $h=sqrt(n)+O(1)$ above for larger $t$.
]

#proposition(name: "comparison of two dense hollow templates")[
  Let $p>1/2$ with hollow diagonal. Write $ell=log_2(1/p)$, $D=log_2(p/(1-p))$ and $rho=t/n$ near $4/5$. For $1≤h≤t$ use the two dense hollow constructions above, with $a=t-h$ free vertices in the first and $a=floor((t-h)/2)$ hubs in the second. Both force rank at most $t$ by merging each part in the first and deleting the hubs in the second. Write $I_"tw",I_"ind"$ for their minimum negative binary log probabilities with one placement per $h$. These costs compare only the specified families. Then respectively
  $
    I_"tw"&=ell(M-F_0)+n^(3/2)(1-rho)sqrt(2 ell rho D)+O_p (n), \
    I_"ind"&=ell(M-F_1)+n^(3/2)(1-rho/2)^(3/2)sqrt(ell D)+O_p (n).
  $
  Thus the comparison changes sign within $O_p (1)$ ranks of $t_*=4n/5-c_p sqrt(n)$, where
  $ c_p=2((3/5)^(3/2)-sqrt(8/5)/5)sqrt(D/ell). $
] <dense-template-comparison>

#proof[
  With $f$ free edges the cost is $ell(M-f)+D z$ where $z=m^2/(2h)-m/2+O(h)$ counts the missing edges in the balanced partition of $m$ vertices. Since the excess over the quadratic term is at least $Omega_p (n h+n^2/h)-O_p (n)$, comparing with $h$ near $sqrt(n)$ restricts minimizers to $h=Theta_p (sqrt(n))$. Indeed $F_0-f≥t h/2$ in the first and $F_1-f≥(n-t/2)h/2$ in the second, with $m=n-a=Omega(n)$ in both. Up to $O_p (n)$ the excesses are then
  $
    ell t h+D(n-t)^2/(2h), quad
    ell(n-t/2)h/2+D(n-t/2)^2/(2h).
  $
  Minimize by AM–GM and round within two, respecting parity on the second branch. The difference of the main terms vanishes to $O_p (n)$ at $t_*$ and has derivative $-ell n/2+O_p (sqrt(n))$ within $O_p (sqrt(n))$ of $4n/5$, staying negative of order $n$ nearby.
]

*Allowing all placements.* Fix the $a$ free vertices for the first construction or the $a$ hubs for the second. The balanced partitions give disjoint events numbering $2^(m log_2 h+O(h log_2 n))$ by multinomial counting. Varying the special vertices and $h$ costs at most $n+log_2 t$ more bits. As $n log_2 n=o(n^(3/2))$, minimizers still have $h=Theta_p (sqrt(n))$. For these $h$ subtract $m log_2 h+O_p (n)=(m/2)log_2 n+O_p (n)$ from the fixed-placement costs. Thus the first cost minus the second increases by $frac(t log_2 n,4)+O_p (n)$. Since the slope is $-ell n/2+O_p (sqrt(n))$ and $t_*=4n/5+O_p (sqrt(n))$, the comparison now changes sign at $t_*+frac(2 log_2 n,5 ell)+O_p (1)$. Both locations persist for exact rank by @expose-rank at the rounded choices.

// ---------------------------------------------------------------- 9
= Consequences, extensions and limits of stability <consequences>

What survives a change of alphabet? For signs one can transfer the answer exactly by removing a border. More general weights require the argument in @grid-proof. For the structure of a typical graph, one can go directly to @sharp-structures. The level bounds and the principal-block lemma give the two conditional alternatives. We count again on the small principal rank side to improve the error, then compare adjacent orders. Together the estimates control changes as the rank varies.

== Exact identities for symmetric sign matrices <sign-section>

Write $N_(plus.minus,"free")$ for symmetric matrices with entries in ${-1,1}$ and a free sign diagonal, and $N_(plus.minus,+)$ when every diagonal entry is $+1$. For $1<=t<=n$ and $diamond in {=,<=}$,
$ N_(plus.minus,"free")(n,diamond t)=2^n N(n-1,diamond(t-1)), $
$ N_(plus.minus,+)(n,diamond t)=2^(n-1)N_0 (n-1,diamond(t-1)). $ <sign-identities>
The empty matrix has rank zero. The normalization for free-diagonal singularity in #cited("OAI")[Lemma 2.1] gives both counts, transferring @main with the indicated shifts. For fixed positive diagonal the rank shift also appears in Ghorbani’s shifted Seidel matrix after adding an isolate #cited("Gho")[§1.2, p. 4].

#proof[
  Given a sign matrix $M$, put $epsilon=M_(11)$ and let $D$ be diagonal with $D_(i i)=epsilon M_(1i)$. Then $D_(11)=1$, and the first row and column of $epsilon D M D$ are all ones. Its remaining block is $J-2B$ for a symmetric binary matrix $B$. The Schur complement of the upper-left one is $-2B$, so $rank M=1+rank B$. Conversely, $B$, $epsilon$ and the other $n-1$ signs of $D$ determine $M$ uniquely, giving $2^n$ choices. Fixing every diagonal sign to one forces $epsilon=1$ and makes $B$ hollow, leaving $2^(n-1)$ choices. The fixed $+1$ diagonal is a different model from a zero diagonal with signs off it.
]

== Fixed finite alphabets, weights and alternating matrices <alphabet-section>

The entries may now be complex. We use the ordinary transpose even over $CC$. Every strict upper position has its own finite set of choices and its own weights. A matrix has the product of its strict upper weights. Write $W$ for the sum of these products. Diagonal choices each count once.

#proposition(name: "weighted finite grids")[
  Fix $a>1$, a finite pool of complex numbers and $epsilon in {1,-1}$. At each strict upper position assign weights in $[0,1]$ to the pool elements, with sum at most $a$. Impose $A^T=epsilon A$. Permit any prescribed diagonal sets from the pool enlarged by zero, with diagonal zero for $epsilon=-1$. Uniformly for $2<=t<=n$ and all these weights and sets,
  $ W(rk A<=t)<=a^(F(n,t)+O(n t omega_t)). $
  The constant is uniform for a fixed pool and $a$ in a compact subinterval of $(1,infinity)$. At ranks zero and one a bound $a^(O(n))$ suffices.

  In particular allow at most $a$ choices per strict upper position, each of weight one. If there are exactly $a$ in each, including zero, and the diagonal permits zero, the logarithm to base $a$ of the count equals $F(n,t)+O(n t omega_t)$ both at rank $t$ and up through rank $t$, excluding exact odd rank for alternating matrices. Thus
  $ log_3 \#{A^T=-A, A_(i j) in {-1,0,1}, rk A<=t}=F(n,t)+O(n t omega_t). $
] <alphabet-extension>

For example, let all entries, including the diagonal, lie in a fixed finite pool. Suppose the strict upper entries are independent with atom masses at most $q<1$. Use their probabilities divided by $q$ and take $a=1/q$. For either transpose sign the probability of rank at most $t$ is at most $q^(M-F(n,t)-O(n t omega_t))$, where $M=binom(n,2)$. The diagonal may depend on the other entries since we sum over its allowed choices. There is no requirement that the off-diagonal laws be identical.

The proof in @grid-proof preserves marked density across the coordinates of a fixed number field. Carrying weights through projection retains the leading term. Grouping outside columns in batches at most the pivot order avoids a $log_2 n$ cost per column.

For a common $a$-element alphabet in the free symmetric model, subtracting one alphabet element times $J$ also gives the matching cumulative count for $t>=2$ even if zero is absent. Apply the lower construction at $t-1$ and shift back, changing rank by at most one and $F$ by $O(n)$. At $t=2$ a constant matrix suffices within the stated error. For $t=1$ the cumulative count is between one and $a^(O(n))$. A nonzero-only alphabet has no rank-zero matrix. The shift does not supply a hollow or alternating lower bound. With only $plus.minus 1$ above the diagonal, either a hollow symmetric or an alternating matrix reduces modulo two to $J-I$, of rank at least $n-1$.

*Independent entries.* For comparison, @weighted-incidence also gives the square case of the independent-entry bound in #cited("RF")[“Coranks proportional to the size”]. Use the binary weights and notation of @weighted-lists. For $0≤k≤m≤s$ the total weight of binary squares of order $m$ and rank at most $k$, weighting *all* entries, satisfies
$ L(W)≤m k+O_p (s^2/T). $ <sharp-square>

#proof[
  Work at exact rank $k>0$. Choose a nonsingular minor of order $k$ at cost $k^2+O(s)$, including positions. By @rankfact the remaining $m-k$ row words and $m-k$ column words of length $k$ determine the rest. Each row must accept every column under the inverse of the minor.

  Start with all column words as candidates. While their weight exceeds one and some remaining row accepts at most a fraction $s^(-beta/2)$ in weight, record its position and value and keep only accepted columns. There are at most $1+frac(2k log_2 b,beta log_2 s)$ such rows, each costing $O(s)$ bits, so the record costs $O_p (s^2/T)$. If the remaining column weight is at most one, the rows cost at most $k(m-k)$. Otherwise all unrecorded rows are heavy into the surviving column set. The product of the two set weights, each enlarged to one if smaller, is at most $b^(k+O_p (s^(1-beta)+log_2 s))$ by @weighted-incidence, or by projection if one weight is below one. Raising to $m-k$ bounds the remaining list cost by $k(m-k)+O_p (s^2/T)$ even if some rows were already recorded. Add the minor cost and sum over ranks, including the single zero matrix.
]

== Typical matrices on both sides of the crossing <block-section>

Use @binary-weights with $0<p<1$ fixed. Conditioning on rank gives the uniform law for fair bits.

At actual rank $s$ any _basis_ of $s$ independent rows $I$ gives a pivot $U=A[I,I]$. Let $C_p (U)$ be its completion weight at rank $s$ under the given diagonal convention, omitting pivot and diagonal weights. The _discrepancy_ on a rectangle is the absolute value of the sum of $A_(i j)-p$ over its ordered pairs, restricted to the specified positions.

#theorem(name: "two alternatives, including the crossing", main: true)[
  Fix a compact subinterval of $(0,1)$ for $t/n$. For $1/T_t≤u≤c$ and large $n$, condition on either rank relation under either diagonal convention. Except with probability at most $b^(-u n^2/2)$, we have $s=t-O(u n)$ and exactly one of the following alternatives. The choice is common to all bases.

  + *Free pivot.* For every basis $I$, $C_p (U)≤b^(O(u n^2))$. Each rectangle of area $a$ inside any such pivot has discrepancy $O(n sqrt(u a))$, and every principal submatrix of a pivot has nullity $O(sqrt(u) n)$. If $p≠1/2$, the rows outside $I$ have joint rank $O(u n)$, and only $O(u n^2)$ entries outside the pivot differ from the more likely bit.
  + *Small principal rank.* For every basis $I$,
    $ L(C_p (U))=s(n-s)/2+O(u n^2). $
    Some set of $n-floor(t/2)$ vertices induces a block of rank $O(sqrt(u) n)$. Outside that square all rectangles have discrepancy $O(u^(1/4)n^2)$. If $p≠1/2$, the bounds improve to $O(u n)$ and $O(sqrt(u)n^2)$ respectively, and only $O(u n^2)$ entries inside the square differ from the more likely bit.

  The first requires $t≥4n/5-O(u n)$, the second $t≤4n/5+O(u n)$. All constants, including $c>0$, may depend on $p$ and the interval.
] <sharp-structures>

For $t/n$ a fixed positive distance from $4/5$ the appropriate alternative holds with exponentially small exceptional probability at every fixed tolerance. Taking $u=1/T_t$ puts the change of dominance inside a band of width $O(n slash log_2 n)$. In particular, at fair weights the second alternative gives a principal block of rank $O(n/sqrt(log_2 n))$. Small rank alone permits many edges.

To count even the less frequent structure we need a partition defined on *all* matrices. Let $cal(E)_1$ be the event that some principal block of order $n-floor(t/2)$ has rank at most $n/10$, and let $cal(E)_0$ be its complement. The constant $1/10$ is convenient because this block must meet any basis in about $2n/5$ or more indices when $s$ and $t$ are close to $4n/5$.

#theorem(name: "separate branch estimates")[
  There exists $delta_p>0$ such that for $|t/n-4/5|≤delta_p$, $i=0,1$, either diagonal convention and $diamond in {=,≤}$,
  $
    L(pr_p (rk A diamond t, cal(E)_i))=F_i (n,t)-M+O_p (n^2/T_t).
  $
  For $1/T_t≤u≤c$ and large $n$, conditional on both events on the left, we have $s=t-O(u n)$ and the corresponding alternative in @sharp-structures, with the same form of exceptional probability. Here $i=0$ gives the free pivot and $i=1$ the small principal rank. The location requirements on $t$ in that theorem apply only before conditioning on $cal(E)_i$.
] <sharp-odds>

The difference of the two estimates locates the crossing to within $O_p (n/T_t)$ ranks. To see how quickly the odds change, @adjacent compares nearby orders directly. We then vary the rank in @width-rank.

== How the alternatives separate <sharp-bases>

The key geometric step is to locate the small principal block when there are many completions. Here is the form we need. The weight in the hypothesis includes both the pivot and its completion.

#lemma(name: "from many completions to a small principal rank")[
  Let $s/n$ lie in a compact subinterval of $(0,1)$ and fix $D>0$. Let $1/T_n≤u≤c$, with $c$ sufficiently small, and let $n$ be sufficiently large. Suppose a family of rank-$s$ matrices has total weight at least $b^(F_1(n,s)-D u n^2)$, and each member has a pivot at level $j_p (U)≥s/2-D u n$. Some member has a principal block of order $n-floor(s/2)$ and rank $O(sqrt(u)n)$, improved to $O(u n)$ if $p≠1/2$. The constants can depend on $D,p$ and the interval.
] <block-rate>

In @block-proof we choose one pivot $U$ with many completions, then one projection $E^T$ valid for every large orthogonal pair on $U$. Partitioning the remaining columns into sets with orthogonal partners lets us bound the number of projected arrays and fix $E^T Z$ at a cost of $O(u n^2)$ in log weight. At fair weights @block-arrays converts that loss to a rank bound of order $sqrt(u)n$. At unequal weights @sharp-contraction gives order $u n$. We apply the lemma to the family failing the small principal rank alternative, so a single successful member suffices.

#proof(of: [@sharp-structures and @sharp-odds])[
  First mark a pivot and bound the weight near either end of the level interval. A matrix can occur with several marked pivots. We show that, apart from negligible weight even on the scale of the rarer part, all its pivots give the same end and the principal-block test identifies it.

  *Weight at each end.* For $j=j_p (U)$ take $i=0$ if $j≤s/4$ and $i=1$ otherwise. With $m=|j-i s/2|$, @sharp-sum before errors gives
  $ F_i (n,s)+(-1)^i (n-5s/4)m-c_1 s m. $
  Replacing $s$ by $t$ here adds $t-s$ times
  $
    cases(
      (t+s)/2-(5/4+c_1)m≥t/2 & (i=0),
      n/2-(t+s)/8+(5/4-c_1)m≥n/4 & (i=1),
    )
  $
  since $m≤s/4$. For $G=F(n,t)$ interpolation bounds the first two terms at $t$ by $G$. For the full event keep this $G$ throughout. When $|n-5t/4|≤c_1 t/2$, we may also run the argument separately at each end with $G=F_i (n,t)$, retaining half the saving on $m$. Thus in either case the log weight is at most
  $ G-min(t/2,n/4)(t-s)-c_1 t m/2+O_p (n^2/T_t), $ <local-sum>
  including ranks, levels and positions. Bounded ranks cost $O(n)$ directly.

  At each step discard weight $O(b^(G-u n^2))$, choosing constants successively and the upper limit $c$ on $u$ last. Since $u≥1/T_t$ we may require
  $ s=t-O(u n), quad m=O(u n) $ <near-ends>
  for every pivot at the given end. Its log weight including completions, summed as in @sharp-sum, is then at most $F_i (n,t)+O(u n^2)$. Thus for the full event the location conditions follow from $F_0-F_1=5t(t-4n/5)/8$.

  *End zero.* By @qr-count, $L(C_p (U))≤O(u n^2)$. As $G≥s^2/2$ we may discard any pivot event of probability at most $b^(-C u n^2)$ for independent Bernoulli $p$ upper entries with any fixed diagonal and sufficiently large $C$. Diagonals cost $O(n)$ bits.

  A rectangle of ordered area $a$ has at most $sqrt(a)$ diagonal terms. The squared ranges of independent off-diagonal contributions sum to at most $2a$ by symmetry. A centered variable of range length $h$ has exponential moment at most $exp(lambda^2 h^2/8)$ by bounding the second derivative of its log moment by $h^2/4$. Optimize and sum over rectangles to obtain discrepancy $O(n sqrt(u a))$.

  For each integer $v≥0$ before imposing invertibility,
  $ pr_p (exists S: |S|-rk U[S,S]≥v)≤3^s q^binom(v,2). $ <pivot-nullity>
  Indeed choose $S$ and a row basis $P subset.eq S$ there in at most $3^s$ ways. Given all entries except the principal square on $S without P$, @schur prescribes that square, fixing at least $binom(v,2)$ independent bits. Different biases with the same atom bound work too. Take $v=ceil(C' sqrt(u)n)$ for large $C'$.

  At unequal bias call the less likely bit _atypical_, of weight $theta=(1-q)/q<1$. The last bound of @qr-count excludes fair levels above $C u n$ at cost $C u n s/4-O(s^2/T_s)$ in pivot log weight, still charging completions at $p$. The fair list bound then leaves only $b^(O(u n^2))$ completions. More than $C' u n^2$ atypical entries outside the pivot cost a factor $theta^(C' u n^2/2-O(n))$, enough for large $C'$.

  *End one.* Put $R=n-s$. By @qr-count summed pivot weight is at most $b^(3s^2/8+O(u n^2))$ and $L(C_p (U))≤R s/2+O(u n^2)$. The same pivot estimate times $b^(R s/2-C u n^2)$ excludes smaller completion weights since $3s^2/8+R s/2=F_1(n,s)≤G$.

  At each actual rank apply @block-rate to the matrices with a retained end-one pivot but no square as asserted. By @near-ends the rank ratio stays in a compact subinterval of $(0,1)$ and $j_p (U)≥s/2-D u n$ for large fixed $D≥2$. If this family had weight at least $b^(G-2u n^2)$ it would satisfy the hypotheses of the lemma since $G≥F_1(n,s)$. Its conclusion contradicts the defining failure. For the surviving matrices shorten the square to order $n-floor(t/2)$ and sum the exceptions over $s$. Specify the square of rank $r$ by positions and basis rows at cost $O(n r+n)$. Remaining positions give log weight at most $F_1(n,t)+O(n)$. The same rectangular estimate there with $u$ replaced by $sqrt(u)$ covers this cost. At unequal bias $r=O(u n)$, so the original $u$ suffices and the same factor $theta^(C' u n^2/2-O(n))$ excludes too many atypical entries inside.

  *Separation.* The small square meets any basis in at least $s-floor(t/2)$ indices, giving principal nullity at least $t/2-O(sqrt(u)n)$. For small $c$ this excludes end zero on the same matrix. Near the crossing take a small fixed $v_0$ for $u$. The square certifies $cal(E)_1$, whereas an end-zero pivot rules out that event since even rank $n/10$ gives nullity at least $s-floor(t/2)-n/10$. Thus the wrong event at end $i$ costs weight $O(b^(F_i (n,t)-v_0 n^2))$. Shrink the neighborhood until $|F_0-F_1|≤v_0 n^2/4$. Within $cal(E)_i$ the weight with any opposite-end pivot is thus $O(b^(F_i (n,t)-3v_0 n^2/4))$. Sum @local-sum for the rest and multiply by $q^M$ for the probability bound. For the structural claim use the end-$i$ tests at $G=F_i (n,t)$ and $u≤3v_0/4$.

  Now whenever end zero holds throughout at unequal bias, all but $O(u n)$ exterior rows have fewer than $min(p,1-p)s/4$ atypical entries. Extend any independent set among these to a basis. Against it the set gives discrepancy at least a fixed fraction of the rectangle area $a$, hence $a=O(u n^2)$. This proves the exterior rank assertion.

  The exact-rank constructions of @biased-section give lower log probabilities $G-M-O_p (n^(3/2))$ also in the required parts. Near the crossing the second has its prescribed small square. Every candidate for $cal(E)_1$ in the first meets the free block in at least $t/2-O(sqrt(n))$ indices. By @pivot-nullity all intersections have rank above $n/10$ except with probability $b^(-Omega(n^2))$, while @expose-rank costs only a bounded factor. Dividing all exceptional probabilities by these lower bounds gives at most $b^(-u n^2/2)$.
]

*Linear containers for typical matrices.* Put $h=floor(t/2)$ and $m=n-h$. In the small principal rank alternative fix the set $S$ of $m$ vertices and the binary symmetric block $C$ there, of rank at most $r$. Let this block range over the rational span of $C$ and vary all other symmetric entries freely, respecting the diagonal convention. The upper rank is at most $2h+r$. The dimension is
$ h m+binom(h,2)+bold(1)_"free" h+bold(1)_(C≠0)=F_1(n,t)+O(n). $
There are at most $2^(2 n r+O(n))$ choices of $(S,C)$ by storing the basis rows.

In the free pivot alternative with $p≠1/2$, fix all entries outside a pivot and allow scalar multiples there. The symmetric matrix of these entries with zero pivot has rank $O(u n)$, at most twice the joint rank of the exterior rows. Hence the upper rank is $t+O(u n)$ and the fixed entries cost $O(u n^2)$ bits by the same basis storage argument. Taking $u=1/T_t$ gives $2^(o(n^2))$ rational linear spaces of upper rank $t+o(n)$ covering a conditional proportion tending to one at fixed unequal bias. For fair bits this conclusion holds on compact subintervals of $(0,4/5)$.

== A power saving on the small principal rank side <branch-saving>

#theorem(name: "small principal rank branch")[
  In the logarithmic probability estimate of @sharp-odds for $i=1$ the error improves to $O_p (n^(2-beta))$ with the fixed $beta$ from @weighted-lists. The same error holds in @biased-rate on compact subintervals of $0<t/n<4/5$.

  Let $cal(H)$ be the intersection of the rank event with $cal(E)_1$ in the first setting and the rank event alone in the second. For either rank relation and either diagonal convention, uniformly for integers $x≥0$,
  $ pr_p (D_1(A)≥x thin | thin cal(H))≤b^(-c x^2+O_p (n^(2-beta))), quad
    D_1(A)=min_(|S|=n-floor(t/2)) rk A[S,S]. $
  The constant $c>0$ and the implicit constants may depend on $p$ and the interval.
] <small-branch>

For the improvement to $O((n T_n)^(4/3))$ at fair weights see @small-fixed. The proof will also let us improve the estimate at unequal bias in @unequal-sharp.

Start with a principal square of the required order and minimum rank $r$. Either a small part of it witnesses that the rank resists deletion, or deleting $floor(r/2)$ positions reduces the rank to at most $r/8$. In the first case we save on the witness. In the second we save on the entries needed to return to the required order.

#proof(of: [@small-branch])[
  Put $h=floor(t/2)$ and $r=D_1(A)$. We use log weights as in @binary-weights, with constants allowed to depend on $p$ and the interval. We first bound the tail using @sharp-odds when conditioning also on $cal(E)_1$ and @sharp-structures on compact intervals below the crossing. Set $u=alpha x^2/n^2$ for $0<x≤n$. Fix $alpha>0$ small enough to meet the upper cutoff on $u$, ensure that the bound $O(sqrt(u)n)$ is less than $x$ and exclude the free pivot on those compact intervals. Then take $C_0$ large enough that $u≥1/T_t$ for $x≥R=ceil(C_0 n/sqrt(T_n))$, since $T_t=T_n+O(1)$. For $R≤x≤n$ the small principal rank alternative therefore gives $r<x$ outside the exceptional event, so $pr_p (r≥x thin | thin cal(H))≤b^(-alpha x^2/2)$. In particular at least half the probability of $cal(H)$ has $r≤R=o(n)$.

  We will bound the log weight at each $r≤R$ by
  $ F_1(n,t)-c r^2+O(n^(2-beta)). $ <small-target>
  For bounded $r$, specifying a minimizing square by its positions and basis rows costs $O(n)$ by @rankfact. The remaining entries cost at most $(n-h)h+h^2/2+O(n)=F_1(n,t)+O(n)$. We may therefore require $r$ large enough for the fixed tolerance in the witness estimate below.

  *Choosing the square.* Start with a minimizing square of order $n-h$. Choose a principal square $C$ of order $n-h-a$ and rank $s$, and $32s$ positions $S$ in $C$ inducing rank $s$, as follows.

  + *Reduction.* If deleting $a=floor(r/2)$ positions can leave rank $s≤r/8$, use the resulting square as $C$. Take any $S$ containing a pivot of $C$.
  + *Witness.* Otherwise take $a=0$, $C$ the original square and $s=r$. Choose $S$ so that deleting any $floor(r/2)$ of its positions leaves principal rank greater than $r/16$.

  For the witness, take a basis of the remaining rows of $C$ and remove those rows, repeating for 32 rounds with all columns retained. Pad the union to size $32r$, possible since $r=o(n)$. The first basis gives principal rank $r$ by @rankfact. A deletion of $floor(r/2)$ positions in $S$ hits one of the disjoint bases in at most $r/64$ places. That basis spanned all rows outside $S$, and by symmetry the corresponding columns spanned all columns outside $S$. Restore the outside columns to the surviving square, then the outside rows. At each step the new vectors modulo the surviving ones lie in the span of at most $r/64$ missing basis vectors. Thus surviving rank at most $r/16$ would give rank at most $r/16+2(r/64)=3r/32<r/8$ after restoration, a reduction.

  *The joining rectangle.* Arrange the labels so that
  $
    A=mat(C,B;B^T,U), quad H=h+a, quad m=n-H, quad l=rk[C,B]=s+H-d,
  $
  with $C$ of order $m$. Split $B=[X,Y]$ so the $H-d$ columns of $X$ form a basis modulo $col C$ of the columns of $B$. Use the same labels on both axes of $U$, with the original order inside each set. Thus $Y=X F+C G$ for a unique $F$ and some $G$. We use this dependence twice, first to constrain $U$ and then to count part of $Y$ jointly with $C$.

  Choose pivot positions $P_C subset.eq S$ of $C$ and put $K=C[P_C,P_C]$, $Z=C[:,P_C]$. By @rankfact $C=Z K^(-1) Z^T$, with empty factors for $s=0$. Eliminating $K$ leaves a zero square joined to the last $H$ positions by $B-Z K^(-1) B[P_C,:]$ with its zero pivot rows removed. The map $x |-> x-Z K^(-1)x[P_C]$ has kernel $col C$, so the rectangle has rank $H-d$ and kernel basis $Q=mat(-F;I_d)$. Use $Q$ as the last $d$ vectors in a basis on the $H$ positions. Reducing the rectangle to an identity block and zeros gives $2(H-d)$ more pivots. Using only $rk A≤t$ for either rank relation gives
  $
    rk (Q^T U Q+L_0)≤e=t-s-2(H-d)
  $
  where the contribution from eliminating $K$ is
  $ L_0=-(B[P_C,:] Q)^T C[P_C,P_C]^(-1) (B[P_C,:] Q). $
  Indeed the paired coordinates have block $mat(0,I;I,W)$ for some $W$. The $Q$ coordinates couple only to its second half and the inverse has zero lower right block. Thus the second elimination leaves the compression unchanged. In particular $e≥0$, and $C,B$ determine $L_0$ of rank at most $s$.

  *How many rows of $B$ can we leave until later?* Choose $|I|=floor(n/2)$ positions of $C$ containing $S$ and a row basis of $[C,X]$. This is possible since $l≤h+2r$, $32s=o(n)$ and $t/n$ stays away from one. The complement $I^c$ in $C$ has size $Delta=m-|I|≥delta n$ for some fixed $delta>0$. Given $C$ and $B[I,:]$, solve $Y[I,:]=X[I,:]F+C[I,:]G$. In any completion a relation among columns of $[C,X]$ on $I$ holds on all rows by the basis property. Thus two solutions have the same $F$ by independence modulo $col C$, then the same $C G$ everywhere. Neither requires knowing $X[I^c,:]$.

  Let $H-d-z$ be the maximum over shifts $c$ of the log weight of the family of binary pairs $(x,x F+c)$. Only shifts given by binary pairs matter. Using the most likely bit throughout both words gives weight at least one, while dropping output weights gives the upper bound $b^(H-d)$. Thus $0≤z≤H-d$. With $C,B[I,:]$ known, each row of $B[I^c,:]$ costs at most $H-d-z$, using the corresponding row of $C G$ as shift.

  This already handles large $d+z$. Store $C$ by basis rows at cost $O(n r)$, pay $|I| H$ for $B[I,:]$ and $H^2/2+O(n)$ for $U$. Since $m H+H^2/2=F_1(n,t)+O(n r)$, the total is at most $F_1(n,t)+O(n r)-Delta(d+z)$, including the index sets. For $d+z$ above a sufficiently large fixed multiple of $r$ this saves at least $n r≥r^2$. Henceforth $d,z=O(r)$.

  *Which columns on $I$ must we give first?* At a maximizing shift, the expected product weight of the output on Bernoulli $p$ inputs, zero on failure, is $b^(-z)$ by normalizing the input weights. As in @sharp-affine, @block-affine at fair weights or @sharp-contraction at unequal weights gives $F=J+N$ with $J$ a signed coordinate matrix and $rk N=O(z)$. At unequal weights $J=0$.

  Fix $epsilon>0$ small enough that $2epsilon |I|≤Delta$ uniformly. We can remove a set $D_0$ of $O_epsilon (z)$ rows of $N$ leaving rank $f≤epsilon z$. Indeed use the minimization in @deficiency-projection with an even parameter $k$ so large that $4mu_k≤b^(-1/epsilon)$. Its proof gives $|D_0|≤k rk N$ and $b^(-z)≤(4mu_k)^f$. It uses only that the success probability is at least $b^(-z)$, as follows from the expectation, and that on success $x N+c$ has at most four symbols per coordinate.

  Choose $f$ column labels $T$ forming a basis of $N$ after these rows are removed. Specify the index sets and partitions (including later basis positions), $J$ and $floor(z)$ first. This costs $O(n log_2 n)$ since each column of $J$ is zero or a signed unit vector. Sum over these choices even though they can depend on the completed matrix. Within a class $z$ varies by less than one, changing $Delta z$, $r z$ and $d z$ by $O(n)$ in all.

  Give $X[I,:]$ and $Y[I,T]$ at cost $|I|(H-d+f)$. Set $sigma=X[I,:]J$ and form
  #block(width: 100%)[
    #set math.equation(numbering: none)
    $ P=[X[I,D_0], Y[I,T]-sigma[:,T]], quad v=|D_0|+f=O(z). $
  ]
  For the $D=d-f$ remaining labels $j in T^c$ of $Y$, the extra columns $Y[I,j]$ lie in translates of
  $ col [C[I,:],P] $
  by the corresponding columns $sigma_j=sigma[:,j]$. Indeed subtract from $N[:,j]$ a combination of $N[:,T]$ leaving support in $D_0$. The same subtraction on $Y[I,:]-sigma=X[I,:]N+C[I,:]G$ leaves a vector in $col [X[I,D_0],C[I,:]]$.

  Thus $P$ and the shifts are known before counting $C$. Once we give $C$ and the extra columns we can count $B[I^c,:]$ without having specified $F,N$ or the coefficients of the combinations.

  *Cost of $C$ with the $D$ extra columns.* We claim an upper bound
  $
    m s/2-s^2/8+d s/2+E+O(r v+r^2/T_n+n^(2-beta)),
  $ <small-extra>
  where $E=0$ for a reduction and $E=-c_* r^2$ for a witness, with $c_*>0$. If $s=0$, $C$ is zero and projection gives cost at most $D v=O(r v)$ for the columns. Assume $s>0$.

  *The square on $S$.* Its log weight is at most $F_1(32s,s)+E+O(s^2/T_s)$. For a reduction use @binary-weight-bound at ratio $1/32$, counting bounded $s$ directly. For a witness $s=r$. At this ratio choose a fixed tolerance $u_*$ in @sharp-structures small enough to exclude the free pivot and force a principal square of order $32s-floor(s/2)$ and rank at most $s/16$. For large $s$ we have $1/T_s≤u_*$. Thus conditional on rank $s$ the witness has probability at most $b^(-u_* (32s)^2/2)$. Multiply by the rank probability from @biased-rate. Passing back to weight cancels the factor $q^binom(32s,2)$ and costs at most $O_p (s)$ more in the logarithm, since each allowed diagonal has probability at least $min(p,1-p)^(32s)$. This gives $E=-c_* r^2$ with $c_*=u_* 32^2/2$. In both cases $s^2/T_s=O(n+r^2/T_n)$ by splitting at $sqrt(n)$.

  *Ordinary rows.* Given the square on $S$, the rows of $Z$ outside $S$ determine the rest of $C$. Each entry uses a distinct unordered pair joining a position outside $S$ to $P_C$. We may drop the remaining weight factors. In any fixed order these rows form a compatible list under $K^(-1)$, repetitions allowed. A list of $j≤n$ such rows costs at most
  $ j s/2+O(s^2/T_n+n^(2-beta)). $
  Use @weighted-incidence at scale $n$ with $eta=n^(-beta/2)$, one label and pairing matrix $K$. Among current candidates $cal(A)$ let $cal(L)$ be the choices accepting more than a fraction $eta$ of the candidate weight. Since $cal(L) subset.eq cal(A)$, we get
  #block(width: 100%)[
    #set math.equation(numbering: none)
    $ W(cal(L))^2≤W(cal(L))W(cal(A))≤b^(s+O(n^(1-beta))). $
  ]
  Thus heavy choices cost at most $s/2+O(n^(1-beta))$ per row. In the notation of @list-recurrence take $G=N=b^s$. The light choices cost at most $s(1+frac(s log_2 b,log_2 (1/eta)))=O(s+s^2/T_n)$, the patterns cost $O(j)$ and the heavy errors sum to $O(j n^(1-beta))=O(n^(2-beta))$.

  The allowance $s/2$ for each of the $m-32s$ rows extends $F_1(32s,s)$ to $F_1(m,s)$ exactly. For $D=0$ this suffices. For $D>0$ we allow another $s/2$ per extra column and show how to share this allowance with $D$ rows if the columns cost more.

  *Testing the extra columns.* Extend $Z[I,:]$ by selected columns of $P$ to a basis matrix $V$ of width $q_0≤s+v$ for $col [C[I,:],P]$. The pivot rows already have rank $s$ on $Z$, so extend them to $q_0$ positions $J_0 subset.eq I$ with $V[J_0,:]$ invertible. Give the at most $v$ new rows of $Z$ outside $S$, each of length $s$, at cost $O(r v)$. This fixes $V[J_0,:]$.

  Start with every pair $(j,y)$ of an extra column label and a binary word of length $q_0$, with product weight on $y$. The word gives the proposed entries on $J_0$. For $i in I without (S union J_0)$ the row $Z[i,:]$ tests whether
  $
    V[i,:] V[J_0,:]^(-1)(y-sigma_j [J_0])+sigma_j [i] in {0,1},
  $
  where the expression on the left recovers the entry at $i$ in the translated space. Every actual labelled column passes every test. Once $Z$ is known, $y$ determines that column on $I$, so we may discard its weight factors off $J_0$.

  While the candidate weight exceeds $b^(s/2)$ and some unrecorded row accepts at most a fraction $eta$ of it, record the row position and its word in $Z$ and keep only accepted pairs. Starting at $D b^(q_0)$ we make at most
  #block(width: 100%)[
    #set math.equation(numbering: none)
    $ 1+frac(log_2 D+q_0 log_2 b,log_2 (1/eta))=O(1+r/T_n) $
  ]
  records, since $D,q_0=O(r)$. At $O(s+log_2 n)$ bits each this costs $O(n+r^2/T_n)$ in all. The ordered record determines the surviving set independently of the unrecorded rows.

  Write $w$ for the log weight of the surviving set. For any subsequent choice of $Z$ each extra column costs at most $w$, since we sum over just the surviving words of its label on $J_0$. If $w≤s/2$ the allowance suffices.

  Suppose $w>s/2$. By the stopping rule every unrecorded test row is heavy against this same set. At each such position $i$, @weighted-incidence bounds the log weight of possible heavy rows by $q_0+1-w+O(n^(1-beta))$.

  Indeed pad a row word of length $s$ to length $q_0$ with the most likely bit, of weight one. Translate the added coordinates to the selected entries of $P$ at $i$ and append a one. Send $y$ to $(y-sigma_j [J_0],sigma_j [i])$ and use $Pi=mat(V[J_0,:],0;0,1)$. The affine maps are injective for each label. The entries of $P,sigma$ are bounded integers, so the coefficients and $Pi$ are controlled at scale $n$ by @qr-controlled. The acceptance density exceeds $eta$ on the heavy rows against the survivors, giving the bound after subtracting $w$.

  Take the first $D$ unrecorded test positions in label order. They exist since only $O(r)=o(n)$ positions of $I$ have been excluded. Charge these rows independently at the heavy bound and each extra column at $w$ once $Z$ is known, allowing repeated words. Together they cost at most
  #block(width: 100%)[
    #set math.equation(numbering: none)
    $ D(q_0+1-w)+D w+O(D n^(1-beta))≤D s+O(r v+n^(2-beta)). $
  ]
  Here $D s$ is exactly the allowance for $D$ rows and $D$ columns, and $D(v+1)=O(r v+n)$. In either case use a *single* ordinary list for all remaining rows of $Z$ outside $S$, including those outside $I$. The rows given in $J_0$ or in the record were paid in full and need no list charge. Thus before errors the total allowance is
  #block(width: 100%)[
    #set math.equation(numbering: none)
    $ F_1(32s,s)+E+(m-32s+D) s/2=F_1(m,s)+D s/2+E. $
  ]
  The basis extension and the excess $D(v+1)$ cost $O(r v+n)$. The errors from $S$, the record and the light list choices total $O(n+r^2/T_n)$. The list patterns and both uses of the heavy bound contribute $O(n^(2-beta))$ more. Since $D≤d$, this proves @small-extra.

  *Cost on the last $H$ positions.* Write $j=rk J$. Given $C,B$, we claim that $U$ costs at most
  $ H^2/2-d^2/2-c_0 j^2+O(n+d(e+z)) $
  for some $c_0>0$. Replace $F$ by $J$ in $Q$ to form $Q_0$. Changing one factor at a time shows that $Q_0^T U Q_0+L_0$ has rank at most $e+2 rk N=O(e+z)$. Each entry before the known shift is a sum of at most four signed bits, hence has at most nine possible values. Store basis positions and basis rows of the shifted symmetric matrix at cost $O(n+d(e+z))$ by @rankfact. This fixes the compression, so
  $
    U_(Y Y)=Q_0^T U Q_0-J^T U_(X X)J + J^T U_(X Y)+U_(X Y)^T J.
  $
  The remaining $binom(H,2)-binom(d,2)$ strict upper bits and any free diagonal cost at most $H^2/2-d^2/2+O(n)$ before testing that the determined entries are binary.

  Put $g=floor(j/2)$ and split $2g$ independent columns of $J$ into two groups of $g$. Each such column $u$ selects a distinct row $rho(u)$ with a sign. For $u$ in the first group and $u'$ in the second, the last two terms above add signed bits from $U_(X Y)$ at $(rho(u),u')$ and $(rho(u'),u)$. All $2g^2$ bits are distinct. Freeze all other entries outside $U_(Y Y)$ and keep only the binary tests on this cross square. The selected bits have total weight at most
  $ b^(2g^2)(1-min(p,1-p)^2)^(g^2). $
  Indeed normalizing the full cube of these bits gives independent Bernoulli $p$ inputs. Each signed sum has three possible values, each of probability at least $min(p,1-p)^2$, and any fixed shift rules out at least one. The determined entries have weight at most one. Since $g≥j/3$ for $j≥2$, this proves the saving, with $j=0,1$ covered by the error.

  *Accounting.* For fixed labels, sum the following charges in order.
  #align(center)[
    #set par(justify: false)
    #table(columns: (95pt, 163pt, 142pt), align: left,
      tcell[Entries], tcell[Log weight bound], tcell[Additional error],
      [$X[I,:],Y[I,T]$], [$|I|(H-d+f)$], [—],
      [$C,Y[I,T^c]$], [$m s/2-s^2/8+d s/2+E$], [$O(r v+r^2/T_n+n^(2-beta))$],
      [$B[I^c,:]$], [$Delta(H-d-z)$], [—],
      [$U$], [$H^2/2-d^2/2-c_0 j^2$], [$O(n+d(e+z))$],
    )
  ]
  Each row bounds choices given the preceding data. The first and third charges satisfy
  #block(width: 100%)[
    #set math.equation(numbering: none)
    $ |I|(H-d+f)+Delta(H-d-z)≤m(H-d)-Delta z/2 $
  ]
  since $f≤epsilon z$ and $2epsilon |I|≤Delta$. The charge $m(H-d)+(H^2-d^2)/2$ equals $(n^2-(m+d)^2)/2$. The terms in $s$ give $((m+d)^2-(m+d-s/2)^2)/2$. The middle squares cancel. Since $m+d-s/2=n-(t-e)/2$, the sum is
  $
    F_1(n,t-e)=F_1(n,t)-e(2n-t)/4-e^2/8≤F_1(n,t)-n e/4.
  $
  Specifying the labels and rounding $z$ cost $O(n log_2 n)$ in all. We have $r v+d(e+z)=O(r(e+z))$ since $v=O(z)$ and $d=O(r)$. As $Delta≥delta n$ and $r=o(n)$, the savings $n e/4$ and $Delta z/2$ absorb this error, leaving an excess over $F_1(n,t)$ of at most
  #block(width: 100%)[
    #set math.equation(numbering: none)
    $ -c_2(n(e+z)+j^2)+E+O(r^2/T_n+n^(2-beta)) $
  ]
  for some $c_2>0$. A witness already saves $c_* r^2$ through $E$.

  In a reduction $2(H-d)≤t$, so adjoining the $Y$ positions to $C$ gives a principal square of order $m+d≥n-h$ and rank at least $r$ by minimality. The $Y$ positions need not be the deleted ones. Restore the $X$ columns, then the $X$ rows. By restricting to the $C$ positions we see that each step raises rank by at least
  $ rk[C,B]-rk[C,Y]=(s+H-d)-(s+rk F)=H-d-rk F $
  by independence of $X$ modulo $col C$. Vectors independent modulo the old span after restriction remain so before restriction. Hence
  $ r≤t-2(H-d-rk F)=s+e+2 rk F≤r/8+e+2j+O(z). $
  Squaring and using $0≤e,z≤n$ gives $r^2=O(n(e+z)+j^2)$. Thus both cases save a fixed positive multiple of $r^2$. For large $n$ this absorbs $O(r^2/T_n)$ with a fixed fraction to spare, proving @small-target.

  *Returning to probability.* Sum @small-target over $r≤R$ and multiply by $q^M=b^(-M)$. This bounds at least half of $pr_p (cal(H))$. The lower bound $b^(F_1(n,t)-M-O_p (n^(3/2)))$ follows from @biased-section below the crossing or the proof of @sharp-odds for the specified branch. Since $beta<1/2$, both the lower error and the $O(log_2 n)$ cost of the sum fit the claimed error.

  For $0≤x≤R$ sum only over $x≤r≤R$, retaining $-c x^2$, and divide by the same lower bound. Add the conditional tail above $R$, at most $b^(-alpha R^2/2)$. Reducing $c$ to at most $alpha/2$ covers this tail and the range $R≤x≤n$. For $x>n$ the event is empty.
]

=== The gain at fixed density <small-fixed>

#[
  #set math.equation(numbering: none)
  At fair weights put $B_n=(n T_n)^(2/3)$. We can replace $n^(2-beta)$ in both conclusions of @small-branch by
  $ B_n^2=(n log_2(n+2))^(4/3). $
  This uses @marked-rectangle. There are two changes in the accounting. Measure the complexity of the tests at the rank $r$ of the minimizing square. Use a small _constant_ acceptance threshold, paid for by the saving in $r^2$.

  Keep the initial cutoff $R=ceil(C_0 n/sqrt(T_n))$ and the tail estimate above it. The cut to $B_n$ will come only after the count. For $r≤R$ use the reduction or witness and all steps up to @small-extra unchanged. In particular $d,z,v,D,q_0=O(r)$ with constants fixed independently of the new threshold. When $s=0$ use the original projection bound. Bounded $r$ costs an extra $O(n)$ as before.

  Fix a large constant $J_*$ and put $eta=2^(-J_*)$. In @weighted-incidence at this density the log error at scale $S$ is $O_(J_*) (sqrt(S) log_2(S+2))$. Indeed the same choice of labels and weights leaves one value at density at least $eta/4$. Apply @marked-rectangle to the shifted table and project as in @weighted-lists.

  *Ordinary rows.* Apply this at each heavy step with $S=ceil(C r)$, for a sufficiently large fixed $C$, since the pairing matrix $K$ is binary of order $s≤r$. The possible heavy rows cost at most $s/2+O_(J_*) (sqrt(r) T_r)$ each. For the single list of all remaining ordinary rows the light choices in @list-recurrence cost at most $s+s^2/J_*$. The patterns cost $O(n)$.

  *Extra tests.* When $D>0$ the record now has at most $1+(log_2 D+q_0)/J_*$ entries. Including positions, its cost is $O(n T_n+r^2/J_*)$ with constant independent of $J_*$. There are still $D$ unrecorded test positions available. For $w>s/2$ apply the same incidence bound at scale $S$ separately at each such position. There is only one row label in that application and there are $D$ column labels. The padded maps and the matrix formed from $V[J_0,:]$ have bounded integer entries and dimensions $O(r)$, so @qr-controlled applies at this scale. The $D$ rows and columns now cost at most
  $ D(q_0+1-w)+D w+O_(J_*) (D sqrt(r) T_r)
    ≤ D s+O(r v+n)+O_(J_*) (D sqrt(r) T_r). $
  If $w≤s/2$ use the original allowance.

  *Absorbing both errors.* The square on the witness or reduction positions still costs its stated allowance with error $O(n+r^2/T_n)$. The remaining charges and the cancellation of the middle squares are unchanged. Thus the upper bound at rank parameter $r$ is
  $ F_1(n,t)-c r^2 + O(n T_n+r^2/T_n+r^2/J_*)+O_(J_*) (n sqrt(r) T_n). $
  Here $c$ and the first implicit constant are independent of $J_*$. Choose $J_*$ and then $n$ large enough to absorb the two quadratic errors in $c r^2/2$. Since $B_n^(3/2)=n T_n$, writing $r=x B_n$ bounds the last error by $c r^2/4+O(B_n^2)$.

  For the lower bound at fair weights use the second construction in @exact-lower. It has log count at least $F_1(n,t)-O(n)$ even for exact rank, and its large principal square has rank at most three, allowing for the triangle. Hence it lies in part one near the crossing. Free diagonal normalization costs only $n$ more bits. Summing as at the end of @small-branch gives both assertions, retaining the original tail for $x≥R$.

  *One side of the location bound.* At fair weights the first construction in @exact-lower has $F_0-O(n)$ bits. As in @sharp-bases, any competing square meets its pivot on at least $t-floor(t/2)$ vertices. By @pivot-nullity the excluded pivots cost a fraction $2^(-Omega(n^2))$ of all hollow $t$-blocks. Thus part zero retains $F_0-O(n)$ bits, and in the neighborhood of @sharp-odds
  $ log_2 frac(pr(cal(H)),pr(rk A diamond t,cal(E)_0)) ≤ -5t(t-4n/5)/8+O(B_n^2). $
  In particular the first rank $tau_n$ of @width-rank is at most $4n/5+O(n^(1/3) T_n^(4/3))$. The lower estimate $4n/5-O(n/T_n)$ is unchanged.
]

== Unequal weights <unequal-sharp>

#theorem(name: "second term for the small principal rank")[
  In the settings of @small-branch take $p≠1/2$, $m_0=n-t/2$ and $D=L(q/(1-q))$. Then
  $
    L(pr_p (cal(H)))=F_1(n,t)-M+
    cases(
      -sqrt(D) m_0^(3/2)+O_p (n T_n) & "if the diagonal is zero and" p>1/2,
      O_p (n) & "otherwise".
    )
  $
  Also $pr_p (D_1≥x thin | thin cal(H))≤b^(-c n x)$ for $x≥C sqrt(n)$ in the first case and $x≥C$ otherwise, with $c,C>0$ depending only on $p$ and the interval.
] <unequal-branch>

#proof[
  Repeat the accounting of @small-branch with a different square. Keep the notation of that proof, in particular $r=D_1(A)$ and $h=floor(t/2)$. For $R=n/sqrt(T_n)≤x≤n$ take $u=alpha x/n≥1/T_t$ in @sharp-odds and @sharp-structures. Choose $alpha$ so small that the unequal-bias rank bound is less than $x$ and, on the compact subinterval below the crossing, the free pivot is excluded. This gives the conditional tail $b^(-Omega(n x))$. It remains to count at $r≤R$.

  For $lambda=(r+1)/n$ and $k=ceil(K L(1/lambda))$, $K>8/D$, delete $a$ vertices of the minimizing square to minimize $a+k s$, where $s$ is the remaining rank. Thus $a≤k r=O(n(log_2 T_n)/sqrt(T_n))=o(n)$ and $s≤r$. Write $H=h+a$ and $m=n-H$ as before. The remaining square $C$ has $k$ disjoint row bases as in @deficiency-projection, since deleting $j$ rows drops rank by at most $j/k$ even with their columns deleted.

  *Cost of $C$.* Write $Z$ for its number of atypical strict upper bits. One basis has at most $(2Z+n)/k$ atypical bits. Encoding a basis with $l$ such bits costs $O(n+r s)+l L(1/lambda)$, since $binom(m s,l) lambda^l≤(1+lambda)^(m s)$. Hence after weighting by $b^(-D Z)$ the log cost is $A_C≤O(n+r s)$, including the sum over $l,Z$.

  For the dense hollow case let $d_i$ count zeros in row $i$, including the diagonal, and put $w=m/(s+1)$, $E=sum_i d_i-m w$. The random ordering argument in @biased-section gives $sum_i 1/d_i≤s+1$, so $sum_i (d_i-w)^2/d_i≤E$. Hence rows with $d_i≥2w$ have at most $4E$ zeros together. Some basis has at most $2s w+4E/k$ zeros, by averaging over the disjoint bases on the heavy rows and charging at most $2w$ per other row. Since $2Z=m w+E-m$, this yields
  $ A_C≤-D m^2/(2(s+1))+O(n T_n+r s). $
  Indeed $s w≤m$ and the coefficient of $E$ in the bound for $l L(1/lambda)-D Z$ is at most $4/K-D/2<0$.

  *Remaining costs.* Use the joining rectangle and $I$ as before, omitting $S$. We still have $s+H-d≤h+o(n)$ and $Delta≥delta n$ for some $delta>0$. In the row removal for $F$ use the same fixed auxiliary even parameter as before, independently of $k$. This gives $f≤epsilon z$ and $v=O(z)$ without requiring $z=O(r)$. For $d≥n/T_n^(1/4)$ the crude estimate $F_1(n,t)+O(n(1+k r))-Delta d$ already saves $Omega(n^2/T_n^(1/4))$. Otherwise $J=0$ by unequal bias, so labels cost $O(n)$. Charge the extra columns by projection at $d(s+v)$. With the same bound on $U$, the total is at most
  $
    A_C+F_1(n,t-s-e)-Delta z/2+O(n+d(s+e+z)),
  $
  since $m+d=n-(t-s-e)/2$. Adjoining $Y$ to $C$ as in the reduction gives $r≤s+e+2 rk F=s+e+O(z)$. Thus $d=o(n)$ and the first bound on $A_C$ give $F_1(n,t)-Omega(n(s+e+z))+O(n)$. Summing over $x≤r≤R$ and multiplying by $q^M$ gives log probability at most $F_1(n,t)-M-Omega(n x)+O(n)$. In the second constructions of @biased-section the non-hubs have order at least $n-h$ and rank $O(sqrt(n))$, so they also witness $cal(E)_1$. They give lower log probability $F_1(n,t)-M-O_p (n^(3/2))$ in the dense hollow case and $F_1(n,t)-M-O_p (n)$ otherwise, even for exact rank. Division and the conditional tail above $R$ give the asserted cutoffs and the rate outside the dense hollow case.

  For that case it suffices now to take $s+e+z=O(sqrt(n))$. Since $2d=2a+s+e-(t mod 2)$, $d+a=O(sqrt(n) T_n)$. The second bound on $A_C$ saves in total, up to $O(n T_n)$,
  $ m_0 s/2+D m^2/(2(s+1))≥m sqrt(D m_0)-m_0/2. $
  Since $m=m_0+O(sqrt(n) T_n)$ this suffices. Take $j=sqrt(D m_0)+O(1)$ classes of the required parity in the second construction of @biased-section. The loss $m_0 j/2+D m_0^2/(2j)+O_p (n)$ gives the reverse estimate.
]

For dense hollow matrices in @sharp-odds let $g_t$ be the base-$b$ log odds for $cal(E)_1$. Taking $h=(n-t)sqrt(D/(2t))+O(1)$ multipartite classes in the first construction of @biased-section gives
$
  g_t (n)≤(n-5t/4)t/2-sqrt(D)(m_0^(3/2)-(n-t)sqrt(2t))+O_p (n T_n).
$
Indeed the first construction loses $t h+D(n-t)^2/(2h)+O_p (n)$ from $F_0$. By @pivot-nullity the free block excludes $cal(E)_1$ except with probability $b^(-Omega(n^2))$, and @expose-rank gives exact rank with probability bounded below. Thus with $c_p=2sqrt(D)((3/5)^(3/2)-sqrt(8/5)/5)$, for $t≥4n/5-c_p sqrt(n)+C_p T_n$ the conditional probability of $cal(E)_1$ is at most $b^(-n T_n)$ for sufficiently large $C_p$. The displayed main terms have derivative $-n/2+O_p (sqrt(n))$ within $O_p (sqrt(n))$ of $4n/5$ and decrease throughout a fixed small neighborhood.

== The two parities when zeros are more likely <parity-section>

#theorem(name: "multiplicative asymptotics for biased graphs")[
  Assume a zero diagonal and $p<1/2$ in either setting of @small-branch. Write $h=floor(t/2)$, $m=n-h$, $f_0=binom(h,2)+h m$, and $gamma_"pair"=(p^2+q^2)/q<1$. This is the square of $gamma$ in @sharp-contraction. Then
  $
    frac(q^(-M) pr_p (cal(H)),binom(n,h) b^(f_0))
    =(1+O(exp(-c n))) times
    cases(
      p h m gamma_"pair"^(m-1)/2 & "for exact odd rank",
      1 & "otherwise",
    )
  $
  for some $c>0$. Thus at odd $t$ the fraction of this cumulative probability at exact rank is exponentially small.
] <parity-graph>

#proof[
  For cumulative or exact even rank leave all edges at $h$ hubs free and take an independent set elsewhere. For exact odd rank take $h+1$ hubs with one specified pair adjacent and having identical connections to the independent set. This gives weight
  $
    binom(n,h) b^(f_0) quad "or" quad
    binom(n,h+1) binom(h+1,2) p b^(f_0) gamma_"pair"^(m-1)
  $
  counting placements. Indeed the fixed edge costs a factor $p$ and the matched bits have weight $1+(p/q)^2=b gamma_"pair"$ per vertex. Both pass $cal(E)_1$, since adding one hub to the smaller independent set gives rank at most two.

  Under the normalized weights the hub columns against the independent set have independent entries of parameters $p$ or $p^2/(p^2+q^2)$, taking the specified pair once. Their rank is $h$ except with exponentially small probability by projection, since $m-h=Omega(n)$. Hence the ranks are $2h$ and $2h+1$ respectively by the joining rectangle calculation, with compression $(-2)$ for the pair. The independent set of the prescribed order is unique except with exponentially small probability. Replacing $j≥1$ vertices by hubs requires at least $(j/2)(m-1-j)$ independent zeros, and there are at most $n^(2j)$ replacements. Full column rank also identifies the pair.

  *No other contribution at this scale.* In the proof of @unequal-branch we may restrict to $s+e+z=O(1)$, hence $r=O(1)$, by choosing the cutoff large compared with the linear losses above. Thus $a,d=O(log_2 n)$. In fact $A_C≤o(n)$. The chosen basis has $O(frac(n,log_2 n))$ ones for $Z=O(n)$, giving $2^(o(n))$ descriptions including the row indices. For larger $Z$ use $2^(n s)b^(-D Z)$ up to a polynomial factor and take the cutoff large.

  Count again without recording $I$ or the original minimizing square. After fixing the cutoff $B_0$ on $s+e+z$, repeat the row removal for $F$ in $Y=X F+C G$ with $epsilon<1/(B_0+1)$. Then $f=0$, so $F$ is supported on boundedly many rows. Give those row indices and choose rows on which the corresponding columns of $X$ together with pivot columns of $C$ restrict to a basis matrix. Their entries and those of $Y$ there specify $F$ and $C G$, at cost $O(log_2 n)$ after $C$. Thus the rows of $B$ cost at most $H-d$ each. The placements of the $H$ hubs and the split cost $L binom(n,h)+o(n)$, since $H=h+O(log_2 n)$ and $d=O(log_2 n)$. Including $U$, the free positions contribute at most
  $
    binom(H,2)+(n-H)(H-d)=f_0-m(h-H+d)+O((log_2 n)^2).
  $
  We have $H-d≤h$. Strict inequality saves $m-o(n)$, enough even for exact odd rank since $gamma_"pair">1/b$.

  Hence $H-d=h$ and $s≤1$, so $C=0$ by hollowness. For $F≠0$ a row of $B$ costs at most $h+L(gamma_"pair")$. To see this, use independent Bernoulli $p$ inputs and put $rho=p/q$. Expose a bit with nonzero row $v$ of $F$ last. The two possible outputs are $y,y+v$. Count a nonbinary output with weight zero. For $y≠0$ their mean weight is at most $q rho+p<gamma_"pair"$. For $y=0$ it is at most $q+p rho=gamma_"pair"$, and at most $q+p rho^2$ unless $v$ is a unit vector. If there is another nonzero row, exposing its bit last among the others gives $"Pr"(y≠0)≥p$. Thus every nonzero map except a single unit entry loses a fixed positive amount. Over $m-O(log_2 n)$ independent rows the loss is exponential. Only for exact odd rank need we retain a map with a single unit entry.

  The compression $Q^T U Q$ has rank at most one. Every zero column of $F$ gives a zero diagonal there and hence a zero row. Its vertex may therefore join the independent set, preserving also the matched connections when a unit column occurs. If $F=0$ the rank is $2h$. At exact odd rank the unit column must give a nonzero diagonal in the compression, so its vertex is adjacent to the copied hub. This recovers exactly the two constructions.
]

== Adding one vertex <adjacent-orders>

#theorem(name: "adjacent orders")[
  For either rank relation and diagonal convention let
  $
    W_i (n,t)=q^(-M) pr_p (rk A diamond t,cal(E)_i), quad
    g_t (n)=L(W_1(n,t)/W_0(n,t)).
  $
  Uniformly for $n$ and $n+1$ both in the neighborhood of @sharp-odds, with $p,t$ fixed across the step,
  $
    L frac(W_i (n+1,t),W_i (n,t))=i t/2+O_p (t/T_t).
  $
  Interpolate $g_t$ linearly between successive orders there. For large $t$ its unique zero is $theta_t=5t/4+O_p (t/T_t)$ and
  $ g_t (n)=(n-theta_t)(t/2+O_p (t/T_t)). $
  At most one order in this interval has both conditional probabilities above $b^(-t/5)$.
] <adjacent>

#proof[
  Use the weights of @binary-weights with the *actual* diagonal probabilities, giving exactly $W_i$. Here $M=binom(n,2)$ varies with $n$. At fair weights $W_i$ is the count in part $i$ for hollow matrices and $2^(-n)$ times that count for a free diagonal. The latter factor cancels in the odds. Keep at least half the weight in each part using @sharp-odds at $u=1/T_t$ and in part one also @small-branch at $D_1≤K n^(1-beta/2)=o(n/T_t)$ for large fixed $K$. Put $h=floor(t/2)$. In part one use a minimizing square of order $n-h$ at fair weights, and the square of rank $O_p (n/T_t)$ with $O_p (n^2/T_t)$ atypical entries from @sharp-odds otherwise.

  *Deletion.* Group retained matrices by the basis obtained by scanning the rows in label order, accepting independent additions, and by its pivot $U$. Deleting any exterior vertex preserves all dependencies and independences among surviving rows, since the omitted column depends on pivot columns. Thus the same basis is selected. The part also persists. In part one retain a square of order $n-1-h$ inside the chosen one by deleting the vertex if present and otherwise any one index. In part zero even at order $n'=n±1$, any square of order $n'-h$ meets the surviving pivot in at least $s-h=t/2-o(n)$ indices. Its rank exceeds $n'/10$ by the principal nullity bound in @sharp-structures.

  For fixed pivot data let $C'$ be the retained completion weight without pivot factors. Let $C_j$ be the corresponding weight of the projection dropping exterior vertex $j$, counting each surviving column list once with all remaining factors. For $R=n-s$,
  $
    (C')^(R-1)≤product_j C_j, quad L(C')≤R i t/2+O_p (n^2/T_t).
  $
  Indeed by @schur projection simply drops one column of $Z$. Extend the projected weight functions by zero off their supports. Their product to power $1/(R-1)$ dominates the original weight function since each factor is at most one and occurs at most $R-1$ times. Sum over the columns successively by Hölder, with $R-1$ functions depending on each. The second bound follows from @sharp-structures since diagonal factors are at most one. Thus $sum_j C_j≥R C' b^(-i t/2-O_p (n/T_t))$. Restore pivot weights and sum. Each smaller matrix and deleted label determine the pivot data, so the left side totals at most $n W_i (n-1,t)$. Since $R≥n-t=Omega(n)$ this proves the upper bound after shifting $n$ by one.

  *Extension.* In part zero duplicate an exterior row and column, including the diagonal bit. At unequal bias choose one with $O_p (n/T_t)$ atypical entries by averaging. This costs $O_p (n/T_t)$ in log weight and preserves part zero by the same nullity bound.

  In part one write $A=mat(C,B;B^T,U)$ with $C$ the chosen square. Give $C$ by basis rows, then $U$ and the rows of $B$ on a row basis $I$ of $[C,B]$. For each $j$ outside $I$ in the square, let $w_j$ be the weight of binary $y$ with $(C[j,:],y)$ in that row space. Except on negligible weight,
  $
    sum_j (h-L(w_j))=O_p (n^2/T_t).
  $
  Indeed the given data cost at most $h^2/2+h|I|+O_p (n^2/T_t)$ including positions and determine all the $w_j$. The remaining rows cost at most $sum_j L(w_j)$. Since $h^2/2+h(n-h)=F_1(n,t)+O(n)$, total deficit at least $D$ leaves log weight at most $F_1(n,t)-D+O_p (n^2/T_t)$. Compare with the lower bound on $W_1$ in @sharp-odds. There are $Omega(n)$ such rows since $|I|≤h+rk C$. Choose one with deficit and, at unequal bias, atypical entries in its row of $C$ together $O_p (n/T_t)$ by averaging.

  Append any such $(C[j,:],y)$ and its transpose, with diagonal $C[j,j]$. If the row is given by $alpha^T [C,B]$, the same combination works on the new column since $alpha^T C[:,j]=C[j,j]$. Thus rank is unchanged and the square grows by duplication. With the new diagonal probability bounded below, these extensions weigh at least $b^(h-O_p (n/T_t))$ times the original weight. In both parts the original is recovered by deleting the last vertex.

  Finally @sharp-odds gives $g_t (n)=(n-5t/4)t/2+O_p (t^2/T_t)$, hence opposite signs beyond a sufficiently large multiple of $t/T_t$ on either side. Every interpolated slope is $t/2+O_p (t/T_t)>2t/5$. This proves uniqueness and the formula by summing from the zero. Both probabilities can exceed $b^(-t/5)$ only for $|g_t (n)|<t/5$, an interval containing at most one integer order.
]

=== A more precise increment in part one <precise-step>

#[
  #set math.equation(numbering: none)
  In @adjacent the log increment of $W_1$ is $t/2+O_p (B)$, where
  $ B=cases(
      (n T_n)^(2/3) & p=1/2,
      sqrt(n) & "zero diagonal and" p>1/2,
      1 & "otherwise".
    ) $
  Only the fair case here uses @marked-rectangle. This improves the estimate for one part. The uncertainty about the zero of the log odds still includes the error from part zero.

  Write $h=floor(t/2)$. By @small-fixed or @unequal-branch we have $L(W_1)≥F_1-O_p (n B)$ and can retain at least nine tenths of the weight with a minimizing square $C$ of order $n-h$ and rank $r=O_p (B)$. Denote the joining rectangle by $X$ and the remaining $h$ positions by hubs. Put $d=h+r-rk [C,X]$. At unequal weights let $Z$ count atypical strict upper entries of $C$, and at fair weights set $Z=0$.

  Specify positions, basis rows of $C$, the hub square and the rows of $X$ on a row basis $I$ of $[C,X]$. Listing basis subsets in increasing order costs $O(n)$ bits. There are $2^(O_p (n B))$ choices for $C$, each with weight at most $((1-q)/q)^Z$. For every remaining row, fixing its $C$ portion leaves an affine slice of dimension $h-d$ by projection of the row space onto the first $n-h$ coordinates. Thus its weight costs at most $h-d$ in logarithms. There are $N=n-h-|I|≥n-2h-r=Omega(n)$ such rows. At fixed $d,Z$ the log weight is at most
  $ F_1+O_p (n B)-N d-L(q/(1-q)) Z. $
  We can therefore retain more than half the weight with $d=O_p (B)$ and $Z=O_p (n B)$.

  For deletion, fix the greedy pivot positions $P$ and pivot values as in @adjacent. At most $d$ hubs are exterior since the pivot columns restricted to the square positions span dimension $r+h-d$ and its own columns supply at most $r$. For the completion sum give the square positions and a basis of the restrictions of its columns to the pivot rows in the square, at cost $O_p (n B)$. Each exterior square column on $P$ now costs at most $h+r$ by projection. Each exterior hub costs at most $n$. Thus with $R=n-|P|$, the completion log is at most $R h+O_p (n B)$. The same projection inequality in @adjacent gives the upper increment since $R=Omega(n)$.

  For extension repeat the sum over the $N$ remaining rows with their actual slice weights $w_j$. The total deficit $sum_j (h-L(w_j))$ is $O_p (n B)$ outside negligible weight by the same comparison with the lower bound. As $Z=O_p (n B)$, one row has both deficit and, at unequal weights, atypical count $O_p (B)$. Choose such a row deterministically. Duplication with any hub word in its slice as in @adjacent gives the lower increment.
]

== Matching costs for failure of the rank bounds <sharp-tails>

For the stated exceptional probability both rank scales are necessary. Define
$
  D_1(A)&=min_(|S|=n-floor(t/2)) rk A[S,S], \
  D_0(A)&=cases(
     max_(J " independent rows") (|J|-rk A[J,J]) quad & "if" p=1/2,
     min_(|I|=t) rk A[I^c,:] quad & "if" p≠1/2
  ).
$
Allow the empty independent set. On the free pivot side $D_0$ measures the largest principal nullity inside any basis at fair weights, and the least exterior row rank at unequal weights. At fair weights one can make the latter quantity linear by copying distinct pivot rows.

#theorem(name: "rank tails in each alternative")[
  For $t/n$ in a fixed compact subinterval of $(4/5,1)$ take $i=0$, and on a fixed compact subinterval of $(0,4/5)$ take $i=1$. Condition on either rank relation with either diagonal convention. Alternatively use the neighborhood in @sharp-odds and condition also on $cal(E)_i$, for either $i$. Write $cal(H)$ for the conditioning event. Put $G_p (r)=r^2$ at $p=1/2$ and $G_p (r)=n r$ otherwise.

  There are $C,c>0$ such that for all large $n$, uniformly for integers $0<r≤c n$ with $G_p (r)≥C n^2/T_t$, we have
  $ -log_2 pr_p (D_i (A)≥r thin | thin cal(H))=Theta(G_p (r)). $
] <sharp-tails-theorem>

#proof[
  Put $u=epsilon frac(G_p (r),n^2)$ for sufficiently small fixed $epsilon>0$, then take $C$ sufficiently large. The upper probability bound follows from @sharp-structures and @sharp-odds. In the open phases choose $c$ small enough to exclude the other alternative. Every independent set extends to a basis, and one can enlarge any basis to a $t$-set when $s≤t$.

  For the reverse bound we construct exact-rank events of logarithmic probability at least $F_i (n,t)-M-O(G_p (r))$ in base $b$. This suffices by @biased-rate or @sharp-odds. In particular $r$ grows faster than $sqrt(n)$, uniformly in the stated range.

  *Small principal rank.* Take $d=0$ for even $t$ or $d=3$ for odd $t$ at $p≤1/2$. At $p>1/2$ take $d=sqrt(n)+O(1)$ of the parity of $t$. Put $a=(t-d)/2$ and $m=6r$. Use $a$ hubs, of which $m$ are marked, $m$ auxiliary vertices matched to the marked hubs, and a set $Y$ of $n-a-m$ ordinary vertices. These sizes are available for small $c$. Use the following prescriptions.

  + On $Y$ prescribe the empty graph, one triangle with isolates, or a balanced complete $d$-partite graph, respectively for $d=0$, $d=3$ in the sparse construction, or $p>1/2$. Its rank is $d$.
  + Set all entries within the union of the marked hubs and auxiliary vertices to zero. Each auxiliary vertex copies the edges of its marked hub to $Y$.
  + Set the diagonal to zero and leave all remaining edges free.

  Take probabilities in the next two estimates over the original free edges, charging the cost of the prescribed copies afterwards. Simultaneously subtract each marked hub from its auxiliary vertex on both axes. The block off the hubs now has just the prescribed graph on $Y$ and zero elsewhere, so the rank is at most $2a+d=t$. With probability $1-o(1)$ over the free edges, the independent hub rows on $Y$ project to independent vectors modulo the row space of the prescribed graph there. Indeed expose them in order. Each failure probability is at most $b^(-(|Y|-d-a+1))$ by projection, and $|Y|-d-a=n-t-m$ is linear. This gives rank $t$ on the hubs together with $Y$ alone. To see it, in the kernel equations on $Y$ the hub coordinates must vanish by projected independence. The $a$ remaining linear tests on the kernel of the prescribed graph are independent by the same property.

  Any $S$ of order $n-floor(t/2)$ contains at least $m-floor(d/2)$ hubs or auxiliary vertices altogether, and $|S inter Y|≥n-t-m$. The former give at least $(m-floor(d/2))/2≥2r$ distinct hub indices. Their rectangle against $S inter Y$ thus contains $2r$ distinct rows of the independent hub array. If its rank is below $r$, some $r$ rows span the others, padding a basis if necessary. At fixed row and column sets the probability is at most
  $ binom(2r,r)b^(-r(|S inter Y|-r)). $
  A union bound over the sets costs $2^(O(n))$, so with probability $1-o(1)$ every such square has rank at least $r$. The event $cal(E)_1$ holds as well, by taking the vertices off the hubs. Their block has rank at most $d+2m$, and we can delete vertices to reach the required order.

  There are $binom(a,2)+a(n-a)-binom(m,2)-m^2$ free edges. Compared with $F_1$ the loss is $O(n(d+1)+m^2)$. For $p>1/2$ the $binom(2m,2)$ forced zeros among marked hubs and auxiliary vertices cost another $O_p (m^2)$ in log weight. The prescribed entries above the diagonal on $Y$ have weight one except for $O(1)$ edges when $p≤1/2$, or $O(n^(3/2))$ when $p>1/2$. At fair weights every copy also has weight one. At unequal weights the copy constraints cost at most $O_p (n m)$ further in the logarithm beyond the loss of free positions, since each required bit has weight bounded below by a positive constant. Diagonal choices cost at most $O_p (n)$. These losses give the desired bound.

  *Free pivot, fair weights.* On $t$ vertices prescribe a principal zero square of order $r$, force a hollow diagonal and leave all other edges free. Isolate the rest. Starting with the zero square, add $r$ vertices by @expose-rank to get an invertible prefix with probability bounded below. For each remaining vertex the hollow Schur test in the same proof keeps the prefix invertible with probability bounded below. Thus the final $t$ rows are independent with probability at least $2^(-O(n))$, giving $D_0≥r$. This costs $O(r^2+n)$ beyond the main exponent.

  *Free pivot, unequal weights.* Put $d=0$ for $p<1/2$ and $d=sqrt(n)+O(1)$ for $p>1/2$. Use a free hollow graph on $t-d$ vertices. If $d=0$ adjoin $n-t-m$ isolates. Otherwise join the free vertices completely to a prescribed balanced complete $d$-partite graph on $n-t+d-m$ vertices. In both cases add $m=6r$ vertices by copying distinct free vertices, duplicating both rows and columns. As in @biased-section, with probability bounded below over the free graph the rank is exactly $t$ and the original free rows are independent. Every exterior set of size $n-t$ contains at least $m-d$ originals or copies of free vertices, hence at least $(m-d)/2≥r$ independent rows. Here the loss is $O_p (n^(3/2)+n m)$ by the same weight accounting.

  In either free pivot construction the event $cal(E)_0$ also holds apart from a probability $b^(-Omega(n^2))$ over the free entries near the crossing. Any candidate square intersects the original free vertices in at least $t/2-d$ positions, using $d=0$ at fair weights. For fair weights discard also the planted $r$ vertices. What remains is a principal square on independent upper bits with hollow diagonal, of order greater than $n/4$ for small $c$. The principal nullity estimate in @sharp-bases and a union over sets suffice. This proves the reverse bound.
]

== Two stronger stability claims that fail

In each construction assume that $t/n$ stays in a fixed compact subinterval of its indicated open phase, $(4/5,1)$ or $(0,4/5)$. At fair weights both claims fail on the scale of the quadratic exponent. There are $2^(F(n,t)-O(n))$ matrices of rank at most $t$ requiring $Omega(n^2)$ edge edits to reach the respective targets. The count does not show that the counterexamples have positive conditional probability.

*Ordinary twins above the crossing.* Can we edit down to at most $t$ classes of twins, where a pair must agree off its own two positions? Require the first two rows of a hollow $t$-vertex matrix $U$ to sum to the all-ones row. With $w=e_1+e_2$, append columns $w-e_i$ for $n-t$ distinct $i≥3$ to the identity matrix, giving $H$. Then $H^T U H$ is binary and hollow of rank at most $t$. Its new rows complement the indicated old rows. There are $2^((t-2)+binom(t-2,2))=2^(F-O(n))$ choices, recoverable from the first $t$ vertices.

Represent each row on the old columns by row $1$ or a row $i≥3$ of $U$, possibly complemented. Rows with the same representative differ everywhere. For different representatives discard their indices from columns $3,dots,t$. On any $t-4$ remaining columns the two bits use distinct free edges, independently across columns. Thus the chance that some pair differs on fewer than $(t-4)/4$ old columns outside the pair is at most
$ binom(n,2) exp(-(t-4)/8)=o(1). $
Here and below we use $pr("Bin"(m,1/2)≤m/4)≤exp(-m/8)$. A partition into at most $t$ twin classes gives at least $(n-t)/2$ disjoint pairs inside the classes. Editing one edge corrects at most two of their discrepancies. This forces $Omega(n^2)$ edits.

*Cut switching below the crossing.* Can we make a set of $n-floor(t/2)$ vertices independent by switching a cut and editing a few edges? Take $floor((t-3)/2)$ hubs with all incident edges free and put a balanced complete tripartite graph on the remainder. The core has rank three, so the whole rank is at most $t$, and the free-edge count is $F-O(n)$. A block of order $n-floor(t/2)$ with fewer than $n/12$ hubs misses at most $n/12+2$ core vertices. Each core class has size at least $n/5-1$, leaving at least $n/10$ per class for large $n$. Every one of the resulting tripartite triangles has odd edge parity after any cut switching. An edge belongs to at most $n$ such triangles, leaving at least $n^2/1000$ edges.

Otherwise the block contains at least $m=binom(ceil(n/12),2)$ independent free edges between hubs. For a fixed block and switch these bits remain independent and fair. The chance that any block of this kind has fewer than $m/4$ edges after some switching is at most
$ 4^n exp(-m/8)=o(1), $
since there are at most $2^n$ choices each of the block and the switching set.

== Transition width and failure of log-concavity <log-concavity>

#corollary(name: "varying the rank")[
  Fix either diagonal convention and rank relation. In a neighborhood of @sharp-odds let $tau_n$ be the first rank there with $g_t (n)≤0$. Then $tau_n=4n/5+O_p (n/T_n)$. Put
  $
    w_n=cases(
      n^(1-beta) & "at fair weights",
      T_n & "for zero diagonal and" p>1/2,
      1 & "otherwise".
    )
  $
  For $t$ in this same neighborhood with $d=|t-tau_n|≥C_p w_n$, the conditional probability given the rank event of $cal(E)_0$ below $tau_n$ or $cal(E)_1$ above $tau_n$ is at most $b^(-a_p n d)$. Here $C_p,a_p$ are positive constants. For $P_j=pr_p (rk A diamond j)$, some $r=tau_n+O_p (w_n)$ satisfies
  $ frac(P_(r-1) P_(r+1),P_r^2)≥b^(a_p n/w_n). $
  At fair weights this is the same ratio for the counts. With @marked-rectangle, all conclusions also hold with $w_n=n^(1/3) T_n^(4/3)$ at fair weights.
] <width-rank>

#proof[
  Write $a_i (t)=L(W_i (n,t))$. Shrink the neighborhood to allow the intermediate orders. In part zero keep the typical matrices of @sharp-odds at $u=1/T_t$. After a rank gain $k=2,3$ any proposed new square meets the old pivot in at least $s-floor((t+k)/2)$ indices. Its rank is thus at least $t/2-o(n)$ by the principal nullity bound, excluding part one.

  A random new vertex gains two ranks with probability $1-o(1)$ by @expose-rank since $n-s=Omega(n)$. Hence $W_0(n+1,t+2)≥(1-o(1))b^n W_0(n,t)$ by the change in $M$. Apply @adjacent at $t+2$ to obtain
  $ L(W_0(n,t+2)/W_0(n,t))≥n-O_p (n/T_n). $
  An isolated triangle with zero diagonal gains three ranks at log cost $O_p (n)$. Apply @adjacent three times at $t+3$ to return to order $n$.
  For $l≥2$, using one triangle for odd $l$, we get
  $
    a_0(t+l)-a_0(t)&≥n l/2-O_p (n+l n/T_n), \
    a_1(t+l)-a_1(t)&≤(n/2-t/4)l+O_p (n w_n+l sqrt(n)).
  $
  The second bound follows from @small-branch at fair weights and @unequal-branch otherwise. For the sharper fair-weight assertion use @small-fixed instead, since $n w_n=(n T_n)^(4/3)$ for the smaller choice of $w_n$. The quadratic difference is $(n/2-t/4)l-l^2/8$ and the additional dense term changes by $O_p (l sqrt(n))$. Thus $g_(t+l)(n)≤g_t (n)-c n l$ for $l≥C w_n$. Use @sharp-odds to locate $tau_n$ and compare with $tau_n$ on the right and $tau_n-1$ on the left, increasing $C$ if necessary.

  Put $a(t)=L(P_t)+M$, $j=tau_n-1$ and $h=ceil(C w_n)$. Then $a(j)≤a_1(j)+O_p (1)$ and $a_0(j+1)≥a_1(j+1)≥a_1(j)-O_p (n w_n)$ by the same branch estimates. For large $C$ the two increment bounds starting at $j+1$ and $j-h$ give
  $ a(j+h)+a(j-h)-2a(j)≥n h/10. $
  This is a sum of second differences at $r$ with weights $h-|r-j|$ for $|r-j|<h$, totaling $h^2$. One difference is at least $n/(10h)$.
]

// ---------------------------------------------------------------- 10
= Naming cube sets and containing every point <naming>

For @grid-name one catalogue must cover all dimensions. Compare @qr-naming (also deducible qualitatively from #cited("OAI"), see @name-comparison) with retaining every point in @thm-C.

#theorem(name: "quantitative universal rational naming", main: true)[
  A catalogue $cal(C)_s$ of rational subspaces of $QQ^s$ costing $O(s^2 omega_s)$ bits gives every nonempty $P subset.eq {0,1}^s$ a name $S$ with
  $ dim S>=log_2|P|-O(s/T_s), quad e(S,D_P):=dim S-dim(S inter D_P)=O(s omega_s), \
    D_P=spn_QQ (P-P). $
  Each name is the kernel of at most $s$ integer rows with entries of magnitude at most $s$. Deterministic dimension reductions may be included with the same bounds.

  Before reduction the successful name comes with nonempty $Y subset.eq P$ satisfying
  $ log_2 (frac(|P|, |Y|))=O(s/T_s), quad D_Y subset.eq S, quad dim S-dim D_Y=O(s omega_s). $
  Thus one sequence costing $o(s^2)$ bits gives $dim(S inter D_P)≥log_2|P|-o(s)$ with excess $o(s)$.
] <qr-naming>

#proof[
  Use @qr-peeling at $K_0$, losing $O(s/T_s)$ bits. The retained $Y$ is intrinsically $K_1$-spread, so @sharp-sample for the identity at $alpha=omega_s=sqrt(frac(log_2(2T_s),T_s))$ costs $O(s^2 omega_s)$ bits even listing all dimensions. It gives $D_Y subset.eq S$ with excess $O(d_Y omega_s)$. Now $D_Y subset.eq D_P$ and $d_Y≥log_2|Y|$.

  Keep independent rows. Appending independent coordinate rows in fixed order costs $O(log_2 s)$ bits for all trims, preserving the coefficient bound and never increasing the image dimension modulo $D_P$. Enlarge constants for bounded $s$.
]

#theorem(name: "catalogues containing the whole set")[
  #set math.equation(numbering: none)
  For nonempty $P subset.eq {0,1}^t$ put $d(P)=dim aff P$, $r(P)=d(P)-log_2 |P|$. For $t≥1$, $0≤r≤t$, let $H(t,r)$ be the least number of rational flats needed to contain every $P$ of deficiency at most $r$, each in a flat of dimension at most $d(P)+r$. Put $b=floor(r)$, the largest allowed increase in dimension. With absolute constants,
  $
    log_2 H(t,r) = Theta lr((min lr({t(r+log_2 (t+1)), (t-b)^2}))).
  $
] <thm-C>

#proof[
  #set math.equation(numbering: none)
  Put $d=d(P)$ and $s=t-b$. For each projection $pi$ store an affine basis of $pi P$ from its points and pull back the span. Keeping the first $s$ coordinates costs $s(s+1)$ bits with padding and adds at most $b$ dimensions.

  Alternatively take @deficiency-projection at fair weights and $h=42$. No spread is needed. Here $|D_0|≤42 dot 46r$ and $a≤r$. Indeed at fair weights $mu_(42)=2^(-42) binom(42,21)<1/8$ by binomial expansion, so $2^(-r(P))≤(4mu_(42))^a≤2^(-a)$. The host has dimension $d+a$. Four possible values per coordinate and image dimension $|D_0|+a$ give $O(t(r+1))$ bits for the basis. Positions and $J$ cost $O(t log_2(t+1))$ more, with at most $2d+1$ choices per column of $J$.

  Conversely take zero and $k=min(b,floor(s/2))$ uniform independent cube draws. Deficiency is at most $k$. An eligible host has dimension at most $k+b$, hence covers at most a fraction $2^(-k(s-k))$ of the ordered lists by projection. Thus $log_2 H≥k(s-k)$, at least $b t/3$ for $b≤t/3$ and equal to $floor(s^2/4)$ otherwise. Singletons require two or more hosts for $s>0$, and one host suffices at $s=0$.

  For $b≤log_2(t+1)$ also take the $m!$ permutation graphs ${(x,pi x):x in {0,1}^m}$, $m=floor(t/2)$, padding by zero. They have deficiency zero. A covering host projects onto the inputs and has dimension at most $m+b$. Its fibre over each $e_i$ contains at most $b+1$ unit outputs by affine independence, so it covers at most $(b+1)^m$ graphs. For large $t$, $log_2(m!/(b+1)^m)=Theta(t log_2(t+1))$ uniformly in this range.
]

The cost is $o(t^2)$ for $r=o(t)$ but quadratic at any fixed $r/t in (0,1)$ even with unrestricted equations.

Hu, Song and Wu #cited("HSW")[Theorem 3.1, (3.1)] already give the upper order $t log_2(t+1)$ for exact spans whenever $(r+2)^2 4^r=O(log_2(t+1))$. Flips sending one point to zero give a binary-generated span with at least $2^(d(P)-r)$ binary points, recovered from its real span by intersection with $QQ^t$. Apply their count with alphabet ${0,1}$ and codimension $t-d(P)$. Including all dimensions and $2^t$ flips costs $O(t log_2(t+1)+t(r+2)^2 dot 4^r)$ bits. Their perfect matchings show the order $t log_2 t$ at zero deficiency.

== Which directions may a name miss? <name-comparison>

For $KK in {QQ,FF_q}$ write $dir P$ for the direction of $aff P$. A flat $W subset.eq KK^t$ is _closed_ if $W=aff Z$ for $Z=W inter {0,1}^t≠emptyset$. Write $D=dir W$, $d=dim D$, $sigma=log_2 |Z|$ and $r=d-sigma≥0$ by projection, as for signs in Odlyzko #cited("O")[proof of Proposition 2.2]. Call $W$ _rich_ if $sigma≥gamma t$ for fixed small $gamma>0$.

A subspace $S$ names $W$ with _excess_ $u=dim S-dim(S inter D)$ and _loss_ $w=d-dim(S inter D)$. Put
$ cost_W (S)=w+3u=d-dim S+4u, quad cost_W (S)-r=sigma-dim S+4u. $
Equivalently, for $Phi=D^perp$, $Psi=S^perp$, $k=dim Phi=t-d$, $p=dim Psi$ and $a=dim(Psi inter Phi)$, we miss $u=k-a$ relations and impose $w=p-a$ others, paying $p+3k-4a$.

In both definitions require a family $cal(S)_t$ of subspaces of $KK^t$ with $log_2|cal(S)_t|≤epsilon t^2$ for every $epsilon>0$ and all sufficiently large $t$, allowing dependence on $epsilon$.

#definition(name: "inner naming")[
  The field has _inner naming_ if such a family supplies every nonempty $P subset.eq {0,1}^t$ with a name $S$ satisfying $dim S≥log_2 |P|-epsilon t$ and $dim S-dim(S inter dir P)≤epsilon t$.
] <conj-inner>

#definition(name: "trade naming")[
  The field has _trade naming_ if for every $sigma in [0,t]$ the same family supplies every pair of nonempty $X,Y subset.eq {0,1}^t$ of sizes at least $2^sigma$ and directions $D_1,D_2$ with names $S_1,S_2$ satisfying
  $ min(dim S_1, dim S_2) - 2(e_1 + e_2) >= sigma - epsilon t, quad e_i = dim S_i - dim(S_i inter D_i). $ <trade>
] <conj-trade>

With $u_i=e_i$ and $r_i=dim D_i-sigma$, @trade says $w_i+u_i+2u_j≤r_i+epsilon t$ for $(i,j)=(1,2),(2,1)$. The two inequalities together charge three per missed relation and one per imposed relation.

Over $QQ$, @qr-naming proves both requirements. Indeed for $d_P=dim D_P$, $r_P=d_P-log_2|P|$ and $u,w$ relative to $D_P$,
$ w+3u=d_P-dim S+4u<=r_P+O(s omega_s). $ <qr-trade>
The same catalogue independently names both sets of size at least $2^sigma$ with
$ min(dim S_1,dim S_2)-2(e_1+e_2)≥sigma-O(s omega_s). $

#remark[
  *What the earlier cover gives.* With $L=log s$, $ell=log L$ and $a=(ell/L)^(1/4)$, tracking the proof in #cited("OAI")[pp. 10–17] gives loss at most $s/L$ bits in retaining $Y$, a catalogue costing $O(s^2 a ell)$ bits and excess $O(s a^3)$ over $D_Y$. This spends more bits and allows less excess than $omega_s=Theta(a^2)$.

  Take $rho=1/L$ in #cited("OAI")[Lemma 3.7] and repeat their proof of Lemma 3.8. On p. 12 the logarithm of the projection count is $O(s/L^6)$. Codimension-$j$ fibres have relative size at most $2^(-j/L)$, giving $j=O(s/L^5)$. Their determinant estimate bounds log covolume of $D_Y inter ZZ^s$ by $M=C s ell$.

  Use $M,a$ in #cited("OAI")[proof of Theorem 4.1]. The estimates on pp. 13–16 apply since $a=o(1)$ and $a L/ell→infinity$. Comparing the last minimizer $U$ with $D_Y$ bounds its log covolume by $M$ and $dim U+dim D_Y-2 dim(U inter D_Y)$ by $Delta=M/(a L)$. Substituting $4 Delta$ for total nonsingleton drops in the first cost bound on p. 17 gives
  #block[
    #set math.equation(numbering: none)
    $ O(s^2 exp(-2 a L)L^2+a s M+M^2/(a^3 L)+s L/a)=O(s^2 a ell) " bits". $
  ]

  Adjoining at most $Delta$ differences of $Y$ to $U$ gives containment at cost $O(s Delta)$ bits, excess at most $Delta$ and log covolume at most $M+Delta L/2$. By Bombieri–Vaaler #cited("BV") as in #cited("ZC")[Theorem 1.4], choose per space a basis of integral normals with product of sup norms at most the new covolume. Discard the $O(Delta)$ normals longer than $s$ in sup norm and take the common kernel, using $Delta=O(s a^3)$.

  *Linear images.* For the fixed-tolerance conclusion of @sharp-sample project $pi P$ to $m$ coordinates with law pushed forward from $P$. A fibre of codimension $j$ in its affine span pulls back in $aff P$ with the same codimension, hence mass at most $2^(-j/K_1)$. On p. 12 use actual image differences of norm at most $4 sqrt(m)$. The projection count is at most $(3/2)exp(O(m/L^6))$, hence one for small $m/L^6$. Thus $j=O(m/L^3)$ and log covolume in dimension $d$ is $O(d ell+m/L^2)$.

  On the $m=l+min(l,e)$ coordinates in our excess proof every nonzero integral normal has sup norm at least $B$, so Bombieri–Vaaler gives $(m-d)log B≤O(l ell)$, recovering @qr-small-excess. For $l<s/L$ list $l$ actual image differences and keep all true short equations at $alpha=1$. Otherwise apply the cover and adjunction to all image coordinates with $M=C l ell$. This costs $O(s l a ell+s^2/L)$ bits with excess $O(l a^3)$. The full list cost dependence on $alpha$ in @sharp-sample uses @qr-recovery, the deficiency bound also @deficiency-projection.
]

#conjecture(name: "naming, order-free form")[
  For every $epsilon > 0$, every $gamma > 0$ and $t >= t_0 (epsilon, gamma)$, every closed flat $W$ over $QQ$ with $sigma >= gamma t$ has a subspace $S_1 subset.eq D$ with $codim_D S_1 <= r + epsilon t$ and $S_1^perp = Sigma + Lambda$, where $Sigma$ is spanned by integer vectors each described by at most $epsilon t$ bits in a fixed encoding (for instance of support $o(t slash log_2 t)$ with bounded entries) and $dim Lambda <= epsilon t$.
] <conj-orderfree>

#proposition(name: "implications")[
  (i) @conj-orderfree implies @conj-inner over $QQ$, with $epsilon$ replaced by $2 epsilon$. (ii) @conj-inner implies @conj-trade over the same field, with $5 epsilon$ in place of $epsilon$. (iii) Under @conj-trade every closed flat $W$ has a name $S in cal(S)_t$ with $cost_W (S) <= r + epsilon t$.
] <implications>

#proof[
  _(i)._ List zero and all $Sigma^perp$, using $t$ basis slots with at most $2^(epsilon t+1)$ choices each including a blank. This costs at most $2epsilon t^2$ bits for large $t$. Zero works for $log_2|P|<epsilon t$. Otherwise $W=aff P$ is closed with $sigma≥log_2|P|$. Apply @conj-orderfree with $gamma=epsilon$. Then $S=Sigma^perp$ contains $S_1 subset.eq D$ of dimension at least $sigma-epsilon t$, and $dim S-dim S_1≤dim Lambda≤epsilon t$.

  _(ii)._ Two inner names lose $epsilon t$ in the minimum and at most $4epsilon t$ for excess. _(iii)._ Use @trade on $X=Y=Z$. For the smaller excess, $4e_i≤2(e_1+e_2)$ gives $dim S_i-4e_i≥sigma-epsilon t$.
]

*Converse to (ii).* Over either field, pair $X$ with a coordinate subcube of dimension $s=floor(log_2|X|)$. In @trade take $sigma=s$ and write $h_i=dim S_i$. Since $h_2≤s+e_2$, we obtain
#block[
  #set math.equation(numbering: none)
  $ h_1≥s-epsilon t+2(e_1+e_2), quad 2e_1+e_2≤epsilon t. $
]
Thus the same catalogue supplies inner names with dimension loss at most $epsilon t+1$ and excess at most $epsilon t/2$. This works even if @trade is required only for sets of equal size. First trim $X$ to $2^s$ points and observe that restoring the others cannot increase excess. Hence the two properties, each required at every tolerance, are equivalent.

*Fixed primes.* Inner naming fails at every fixed prime $q$. Put $epsilon=1 slash (48 log_2 q)$. Take $t≥4 log_2 q$ and $k=floor(24epsilon t)≥12epsilon t$. Every $A in FF_q^(k times t)$ has a cube fibre of size at least $2^(t slash 2)$ since $q^k≤2^(t slash 2)$. Its direction lies in $ker A$. An inner name $S$ for the fibre therefore has
#[
  #set math.equation(numbering: none)
  $ h=dim S≥t slash 3, quad rk(A|_S)≤e=floor(epsilon t). $
]
Only these two bounds matter. They follow also from trade naming at tolerance $epsilon/2$. Pair the fibre with a coordinate cube of dimension $s=floor(t slash 2)$ as in the converse above. Then $h≥s-epsilon t/2≥t slash 3$ and the excess is at most $epsilon t/4$.

It remains to count the maps that one name can serve. Conditioned on full row rank, a uniform $A$ has uniform kernel of dimension $t-k$, so Gadouleau and Yan #cited("GY")[Lemma 2, p. 2099] give the exact distribution of $dim(S inter ker A)$ for fixed $S$. Without conditioning, $A|_S$ is a uniform $k times h$ matrix. A map of rank at most $e$ factors through $FF_q^e$. Counting pairs of factors gives probability at most $q^(e(k+h)-k h)≤q^(-2epsilon t^2)$ since $k h≥4epsilon t^2$ and $k+h≤2t$. Thus at least $2^(t^2 slash 24)$ names are needed, exceeding the budget for either requirement.

*Fixing the tolerance first.* We will use the same rational name and the same subset of points at every sufficiently large prime. The issue is how much rank the differences of those points can lose on reduction. To control this loss we first count integer sums at every large scale. The extra term $J$ below lets us impose a further spread condition in the same restriction.

Taking equal summands in the classical cube bound gives $|m Y|≥(m+1)^(log_2 |Y|)$. For Hajela and Seymour’s reduction and the required inequality see Landau, Logan and Shepp #cited("LLS")[p. 337 and Theorem 2, p. 341]. Gonçalves and Radchenko #cited("GR")[Corollary 2] allow cubes of different side lengths. We need the exponent to approach $d_Y$. For a product of $l$ copies of three vertices of a square the gap is $d_Y-log_2|Y|=l log_2(4/3)$.

#lemma(number: "G", name: "integer sums at all large scales")[
  #set math.equation(numbering: none)
  Let $P subset.eq {0,1}^t$ be nonempty and $J$ a nonnegative real function on its nonempty subsets that never increases on restriction. For every integer $k$ above an absolute constant there is a nonempty $Y subset.eq P$ such that
  $
    log_2 frac(|P|,|Y|) &≤ frac(d_P,2(k-1)^2)+J(P)-J(Y), \
    log_2 frac(|Y|,|A|) &≥ J(Y)-J(A) quad (emptyset≠A subset.eq Y).
  $
  #block(breakable: false)[
    For every integer $m≥2^k$ and every prime $q≥2^k+1$ this same $Y$ satisfies
    $
      log_2 |m Y| &≥ d_Y log_2 m-O(d_Y log_2 log_2 m), \
      0≤d_Y-d_(Y,q) &≤ O(d_Y frac(log_2 log_2 q,log_2 q)).
    $
    Here $d_A$ denotes rational affine dimension. All constants are absolute.
  ]
] <all-sums>

#proof[
  #set math.equation(numbering: none)
  *Restriction.* For $j≥1$ reduce the difference lattice $L_A=spn_ZZ (A-A)$ modulo $3^j$. Put
  $ H_j (A)=op("im")(L_A→(ZZ slash 3^j ZZ)^t), quad r_j (A)=dim_(FF_3)(H_j (A) slash 3H_j (A)). $
  This last quotient is an image of $L_A slash 3L_A$, so $r_j (A)≤d_A$. Lifts of a basis generate $H=H_j (A)$, since their subgroup $U$ satisfies $H=U+3H=U+3^j H=U$ by iteration. Hence $log_3|H|≤j r_j (A)$. Put
  $ R_k (A)=sum_(j≥k) j^(-4) log_3|H_j (A)|≤d_A sum_(j≥k) j^(-3)≤frac(d_A,2(k-1)^2). $

  Maximize $log_2|A|-R_k (A)-J(A)$ over nonempty $A subset.eq P$. Each summand in $R_k$ is nonincreasing on restriction. Comparing a maximizer $Y$ with $P$ and with its own subsets gives the first two bounds.

  Write $L=L_Y$, $d=d_Y$, $H_j=H_j (Y)$ and $r_j=r_j (Y)$. Fix $y_0 in Y$. The uniform point $y$ of $Y$ gives labels $y-y_0$ spanning $H_j slash 3H_j$ affinely, since they include zero and generate. For every $j≥k$ this law is $j^4$-spread. Indeed a violating flat of codimension $c$ would give a restriction costing fewer than $c/j^4$ bits. Its differences map into the direction of the flat, dividing the group order at $j$ by at least $3^c$. The decrease in $R_k$ alone would more than pay the cost.

  *Comparing exponents.* At index $n≥k$ use @sumsets with $p=3$, $K=n^4$ and $theta=1/n$. The threshold is $m_0(n)≤n^(O(1))$. Applying @lattice-growth to the quotient $H_n slash 3H_n$ and undoing the translation gives
  $ log_3|m Y|≥(1-1/n)r_n (log_3 m-log_3(3m_0(n))) quad (m≥m_0(n)). $
  Take $n=2j$ but count only $m=3^j-1$ summands. This exceeds the threshold for every $j≥k$ once $k$ is large enough. Reduction modulo $3^j$ is injective on the entire box $[0,m]^t inter ZZ^t$ and carries the sums into a coset of $H_j$. Thus for an absolute $C$,
  $ j r_j≥log_3|H_j|≥log_3|m Y|≥(j-C log_2 j)r_(2j). $

  For each fixed $Y$ we have $r_N=d$ eventually. This is immediate for $d=0$. Otherwise take a nonzero maximal minor $a$ of a basis matrix of $L$. For an element in $L inter 3^N ZZ^t$, the adjugate on these rows shows that each basis coefficient times $a$ is divisible by $3^N$. Thus for $N>v_3(a)$ the kernel of $L→H_N$ lies in $3L$, giving $L slash 3L ≅ H_N slash 3H_N$.

  Sum $r_(2j)-r_j≤frac(C d log_2 j,j)$ along $j,2j,4j,dots$ up to stabilization. Independently of when this occurs,
  $ 0≤d-r_j≤frac(C d,j)sum_(i≥0) 2^(-i)(log_2 j+i)=frac(2C d,j)(log_2 j+1). $
  For $m≥2^k$ now use the sum bound with $n=floor(log_2 m)$. Then $m≥2^n≥m_0(n)$ and $log_2(3m_0(n))=O(log_2 n)$, proving the asserted growth.

  Finally take $m=q-1$. Reduction modulo $q$ is injective on these sums and puts them in a coset of $D_(Y,q)$, so $|m Y|≤q^(d_(Y,q))$. Compare the logarithms and use $d_(Y,q)≤d$ by reduction of minors.
]

#remark[
  #set math.equation(numbering: none)
  *Rank loss alone.* One can also control all the modular ranks using Blackthorn’s point count #cited("BlaH")[Proposition 2.3, (2.1)], based on Letwin, Reis and Rothvoss #cited("LRR")[Theorem 1.1 and proof of Lemma 4.3]. Replace $R_k (A)$ by $rho d_A$ with $rho=1/(2(k-1)^2)$. The same two size inequalities hold. By maximality each codimension-$j$ flat in $aff Y$ contains at most $2^(-rho j)|Y|$ points of $Y$.

  Project onto $d=d_Y$ independent coordinates and let $L$ be the projected difference lattice. For integers $i≥0$ minimize $log_2 det M+i(d-rk M)$ over sublattices $M$ of $L$, using covolumes. The minimum starts at zero by integrality and equals $log_2 det L$ once $i>log_2 det L$. Testing a current primitive minimizer at $i+1$ bounds the increment by $j=d-rk M$. By #cited("OAI")[Lemma 3.6] every rank-$a$ sublattice of the orthogonal quotient $L slash M$ has covolume at least $2^(i a)$. Projecting the anchored differences into this quotient gives at least $2^(rho j)$ points of norm at most $sqrt(d)$ by the flat bound. Thus (2.1) at scale $2^i$ and rank at most $d$ gives $rho j≤O(d(1+i)4^(-i))$. Sum the increments using $j≤d$ up to $ceil(log_2(1/rho))$ and this bound thereafter. Since projection cannot raise modular rank, elementary divisors give
  $ sum_(q " prime") (d-d_(Y,q))log_2 q≤log_2 det L=O(d log_2 k). $
]

For a rational space $S subset.eq QQ^t$ write $S[q]$ for the image of its saturated lattice $M=S inter ZZ^t$ in $FF_q^t$. Clearing denominators gives $rk M=dim S$, and $M inter q ZZ^t=q M$ since division by $q$ keeps such vectors integral and in $S$. Thus $dim S[q]=dim S$. Reducing a list of defining equations and taking their common kernel can give a larger space if the rows lose rank.

#block(breakable: false)[
  #theorem(name: "one rational name for all sufficiently large primes")[
    #set math.equation(numbering: none)
    For all sufficiently large $t$ the rational catalogue of @qr-naming, costing $O(t^2 omega_t)$ bits, can be chosen as follows. For every sufficiently large integer $k$ and nonempty $P subset.eq {0,1}^t$ there are a name $S$ and a nonempty $Y subset.eq P$ with
    $
      log_2 frac(|P|,|Y|) = O(d_P (T_t^(-2)+k^(-2))), quad
      D_Y subset.eq S, quad dim S-d_Y=O(d_Y omega_t).
    $
    Simultaneously for every prime $q≥2^k+1$,
    $ D_(Y,q) subset.eq S[q], quad dim S[q]-d_(Y,q)=O(d_Y (omega_t+frac(log_2 log_2 q,log_2 q))). $
    All constants and both lower cutoffs are absolute. Only $t$ enters the catalogue.

    In particular, fix $0<epsilon<1/2$ and put $k=ceil(C epsilon^(-1)log_2(2/epsilon))$ for a sufficiently large absolute $C$. For all $t≥t_0(epsilon)$ and all primes $q≥q_0(epsilon)=2^k+1$, the reduced catalogue meets the size and naming bounds in @conj-inner and @conj-trade at tolerance $epsilon$.
  ] <cor-adaptive>
]

#proof[
  #set math.equation(numbering: none)
  Use @all-sums with the potential from @qr-peeling,
  $ J(A)=frac(d_A log_2 (3sqrt(t))-log_2 Delta_A,K_1 log_2 3), quad K_1=ceil(T_t^3). $
  We have $0≤J(A)=O(d_A/T_t^2)$. For any nonempty restriction $A' subset.eq A$, complete $L_(A')$ by $h=d_A-d_(A')$ actual differences of $A$ to a full rank sublattice $L''$ of $L_A$ as in @qr-peeling. Since $[L_A:L'']Delta_A≤t^(h/2)Delta_(A')$,
  $ K_1(J(A)-J(A'))≥h+log_3[L_A:L'']≥0. $
  If $Y$ fails intrinsic $K_1$-spread in codimension $c$, restricting to the offending flat drops $J$ by at least $c/K_1$ by @qr-peeling while losing fewer bits. This contradicts the second bound of @all-sums.

  Apply @sharp-sample to this $Y$ with the identity and $alpha=omega_t$. As in @qr-naming, list all dimensions. The dimension tag costs $ceil(log_2(t+1))$ bits. At positive dimension $d_Y$ the binary anchor and samples cost $O(t(omega_t d_Y+t/T_t))$ bits. At dimension zero use the zero space. Thus a single catalogue suffices regardless of $k$. Take the successful kernel before any trimming. It contains $D_Y$ with excess $O(d_Y omega_t)$.

  All differences of $Y$ belong to $S inter ZZ^t$. Hence $D_(Y,q) subset.eq S[q]$ and
  $ dim S[q]-d_(Y,q)=(dim S-d_Y)+(d_Y-d_(Y,q)). $
  Use @all-sums for the second term. Since $D_(Y,q) subset.eq D_(P,q)$ and $d_(Y,q)≥log_2 |Y|$ by projection, the inner dimension loss is at most the loss in bits and the excess is at most the displayed sum.

  Uniformly for $q≥2^k+1$ the prime-dependent factor is $O((log_2 k)/k)$. Choose $C$ large enough and then $t_0(epsilon)$ large enough that both errors are at most $epsilon t slash 5$ and the catalogue costs at most $epsilon t^2 slash 5$ bits. Reduction adds no entries. Apply @implications(ii) to the names chosen independently for the two sets.
]

#remark[
  #set math.equation(numbering: none)
  *The cost of retaining a subset.* Fix $A>0$ and take any sufficiently large prime $q$ depending on $A$. Put $k=floor(log_2 q)$. For every $t≥q$ some $P subset.eq {0,1}^t$ of size at least $2^(t/2)$ satisfies
  $ d_Y-d_(P,q) ≥ frac(t log_2 k,32k) quad "for every" quad emptyset≠Y subset.eq P quad "with" quad log_2 frac(|P|,|Y|)≤A t/k^2. $

  We need a binary matrix $M$ of order $r≤4k slash log_2 k$ with $|det M|=q$. Two preprints give stronger bounds. Shitov #cited("Shi")[Theorem 1] states that for large $r$ every integer from zero through $floor(exp(1/2 r log r-7r log log r))$ occurs. Prajapati #cited("Pra")[Theorem 5.2] gives order at most $R+O(R^0.525)$ where $R(log_2 R-2)=2 log_2 q$. Both allow any fixed coefficient above two in place of four, since $log_2(k slash log_2 k)=(1+o(1))log_2 k$.

  For a direct construction take the least positive integer $b$ with $m=4 dot 2^b>s=1+floor(k/b)$. Then $b=(1+o(1))log_2 k$, since $b+log_2 b+2>log_2 k$ and $b≤ceil(log_2 k)$. Minimality gives $m/2≤1+k/(b-1)$ for large $k$. Write $q$ with digits $a_1,dots,a_s$ in base $B=2^b$, most significant first.

  Replace $-1$ by zero in $s$ nonconstant rows of $mat(1,1;1,-1)^(⊗(b+2))$ to obtain $c_0,dots,c_(s-1)$. By balance and orthogonality $c_i c_j^T=B(1+delta_(i j))$. With $z_0=z_s=0$ fixed and $w$ a column of length $m$, let $M$ be the binary coefficient matrix of
  $
    u_j+x = 0 quad (1≤j≤B), quad w+sum_(i=1)^(s-1)c_i^T z_i=0, quad v+c_0 w=0, \
    z_i+c_(i-1)w+v+sum_(j=1)^(a_i)u_j = 0 quad (1≤i≤s).
  $
  Eliminating $u_j,w,v$ by unit pivots gives $(c_(i-1)-c_0)w=-B z_(i-1)$ and hence $z_i=B z_(i-1)+a_i x$. Eliminating $z_1,dots,z_(s-1)$ by unit pivots leaves $q x=0$, proving the determinant claim. The order $r=s+B+m+1≤(7/2+o(1))k slash log_2 k$ suffices.

  The columns of $M$ together with zero form an affinely independent set of $r+1$ points. Let $P$ be the product of $N=floor(t/(2r))$ copies of this simplex with the full cube on the remaining $t-N r≥t/2$ coordinates. Each simplex loses exactly one dimension modulo $q$ since the unit pivots leave just the coefficient $q$, so $d_(P,q)=t-N$.

  A rational affine flat of codimension $h$ contains at most a fraction $exp(-h/(r+1))$ of $P$. Indeed, group the columns of its constraint matrix by simplex, treating free bits as separate blocks. Let $h_i$ be the increase in rank on adjoining block $i$ to its predecessors. Expose independent uniform blocks in reverse order. Given the later blocks, reducing the constraints modulo the span of earlier columns imposes $h_i$ independent affine equations on block $i$. Affine independence leaves at most a fraction $1-h_i/(r+1)$ of its choices. Multiply and use $sum_i h_i=h$.

  Applying this to $aff Y$ gives $t-d_Y≤(r+1)(log 2)A t/k^2≤t/(8r)$ since $r^2=o(k^2)$. Now $t≥q≥4r$ gives $N≥t/(4r)$, so $d_Y-d_(P,q)≥t/(8r)≥frac(t log_2 k,32k)$.

  This also gives the order of the error in @all-sums at this retention. For $m=q-1$ the sumset $m Y$ lies in ${0,dots,q-1}^t$. Reduction is injective there and the image lies in a single coset of $D_(P,q)$. Thus $|m Y|≤q^(d_(P,q))$, giving $d_Y log_2 m-log_2 |m Y|≥frac(t log_2 k,32)-O(t/q)$.

  Since $dim S[q]=dim S$, any rational $S$ containing $D_Y$ has at least the stated rank excess over $D_(P,q)$ on reduction. Here $q≥2^k+1$ and $d_P (T_t^(-2)+k^(-2))≤2t/k^2$ in @cor-adaptive. We can take $t$ so large that $omega_t≤1/k$. Thus the factor $log_2 k$ is necessary with this retention. Ordinary inner naming need not retain such a direction. Indeed deleting the $x$ column and the last row of $M$ leaves determinant $±1$ by the same elimination. The remaining columns on each simplex block, together with the free coordinate directions, span a rational name of dimension $t-N≥log_2|P|$ with zero excess at every prime. Here $r-1≥log_2(r+1)$ for $r≥3$. Thus @q-naming remains open.
]

== Sharpness and sharing a name

We return to $QQ$. Can the coefficient of $r$ in @qr-trade be smaller?

#theorem(name: "the coefficient of deficiency is sharp")[
  Put $t=2m$, fix $0<epsilon<1/4$ and span $V$ by $k=floor(epsilon m)$ independent uniform sign draws in $QQ^m$. For any catalogue of $2^(o(t^2))$ subspaces fixed before the draws, with probability tending to one the closed flat
  $L(V)={(x,x+v): x in QQ^m, v in V}$
  has deficiency $r=k-o(m)$ and every catalogue member costs at least $k-o(m)$. In particular no coefficient below one in front of $r$ suffices up to an $o(t)$ error.
] <sharp-one>

#proof[
  Let $G$ have the draws as columns. The diagonal cube and one binary pair realizing each column as $y-x$ span $L(V)$. The first $l=floor(m/4)$ rows have rank $k$ except with probability at most $2^(k-l)$, since a $j$-space contains at most $2^j$ sign words by projection.

  Fix a full-rank prefix and draw $x,y$ independently and uniformly from the cube. Their prefixes determine at most one $a≠0$ with $G a=y-x$. Given these prefixes each remaining row independently has agreement probability at most $3/8$. Indeed, leaving one sign with nonzero coefficient random gives two equiprobable distinct sums against masses $1/4,1/2,1/4$. Thus the expected off-diagonal count is at most
  #set math.equation(numbering: none)
  $ 4^m (3/8)^(m-l)≤2^m (27/32)^(m/4). $
  Markov’s inequality gives $r=k-o(1)$ with high probability.

  Projection cannot increase loss or excess since the two quotients by the intersection surject onto the projected quotients. Project $S,L(V)$ by $(x,y) |-> y-x$ to $A,V$, and put $p=dim A$, $a=dim(A inter V)$. At rank $k$ a cost below $k-z$, $z≥0$, forces $k+3p-4a<k-z$, hence $p<4k/3$ and $a>z$ since $a≤min(p,k)$.

  Modulo $A$, at least $a$ columns depend on predecessors. Exposing columns without conditioning on the prefix, each dependence has conditional probability at most $2^(p+k-m)≤2^(-5m/12)$ by projection. For $N≥1$ names, summing over positions and names bounds the probability of such a cost at full rank by
  $ N 2^(k-5m z/12)=2^(k-m) quad "at" quad z=frac(12,5)(1+(log_2 N)/m)=o(m). $
]

#proposition(name: "exact two-flat threshold")[
  Let $W_1,W_2$ have directions $D_1,D_2$ and rates $sigma_1≥sigma_2$. For $epsilon≥0$ put $m=max(0,ceil(sigma_1-epsilon))$. A single subspace $S$ satisfies $cost_(W_i) (S)≤r(W_i)+epsilon$ for both flats if and only if
  #set math.equation(numbering: none)
  $
     4 dim(D_1 inter D_2) ≥ 3 m+sigma_2-epsilon.
  $
  One may take $S subset.eq D_1$ of dimension $m$.
] <two-flat>

#proof[
  Put $h=dim S$, $l=dim(D_1 inter D_2)$. We need $h-4u_i≥sigma_i-epsilon$. Zero works if $m=0$, when the criterion also holds. Otherwise $h≥h-4u_1≥m$ by integrality, and $S inter D_1 inter D_2$ has codimension at most $u_1+u_2$ in $S$. Thus
  #set math.equation(numbering: none)
  $ 4l≥2h+(h-4u_1)+(h-4u_2)≥3m+sigma_2-epsilon. $
  Conversely take $m≤dim D_1$ directions in $D_1$, including $min(m,l)$ common ones, as basis. Then $u_1=0$ and $m-4u_2=min(m,4l-3m)≥sigma_2-epsilon$.
]

Take two copies of $x_3=x_1+x_2$ on disjoint triples. Their product has dimension four and rate $log_2 9$. Requiring the four free coordinates to sum to one gives a subflat with four affinely independent cube points, dimension three and rate two. Zero slack would require $12≥14$. Omitting the ceiling gives the wrong answer.

*Containing every direction at positive rate.* For each binary $m times m$ matrix $M$ take the flat $(x,y,M y)$ with $x in QQ^(2m)$, $y in QQ^m$ and $sum_i y_i=1$. Cube points have $y$ a unit vector and span it. Thus $t=4m$, $d=3m-1$, $sigma=2m+log_2 m$ and $r=m-1-log_2 m$.

The first $2m$ coordinate directions alone cost $m-1=r+o(t)$ for every $M$. A name containing the entire direction at this cost has $u≤m/3+o(m)$. Projection onto the first $3m$ coordinates is injective on the direction, so its kernel on the name has dimension at most $u$. Given the first column, every other column differs from it by a vector above $(0,e_i-e_1)$ in the name. This allows at most $2^u$ choices by projection. Each name covers at most $2^(m+(m-1)u)$ of the $2^(m^2)$ matrices, requiring $2^(Omega(t^2))$ names.

== Reductions by projection and restriction

#lemma(name: "subflat transfer")[
  For closed flats $W' subset.eq W$ write $h=d-d'$, $l=sigma-sigma'$. Passing to $W$ never increases excess and $cost_W (S)≤cost_(W') (S)+h$. Relative to deficiency, cost rises by at most $l$ in this direction and at most $4h-l$ in reverse.
] <transfer>

#proof[
  On restriction the excess rises by $a=dim(S inter D)-dim(S inter D') in [0,h]$, giving
  $ cost_(W') (S)-cost_W (S)=4a-h, quad r'-r=l-h. $
]

We use the same affine codimension definition of spread for finite sets over $QQ$ and $RR$.

#theorem(name: "spread reduction")[
  For $K>1$ every closed $W$ of deficiency $r$ has a closed subflat $W'$ with $K$-spread cube set, $sigma(W')≥sigma-r slash (K-1)$ and $r(W')≤r$. By @transfer naming may assume spread for any $K=K(t)→infinity$ at cost $o(t)$.
] <spread>

#proof[
  This also follows from robust cube extraction #cited("OAI")[Lemma 3.7] at $rho=1/K$. For the deficiency bound maximize $K sigma'-d'=(K-1)sigma'-r'$ over closed subflats. A section violating spread in codimension $c$ loses less than $c/K$ in rate and at least $c$ dimensions on taking the affine hull of its cube points, contradicting maximality. Comparison with $W$ gives $0≤(K-1)(sigma-sigma')≤r-r'≤r$.
]

Pullback of a name of $pi D$ under a surjective linear map $pi$ preserves loss and adds $dim ker pi-dim(D inter ker pi)$ to excess by rank-nullity.

#theorem(name: "reduction to a core")[
  For the single-flat bound of @implications at each fixed $gamma>0$ it suffices to treat rich closed flats whose relation space projects to dimension at least $frac(abs(T),164)$ on every coordinate set $T$. Each relation discarded by the reduction saves more than three bits of deficiency. The spread reduction can then be applied while retaining this property.
] <core>

#proof[
  Take $R$ with columns a basis of $Phi$. As in @deficiency-projection minimize $|Y|+l h$ over partitions $X,Y$ of $[t]$, with $l=164$, $h=rk R[X,:]$. Projection to $Y$ gives a closed flat $W_c$, spanned by projected cube points. Its relations are those of $W$ vanishing on $X$. On each $T subset.eq Y$ they have dimension $rk R[X union T,:]-h≥abs(T)/l$ by minimality.

  Deleting $j$ rows from $R[X,:]$ likewise costs at most $j/l$ in rank. Fixing $Y$ fixes the sum of these row vectors weighted by the remaining bits. By the disjoint-bases argument in @deficiency-projection the point masses of such a sum for independent fair bits are at most $mu_l^h$ for any even $l$ with this deletion bound, where $mu_l=2^(-l)binom(l,l/2)$ by expansion. Thus at most $2^(abs(X)) mu_l^h$ assignments work. This atom bound is also the equal-rank case of #cited("FJZ")[Theorem 1.10, numbered 1.11 in the preprint] after scaling and translating the sign sum.

  The fibre dimension is $|X|-h$, so
  #set math.equation(numbering: none)
  $ r≥r(W_c)+h(log_2 (1/mu_l)-1)≥r(W_c)+3h, $
  strictly for $h>0$ since $16 binom(164,82)<2^164$. Pullback costs exactly $3h$ more. For $sigma(W_c)<gamma t$ zero on $Y$ suffices within $gamma t$ of deficiency. Otherwise apply the rich case. Allow $t$ bits for $Y$ and take $gamma$ arbitrarily small. The projection bounds survive @spread since relations only increase on restriction.
]

*Linear deficiency.* In @core it suffices to treat deficiency at least a fixed positive fraction of the dimension of the ambient space, given the result at every such fraction. Multiply by $floor(eta t)$ copies of the core $x_3=x_1+x_2$. Rates and projected relation dimensions add, preserving richness for smaller $gamma$, and deficiency rises by $floor(eta t)log_2 (4/3)$. Project the name back at no increase in cost and let $eta$ decrease.

*Small branch-width.* Suppose a binary tree on the coordinates as leaves has $dim pi_A D+dim pi_(A^c)D-d≤b=o(t)$ across each edge split $A,A^c$. This difference measures the intersection of the two spans of coordinate forms on $D$, so restricting either side cannot raise it. Choose $b+1=o(B)$ with $B=o(t)$. Repeatedly cut off a lowest subtree with at least $B/2$ remaining leaves. Including the remainder gives at most $2t/B+1$ parts of size at most $B$. Each cut increases total projected dimension by at most $b$, so the direct sum of the projections contains $D$ with excess $o(t)$. Partition and bases of projected cube differences cost $O(t log_2(t+1)+t B)=o(t^2)$ bits.

== Names from equations and their fibres

#lemma(name: "fibre name")[
  Let $Z'$ be a largest fibre of an affine map taking $N$ values on the cube set $Z$ of a closed flat $W$. Then $W'=aff Z'$ is closed with cube set $Z'$, and $S=dir W' subset.eq D$ has $u=0$ and $cost_W (S)≤r+log_2 N$.
] <fibre>

#proof[
  Constancy on $W' subset.eq W$ gives the cube set claim. Transfer the cost-zero name $dir W'$ by @transfer, losing at most $sigma-sigma'≤log_2 N$ relative to deficiency.
]

More generally the common kernel of forms taking $N$ joint values contains this fibre direction, so $w≤r+log_2 N$ and the cost is at most $r+log_2 N+3u$.

*Chain complexes.* Take a sparse integer chain complex $C_2 -> C_1 -> C_0$ with boundary maps $partial_2, partial_1$. Write $t=dim C_1$ over $QQ$ and $h=rk H_1$. In ${partial_1 x = c}$ fix the pairings of $x$ with a rational subspace $V$ generated by integral cocycles (“pins”). Choose a basis of rational cohomology and clear denominators to get integral representatives $zeta_1,dots,zeta_h$. Put $kappa(x)=(zeta_j dot x)_j$, the _winding vector_.

#corollary(name: "seam name")[
  Among binary solutions of $partial_1 x=c$, equal winding is equivalent to differing by a rational boundary. Each fibre of $kappa$ (a _seam_) is ${0,1}^t inter (x+B_1)$, $B_1=op("im") partial_2 ⊗ QQ$, independent of $V$. Thus the pinned cube sets are unions of seams. For a pinned flat $W_0$ meeting the cube, put $W=aff(W_0 inter {0,1}^t)$. The direction of a largest seam’s affine span in $W$ gives $u=0$ and cost at most $r+log_2 (\#"seams met")$, with at most $2^t$ names per complex and right side.
] <seam>

#proof[
  The difference is a cycle, annihilated by all cocycles precisely when it is a rational boundary. Every pin combines the $zeta_j$ with a coboundary $delta y$, whose pairing is fixed at $y dot c$. Thus pins depend only on $kappa$. Apply @fibre, listing one direction per nonempty seam.
]

One generic rational linear combination of the $zeta_i$ separates the winding vectors, since collisions exclude only finitely many proper hyperplanes. For $j$ independent pins with i.i.d. coefficients on the $zeta_i$ uniform in ${0,dots,A}$, conditioning on all but one differing coordinate per pair gives collision probability at most $binom(2^t,2)(A+1)^(-j)$ in total. A single such random pin could vanish.

#lemma(name: "Atlas lemma")[
  For flats $W_0 in cal(W)_0$ meeting the cube, put $W=aff(W_0 inter {0,1}^t)$. Then $dir W$ names $W$ at cost zero using at most $|cal(W)_0|$ names. Fix an integer coefficient bound and a total support budget $m(t)=o(t^2 slash log_2 t)$. One family of $2^(o(t^2))$ names then works at cost zero for the affine hulls of all nonempty binary solution sets of systems $A x=b$ within those bounds.
] <atlas>

#proof[
  List $dir W$ for each $W_0$. Keep at most $t$ independent rows of total support $m'$ and coefficient bound $A$. A binary solution bounds each right side by $A m'$, so the rows cost $O(m'(log_2 t+log_2 A)+t log_2(2+A m'))$ bits.
]

*Generating integer points.* In 15 coordinates indexed by two- and four-element subsets of five labels let $v_i$ indicate subsets containing $i$. The $v_i$ are independent since vanishing pair sums force zero. For integral $sum_i a_i v_i$ all pair sums are integral, so the $a_i$ are all integral or all odd halves. Both cosets occur, as $(sum_i v_i)/2$ shows.

Binary points have at most one negative coefficient. For odd halves the other four sum to at least two, impossible. For integers a negative coefficient forces all others positive, also impossible. Only zero and the five unit choices remain. These span the flat but generate a subgroup of index two in its integer lattice, hence the use of actual differences in @qr-intrinsic.

== Counting forms on a spread set

#theorem(name: "forms on a spread set")[
  Suppose a finite set $Z$ affinely spans $RR^d$ and its uniform law is $K$-spread. There are at most $2^(c_0 (K+1) sqrt(d+1))$ affine forms taking only the values zero and one on $Z$, for an absolute $c_0$. For a fixed finite value set $T subset RR$, the bound is $2^(O_T (K sqrt(d+1) log_2 (d+2)))$.
] <spread-forms>

#proof[
  Evaluate the forms as columns on $Z$. Affine spanning gives finitely many distinct columns and rank at most $d+1$. A constant rectangle retaining fractions at least $2^(-l)$ on both sides leaves rows spanning in codimension $e≤K l$. Values at $e$ further points determine each retained form, so there are at most $2^l |T|^e$ forms. For bits use $l=O(sqrt(d+1))$ by Sudakov and Tomon #cited("ST")[Theorem 1.1].

  Assume $|T|≥2$, the other cases immediate. Howe, Huffman, Kohlmeyer and Kruer #cited("HHKK")[preprint, Theorem 4.1] give the required rectangle with constant functions valued in $T$ as types. Here is a direct adaptation of Rothvoß’s hyperplane argument #cited("Rot")[§3] for Lovett’s bound #cited("Lov")[preprint, §§3–4].

  On a nonconstant submatrix subtract the midpoint between consecutive present values. Scale to give at least half positive entries and moduli in $[c_T,1]$ for some $c_T>0$. Factor as $M_(i j)=u_i^T v_j$ in dimension $r=rk M≤d+2$. Maximize $det G$ for $G=sum_i p_i u_i u_i^T$ over probability weights. The maximum is positive. Differentiating $log det G$ towards each atom gives $u_i^T G^(-1)u_i≤r$, while $v_j^T G v_j≤1$. Normalize $G^(-1/2)u_i,G^(1/2)v_j$ to unit vectors, preserving signs with inner products of modulus at least $c_T/sqrt(r)$.

  Keep vectors positive against a common uniform unit normal. A pair of inner product $a$ survives with probability $1/4+arcsin(a)/(2pi)$ by the angle formula. Thus positive entries survive with probability at least $p_+$ and negative ones at most $p_-$, where $p_(±)=1/4±c_T/(2pi sqrt(r))$.

  Any subset indicator on $T$ has rank at most $D=(d+2)^(abs(T)-1)$. By interpolation its columns are spanned by products of $|T|-1$ factors from $1,x_1,dots,x_d$. Take $m=O_T (sqrt(d+1)log_2(d+2))$ with $(p_-/p_+)^m≤1/(16D)$. After $m$ independent cuts the surviving positive and negative fractions $g,b$ of original area satisfy $bb(E)(g-4D b)≥p_+^m/4$. Hence some rectangle retains at least $p_+^m/4$ per side at negative density at most $1/(4D)$.

  Keep rows with negative fraction at most $1/(2D)$, then delete columns negative on a basis of the remaining negative indicator rows. Both steps retain at least half. Linear dependence leaves only positive entries, removing a value. Thus $|T|-1$ rounds suffice at $l=O_T (sqrt(d+1)log_2(d+2))$.
]

The stronger log-rank bounds stated in preprints by Luo #cited("Luo")[Theorem 1.1] and Zhao Song and Xinzhi Zhang #cited("SZ")[Theorem 4.39] each give $2^((1+K log_2 |T|) L)$ forms at most, $L=exp(O_T (sqrt(log(2d) log log(4d))))$, for fixed nonempty $T$, $d≥1$. Apply the monochromatic rectangle bound successively to nonconstant value indicators under the current uniform product law. Their ranks are at most $D$, or $D+1$ for signs. In at most $|T|$ steps we reach constancy with total loss $l≤L$. This requires a fixed alphabet, unavailable in general in @qr-rectangle.

Affine spanning matters. Every multiple of $sum_i x_i-1$ vanishes on the coordinate vectors. Here we fix a spread set. Kupavskii and Weltge #cited("KW") bound the size product for arbitrary spanning families, and Kupavskii and Tsarev #cited("KT") study stability near equality.

// ---------------------------------------------------------------- 11
= Open problems <open>

The two competing graph families explain the leading count. How do they compete within the band in @sharp-odds?

#question(name: "the full transition window")[
  At fixed $p$, where exactly do the two parts exchange dominance near $t/n=4/5$? Can one locate $theta_t$ of @adjacent to within $o(1)$ and determine the mixture weights there? At fixed order, how sharp are the width bounds in @width-rank?
] <q-transition>

#question(name: "multiplicative asymptotics and exact biased ranks")[
  Can one obtain multiplicative asymptotics for both rank relations in the free pivot part, or extend @parity-graph to other biases and diagonal conventions? At fair weights can one determine the fraction with rank exactly $t$ inside the event of rank at most $t$?
] <q-exact-biased>

#question(name: "stronger naming and catalogue size")[
  Does @conj-orderfree hold? How small can a catalogue be as a function of deficiency when names may miss directions as in @qr-naming? @thm-C requires containment of the entire set. For @conj-inner and @conj-trade at tolerance $epsilon$, the fixed-prime obstruction requires $log_2 q=Omega(1/epsilon)$. If we require only the inner and trade bounds, can one rational catalogue and the same choices of names meet them simultaneously for all primes above a threshold with $log_2 q_0(epsilon)=O(1/epsilon)$, removing the factor $log_2(2/epsilon)$ in @cor-adaptive?
] <q-naming>

#question(name: "effective constants and smaller errors")[
  Can one give practical numerical constants and thresholds in the binary bound $O(n t/T_t)$, and improve its error scale? How far can the pool in @alphabet-extension grow with $n$ while preserving the leading exponent?
] <q-error>

#remark[
  An elementary obstruction rules out an $O(n)$ remainder after $F$. For $2<=t<=n$, the twin construction gives
  $ log_2 N_0 (n,<=t)>=t^2/2+(n-t)log_2 t-O(n). $
  Take any of the $2^(t^2/2-O(t))$ or more nonsingular hollow $t$-blocks from @exact-lower. For each remaining labelled vertex copy one row and the corresponding column. This keeps the diagonal zero and rank exactly $t$. Distinct pivot columns make the copied types recoverable, yielding $t^(n-t)$ extensions per pivot. At $t=4n/5$ the gain has order $n log_2 n$.
]

#question(name: "covering every matrix")[
  Can every binary symmetric matrix of rank at most $t$ be covered by a family of $2^(o(n^2))$ linear or affine spaces of upper rank at most $t+o(n)$? The spaces in @sharp-bases cover almost all matrices in the low phase and, at unequal bias, almost all the conditional probability in both phases. Even typical coverage for fair bits in the high phase is open here.
] <q-containers>

#question(name: "other entry laws")[
  Under what conditions on the individual laws and their most likely entries is the weighted upper bound of @alphabet-extension attained at the leading exponential scale? Even a fixed hollow alphabet can forbid all ranks below $n-1$.
] <q-other-laws>

#show: appendices
#include "symmetric-rank-block.typ"
#include "symmetric-rank-grids.typ"

= Counting bordered pivots modulo a prime <mod-counting>

Only the list bound in @sharp-penalty depends on the field. We supply it over $FF_q$, allowing singular pivots.

#theorem(name: "counting theorem, bordered form modulo q")[
  Fix $0<epsilon≤1$ and a prime $q>Q_0 (epsilon)=2^(2+4 slash epsilon)$. For $s≥s_0 (epsilon,q)$, $0≤d≤s slash 2$, any integer $r≥0$ and any two rank-$d$ borders $Lambda_i in FF_q^(s times d)$, the symmetric binary matrices $U$ of order $s$ satisfy
  $ \#{U : rk_(FF_q) B(U)≤s+r}≤ 2^(s^2 slash 2-d s slash 4+r s slash 2-s m_s (d) slash 50+epsilon s^2 slash 2). $
  No invertibility of $U$, over $QQ$ or modulo $q$, is assumed.
] <thm-M>

#corollary(name: "rational form")[
  The bound also holds for symmetric binary $U$ invertible over $QQ$ with $rk_QQ (Lambda_1^T U^(-1)Lambda_2)≤r$, where $Lambda_i$ is a lattice basis of $D_i inter ZZ^s$ for any rational $d$-spaces $D_i subset.eq QQ^s$.
] <cor-M>

#proof[
  Saturation extends each basis to one of $ZZ^s$, preserving border rank modulo $q$. Schur complementation gives $rk_QQ B≤s+r$. Reduce and apply @thm-M.
]

== The two-sets inequality

#proposition(name: "two-sets inequality")[
  Fix a prime $q$, $0<gamma<1$ and $2 slash q<eta≤1$. For $W$ invertible of order $m≥0$ over $FF_q$ and nonempty $X,Y subset.eq {0,1}^m$, if more than a fraction $eta$ of pairs satisfy $y^T W x in {0,1}$ then $|X| thin |Y|≤C_0 2^((1+gamma)m)$ for some $C_0=C_0 (q,eta,gamma)≥1$.
] <weighted>

This is #cited("RB")[#link("https://github.com/nousance/finite-math-papers/blob/corank-v1/docs/papers/corank.pdf")[version 1, Lemma 2]] and the fair case of #cited("RF")[“Two large sets with many compatible pairs”]. Multiply the mass bound $C_0 2^(-(1-gamma)m)$ for largest atom $1 slash 2$ by $2^(2m)$.

#proof[
  Allow indexed families with at most $B_i 2^f$ points per affine $f$-space on side $i$, counting multiplicities, for an extra factor $B_1 B_2$. Projection gives $B_i=1$ on cubes.

  For a bilinear value of frequency at least $a>1 slash q$ use @peeling as in @digit with $K≥1$, leaving fraction at most $z=(a-1 slash q) slash 4$ uncovered per side. Each piece on a side of dimension $d$ retains fraction at least $z 2^(-d/K)$. Keep spread sides whole. Some pair has frequency at least $a-2z$, so Fourier inversion gives bias at least $(q(a-2z)-1) slash (q-1)$ at a nonzero frequency. By @pairing the restricted rank is $(2K)^(O_(q,a)(1))$ at most.

  Use $a=eta slash 2$ for the more frequent value, $K=2 slash gamma$. Invertibility bounds the sum of retained dimensions by $m$ plus this rank. Restore $2m slash K+O_(q,eta)(1)$ bits.
]

Over $FF_4$ the identity accepts both full cubes. For primes absorb into $W$ a nonzero frequency of bias above $alpha=(q eta slash 2-1) slash (q-1)$ from Fourier inversion on the original sets. At fixed $eta$ and large primes $alpha>2/(3q^(3 slash 2))$, so #cited("HMST")[Theorem 3.7] gives a constant rectangle on $W X,Y$ losing $O_q (m slash log_2 m)$ bits.

For any fixed prime $q$, $eta>2 slash q$, Blackthorn #cited("Bla")[Theorem 1.2] gives two cosets losing $O_(q,eta)(sqrt(m))$ bits per side. Use independent uniform points of $W X,Y$, $G=FF_q^m$, $h=log_2(1 slash alpha)≤log_2 |G|$ for large $m$. Constancy of the character fixes the pairing. Either rectangle has orthogonal directions, bounding the retained product by $2^m$ after pullback and projection. Thus Blackthorn gives $log_2(|X| thin |Y|)≤m+O_(q,eta)(sqrt(m))$.

== Labelled pairs and labelled tuples

Take $0<gamma<1$, $0<eta≤1 slash 2$, $L=log_2(1 slash eta)$, a prime $q>4 slash eta$ and $C_0=C_0(q,eta slash 2,gamma)$ from the indexed proof of @weighted. For $R≥1$ labels $c in C$ allow any affine $y_c,z_c:FF_q^g -> FF_q^(p_0)$ of augmented rank at least $g$, with $g,p_0≥0$ and $Pi$ invertible of order $p_0$. Say $(a,x)$ _fits_ $(b,x')$ if $y_a (x)^T Pi^(-1)z_b (x') in {0,1}$.

#lemma(name: "labelled two-sets lemma")[
  If the fraction fitting on nonempty $X,Y subset.eq C times {0,1}^g$ exceeds $eta$, then $|X| thin |Y|≤K:=(2 slash eta)R^2 C_0 2^((1+gamma)(p_0+2))$.
] <labelled>

#proof[
  Linear rank at least $g-1$ gives at most $2^(f+1)$ preimages on the cube per label for an affine $f$-space. Use @weighted at $eta slash 2$ with $B_i=2R$, giving $4R^2 C_0 2^((1+gamma)p_0)≤K$.
]

#lemma(name: "labelled tuples")[
  In any fixed order on $C$, the number $cal(T)$ of lists with one word per label, each fitting all later words, satisfies
  $ log_2 cal(T)≤R(1+frac(1,2)log_2 K)+g(1+(g+log_2 R)/L). $
] <tuples>

#proof[
  With unit weights and cutoff $2^(-L)$ for any $L>0$, @list-recurrence bounds directed lists of length $R$ from $N≥1$ candidates with at most $2^g$ allowed and $2^h$ heavy choices per step ($g,h≥0$) by
  $ 2^(R(h+1)+g(1+frac(log_2 N,L))). $ <greedy-labelled>
  Prescribe each label and take $N=R 2^g$. For the heavy subset $X$ of current candidates $Y$, @labelled gives $|X|^2≤|X| thin |Y|≤K$, so take $h=(log_2 K) slash 2$.
]

#block(breakable: false)[
  #corollary(name: "encoding modulo a prime")[
    For each realized label $lambda$ of @thm-G,
    $ log_2 |cal(U)(lambda)|≤s^2 slash 2-S+frac(gamma s^2,4)+s^2/L+2s log_2 s+frac(s,2)log_2 (frac(2 C_0,eta))+5s. $
  ] <mod-encoding>
]

#proof[
  Use @tuples in @thm-G for $g=g_0$, $R=kappa-delta>0$, $p_0=s-kappa+d$ since @qr-affine-maps copies the word. Here $R p_0≤kappa(s-kappa)+d(s-d)≤s^2 slash 2$. Since $R+g+2delta=s$ and $L≥1$, the terms $(R+g slash L)log_2 R$ cost at most $s log_2 s$ and $(2+gamma)R+3g slash 2+delta≤3s$. For $R=0$ only $g slash 2+delta$ remains beyond $s^2 slash 2-S$.
]

#proof(of: [@thm-M])[
  Set $gamma=epsilon slash 2$, $eta=2^(-4 slash epsilon)$, so $Q_0=4 slash eta$. Use @mod-encoding at the length of @sharp-penalty. Since $gamma slash 4+1 slash L=3epsilon slash 8$, the spare $epsilon s^2 slash 8$ absorbs rounding, lower-order terms and $6^s$ labels.
]

= Rectangles and names modulo a prescribed prime <route>

We need a congruence on a large rectangle and short descriptions of both borders at the same prime. The rectangle argument allows any fixed finite list. We will use it for a single prime and construct the names directly over its field, independently of rational sample recovery.

== A common rectangle for finitely many primes <common-rectangle>

#proposition(name: "common rectangle")[
  Fix $0<delta≤1$, $A_0>0$ and a finite nonempty set $P$ of primes above $4 slash delta$. Take a nonsingular integer matrix $U$ of order $s$ with $log_2 |det U|≤A_0 s log_2 (s+2)$. On finite nonempty $X,Y subset.eq ZZ^s$ let $E$ be the zeros of $B(x,y)=x^T U^(-1)y-c$, $c in ZZ$. If $E$ has density at least $delta$, some $X' times Y' subset.eq X times Y$ loses at most $omega(s)=o_(P,delta,A_0)(s)$ bits per side, retains density at least $delta slash 2$ for $E$ and satisfies
  $ B(x,y) in p ZZ_((p)) quad "for every" p in P. $
] <cr>

#proof[
  Assume $s≥1$ since $s=0$ is immediate. By @qr-bordered-height, $B$ has rank at most $s+1$ and minor valuations at least $-v_p (det U)$. Mark $E$. For integer $ell≥1$ put $K=ell^2$, $b=delta/(32|P|(ell+1))$. At each $p$ use @truncation with $M=v_p (det U)$, $L=ell$, $epsilon=delta/(16|P|)$, then @digit with $q=p$ on $p^ell B,p^(ell-1)B,dots,B$. Congruences persist and total density loss is at most $delta slash 8+4|P|(ell+1)b=delta slash 4$.

  Since $sum_p v_p (det U)≤log_2|det U|$, the cost per side by @truncation and the one-digit bound from @pairing is $O_(P,delta,A_0)(s T_s slash ell+ell^C)$ for fixed $C=C(P,delta)≥1$. Take $ell=ceil(s^(1 slash (2C)))$ for $O_(P,delta,A_0)(s^(1-1 slash (4C)))$.
]

#corollary(name: "bordered rank at every listed prime")[
  At each $p in P$ take borders $Lambda_X,Lambda_Y$ with columns in $D_(X',p),D_(Y',p)$ respectively. Then
  $ rank_(FF_p) mat(U, Lambda_Y; Lambda_X^T, 0) <= s. $
  Thus $d_(X',p)+d_(Y',p)≤s$. This holds also for subsets. Adjoining $u_X,u_Y$ further columns to the borders raises the bound by $u_X+u_Y$.
] <bordered-rank>

#proof[
  With $A,F$ listing anchored differences in $X',Y'$, the rank-$s$ matrix
  $ mat(U,F; A^T,A^T U^(-1) F)=mat(I;A^T U^(-1))U mat(I,U^(-1) F) $
  has double differences of $B$ in its last block. Reduction zeros this block without raising rank. Take linear combinations for the desired borders. Their ranks sum to at most the full rank, and each added column costs at most one.
]

Both bounds are tight even for singular reduction. For a prime $p≥5$ take $s=p+1$, $U=J-I$ with ones off the diagonal, and split $[s]$ into equal halves $I_1,I_2$. On
#block[
  #set math.equation(numbering: none)
  $ X={0} union {U e_i:i in I_1}, quad Y={0} union {e_j:j in I_2} $
]
every pairing vanishes over $QQ$. Modulo $p$ the kernel consists of constants, so proper subsets of columns are independent. Both directions have dimension $s slash 2$ and with bases as borders the full rank equals $s$.

== Naming at a prescribed prime <adaptive>

#proposition(name: "catalogue from modular equations")[
  Fix $0<tau<1 slash 10$. For every prime $q≥q_1 (tau)$ and every $t≥t_1 (tau,q)$ there is a catalogue $cal(S)_(q,t)$ of at most $2^(tau t^2)$ subspaces of $FF_q^t$. Every nonempty $Z subset.eq {0,1}^t$ admits $Z_* subset.eq Z$, $S_Z in cal(S)_(q,t)$ with
  $ |Z_*|≥2^(-tau t)|Z|, quad D_(Z_*,q) subset.eq S_Z, quad dim S_Z-d_(Z_*,q)≤tau t slash 2. $
] <prop-adaptive>

We use integer sums to bound the excess of the common kernel of short modular equations. A sample of binary points then identifies these equations.

#lemma(name: "Fejér bound")[
  Let $q$ be an odd prime, $D subset.eq FF_q^t$ a $d$-space, $B,m≥1$ integers with $2B m<q$. Write
  $ C=spn(D^perp inter {1-B,dots,B-1}^t), quad u=t-d-dim C $
  over $FF_q$. If $Z subset.eq {0,dots,m}^t$ reduces into a coset $v+D$, then $|Z|≤q^d 4^t B^(-(d+u))$.
] <fejer>

#proof[
  The scaled Fejér kernel
  $ f(z)=4/B^2 abs(sum_(j=0)^(B-1)e_q (j z))^2=4/B sum_(|h|<B)(1-frac(abs(h),B))e_q (h z) $
  lies in $[0,4]$ and majorizes the interval indicator since $sin(pi B z slash q)/sin(pi z slash q)≥2B slash pi$ for $1≤z≤m$. In $F(x)=product_i f(x_i)$ precisely the same frequencies survive averaging over $v+D$ and $v+C^perp$, by definition of $C$. Reduction is injective on the box. Projecting the latter coset onto $d+u$ independent coordinates gives
  $ |Z|≤q^d bb(E)_(v+D) F=q^d bb(E)_(v+C^perp) F≤q^d (4/B)^(d+u) 4^(t-d-u). $
]

First record what the bound gives from spread at a smaller prime. For the catalogue we will use the stronger growth in @all-sums.

#lemma(name: "radix lifting")[
  For an odd prime $p$, $K≥1$ and $eta>0$, there exists $M=M(p,K,eta)$ such that $|m Y|≥m^(d_(Y,p)-eta t)$ for every integer $m≥M$ and nonempty $Y subset.eq {0,1}^t$ that is $K$-spread over $FF_p$. Sums are over $ZZ$.
] <radix>

#proof[
  Take $theta=min(eta slash 4,1 slash 2)$, $m_0$ from @sumsets and $M=ceil((p m_0)^(1 slash theta))$. Apply @lattice-growth in $ZZ^t$, using $(1-theta)^2 d_(Y,p)≥d_(Y,p)-eta t$.
]

#lemma(name: "close dimensions force short relations")[
  Take $0<alpha,eta<1 slash 10$, $K≥1$ and odd primes $p<q$. For nonempty $Y subset.eq {0,1}^t$ put $d_i=d_(Y,i)$, $B=B_q=floor(q^alpha)$ and $m=m_q=floor(q slash (4B))$. Assume
  $ B≥2, quad q/(4B)≥2, quad log_2 B≥(alpha/2)log_2 q, quad log_2 q≥5 slash eta, quad m≥M(p,K,eta). $
  If $Y$ is $K$-spread at $p$ and $|d_q-d_p|≤eta t$, then $u_q≤6eta t slash alpha$, where $C_q,u_q$ are $C,u$ of @fejer with $D=D_(Y,q)$.
] <short>

#proof[
  Whenever $q slash 8≤B m≤q slash 4$ and $log_2|m Y|≥a log_2 m-E$, reduction puts the sums in a coset of $D_(Y,q)$. Thus @fejer gives
  $ u_q log_2 B ≤d_q log_2 (q/(B m))+(d_q-a)log_2 m+2t+E
    ≤5t+(d_q-a)log_2 m+E. $ <short-sums>
  Here $m=floor(q slash (4B))$ gives the required range for $B m$. Use @radix with $a=d_p-eta t$ and $E=0$. For $d_q-d_p≤eta t$ the right side is at most $3eta t log_2 q$, as required. Adding first for two sets gives total excess at most $12eta t slash alpha$ whenever their dimension sum rises by at most $2eta t$.
]

#lemma(name: "heavy restrictions are few")[
  Let $q$ be an odd prime, $K≥1$ and $Y subset.eq {0,1}^t$ nonempty and $K$-spread at $q$. Fix $y_0 in Y$, $D=D_(Y,q)$. At most $2^(O_(q,K)(t slash log_2 (t+2)))$ nonzero $f in D^*$ satisfy $pr_(y in Y)(f(y-y_0)=0)≥2 slash q$.
] <heavy>

#proof[
  For a nonempty family of such functionals apply @peeling to the family at $K'=max(K,t^c)$, losing at most $t slash K'$ bits. Evaluation against $Y-y_0$ still vanishes with frequency at least $2 slash q$, so some nonzero frequency has bias at least $1 slash (q-1)$ by Fourier inversion. The restricted rank equals the retained affine dimension of the family since $Y-y_0$ contains zero and spans $D$. Thus @pairing bounds the original logarithmic count by $t slash K'+(2K')^(O_q (1))log_2 q=O_(q,K)(t^(1-c))$ for sufficiently small $c=c(q)>0$.
]

#theorem(name: "sampling")[
  For any fixed nonempty dictionary $cal(D) subset.eq FF_q^t$ there is $m_*=m_* (q,K,t,|cal(D)|)≤log_(q slash 2)|cal(D)|+o_(q,K)(t)$ such that for every $Y,y_0$ as in @heavy some $y_1,dots,y_(m_*) in Y$ satisfy
  $ {h in cal(D) : h dot (y_i - y_0) = 0 "for" 1 <= i <= m_*} = cal(D) inter D_(Y,q)^perp. $
] <sampling>

#proof[
  Spread bounds each false restriction’s zero probability by $2^(-1 slash K)$. With $N≥1$ the bound in @heavy, the probability that any false equation survives $m_*$ independent uniform samples is at most $|cal(D)|(2 slash q)^(m_*)+N 2^(-m_* slash K)$. We counted the less frequent equations individually and each other distinct false restriction once. This sum is at most $1 slash 2$ for
  $ m_*=ceil(max(log_(q slash 2)(4|cal(D)|), K(log_2 N+2))). $
]

#proof(of: [@prop-adaptive])[
  #set math.equation(numbering: none)
  Put $l=log_2 q$, $k=floor(l/2)$. Apply @all-sums to $Z$ with $J(A)=d_(A,q)/k^2$. This is nonnegative and nonincreasing on restriction. The resulting $Y=Z_*$ loses $O(t/k^2)$ bits and is $k^2$-spread modulo $q$. Indeed a violating flat of codimension $c$ would drop $J$ by at least $c/k^2$ at a smaller cost, contradicting the second bound of @all-sums.

  Put $lambda=sqrt((log_2 l)/l)$, $B=floor(q^lambda)$ and $m=floor(q slash (4B))$. For large $q$ we have $m≥2^k$, $q/8≤B m≤q/4$ and $log_2 B≥lambda l/2$. Take $D=D_(Y,q)$ and $C,u$ from @fejer. By @all-sums we may use $a=d_Y$ and $E=O(d_Y log_2 l)$ in @short-sums, so
  $ u log_2 B ≤ 5t+(d_(Y,q)-d_Y)log_2 m+O(d_Y log_2 l)≤5t+O(t log_2 l), $
  using $d_(Y,q)≤d_Y$ by reduction of minors. Thus $u=O(t lambda)$ with an absolute constant.

  Use @sampling at $K=k^2$ with the full dictionary ${1-B,dots,B-1}^t$. For each binary anchor and ordered sample list the common kernel over $FF_q$ of all passing equations. One output is $C^perp$, containing $D$ with excess $u$. The cost in bits is at most
  $ t(m_*+1)≤ t^2 frac(log_2(2B-1),log_2(q/2))+o_q (t^2)=O(lambda t^2)+o_q (t^2). $
  Choose $q_1 (tau)$ large enough for the absolute bounds and then $t_1 (tau,q)$ large enough for the remaining sampling cost.
]

= Heavy sets at a prescribed prime <deduction>

== How many columns have many compatible partners? <mod-greedy>

For a rationally invertible symmetric binary pivot $U$ write $x∼y$ for compatibility. For $L>0$ and nonempty $X subset.eq {0,1}^s$ put
$ H_U (X)={y in X:\#{x in X:x∼y}>2^(-L)|X|}, quad H(U)=max_X |H_U (X)|. $
Maximize the size of the _heavy set_ $H_U (X)$ over all $X$ without spread or dimension conditions. Zero alone gives $H(U)≥1$. Put $h(U)=log_2 H(U)$, $j_H (U)=floor(min(h(U),s slash 2))$.

Fix $0<tau<1 slash 10$, $L=ceil(1 slash tau)$ and $delta=2^(-L-1)$. Fix any prime $q>max(4 slash delta,2^(2+4 slash tau))$ sufficiently large for @prop-adaptive. For large $s$ we have that catalogue in dimension $s$, @thm-M at $epsilon=tau$ and @cr at $P={q}$, $A_0=1 slash 2$ with cost at most $tau s$ bits per side.

#lemma(name: "heavy witness")[
  We have $h(U)≤s slash 2+tau s$. There are two members of $cal(S)_(q,s)$, each of dimension at least $h(U)-2tau s$. With any bases as borders the possibly rectangular matrix in @bordered-rank has rank at most $s+floor(tau s)$ over $FF_q$.
] <witness>

#proof[
  On a maximizing $X$ against $H_U (X)$ one compatible value has density at least $delta$. Since $|det U|≤s^(s slash 2)$, @cr retains at least $h(U)-tau s$ bits per side, whose sum cannot exceed $s$ by projection and @bordered-rank. Now @prop-adaptive loses at most $tau s$ further bits per side. Projection gives the dimensions, and @bordered-rank charges only the combined excess, at most $tau s$.
]

#theorem(name: "heavy-set tail")[
  For each fixed $0<tau<1 slash 10$ and all sufficiently large $s$, uniformly for $h≥0$, put $h'=min(h,s slash 2)$. Then
  $
    \#{U : H(U)≥2^h}≤2^(s^2 slash 2-h s slash 4-s m_s (h') slash 50+4tau s^2).
  $
  Taking $h=j$ bounds in particular the number of pivots with $j_H (U)=j$.
] <chord>

#proof[
  A counted pivot has $h≤s slash 2+tau s$. In @witness trim both bases in fixed echelon order to $d=max(0,ceil(h-2tau s))≤h'$ for large $s$. Rank cannot increase. By @thm-M with $r=floor(tau s)$ each pair contributes at most
  $ 2^(s^2 slash 2-d s slash 4-s m_s (d) slash 50+tau s^2). $
  The two names cost at most $2tau s^2$ bits. Since $h-d≤2tau s$ and $m_s$ is $1$-Lipschitz, the total error is at most $(3+1 slash 2+2 slash 50)tau s^2$. It is even $o_tau (s^2)$ uniformly in $h$, since decreasing $tau$ only enlarges heavy sets and we may choose a new prime for each smaller tolerance.
]

== Consequences for the count

For arbitrary $L>0$ use the same definitions also over $FF_q$ with pivots invertible there, calling the list count $T_q$.

#lemma(name: "greedy count")[
  For every pivot $U$ and $R≥0$, $T(U,R)≤2^(R+s(s slash L+1)) H(U)^R$, also for $T_q$.
] <greedy>

#proof[
  Use @greedy-labelled with $N=2^s$, $g=s$ and $h=h(U)$.
]

#proposition(name: "bound from one fixed prime")[
  For every $epsilon>0$ and all sufficiently large $n$, $log_2 N(n,≤t)≤t n slash 2+epsilon n^2$ uniformly for $0≤t≤n$.
] <tn2>

#block(breakable: false)[
  #proposition(name: "summing the levels")[
    For fixed $s>=1$ and $L>0$, suppose every pivot has $h(U)≤s slash 2+a$ and for all $0≤j≤s slash 2$ the number with $j_H (U)=j$ is at most $2^(s^2 slash 2-j s slash 4+b)$, where $a,b>=0$. Then
    $ log_2 N(n,=s)<=F(n,s)+(n-s)a+b+s^2/L+O(n). $
  ] <level-sum>
]

#proof(of: [@tn2 and @level-sum])[
  With $R=n-s$ apply @greedy in @pivot-sum over either field. In @level-sum use also $h(U)≤j_H (U)+1+a$ to obtain
  $ log_2 T(U,R)≤R h(U)+s^2/L+n≤R j_H (U)+R a+s^2/L+2n. $ <qr-completions>
  Maximize $s^2 slash 2+j(R-s slash 4)$ at the endpoints as in @sharp-sum. Levels and positions cost $O(n)$ bits.

  For @tn2 take $0<gamma<1$, $L>0$ with $gamma slash 8+1 slash L<epsilon slash 2$. Reduce modulo a prime $q>2^(L+1)$, preserving bits without increasing rank. At rank $s≤t$, apply @weighted at $eta=2^(-L)$ to a maximizing $X$ against $H_U (X)$, giving $H(U)^2≤C_0 2^((1+gamma)s)$. Add $s^2 slash 2+O(s)$ pivot bits to the first bound in @qr-completions. Since $R s≤n^2 slash 4$ the cost including ranks and positions is at most $n t slash 2+gamma n^2 slash 8+n^2 slash L+O_(q,gamma,L)(n)$.
]

Apply @level-sum with $L=ceil(1 slash tau)$, $a=tau s$, $b=4tau s^2$ by @witness and @chord. Sum as in @levels using @schur for bounded ranks and $1 slash L≤tau$ to get
$ log_2 N(n,≤t)≤F(n,t)+5tau n t+O_tau (n). $
Let $tau→0$ after $t→infinity$ for uniform $o(n t)$ error or after $n→infinity$ for cumulative $o(n^2)$ error. Use @exact-lower for both diagonals and rank relations. No rate follows as $tau$ decreases.

#remark[
  Conversely let $T^"self" (U,R)$ count compatible lists whose members also accept themselves. By @schur each pivot and list give a distinct matrix of order $s+R$ and rank $s$. At $R=floor(s slash 4)$ both branches equal $s^2 slash 2+O(s)$, so @main gives
  $ \#{U:T^"self" (U,R)≥2^(R sigma)}≤2^(s^2 slash 2-sigma s slash 4+o(s^2)). $
  The trivial pivot and list bounds cover $sigma<0$ and $sigma>s$ respectively.
]

#verification[
  #lean-intro

  *Checked in Lean.* #comparison("SymmCountMain", public: true) gives the leading term in @main over $QQ$, with error $O(n t omega_t)$ for $2≤t≤n$, for both diagonal conventions and both rank relations. Here $omega_t=sqrt(frac(log_2 (2 T_t),T_t))$. This bound assumes `FreimanRuzsa`, the covering theorem of Gowers, Green, Manners and Tao #cited("GGMT")[Theorem 1.1] at a single prime. The comparison includes the uniform $o(n t)$ estimate as $t→infinity$ and the uniform $o(n^2)$ estimate for cumulative rank over $0≤t≤n$. The identity locating the positive crossing at $4n/5$ needs no such hypothesis.

  The proof of `SymmCountMain` uses heavy sets as in @mod-greedy, a rational rectangle and the universal catalogue of @qr-naming. It bounds the exponent by linear interpolation between the endpoints. #comparison("SymmSharpRate", public: true) gives the sharper error $O(n t/T_t)$ in @main and the corresponding estimates in @biased-rate, under the same single-prime hypothesis. Its proof uses the strict saving at intermediate levels, with separate catalogues near the endpoints. The exact statement to compare with @main is `SymmSharpRate.binary_count`. The flags `hollow` and `exactRank` select the diagonal convention and rank relation. The hypothesis `FreimanRuzsa` occurs before the error constant, which in turn precedes $n,t$ and the flags.

  *Discharging the covering hypothesis.* A #release-file("papers/symmetric-rank/code/pfr/README.md")[separate Lean project] imports the #link("https://github.com/teorth/pfr/blob/9a7368ad4550d2c5c2b7a0d4ee256571c24aa553/PFR/TorsionEndgame.lean#L974")[PFR project’s proof of `torsion_PFR`]. At each prime $l$ the subgroup is a linear subspace and the coset bound $l M^C$ is at most $(2M)^C$ for $C=256l^3+1$. Taking $l=3$ in `SymmSharpRate` gives both rates without a covering hypothesis. The separate project also gives the rational rectangle, recovery and naming statements described below. Its two rate statements were checked separately from the comparisons counted here.

  #comparison("SymmetricLower", public: true) proves the lower bounds in @lower and @exact-lower with a loss of at most $2n$ bits for $2≤t≤n$, and gives the counts at ranks zero and one. It also treats graphs in which each edge meets a fixed set of $a$ vertices or lies inside a further set of $b$ vertices. For $b≠1$ and $2a+b≤n$, one can reserve at most $2a+b$ edge positions in advance and fill them last to attain rank $2a+b$. For general graphs #comparison("SymmetricPositions", public: true) characterizes the adjustable edge sets that guarantee rank *at least* a given target for every assignment elsewhere.

  #comparison("SymmCountPivot", public: true) proves @rankfact over any field, @pivot-sum for both diagonal conventions and @greedy over $QQ$ for positive integer $L$. #comparison("SymmCountStructure", public: true) proves @structure and @scalar. The Lean argument uses the full matroid intersection theorem proved in the library. The written argument uses direct basis exchange. #comparison("SymmCountEncoding", public: true) proves @thm-G and the deduction of a bordered count given a bound on the number of word families. Both comparisons on bordered matrices allow any field. The proof of @thm-M also needs @tuples over a prime field, which these comparisons omit.

  #comparison("SymmCountCollision", public: true) proves @slow and @collision, #comparison("SymmCountMixing", public: true) proves @qr-pgroup, and #comparison("SymmCountCharacter", public: true) proves @qr-character. These comparisons use `FreimanRuzsa`. Their mixing and character bounds allow additive errors. The tensor argument and the numerical constants above are additions to the written proof. The first comparison also proves a Balog–Szemerédi–Gowers bound without this hypothesis, with power $10$ in place of $4$ in the difference bound. #comparison("SymmCountSampling", public: true) proves @fewgen for scalar linear tests and for homomorphisms on finite abelian $p$-groups. #comparison("SymmTextFew", public: true) gives the latter case with a different target group allowed for each row.

  #comparison("SymmCountRectangle", public: true) proves the existence of $beta>0$ in @qr-rectangle at any fixed prime. The printed proof gives $beta=1/5000$ at $p=2$. The Lean proof uses a minor of largest weighted norm and Cramer’s rule for local elimination. #comparison("SymmCountControl", public: true) gives the bound in @qr-pivot without the saving $frac(s m_s (d),50)$, at fair weights for kernels of integer matrices with entries of magnitude at most $s$. Any bases of these kernels may be used and one constant serves every $s$. Both comparisons assume `FreimanRuzsa` at one prime.

  #comparison("SymmCountNaming", public: true) proves @qr-naming, including the retained subset and dimension reductions. #comparison("SymmCountRecovery", public: true) proves @qr-prefix and @qr-recovery, and #comparison("SymmNamingGrowth", public: true) proves @qr-growth. The recovery and growth comparisons take $K=K_0$. Supporting Lean lemmas also give the heavy restriction and recovery bounds at $K_1$. These three comparisons assume `FreimanRuzsa`. #comparison("SymmNamingPeeling", public: true) proves @qr-peeling at $p=3$ and #comparison("SymmNamingBox", public: true) proves @qr-box, both without it. The Lean proof of @qr-naming uses variants of the last two results. For @qr-box Lean covers a zonotope by one tile for each basis.

  *The finite-prime route.* #comparison("SymmFirstSpaces", public: true) proves @containers, and that both constructions in @meshulam have the stated dimensions and ranks. The bounds of #cited("dSP")[Theorems 1.2 and 1.4] for spaces of bounded rank are the hypotheses `LinearMeshulam` and `AffineMeshulam`. #comparison("SymmFirstBound", public: true) proves @weighted and @tn2, and #comparison("SymmFirstCount", public: true) proves @labelled and @tuples. Its bounds corresponding to @thm-M and @cor-M omit the saving $frac(s m_s (d),50)$ and use error $epsilon s^2$. #comparison("SymmPrimeSpread", public: true) proves the vector-space case of @peeling, @pairing and @radix. For @sumsets it treats integer vectors reduced modulo $p$, with existence of a threshold but no polynomial estimate for it. #comparison("SymmPrimeShort", public: true) proves @fejer and @short, and #comparison("SymmPrimeSampling", public: true) proves @heavy and @sampling. Here @labelled and @tuples take the constant of @weighted as given, and @short the threshold of @radix. These three, @peeling and @fejer do not need `FreimanRuzsa`. The other results of these five comparisons assume it. #comparison("SymmPrimeRectangle", public: true) proves @cr and @bordered-rank, the one-digit case of @digit used here and @truncation for integer labels on the inverse pivot. #comparison("SymmPrimeCatalogue", public: true) proves earlier versions of @prop-adaptive and @cor-adaptive in which a prime from a finite list may be selected for each pair of sets. The truncation and bordered-rank statements do not need `FreimanRuzsa`. The others use it at the indicated primes.

  #comparison("SymmDeduction", public: true) assumes `FreimanRuzsa` at all primes. It gives the version of @witness with that choice of prime and the summed bound at the end of @deduction. Its cumulative version of @chord drops the strict saving and allows $5tau s^2$ in the exponent.

  *Bias and block structure.* #comparison("SymmBiasRate", public: true) proves the lower bound on $I_p$ in @biased-rate with error $O_p (n t omega_t)$ and the two upper bounds with their stated errors. The secondary estimate and combined upper bound in the remark have written proofs only. #comparison("SymmBlockRank", public: true) gives the principal block count of @block-section for fair entries on compact subintervals of $0<t slash n<4 slash 5$, with $omega_t<=u<=c$. Both comparisons assume `FreimanRuzsa` at one prime. #comparison("SymmGridCount", public: true) proves @alphabet-extension in full and #comparison("SymmGridLaws", public: true) the example after it, under the same hypothesis. #comparison("SymmTextAttain", public: true) has the lower bounds of @alphabet-extension and of the remark on a common alphabet by themselves, without a hypothesis.

  *Changing the diagonal.* #comparison("SymmDiagonal", public: true) proves the single change of rank, the existence of a diagonal attaining the target rank, and both mass bounds in @biased-section. The base matrix may have any finite law. These statements apply to two choices per diagonal position.

  *One end per matrix.* #comparison("SymmNullity", public: true) proves @pivot-nullity over $QQ$, including the version with different biases. #comparison("SymmSeparation", public: true) proves the deterministic exclusion in @sharp-structures and its use in @sharp-odds. If a principal block of order $n-floor(t/2)$ has rank at most $r$ and every principal subset of $B$ has nullity at most $d$, then $|B|≤floor(t/2)+r+d$. The transfer to the conditional law uses the written estimates on completion weights.

  *After the block theorem.* #comparison("SymmTextBlocks", public: true) proves the conditional failure bound and its two consequences in @block-section and the container statements in @sharp-bases for fair entries below the crossing at the original scale $omega_t$. #comparison("SymmTextPivots", public: true) treats typical pivot completions at exact rank for fair entries, at each fixed tolerance inside the two open phases. Both assume `FreimanRuzsa`. #comparison("SymmTextFail", public: true) proves that the two stronger stability claims fail, with the counts $2^(F(n,t)-O(n))$. The comparison gives the required estimates for at least half of the choices. The proof here gives a fraction tending to one.

  *Smaller statements.* #comparison("SymmBiasExpose", public: true) proves both parts of @expose-rank, for entries with finitely many values. #comparison("SymmBiasTemplates", public: true) proves @dense-template-comparison. #comparison("SymmBiasSigns", public: true) proves the two identities in @sign-section, and #comparison("SymmBiasLog", public: true) the divergence of the quotient testing log-concavity for the fair counts in @log-concavity, under `FreimanRuzsa`. The comparison does not give the rate in @width-rank. #comparison("SymmBlockArrays", public: true) proves @block-affine and the bound for adding two cubes. For @block-arrays, `two_arrays_sharp` gives $64v b+2048z$. The comparison also retains the consequence with twice these coefficients.

  *Naming.* #comparison("SymmNameImplications", public: true) proves @implications. #comparison("SymmNameFlats", public: true) proves @transfer, @spread, @fibre and @two-flat, #comparison("SymmNameSeam", public: true) proves @seam, and #comparison("SymmNameAtlas", public: true) proves @atlas. #comparison("SymmNameSharp", public: true) proves @sharp-one and that names as in @conj-inner and @conj-trade exist over the rationals. The last fact and the size of the deficiency in @sharp-one assume `FreimanRuzsa`. The lower bound for the cost in @sharp-one does not. #comparison("SymmNameCore", public: true) proves @core and #comparison("SymmNameHosts", public: true) proves @thm-C, both without a hypothesis. #comparison("SymmNameForms", public: true) proves @spread-forms. Its bound for the values zero and one assumes the theorem of Sudakov and Tomon #cited("ST")[Theorem 1.1], as a hypothesis named `SudakovTomon`. The other bound does not.

  *Obstruction at a fixed prime.* #comparison("SymmFixedSpace", public: true) counts all linear maps of low rank on a fixed subspace and gives two covering inequalities. #comparison("SymmFixedNaming", public: true) constructs the cube fibre, makes the parameter choices and proves the lower bound for the catalogue in @conj-inner and @conj-trade. It works over any finite field of order $q$ for $t≥4 log_2 q$ and tests trade naming against a coordinate cube.

  *Overlap with other papers.* The Lean libraries of #cited("RB") and #cited("RF") give @weighted in `Large.uniform_incidence` and its weighted form in `FiniteMath.LawEvery.two_sets`, respectively. The independent-entry estimate in @sharp-square also follows by normalizing the probabilities in `large_corank` of `LawEverySteps` in #cited("RF"). We prove both estimates directly. The comparisons counted here are independent of the companion files.

  *Proved only on paper.* The general converse between the two naming requirements, @all-sums, the simultaneous reductions in @cor-adaptive and the prescribed-prime forms of @prop-adaptive and @witness have written proofs only. The strict savings in @thm-M, @cor-M and @chord have no separate comparison. The alternatives @sharp-structures down to $u=1/T_t$, the separate branch estimates in @sharp-odds, @sharp-tails-theorem and the refinements in @unequal-branch, @parity-graph, @adjacent and @width-rank use the sharper error in @main and @biased-rate. These refinements and the estimates for the last two ranks in @biased-section have written proofs only. The general vector-space formulation of @fewgen and the small-rank estimate in @previous also have written proofs. In @grid-proof we use specialization and restriction of scalars. The Lean argument for @alphabet-extension instead encodes the letters by binary words.

  The power saving and the conditional upper bound for $D_1$ in @small-branch have written proofs only. So do @marked-rectangle and the sharper bounds in @small-fixed, @precise-step and @width-rank. Only the sharper fair-weight versions of these counting and width estimates use @marked-rectangle.

  *Computed.* The opening counts are $binom(t,2)$ and $binom(a,2)+a(n-a)$ for $n=100$, $t=60,90$ and $a=t/2$. The following examples in `code/scripts` use exact arithmetic for ranks, counts and probabilities. The tests for #release-file("papers/symmetric-rank/code/scripts/principal_blocks.py")[`principal_blocks.py`] check principal determinants through order four, sign identities through order five and small cases of the simultaneous restrictions and coordinate change. Those for `cube_hosts.py` check every nonempty subset of the three-cube and a separate calculation of the minimum common slack. The program returns $2^epsilon=9/8$ for the pair following @two-flat. For @expose-rank, `exact_mass.py` computes finite lower bounds and rounds the displayed logarithms. Its tests enumerate all free entries of the two constructions through order five at $p=1/3,3/5$ for both diagonal conventions. None of the estimates relies on these tests.

  #lean-checks(statements: 148, "SymmetricLower", "SymmetricPositions", "SymmCountPivot", "SymmCountStructure", "SymmCountEncoding", "SymmCountCollision", "SymmCountMixing", "SymmCountCharacter", "SymmCountSampling", "SymmCountRectangle", "SymmCountControl", "SymmCountMain", "SymmSharpRate", "SymmCountNaming", "SymmCountRecovery", "SymmNamingPeeling", "SymmNamingBox", "SymmNamingGrowth", "SymmFirstSpaces", "SymmFirstBound", "SymmFirstCount", "SymmPrimeSpread", "SymmPrimeShort", "SymmPrimeSampling", "SymmBiasExpose", "SymmBiasTemplates", "SymmBiasSigns", "SymmBiasLog", "SymmBlockArrays", "SymmNameImplications", "SymmNameFlats", "SymmNameSeam", "SymmNameAtlas", "SymmNameSharp", "SymmPrimeRectangle", "SymmPrimeCatalogue", "SymmDeduction", "SymmBiasRate", "SymmBlockRank", "SymmDiagonal", "SymmFixedSpace", "SymmFixedNaming", "SymmNullity", "SymmSeparation", "SymmNameCore", "SymmNameHosts", "SymmNameForms", "SymmGridCount", "SymmGridLaws", "SymmTextAttain", "SymmTextBlocks", "SymmTextPivots", "SymmTextFail", "SymmTextFew")
]

#ai-disclosure(
  read: 23, of: 148,
  written: [The estimates near the crossing in @sharp-odds, @sharp-tails-theorem, @adjacent and @width-rank, the alternatives in @sharp-structures at their full range and the power saving in @small-branch have written proofs only.],
  assumed: [The sharper rectangle in @fixed-density uses the preprint #cited("Bla")[Theorem 1.5]. The root Lean proof of the main count assumes the covering theorem of Gowers, Green, Manners and Tao #cited("GGMT")[Theorem 1.1]. A separate Lean project supplies this input from the PFR project and proves the quantitative bounds of @main and @biased-rate without that hypothesis. Other statements assume the theorems named in Verification. The project’s full search for earlier work is not complete for this paper.],
  open: [The attribution, acknowledgements and funding of this paper also await the author’s confirmation.],
)

#references()

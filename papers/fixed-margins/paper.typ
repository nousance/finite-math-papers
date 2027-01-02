#import "../template/article.typ": *
#let release-file = release-file.with(tag: release)
#let comparison = comparison.with(tag: release)
#show: article.with(
  title: "The singularity probability of dense random regular digraphs: the exact exponential rate",
  display-title: [The singularity probability of dense random regular digraphs: the exact exponential rate],
  short: "Singularity of dense random regular digraphs",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  version: 2,
  keywords: ("random regular digraphs", "singularity probability", "corank", "fixed margins", "switchings"),
  msc: ("60B20", "05C80", "15B52", "05B20"),
  abstract: [
    A uniform dense $d$-regular digraph on $n$ vertices has singularity probability between constant multiples of $n^2 slash binom(n,d)$ and $n^2.424 slash binom(n,d)$, with loops allowed or forbidden. More generally, choose a uniform binary $m times n$ table with $p n$ ones per row and $p m$ per column. As $m$ grows with $m<=n$ and $p$ bounded away from zero and one, a row rank loss of exactly or at least $k$ has probability $binom(n,p n)^(-(1+o(1))k)$, uniformly over attainable $k>=1$. With comparable dimensions and unrestricted diagonals we find the leading term at fixed $k>=1$ in rectangles and fixed $k>=2$ in squares. For square singularity we obtain it when $3p(1-p)log 3>=H(p)$, with binary entropy $H$ in nats, and in a band beyond this interval. The leading term comes from $k$ disjoint pairs of equal rows or, in squares, equal columns. At half density pairs can also be complementary.
  ],
)

= Introduction <intro>
#opening[
  Let each of $n$ vertices independently choose a uniform set of $n slash 2$ outgoing neighbors, allowing loops. Two specified rows agree with probability $1 slash binom(n,n slash 2)$, forcing singularity. Fix all incoming degrees at $n slash 2$ as well. We prove that singularity from _all_ causes is still within a polynomial factor of this probability.
]

Let $1<=m<=n$ and $0<p<1$, with $p n$ and $p m$ integers. A _regular table_ of density $p$ is a binary $m times n$ matrix with row sums $p n$ and column sums $p m$. Choose $X$ uniformly among these tables. Write $D=m-rk X$ for its rank deficiency over $bb(R)$ and $r_*$ for the smallest attainable rank.

#theorem(main: true)[
  For all $eta in (0,1/2]$ and $epsilon>0$ there is $m_0$ such that if $m_0<=m<=n$ and $eta<=p<=1-eta$, then simultaneously for all integers $1<=k<=m-r_*$
  #eq[$ binom(n,p n)^(-(1+epsilon)k) <= pr(D=k) <= pr(D>=k) <= binom(n,p n)^(-(1-epsilon)k). $] <rate>
  Here $r_* = O_eta (log m)$, and $r_*=2$ when $p=1 slash 2$.
] <main>

Logarithms are natural. We measure the cost of an event by the negative logarithm of its probability. Put $H(p)=-p log p-(1-p) log(1-p)$. Since $log binom(n,p n)=n H(p)+O_eta (log n)$, a loss of $k$ dimensions costs $(1+o(1))n k H(p)$, even for growing $k$.

#caveats[
  Of the $8 times 8$ tables with four ones per line, 88% are singular, while $1 slash binom(8,4)<0.015$. We give no numerical cutoff, and the number of rows must grow (@limits). At $k=1$ in squares, @link-count and @fine-rate leave a factor $O(n^0.424)$ between the bounds. We obtain the leading term in a range including $1/6<=p<=5/6$ (@square-factor).
]

A square regular table describes a digraph on $n$ labelled vertices with every in-degree and out-degree equal to $d=p n$. A zero diagonal forbids loops.

#corollary[
  Let $A$ be the adjacency matrix of a uniform $d$-regular digraph on $n$ vertices, with loops allowed or forbidden. For fixed $eta in (0,1/2]$, uniformly for $eta n<=d<=(1-eta)n$,
  $ log pr(A "is singular")=-n H(d slash n)+O_eta (log n) quad (n arrow.r infinity). $
] <digraphs>

With loops allowed, @poly-rate sharpens the $o(n)$ error from @main to $O_eta (log n)$. Forbidding loops costs at most this much again, since the fraction of column permutations giving a zero diagonal varies by at most a polynomial factor across regular tables (@loopless).

*What causes the rank loss?* A polynomial bound alone cannot tell us how often two rows agree given that the matrix is singular. A fixed positive gap between the dimensions can suffice. The denominator of $p$ in lowest terms divides both dimensions, so the smallest possible gap at half density is two. For $m<n$ with $m slash n$ bounded below, @match-rate at $k=1$ gives
$ pr(D>=1) tilde.op A_1=frac(binom(m,2), binom(n,p n)) (e^(-n slash m)+bold(1)[p=1 slash 2] e^(n slash m)). $
The first term counts equal rows. At half density the second counts complementary rows, more likely by a factor tending to $e^2$ as $m slash n arrow.r 1$. In a square the same mechanisms occur on the column side. At each fixed $k>=2$ the two sides contribute equally and account for the entire leading term. The proof changes two rows while preserving a relation with zeros in those two places. At $k=1$ there may be no such relation (@square-family). Counting completions of three rows gives the square equivalent $2 A_1$ (set $m=n$) when $3p(1-p)log 3>=H(p)$ and in a band of order $sqrt(n log n)$ in the degree beyond each endpoint (@square-factor).

== Previous work <previous>
*Both line sums fixed.* Take $m=n$ and $min(d,n-d)>=eta n$, with loops allowed. Jain, Sah and Sawhney #cited("JSS4")[Theorem 1.1] proved that the least singular value satisfies
$ pr(s_n (X)<=kappa)<=C_eta kappa sqrt(n)+2 e^(-c_eta n) quad (kappa>=0). $
The case $kappa=0$ settles Cook’s conjecture #cited("Coo")[Conjecture 1.7]. Jain, Sah and Sawhney noted that two equal rows already give an exponential lower bound. Liang, Yu and Yu #cited("LYY")[Theorem 1.1] obtained $pr(D>=k)<=2e^(-c_eta n k)$ for all $1<=k<=n$. Their induction uses Jain, Sah and Sawhney for $k=1$ #cited("LYY")[§2, p. 4]. Both bounds leave the exponential constant unspecified. @main gives the cost $(H(p)+o(1))n k$ for both $D>=k$ and $D=k$ throughout the attainable range, including rectangles.

*Sparse digraphs and undirected graphs.* For fixed $d>=3$, Nguyen and Pan #cited("NP")[Theorem 1.2 and the discussion on p. 2] bound the singularity probability for regular digraphs by $n^(-1 slash 3+epsilon)$ for each $epsilon>0$ and all sufficiently large $n$. They expect order $n^(2-d)$, mainly from equal rows or equal columns.

For the same fixed degrees Ercan #cited("Erc")[Theorem II.A, p. 14] treats both loop conventions. On the orthogonal complement of the constants the probability that the least singular value of $A-z I$ is at most $n^(-a(d))$ tends to zero uniformly over deterministic complex shifts $z$, for some finite $a(d)$. The supremum over shifts is outside the probability. The theorem gives no rate for that probability.

For large $d$, Litvak, Lytova, Tikhomirov, Tomczak-Jaegermann and Youssef #cited("LLT")[Theorem 1.1] give $pr(D>=2)<=C(log d)^2 slash log n$ for $n>d$ with loops allowed. For uniform simple undirected regular graphs, Lei #cited("Lei")[Theorems 1.2 and 1.4] gives a full expansion of the singularity probability at fixed $d>=3$, led by equal columns. In the dense undirected case Song, Wang, Yin and Yu #cited("SWY")[Theorem 1.1] give an exponential upper bound with an unspecified constant.

*Only the row sums fixed.* Let $n$ be even and let the rows of a square matrix be independent and uniform among the $0 slash 1$ vectors with $n slash 2$ ones. Nguyen #cited("Ngu")[Conjecture 1.4] conjectured that the matrix is singular with probability $(1/2+o(1))^n$. Tran #cited("Tra")[Theorem 1.2] proved an exponential bound, and Jain, Sah and Sawhney #cited("JSS3")[Theorem 1.5] proved the conjecture. If the independent rows instead have $p n$ ones with $p<1/2$, a specified column vanishes with probability $(1-p)^n$, much larger than $binom(n,p n)^(-1)$. Fixing the column sums rules it out.

*Independent entries.* For fair signs the rate $(1/2+o(1))^n$ of singularity is due to Tikhomirov #cited("T"). Hu, Song and Wu #cited("HSW")[Corollary 1.2] obtained the leading term for independent entries uniform on a fixed finite subset of $bb(R)$ with at least two elements. Hunter, Kwan, Sauermann and Sawhney #cited("HKSS")[p. 1] conjectured the rate $(1/2+o(1))^(n k)$ for all attainable $1<=k<n$ in the sign model. The companion paper #release-file("papers/corank/paper.pdf")[_Beyond singularity_] proves it, also for rectangular matrices. In @large we use its counting recurrence and prove a weighted version of the moment bound. At $p=1/2$ and $k slash log m arrow.r infinity$ its probability bound also gives a shorter proof of the upper bound by conditioning on the line sums (@half). Small $k$ and the lower bound need more.

*Ranks of regular tables.* Gomory, Hoffman and Hsu #cited("GHH")[Remark 1] observed that a switch (@switches) changes rank by at most one. Together with Ryser’s interchange theorem this gives every rank between the smallest and largest. Newman #cited("New")[Theorem 1] and Houck and Paul #cited("HoP")[Theorem 5] showed that square regular tables of density $0<p<1$ can be nonsingular except in the $4 times 4$ case with two ones per line. Pullman and Stanford #cited("PS") study which ranks occur. Brualdi, Manber and Ross #cited("BMR") and Zhong and Ma #cited("ZM") study minimum rank in the square case. Jørgensen #cited("Jor")[proof of Theorem 3(1)] raises the rank by one with a switch after enlarging a square by repeating its rows and columns.

For sufficiently large integers $n>=2d$, consider a singular $n times n$ regular table of line sum $d$. Suppose $beta_n=C n(log d)^2 slash log n<=n slash 4$ and every level set of every nonzero left or right null vector has size at most $beta_n$. Litvak et al. #cited("LLT")[Lemma 3.1] then count at least $n(n-3 beta_n)d^2$ ordered quadruples of indices giving a rank-raising switch. We use @switch to bound the steps to each higher rank and make no priority claim for the deterministic switch or minimum-rank bounds.

== Why conditioning is not enough
Take independent entries with $pr(1)=p$ and $eta<=p<=1-eta$. Regularity has probability $exp(-Theta_eta (n log m))$ by @cost, since $m log n<=n log m$ for $n>=m>=3$. In squares Liang, Yu and Yu #cited("LYY")[Lemma 3.1] use conditioning to obtain $pr(D>=k)<=e^(-c_eta n k)$ for $k>=C_eta log n$.

The argument extends to $m<=n$. Before conditioning, append $n-m$ independent rows of the same law. A loss of $k$ row dimensions in the rectangle forces the square to have rank at most $n-k$. Since no entry has an atom larger than $1-eta$, Polavarapu #cited("Pol")[Theorem 1.1] bounds this probability by $e^(-c_eta n k)$. Dividing by the probability of the original margins gives $e^(-c_eta n k+O_eta (n log m))$. This still gives exponential decay in $n k$ for $k>=C_eta log m$, but the loss is negligible only when $k slash log m arrow.r infinity$.

Away from half density there is a second problem. For $p>1/2$ first complement the _regular_ table. This preserves its rank (@switch). In the resulting comparison with $p<1/2$, forcing $k$ independent rows to vanish gives $D>=k$ at cost $-n k log(1-p)<n k H(p)$. Such rows are impossible with both margins fixed. We will count the rank constraints together with the line sums.

== Outline of the proof <outline>
For an upper bound count tables losing _at least_ $k$ dimensions. For a lower bound construct tables losing _exactly_ $k$. The two arguments change methods at different scales.

#block(breakable: false)[
  #set par(justify: false)
  #table(columns: (1.15fr, 1fr, 1.4fr), align: left,
    tcell[Range], tcell[Upper bound], tcell[Lower bound for exact rank],
    [$1<=k<=(log m)^2$], [Congruences (@witness–@raising)], [Repeat a row (@lower), then switch (@switch)],
    [$(log m)^2<k=o(m)$], [Congruences (@witness–@raising)], [Complete the margins and switch (@build-low)],
    [$k slash m$ bounded below], [Count blocks (@large)], [Complete the margins and switch (@build-low)],
  )
  Every admissible sequence has a subsequence in one of these three ranges.
]

*Upper bound.* When $k=o(m)$, we allow row combinations with constant image. We extract $k$ independent relations after discarding the automatic all-ones combination. A relation with small support can prescribe a row. For the others we keep more and more binary digits of their coefficients. Higher precision means more systems to count, but fewer tables per system. We must show that this trade pays for all $k$ relations even if we stop early. This is Tikhomirov’s inversion of randomness #cited("T")[§2] in the dyadic form of the companion papers on independent entries. Here the fixed line sums introduce a common shift of the phases, and each relation has its own precision.

*Lower bound.* The constructions guarantee enough rank loss. If they lose too much, @switch repairs one dimension at a time. The number of ways to undo these repairs controls the cost of asking for exact rank.

*Reading the proof.* After @lower, continue at @large and @build-low for the general rate. At half density @half gives a shortcut and a finite bound. To identify the causes of dependence, read the pair calculation in @limits with @matching. For square singularity the proof splits at @all-dense. Read @square-window for the leading factor in a density interval, @polynomial for the bound at every dense degree and @diagonal for the effect of forbidding loops. The first two arguments are combined in @outer-band.

= Switches that raise the rank <switches>
Every regular table has rank at least two. At half density two complementary rows, repeated equally, attain two. For other densities we will construct tables with very few distinct rows (@minrank). The following operation then reaches every higher rank outside one exceptional class.

A _switch_ interchanges the patterns $mat(1,0;0,1)$ and $mat(0,1;1,0)$ in rows $i,j$ and columns $a,b$. It preserves the line sums and adds $plus.minus (e_i-e_j)(e_a-e_b)^top$, changing the rank by at most one.

#lemma[
  Let $X$ be an $m times n$ regular table of density $0<p<1$ with $rk X<min(m,n)$. Then a switch raises the rank by one, unless $m=n=4$, $p=1/2$ and $rk X=3$. Consequently, outside the class $m=n=4$, $p=1/2$, the smallest number of switches that lead from $X$ to a table of rank $r$ with $rk X<=r<=min(m,n)$ is $r-rk X$.
] <switch>
#proof[
  Adding $u v^top$ raises rank exactly when $u$ lies outside the column space and $v$ outside the row space. Both conditions are necessary by containment. Together they give $y$ with $X y=0$ and $v^top y=1$, so the new column space contains $u$ and hence the old space. So the switch in rows $i,j$ and columns $a,b$ raises the rank if and only if there are vectors $z,y$ with $z^top X=0$, $X y=0$, $z_i!=z_j$ and $y_a!=y_b$. Suppose no switch raises the rank. Both kernels are nonzero. Fix a nonzero $y$ with $X y=0$. For every $z$ with $z^top X=0$ we have
  #eq[$ "if rows" i,j "and columns" a,b "form one of the two patterns, then" z_i=z_j "or" y_a=y_b. $] <no-switch>
  Since the line sums are constant and positive, the entries of $z$ sum to zero, and so do those of $y$. Exchanging zeros and ones therefore keeps both kernels, the rank and the patterns. So we may assume $p<=1/2$.

  *A common partition for the left kernel.* Let $a,b$ be columns with $y_a!=y_b$, and sort the rows by their entries in these columns into classes $00,01,10,11$. The column sums agree, so $01$ and $10$ have the same size. Every row in $01$ forms a switch with every row in $10$, so @no-switch makes $z$ constant on $01 union 10$. If $00$ and $11$ are both nonempty, $z$ is also constant on $00 union 11$. To see this, let $i in 00$ and $j in 11$ with $z_i!=z_j$. The row sums agree, so there is a column $c$ in which row $i$ has a one and row $j$ a zero. With each of the columns $a$ and $b$ it forms a pattern in rows $i,j$. By @no-switch $y_a=y_c=y_b$, a contradiction.

  We can ensure $11$ is nonempty. Choose $a$ with $y_a>0$ and a row with a one in column $a$. Since $X y=0$, this row also has a one in some column $b$ with $y_b<0$. For this pair the class $00$ is nonempty as well, because $abs(00)-abs(11)=m-2p m>=0$. If $01 union 10$ were empty, every left null vector would be constant, hence zero. Thus both parts are nonempty.

  *The table is square of rank $n-1$.* The same columns $a,b$ work for every $z$. Thus every left null vector is constant on each of two fixed sets, $01 union 10$ and $00 union 11$. Its entries sum to zero. This leaves one dimension, and every nonzero $z$ takes two distinct values. Apply the same argument to the transpose. The right kernel also has dimension one and $y$ takes two values. Thus $m=n$ and $rk X=n-1$. Fix a nonzero $z$.

  *The density is $1/2$.* Let $x$ be a column and let $S$ be one of the two level sets of $z$. The equations $sum_i x_i=p n$ and $sum_i z_i x_i=0$ determine the numbers of ones of $x$ in $S$ and outside $S$. Since $sum_i z_i=0$, the solution is $p abs(S)$ and $p(n-abs(S))$. For the pair $a,b$ just found, $01 union 10$ is a level set of $z$, and exactly half of its rows have a one in column $a$. So $p=1/2$.

  *Two columns identify every row.* For any pair $a,b$ with $y_a!=y_b$ the classes $00$ and $11$ now have the same size, as do $01$ and $10$. Neither pair of classes can be empty, since then $z$ would be constant. So all four patterns occur. The two level sets of $z$ tell us exactly whether the entries in these columns agree or differ.

  Fix such $a,b$. Suppose two rows agree in both columns. They have the same value of $z$. For each other column $c$ choose $d in {a,b}$ with $y_d!=y_c$. The rule for $d,c$ then tells us that the rows also agree in column $c$. Thus they are identical. But two identical rows $i!=j$ would give a left null vector $e_i-e_j$ separating them, contrary to the common partition for $a,b$. Each of the four patterns therefore occurs once. This gives $n=4$ and $rk X=3$.

  Conversely, for $m=n=4$ and $p=1/2$ the ones form a bipartite graph of degree two. Two four-cycles give $rk X=2$. One eight-cycle gives $rk X=3$ because $X$ is then a permutation of $I+P$ with $P$ a cyclic shift of order four. So rank four does not occur. Outside this class the first claim applies again after each switch until the rank is $r$, and a switch changes the rank by at most one.
]

#remark[
  Constant line sums matter. The table with rows $10000$, $10000$, $01000$, $01100$, $10011$ has rank four, and no single switch raises its rank. A first switch that keeps the rank, in rows $1,4$ and columns $1,2$, and a second one in rows $1,5$ and columns $2,4$ lead to rank five.
]

= The probability of the line sums <margins>
We will prescribe some rows of a table, then impose the remaining line sums. We need an upper bound for arbitrary sums and a matching lower bound near their means.

From now on fix $eta$ with $eta<=p<=1-eta$ and write $q=1-p$, $sigma^2=p q$, $H=H(p)$. Constants and errors may depend on $eta$ but are uniform in $p$. Under $pr_p$ the entries are independent with probability $p$ of a one. Let $cal(R)$ denote regularity. All regular tables are equally likely, so $pr(dot)=pr_p (dot | cal(R))$. A given row with $p n$ ones has probability $e^(-n H)$ under $pr_p$. For $M>=1$ put
$ B(M)=(2 pi sigma^2 M)^(-n/2)(2 pi sigma^2 n)^(-M/2). $

#lemma[
  Let $M arrow.r infinity$ and $M<=n$, and let $Y$ be an $M times n$ table with law $pr_p$.
  + For any prescribed row sums and column sums, $Y$ has them with probability at most $B(M)e^(o(n))$, uniformly in the prescribed values.
  + Let the prescribed row sums all be $p n$ and the column sums $t_1,dots,t_n$, with $sum_j t_j=p n M$ and $max_j abs(t_j-p M)=o(sqrt(M))$. Then the probability is $B(M)e^(o(n))$.
] <cost>

In particular $pr_p (cal(R))=B(m)e^(o(n))$ as $m arrow.r infinity$. For Part 1 we bound a Fourier integral that will also let us impose row relations in @one. The extra $2M^(-10)$ in @integral allows for the terms left over after we select one Fourier character in @system. Write $bb(T)=bb(R) slash bb(Z)$ with its normalized measure, $norm(x)$ for the distance from $x$ to $0$ in $bb(T)$, $e(x)=exp(2 pi i x)$, and
$ K(x)=abs(q+p e(x)), quad Psi(y)=integral_bb(T) product_(i=1)^M K(y_i+u) dif u quad (y in bb(T)^M). $
For fixed row phases $y$, $Psi$ integrates out one column phase. Independence of the columns will give the $n$th power in @integral.
We have $K(x)^2=1-4sigma^2 sin^2(pi x)$. From $sin^2 (pi x)>=4norm(x)^2$ and $sin^2 (pi x)>=pi^2 x^2(1-4x^2)$ for $abs(x)<=1/2$ we get
#eq[$ K(x)<=exp(-kappa norm(x)^2), quad kappa=8eta(1-eta), quad "and" quad K(x)<=exp(-2pi^2 sigma^2 x^2(1-4x^2)) quad (abs(x)<=1/2). $] <K>

#lemma[
  As $M arrow.r infinity$, uniformly for $n>=M$,
  $ integral_(bb(T)^M) (Psi(y)+2M^(-10))^n dif y<=B(M) e^(o(n)). $
] <integral>
#proof[
  We first show that a large integrand forces almost all phases close to one common shift. Suppose $Psi(y)>M^(-10)$. Then the product in $Psi$ exceeds $M^(-10)$ for some $u_0$, and @K gives $sum_i norm(y_i+u_0)^2<=C log M$. So $norm(y_i+u_0)>(log M)^(-1/2)$ for at most $C (log M)^2$ indices $i$. Let $S$ be the set of the other indices, $N=abs(S)>=M-C(log M)^2$, and let $i_0$ be its smallest element. For $i in S$ let $x_i in (-1/2,1/2]$ represent $y_i-y_(i_0)$. Then $abs(x_i)<=2(log M)^(-1/2)$ and $x_(i_0)=0$.

  Keep the factors with $i in S$ and put $w=y_(i_0)+u$. If $norm(w)>=4(log M)^(-1/2)$, each phase $y_i+u=x_i+w$ has norm at least $2(log M)^(-1/2)$, and the product is at most $exp(-c M slash log M)$. For the other $u$ we have $abs(x_i+w)<=6(log M)^(-1/2)$ and may use the second bound in @K with a factor $1-144 slash log M$. With $A=2pi^2 sigma^2(1-144 slash log M)$ and $overline(x)$ the mean of the $x_i$, $i in S$,
  $ Psi(y)<=G_S (y)+exp(-c M/(log M)), $
  $ G_S (y)=integral_bb(R) exp(-A sum_(i in S)(x_i+w)^2) dif w=sqrt(pi/(A N)) exp(-A sum_(i in S)(x_i-overline(x))^2). $
  The function $G_S$ is defined for every $y$ and every nonempty $S$. In the $N-1$ variables $x_i$, $i in S$, $i!=i_0$, the quadratic form $sum_(i in S) (x_i-overline(x))^2$ has determinant $1 slash N$. Hence
  $ integral_(bb(T)^M) G_S^n dif y<=(pi/(A N))^(n/2) sqrt(N) (pi/(A n))^((N-1)/2). $
  Since $pi slash A=(2pi sigma^2)^(-1)(1+O(1 slash log M))$ and $M-N=O((log M)^2)$, and since $(log M)^3$, $(log M)^2 log n$ and $n(log M)^2 slash M$ are $o(n)$, the right side is at most $B(M)e^(o(n))$. The number of sets $S$ to be considered is $exp(O((log M)^3))=e^(o(n))$.

  For every $y$ we have shown $Psi(y)+2M^(-10)<=max_S G_S (y)+4M^(-10)$ if $M$ is large. By Minkowski’s inequality in $L^n$, the $n$th root of the integral in the lemma is at most $B(M)^(1/n)e^(o(1))+4M^(-10)$. Finally $B(M)^(1/n)>=c M^(-1/2) exp(-(M log n+C M)/(2n))>=c' M^(-1)$, because $log n slash n<=log M slash M$ for $n>=M>=3$. So the last term changes the $n$th power by a factor $(1+O(M^(-9)))^n=e^(o(n))$.
]

#proof(of: [@cost])[
  *Upper bound.* By Fourier inversion in all line sums, the probability of any prescribed values is at most
  $ integral_(bb(T)^M) integral_(bb(T)^n) product_(i,j) K(y_i+u_j) dif u dif y=integral_(bb(T)^M) Psi(y)^n dif y. $
  Now use @integral.

  *Lower bound.* Among sums of $n$ independent Bernoulli variables of total mean $p n$, the binomial law minimizes the probability of hitting that mean. Indeed choose a minimizer with the fewest parameters in $(0,1)$. Vary two such parameters keeping their sum fixed. The probability is affine in their product. If they differ, the product is interior to its range, so the probability must be constant and one parameter can move to zero or one. Thus the random part is binomial with integer mean $a<=p n$ and $a+b$ trials, $b<=q n$. Its mass at $a$ is
  $ f(a,b)=binom(a+b,a) a^a b^b slash (a+b)^(a+b), quad
    f(a+1,b) slash f(a,b)=frac((1+1 slash a)^a,(1+1 slash (a+b))^(a+b))<=1 $
  for $a,b>0$, since $(1+1 slash x)^x$ increases. As $f(0,b)=f(a,0)=1$, symmetry gives $f(a,b)>=f(p n,q n)$ even in the deterministic case.

  Condition on the column sums and expose rows in order. Given any exposed rows of weight $p n$, the remaining columns are independent and uniform at their remaining weights. These weights sum to $p n$ times the number of remaining rows, so the next row sum has mean $p n$. The probability of all margins is therefore at least
  $ f(p n,q n)^M product_j binom(M,t_j) p^(t_j) q^(M-t_j)=B(M)e^(o(n)) $
  by Stirling’s formula, uniformly since $max_j abs(t_j-p M)=o(sqrt(M))$.
]

*Balancing.* With column sums fixed, equal row sums maximize the count. Fix all rows but two, of sums $r,r'$. If $w$ columns require sum one and $v$ require two, the number of completions is $binom(w,x)$, with $x=r-v$ and $w-x=r'-v$. Moving $r,r'$ one step towards each other never decreases this count. Repetition makes the sums differ by at most one.

= Relations between the rows <witness>
We now prove the upper bound for $k=o(m)$. In @witness to @raising take any sequence with $m arrow.r infinity$, $n>=m$, $eta<=p<=1-eta$ and $1<=k=o(m)$. All $o(dot)$ refer to this sequence. Fix $0<delta<1/2$. Our goal is
#eq[$ pr(D>=k)<=exp(-(1-delta-o(1))n k H). $] <goal>
This suffices since $log binom(n,p n)=(1+o(1))n H$.

*What counts as a relation?* Write $bold(1)$ for a vector of ones and center the table by putting $Z=X-p bold(1) bold(1)^top$. On constant vectors $X$ has rank one, and on the zero-sum subspace it agrees with $Z$ and takes values of sum zero. Thus $rk Z=rk X-1$. A vector $v$ has $X^top v$ constant exactly when $Z^top v=0$. These relations have dimension $D+1$, one dimension coming from the column sums. We use this description in characteristic zero. When reducing modulo two we work with the integral equations for $X$.

*Two kinds of relation.* If $D>=k$, we choose $k$ relations in addition to the constants. We try first to prescribe rows by relations of support at most $W$ modulo two. For the remaining relations we start with $L$ binary digits and increase the precision in @raising. A square table explains why this matters. Each new bit doubles the number of choices on every free row. Its $n$ column tests almost cancel that increase. The few rows whose coefficients we fix give the saving.

We choose the following scales.
$ x=m slash k, quad rho=k+log m, quad W=floor(k x^(1 slash 4)), quad L=floor((log_2 x) slash 16). $
Then
#eq[$ W=o(m), quad L arrow.r infinity, quad rho L=o(m), quad 4^L rho=o(m), quad frac(W,4^L rho L) arrow.r infinity. $] <scales>
Indeed $x arrow.r infinity$, $rho slash k<=2+log x$ and $4^L rho L=O(k x^(1 slash 8) (log x)^2)=o(W)$. In particular $k=o(W)$.

For $k<=log m$ we can expose every row used by the short relations. For larger $k$ these relations together may use all rows. We remove just one pivot per relation and allow for the resulting uncertainty in the column sums.

== Dyadic relations and short ones
Use rational numbers with odd denominators, writing $cal(O)$ for this ring. They can be reduced modulo any power of two by inverting the denominator. We can thus work at every precision with the same choice of pivots.

#lemma[
  Let $m$ be large and let $X$ be a regular table with $D>=k$. Then there are $k_1,r>=0$ with $k_1+r=k$, a set $U$ of rows, a set $P_1 subset.eq U$ of $k_1$ pivot rows, rows $i_0,i_1,dots,i_r$ outside $U$, vectors $w_1,dots,w_(k_1) in bb(F)_2^m$ and a matrix $V in cal(O)^(m times r)$ with the following properties.
  + The vectors $w_a$ form an identity matrix on $P_1$ and $X^top w_a$ is constant modulo two. If $k<=log m$, they vanish outside $U$ and $abs(U)<=k_1 W$. Otherwise $U=P_1$ and the $w_a$ are obtained by row reduction of $k_1$ words of weight at most $W$.
  + The rows of $V$ are zero in $P_1 union {i_0}$, and the rows $i_1,dots,i_r$ form an identity matrix. For each column $v$ of $V$ the vector $X^top v$ is constant.
  + For every nonzero $z in bb(F)_2^r$ the vector $V z$ modulo two takes each of the values $0$ and $1$ at more than $W-k$ rows outside $U$.
] <relations>
#proof[
  *Choosing coordinates.* For any rational subspace take an integer basis matrix (vectors as columns) and choose a nonsingular maximal row minor $B$ whose determinant is divisible by the fewest powers of two. Multiply on the right by $B^(-1)$. The chosen rows become the identity. By Cramer’s rule, every entry is a ratio of a maximal minor to $det B$, up to sign, so its reduced denominator is odd. The coefficients of any vector in this basis are its entries on the chosen rows. In particular a space of dimension $d$ gives exactly $2^(t d)$ different reductions of its $cal(O)$-valued vectors modulo $2^t$.

  The rational vectors $v$ with $X^top v$ constant form a space of dimension $D+1$, since rank is the same over $bb(Q)$ and $bb(R)$ and $X^top bold(1)=p m bold(1)$. Apply the coordinate choice to a $(k+1)$-dimensional subspace containing $bold(1)$. Its reduction modulo two gives a space $C subset.eq bb(F)_2^m$ of dimension $k+1$ containing $bold(1)$. Every $w in C$ has $X^top w$ constant modulo two.

  *When $k<=log m$.* Start with $U=emptyset$. As long as some $w in C$ has at least one and at most $W$ nonzero entries outside $U$, add the positions of these entries to $U$. Each step raises the dimension of the space $C_U$ of vectors in $C$ that vanish outside $U$. So there are at most $k+1$ steps, and $abs(U)<=(k+1)W=o(m)$ at all times. In particular $bold(1) in.not C_U$ at the end. Let $k_1=dim C_U<=k$ and $r=k-k_1$. There were at most $k_1$ steps, so $abs(U)<=k_1 W$. Choose a basis of $C_U$ that is an identity matrix on a set $P_1$ of $k_1$ rows. This gives part 1.

  The restrictions of $C$ to the rows outside $U$ form a space of dimension $k+1-k_1=r+1$. Choose $r+1$ rows $i_0,dots,i_r$ outside $U$ on which it projects isomorphically. Then $C$ projects isomorphically onto the coordinates in $P_1 union {i_0,dots,i_r}$.

  *When $k>log m$.* In $C$ choose a maximal list of words of weight at most $W$ independent modulo the constants. Write $k_1$ for its length and $r=k-k_1$. Reduce on any $k_1$ pivot rows $P_1$ to obtain the $w_a$, and take $U=P_1$. The $w_a$ need no longer be short. Choose $i_0$ outside $P_1$ so that projection onto $P_1 union {i_0}$ is injective on the span of the $w_a$ and $bold(1)$. This is possible since $bold(1)$ adds a dimension to their span. Extend the positions by $i_1,dots,i_r$ to make the projection an isomorphism on $C$.

  *Both ranges.* The minor on the newly selected rows is invertible modulo two, so its inverse again has entries in $cal(O)$. Multiply the basis matrix on the right by this inverse. Its columns indexed by $i_1,dots,i_r$ give the matrix $V$ in part 2.

  For part 3 let $w$ be $V z$ modulo two. It lies in $C$, it is $0$ at $i_0$ and it is $1$ at some $i_j$. When $k<=log m$, neither $w$ nor $bold(1)+w$ vanishes outside $U$. By the choice of $U$ both have more than $W$ nonzero entries there.

  In the other range $w$ vanishes on $P_1 union {i_0}$ and is nonzero. Hence it lies outside the span of the chosen short words and the constants. So does $bold(1)+w$. Both have weight greater than $W$ by maximality. The first has that weight outside $P_1$, and the second loses at most $k_1$ positions there. Thus both have weight greater than $W-k$ outside $U$.
]

We count the data in @relations before choosing $V$. These are $k_1$, $U$, $P_1$, $i_0,dots,i_r$, the $w_a$ and the $k_1$ constants modulo two in Part 1. Put $s=abs(U)$. In the first range $s<=k W$ and the logarithm of the number of choices is $O((s+k+1)log m+s k)=o(n k)$. In the second, record the short words _before_ reduction and the pivot positions. The logarithm is at most
$ O((k+1)log m + k W log(e m slash W))=o(n k), $
since $W=o(m)$. These data determine the reduced words. With the recorded constants $c_a$ fixed, write
$ cal(S) = {X^top w_a=c_a bold(1) "modulo two for all" 1<=a<=k_1}. $
The pivots cost one prescribed row apiece.
#eq[$ pr_p (cal(S) "and all rows in" P_1 "have" p n "ones")<=e^(-k_1 n H). $] <short>
Indeed, given the other rows, the equations in Part 1 determine the rows in $P_1$. Each prescribed row with $p n$ ones has probability $e^(-n H)$.

Removing $U$ leaves $M=m-s=(1-o(1))m$ rows and changes the cost of the margins by $o(n k)$.
#eq[$ B(M)/B(m)=(m/M)^(n/2)(2pi sigma^2 n)^(s/2)=exp(O((n s)/m+s log n))=e^(o(n k)). $] <shift>
Here $s=o(m)$ and $s log n=o(n k)$ in either range.

*Accounting for the pivots.* For $k<=log m$ expose $U$. Its required event costs at most @short and leaves prescribed line sums for the other rows. For $k>log m$ draw the $M$ nonpivot rows first. Their column sums lie in $p m-k_1,dots,p m$, giving at most $(k_1+1)^n=e^(o(n k))$ lists. Given these rows, the determined pivots have conditional probability at most $e^(-k_1 n H)$ if they have the right weights.

If $r=0$, the pivots account for all $k$ dimensions. By @cost and @shift,
$ pr(D>=k "with" r=0)<=e^(o(n k)) e^(-k n H) B(M)/(B(m))=e^(-(1-o(1))n k H). $
It remains to pay for $r>=1$ further relations. We keep the short data fixed throughout.

== Arrays, precisions and layouts
For each column of $V$ we can choose how many binary digits to retain. A _profile_ lists these precisions $t=(t_1,dots,t_r)$, with integers $t_j>=L$. Put
$ G=product_(j=1)^r bb(Z) slash 2^(t_j) bb(Z), quad g=abs(G)=2^(t_1+dots.c+t_r). $
An _array_ at this profile is a list $v=(v_i)_(1<=i<=m)$ of elements of $G$ with $v_i=0$ for $i in P_1 union {i_0}$ and with $v_(i_j)$ the $j$th unit vector for $1<=j<=r$. The other $m-k-1$ entries are free, so there are $g^(m-k-1)$ arrays. The matrix $V$ of @relations gives an array at every profile by reducing each relation column $l$ modulo $2^(t_l)$. Thus $v_i$ lists all $r$ coefficients on row $i$. By part 2 of the lemma there is $d in G$ with
#eq[$ sum_(i=1)^m X_(i j) v_i=d quad (1<=j<=n). $] <equations>
Summing over $j$ gives $n d=p n sum_i v_i$. For a given array this equation has at most $n^r=e^(o(n k))$ solutions $d in G$.

*What accuracy do we need?* For one system we seek the factor $g^(1-n)$, losing one factor $g$ because of a common shift in Fourier inversion. The count then gives
$ underbrace(g^(m-k-1), "arrays") dot underbrace(g^(1-n), "one system")=g^(-(n-m+k)). $
Fixing $v_(i_0)=0$ pays for the common shift. For $m=n$ the factor is just $g^(-k)$. With no short pivots we thus need $log g$ close to $m H$.

Choose $xi>0$ small, depending on $eta$ and $delta$ only (see @atom). Divide the $M-r-1$ rows outside $U union {i_0,dots,i_r}$ into three blocks $I_1,I_2,I_3$ of sizes $a,h,h$ with $h=floor(xi m)$ and $a=M-r-1-2h$. We call this a _layout_. The large block $I_1$ supplies the probability bound @atom. The block $I_2$ separates the characters in @one and $I_3$ smooths the remaining error in @smoothing. A layout is _suitable_ for $V$ if for every nonzero $z in bb(F)_2^r$ the vector $V z$ modulo two takes each of the values $0$ and $1$ at least $xi W slash 12$ times on $I_2$.

For given $V$ at least half of all layouts are suitable if $m$ is large. Let $I_2$ be a uniform $h$-subset of the $N=M-r-1$ rows. Let $F$ be the set of those of these rows at which $V z$ takes one given value. By part 3 of @relations, $abs(F)>=W-k-r-1>=W slash 2$, so $mu=h abs(F) slash N>=xi W slash 3$. By Maclaurin’s inequality for the elementary symmetric polynomial of degree $h$ in the numbers $e^(-bold(1)[i in F])$,
$ bb(E) e^(-abs(I_2 inter F))<=(1-(1-e^(-1))abs(F)/N)^h<=e^(-(1-e^(-1))mu). $
So $pr(abs(I_2 inter F)<=mu slash 4)<=e^(mu slash 4-(1-1 slash e)mu)<=e^(-mu slash 4)$. There are fewer than $2^(k+1)=e^(o(W))$ sets $F$.

This lets us fix a layout without paying for all possible layouts. For each regular table with $D>=k$ choose data and $V$ as in @relations before drawing a uniform layout. For any fixed data, at least half the probability of tables leading to these data survives on average if we require suitability for the chosen $V$. Hence it suffices to bound the probability for the best layout and multiply by two. We keep both data and layout fixed in @one to @raising.

= The probability that a table satisfies a given system <one>
== Two properties of an array
Each of the $n$ equations in @equations should cost a factor $1 slash g$. We will lose one such factor overall. Two properties of the array suffice.

For $z=(z_1,dots,z_r) in G$ and $v in G$ put $⟨v,z⟩=sum_j v_j z_j slash 2^(t_j) in bb(T)$. The maps $v arrow.r.bar e(⟨v,z⟩)$ are the characters of $G$. Let $Q>=1$ be a constant, to be chosen in @raising depending on $eta$, $delta$, $xi$ and a bound for $n slash m$. An array is _separated_ if
#eq[$ min_(u in bb(T)) sum_(i in I_2) norm(⟨v_i,z⟩+u)^2>=Q rho quad "for all" z in G without {0}. $] <separated>
The shift $u$ accounts for the fixed column sums. Separation rules out two large individual character products. The other $g-1$ terms could still add up. The second property will control their sum.

Let $Y=(Y_i)$ be a column of independent entries, one with probability $p$, indexed by the $M$ rows outside $U$. Let $cal(T)$ be the event $abs(sum_(i in I_1) Y_i-p a)<=4 xi m$. A column of sum $p m$ automatically satisfies $cal(T)$ after removing $U$. The number of ones in $I_1$ lies between $p m-(m-a)$ and $p m$, and $m-a=s+r+1+2h<=4xi m$ for large $m$. By Hoeffding’s inequality $cal(T)$ fails with probability at most $2e^(-c_xi m)$. For every $0 slash 1$ vector $x$ on $I_1$ that is allowed by $cal(T)$,
#eq[$ pr(Y=x "on" I_1)<=exp(-a H+4 xi m log(1 slash eta))<=exp(-(1-delta/2)m H), $] <atom>
if $xi$ is small enough in terms of $eta$ and $delta$ and $m$ is large. This is how we choose $xi$. For $y in bb(T)^M$ and $omega in G$ put
$ Phi(y,omega)=bb(E)[e(sum_i y_i Y_i) bold(1)_(cal(T)) bold(1)[sum_i Y_i v_i=omega]]. $
Sums and products over $i$ without a range are over the $M$ rows outside $U$. An array is _good_ if
#eq[$ g abs(Phi(y,omega))<=max_(z in G) product_i K(y_i+⟨v_i,z⟩)+M^(-10) quad "for all" y in bb(T)^M, omega in G. $] <good>
Goodness bounds the error in keeping just that one character. Both properties can be checked from the array and layout alone.

#lemma[
  There is $Q_0$ depending only on $eta$ such that the following holds for $Q>=Q_0$. For every separated good array and every $d in G$,
  $ pr(cal(S) "and" #[@equations])<=g^(1-n) exp(-k_1 n H+o(n k)), $
  where the error term is uniform in the profile, the array and $d$.
] <system>
#proof[
  Under $pr_p$, fix the rows in $U$ if $k<=log m$. Otherwise defer them and fix one possible list of remaining column sums. Before imposing the margins the remaining columns are independent copies of $Y$. The required row sums are $p n$ and every column must satisfy $cal(T)$. In column $j$ the target in @equations on these $M$ rows is $omega_j=d-sum_(i in U)X_(i j)v_i$. In the second range this is simply $d$ since the $v_i$ on the deferred rows are zero. For _any_ fixed targets $omega_j$, Fourier inversion in the line sums bounds the probability by
  #eq[$ integral_(bb(T)^M) product_(j=1)^n (integral_bb(T) abs(Phi(y+u bold(1),omega_j)) dif u) dif y. $] <inversion>
  Fix $y$. Suppose the product $product_i K(y_i+u+⟨v_i,z⟩)$ exceeds $M^(-10)$ at both $(u,z)$ and $(u',z')$ with $z!=z'$. By @K both $sum_i norm(y_i+u+⟨v_i,z⟩)^2$ and $sum_i norm(y_i+u'+⟨v_i,z'⟩)^2$ are at most $10 kappa^(-1) log M$. Subtracting gives $sum_i norm(⟨v_i,z-z'⟩+u-u')^2<=40 kappa^(-1) log M$. Since $log M<=rho$, this contradicts @separated if $Q>40 slash kappa$. So there is $z^*=z^* (y)$ such that for all $u$ and all $z!=z^*$ the product is at most $M^(-10)$. By @good the inner integral in @inversion is at most
  $ g^(-1) (integral_bb(T) product_i K(y_i+⟨v_i,z^*⟩+u) dif u+2M^(-10))=g^(-1)(Psi(y+(⟨v_i,z^*⟩)_i)+2M^(-10)), $
  for every $j$ with the same $z^*$. Take the $n$th power, bound it by the sum over all $z in G$ in place of $z^*$, and shift $y$. By @integral the expression in @inversion is at most
  $ g^(-n) dot g dot integral_(bb(T)^M) (Psi(y)+2M^(-10))^n dif y<=g^(1-n)B(M) e^(o(n)). $
  The same character serves every column, so the sum costs a single factor $g$. The bound is uniform in the rows in $U$. Account for them as after @shift, including the $e^(o(n k))$ possible lists in the second range. Divide by $pr_p (cal(R))=B(m) e^(o(n))$ and use @shift.
]

If a set of at most $theta g^(m-k-1)$ arrays consists of separated good ones, a union bound over these arrays and over $d$ gives
#eq[$ pr(cal(S) "and" #[@equations] "for some" d "and some array in the set") \ <=theta g^(-(n-m+k)) exp(-k_1 n H+o(n k)). $] <union>

== The first precision
#lemma[
  Let $t_j=L$ for all $j$. For every constant $Q$ and all sufficiently large $m$, the array obtained from a matrix $V$ for which the layout is suitable is separated and good.
] <initial>
#proof[
  Let $z in G without {0}$, and write $z=2^f z'$ with some $z'_j$ odd and $0<=f<L$. Then $⟨v_i,z⟩=N_i slash 2^(L-f)$ with $N_i=sum_j v_(i j)z'_j$. Modulo two, $N_i$ is entry $i$ of a vector $V z''$ with $z''!=0$. So $N_i$ takes each parity at least $xi W slash 12$ times on $I_2$. For $i,i'$ with $N_i$ odd and $N_(i')$ even, $norm(⟨v_i,z⟩-⟨v_(i'),z⟩)>=2^(-L)$, so $norm(⟨v_i,z⟩+u)^2+norm(⟨v_(i'),z⟩+u)^2>=4^(-L) slash 2$ for every $u$. Forming disjoint pairs we see that the left side of @separated is at least $c_xi W 4^(-L)$. By @scales this is larger than $Q rho$ for large $m$.

  For the second property, drop $cal(T)$ from the definition of $Phi$. This changes $g abs(Phi)$ by at most $2g e^(-c_xi m)$. By the orthogonality of characters the changed quantity is at most $sum_z product_i K(y_i+⟨v_i,z⟩)$. If two characters $z!=z'$ had $sum_(i in I_2) norm(y_i+⟨v_i,z⟩)^2<c_xi W 4^(-L) slash 4$, and the same for $z'$, subtraction would contradict the bound just proved. So all but at most one of the products are at most $exp(-c'_xi W 4^(-L))$. Now $log g=r L log 2<=rho L$ and $log M<=rho$. By @scales $rho L$ is small compared with $m$ and with $W 4^(-L)$. So the total error $2g e^(-c_xi m)+g exp(-c'_xi W 4^(-L))$ is less than $M^(-10)$.
]

== Tables that are much wider than high
First suppose $n slash m arrow.r infinity$. Use @initial with $Q=Q_0$ and @union with $theta=1$ and $g=2^(r L)$. The probability is at most
$ exp(-k_1 n H-r L(n-m+k)log 2+o(n k)). $
As $n-m>=n slash 2$ eventually and $L arrow.r infinity$, this is at most $exp(-(k_1+r)n H+o(n k))$. The $e^(o(n k))$ choices of data leave @goal intact. By subsequences we may now assume $n<=C_0 m$ for some constant $C_0$.

= Most separated arrays are good <smoothing>
#lemma[
  Let $D_0>0$. If the constant $Q$ is large enough in terms of $D_0$, $eta$, $delta$ and $xi$, then for all large $m$ and every profile with $log g<=(1-delta)m H$ at most $e^(-D_0 m rho) g^(m-k-1)$ arrays are separated and not good.
] <most>
In a square @union gives only $g^(-k)$, so we may need $log g$ close to $m H$. At such precisions @initial no longer applies. Instead we count exceptional separated arrays, allowing for one lost step of precision in @raising.

The proof extends the smoothing estimate in the companion paper _Fixed corank of random matrices with finitely supported entries_ to phases in each coordinate and different precisions. Here $pr_v$ refers to drawing the free entries $v_i$ independently and uniformly from $G$.

== An estimate for many masks
#lemma[
  Let $I$ be a set of rows with free entries $v_i$, and let $nu$ be a measure on ${0,1}^I$ of total mass at most one, each point having mass at most $nu_0$. Take an integer $j>=1$, a positive $tau>=2^(j+1)nu_0$ and a set $A subset.eq G$ with $alpha g$ elements. Then
  $ pr_v (nu{x: sum_(i in I) x_i v_i in A}>=tau)<=(2 alpha slash tau)^j. $
] <masks>
#proof[
  Suppose that the event holds, and choose successively $j$ vectors $x^1,dots,x^j$ with $sum_i x_i^l v_i in A$, each outside the span over $bb(F)_2$ of the previous ones. This span has at most $2^j$ elements and mass at most $2^j nu_0<=tau slash 2$. So the $nu^(times.o j)$-mass of such $j$-tuples is at least $(tau slash 2)^j$. For a fixed $j$-tuple that is independent over $bb(F)_2$, some $j times j$ minor of its matrix is odd and hence invertible modulo every power of two. So the $j$ sums $sum_i x_i^l v_i$ are independent and uniform on $G$, and all lie in $A$ with probability $alpha^j$. Therefore the expected mass of the tuples is at most $alpha^j$, and Markov’s inequality gives the claim.
]

Apply @masks twice with $j=floor(c_1 m)$ for $c_1>0$ small in terms of $eta$, $delta$ and $xi$. On $I_1$ let $nu$ be the law of $Y$ restricted to $cal(T)$. By @atom its points have mass at most $exp(-(1-delta slash 2)m H)$, so $2^(j+1)nu_0<=1 slash g$ for large $m$. On $I_3$ let $nu$ be the law of $Y$. Its points have mass at most $(1-eta)^h$, so $2^(j+1)nu_0<=e^(-c_2 m)$ with some $c_2>0$.

== Proof of @most
The three blocks have different jobs. We bound the height on $I_1$, make the error small in mean square on $I_2$ and use $I_3$ to keep it from concentrating at a few outputs. Use uniform probability on $G$ for norms and convolutions. For $y in bb(T)^M$ put
$ f_1 (omega)=g bb(E)[e(sum_(i in I_1) y_i Y_i) bold(1)_(cal(T)) bold(1)[sum_(i in I_1) Y_i v_i=omega]]. $
Use the same formula without $cal(T)$ for $f_2,f_3$ on $I_2,I_3$ respectively, and for $f_4$ on ${i_0,dots,i_r}$. All have $L^1$ norm at most one, and $g Phi(y,dot)=f_1*f_2*f_3*f_4$.

*Height.* Let $f_1^0$ be the function $f_1$ for $y=0$. Then $abs(f_1)<=f_1^0$ for every $y$. By @masks for the sets $A={omega}$ with $tau=e^(A_0 rho) slash g$,
$ pr_v (max f_1^0>=e^(A_0 rho))<=g(2e^(-A_0 rho))^j<=e^(-(D_0+2)m rho) $
if $A_0$ is large in terms of $D_0$ and $c_1$. Here $log g<=m$ and $rho>=1$. From now on assume $max f_1^0<e^(A_0 rho)$. This is a condition on the entries in $I_1$ only, and it gives $norm(f_1)_infinity<=e^(A_0 rho)$ for all $y$.

*Middle block.* For fixed $y$ we remove at most one character and bound the rest in $L^2$. Up to the sign of $z$, the Fourier coefficient of $f_2$ at the character $z$ has modulus $product_(i in I_2) K(y_i+⟨v_i,z⟩)$. Let $A_1>=1$. If this were larger than $e^(-A_1 rho)$ for two different characters $z,z'$, then by @K and subtraction $sum_(i in I_2) norm(⟨v_i,z-z'⟩)^2<4 kappa^(-1) A_1 rho$. For a separated array this is impossible if $Q>=4A_1 slash kappa$. So let $z^*$ be the exceptional character, if there is one, and let $w$ be $f_1*f_2$ without its component at $z^*$. By Parseval’s identity
$ norm(w)_2^2<=e^(-2A_1 rho) norm(f_1)_2^2<=e^(-2A_1 rho) norm(f_1)_infinity norm(f_1)_1<=e^((A_0-2A_1)rho), quad norm(w)_infinity<=e^(A_0 rho)+1. $
Hence the set $A_y={omega: abs(w(omega))>M^(-10) slash 8}$ has density at most $64 M^20 e^((A_0-2A_1)rho)$. This set depends only on the entries in $I_1$ and $I_2$. Put $A_y=emptyset$ if these entries violate the bound on $f_1^0$ or separation.

*Last block.* Fix $y$ and expose only $v$ on $I_1,I_2$. When the height and separation tests pass, this fixes $w,A_y$ and leaves the entries on $I_3$ independent and uniform. For $omega in G$,
$ abs((w*f_3)(omega))<=M^(-10)/8+(e^(A_0 rho)+1) pr_Y (sum_(i in I_3) Y_i v_i in omega-A_y). $
So $abs((w*f_3)(omega))<=M^(-10) slash 4$, unless the last probability is at least $tau=M^(-10) slash (8(e^(A_0 rho)+1))$. As $rho=o(m)$, $tau>=e^(-c_2 m)$ for large $m$. Apply @masks on $I_3$ to each fixed translate $omega-A_y$ and sum over $omega$. Since $log M<=rho$, the conditional failure probability at this $y$ is at most
$ g ((128 M^20 e^((A_0-2A_1)rho))/tau)^j<=e^(-D_1 m rho), $
for any prescribed $D_1$ if $A_1$ is large in terms of $A_0$, $D_1$ and $c_1$. Outside this event convolution with $f_4$ preserves the bound $M^(-10) slash 4$.

It remains to restore the component at $z^*$, if present. After convolution with $f_3$ and $f_4$ its modulus is the product of the moduli of the four Fourier coefficients. That of $f_1$ differs from the product of the corresponding factors $K$ by at most $2e^(-c_xi m)$, because of $cal(T)$. So the component has modulus at most $product_i K(y_i+⟨v_i,z^*⟩)+2e^(-c_xi m)$. For this $y$ the probability that the array is separated, passes $max f_1^0<e^(A_0 rho)$ and fails @good with $M^(-10) slash 2$ in place of $M^(-10)$ is at most $e^(-D_1 m rho)$.

*All phases at once.* If $max_i norm(y_i-y'_i)<=beta$, then
$ g abs(Phi(y,omega)-Phi(y',omega))<=2pi M beta dot g pr(cal(T),sum_i Y_i v_i=omega)<=2pi M beta e^(A_0 rho), $
because $g pr(cal(T),sum_i Y_i v_i=dot)=f_1^0*f_2^0*f_3^0*f_4^0$ is at most $max f_1^0$. The products $product_i K(y_i+⟨v_i,z⟩)$ change by at most $2pi M beta$, since $K$ has Lipschitz constant at most $2pi$ and values in $[0,1]$. So for $beta=M^(-13)e^(-A_0 rho)$ it suffices to have the bound with $M^(-10) slash 2$ on a net of at most $(M^13 e^(A_0 rho))^M<=e^((A_0+13)m rho)$ points. Choose first $A_0$, then $D_1=D_0+A_0+15$, then $A_1$ and finally $Q$. Average over the first two blocks before summing the fixed-phase failure bound over this deterministic net. Add the probability $e^(-(D_0+2)m rho)$ of failing the height bound just once, since that test is independent of $y$. The total is at most $e^(-D_0 m rho)$. #h(1fr)$square$

= Raising the precisions one at a time <raising>
Assume $n<=C_0 m$. To use @union we aim for $log g$ close to $(1-delta)m H$, so set $T=floor((1-delta)m H slash log 2)$. Choose $D_0=4C_0$ and then $Q>=Q_0$ as in @most. Fix a regular table $X$ with $D>=k$ leading to our data and suitable layout. Reduce the _same_ matrix $V$ at every profile. This lets us compare arrays at successive precisions.

Start with $(L,dots,L)$, of sum $r L<T$. By @initial the array is separated and good. For $j=1,dots,r$ in turn, raise $t_j$ one step at a time, accepting each increase that preserves separation. If an increase fails, keep the old $t_j$ and continue with $j+1$. Stop when the sum reaches $T$ or the last coordinate is finished. All accepted arrays are separated. Goodness enters only in estimating the probability of the three cases below.

Since $(T+1)^r (r+1)=e^(o(n k))$, we can fix the profile in each case and the index $j$ in Case 1.

== Case 1: an accepted array is not good
Count arrays at the first bad profile but impose their equations one step earlier. If $g$ is the new group size, the previous group has size $g slash 2$ and its array is separated and good. By @most there are at most $e^(-D_0 m rho)g^(m-k-1)$ possible arrays at the new profile. Each determines an array at the previous profile. Retain only separated good predecessors and apply @system with $e^(o(n k))$ choices of $d$. This gives probability at most
$ e^(o(n k)) e^(-D_0 m rho) g^(m-k-1)(g/2)^(1-n)<=e^(o(n k)) 2^n e^(-D_0 m rho)<=e^(-2n k) $
for large $m$, since $D_0 m rho>=4n rho>=4n k$ and $rho arrow.r infinity$.

== Case 2: all accepted arrays are good and the sum reaches $T$
Now $g=2^T$ and $log g=T log 2>=(1-delta)(1-O(1 slash m))m H$. By @union with $theta=1$ the probability is at most
$ exp(-k_1 n H-(1-delta-o(1))m(n-m+k)H+o(n k)). $
Rounding $T$ gives a relative error $O(1 slash m)$ in the second term. Since $m(n-m+k)-n k=(n-m)(m-k)>=0$, with equality for squares, this is at most $exp(-(1-delta-o(1))n k H)$. The entry $v_(i_0)=0$ of an array makes up for the factor $g$ lost in @system.

== Case 3: all accepted arrays are good and the sum stays below $T$
Every coordinate has had one increase rejected. Each rejection supplies a constraint on the final array, and their parities make the $r$ constraints independent. We show that at the final profile $t$, with group $G$, these constraints confine the array to a set of at most $e^(-c m r L)g^(m-k-1)$ possibilities independent of $X$, with $c>0$ depending only on $xi$.

Consider the rejected increase of $t_j$. At that moment the profile was $(t_1,dots,t_(j-1),t_j+1,L,dots,L)$. Since the array there is not separated, there is a nonzero character $z$ with
$ min_(u in bb(T)) sum_(i in I_2) norm(⟨v_i,z⟩+u)^2<Q rho. $
The component $z_j$, taken modulo $2^(t_j+1)$, is odd. Otherwise $z$ would be a character of the group before the increase, and the array there would not be separated.

Double the phases to express this failed test at the final profile. The sum of squares grows by a factor of at most four. In $2⟨v_i,z⟩=sum_l 2z_l v_(i l) slash 2^(t'_l)$, where $t'$ is the profile above, the term with $l=j$ is $z_j v_(i j) slash 2^(t_j)$, with $z_j$ odd. For $l<j$ the coefficient $2z_l$ is even. For $l>j$ the term is $2z_l v_(i l) slash 2^L=2^(t_l-L+1)z_l v_(i l) slash 2^(t_l)$. So there are integers $a_(j l)$, taken modulo $2^(t_l)$, with $a_(j j)$ odd and $a_(j l)$ even for $l!=j$, and shifts $u_j in bb(T)$ such that the array $v$ at the final profile satisfies
#eq[$ sum_(i in I_2) norm(u_j+sum_(l=1)^r (a_(j l)v_(i l))/2^(t_l))^2<4Q rho quad (1<=j<=r). $] <tests>
There are at most $g^r$ coefficient matrices $A=(a_(j l))$. Fix one and draw the free entries independently and uniformly. For $i in I_2$ split the entry in coordinate $l$ into its lower digits and its top $L$ digits,
$ v_(i l)=v'_(i l)+2^(t_l-L) v''_(i l), quad 0<=v'_(i l)<2^(t_l-L). $
Condition on all the lower digits. The phases in @tests before shifting are
$ "constant"_(i j)+2^(-L) sum_l a_(j l) v''_(i l). $
The matrix $A$ is the identity modulo two, hence invertible modulo $2^L$. Thus the $r h$ phases are independent, each uniform on a translate of the grid of mesh $2^(-L)$.

For each $j$, @tests allows at most $b=floor(4 Q rho 4^L)=o(m)$ indices whose shifted phase has distance greater than $2^(-L)$ from zero, by @scales. Round each shift to the nearest grid point. On the other indices the distance is now at most $(3 slash 2) 2^(-L)$, allowing at most four values on each translated grid. Count all rounded shifts and exceptional sets, so the shifts may depend on the whole array. The fraction of arrays is at most
$ g^r 2^((L+h)r) (4 dot 2^(-L))^(r(h-b)) <= e^(-c m r L). $
Indeed, dividing the logarithm by $m r L$ gives at most $-xi log 2+o(1)$ since $log g<=m$, $h slash m arrow.r xi$ and $L arrow.r infinity$. We may take $c=xi slash 4$.

By @union, applied to the separated good arrays in this set, with $theta=e^(-c m r L)$ and $g^(-(n-m+k))<=1$, the probability of case 3 is at most $exp(-k_1 n H-c m r L+o(n k))$. As $m>=n slash C_0$ and $L arrow.r infinity$, this is at most $exp(-(k_1+r)n H+o(n k))$ for large $m$.

Summing the three cases with the factor two for the layout and the $e^(o(n k))$ choices of data gives @goal. This proves the upper bound in @rate for $k=o(m)$. The proportional range will use a different count in @large.

= The lower bound and exact rank <lower>
Let $m arrow.r infinity$ and $1<=k<= (log m)^2$. Repeating one row $k$ times forces $D>=k$. The upper bound just proved lets us obtain $pr(D=k)>=e^(-(1+o(1))n k H)$ with few switches.

*The tail.* Under $pr_p$ the first $k+1$ rows are equal and have $p n$ ones with probability $binom(n,p n)e^(-(k+1)n H)=e^(-k n H-O(log n))$. Let $x$ be the common row. Then $X$ is regular if the other $M=m-k-1$ rows have row sums $p n$ and column sums $t_j=p m-(k+1)x_j$. These have the right total, and $abs(t_j-p M)<=k+1=o(sqrt(M))$. By part 2 of @cost this has probability $B(M)e^(o(n))$. By @cost and @shift with $s=k+1$,
$ pr("the first" k+1 "rows are equal")=e^(-k n H-O(log n)) (B(M)e^(o(n)))/(B(m)e^(o(n)))=e^(-k n H+o(n k)). $
On this event $D>=k$.

*From a tail to one rank.* Outside the exceptional class of @switch, for any $k>=1$,
$ pr(D=k)>=frac(pr(D>=k)-pr(D>=2k),k(m n)^(2k)). $
Indeed each regular table with $k<=D<2k$ reaches $D=k$ in fewer than $k$ switches. To reverse the path, specify its length and the two rows and columns of each switch. This gives at most $k(m n)^(2k)$ preimages of any one output.

Here $pr(D>=2k)<=e^(-(2-o(1))n k H)$ by the upper bound. Subtraction therefore leaves at least $e^(-(1+o(1))n k H)$ and $k log(m n)=o(n k)$. This proves @main when $k<= (log m)^2$. For the rest of the general proof continue at @large. The next two sections give a shortcut and a calculation of pair probabilities.

= Half density: all deficiencies <half>
At $p=1/2$ the next argument is optional. The proof of @main in @large and @build-low covers this density independently. Both dimensions are even. By @lower only $k> (log m)^2$ remains, so $k slash log m arrow.r infinity$. Write $b=binom(n,n slash 2)$. We use Corollary 10.1 of the companion paper #release-file("papers/corank/paper.pdf")[_Beyond singularity_].

#theorem(number: "A")[
  For every $epsilon>0$ there is $n_0$ such that for $n>=n_0$, $1<=l<u<=n$ and a $u times n$ matrix $A$ of independent fair signs, $pr(rk A<=u-l)<=2^(-(1-epsilon)n l)$.
] <signs>

For even $2<=u<=n$ let $F(u)$ be the number of $u times n$ regular tables of density $1/2$.

#lemma[
  For even $2<=u<=n$ we have $b^u (u slash 2+1)^(-n)<=F(u)<=b^u$. If $m-2k>=2$, then $F(m)<=b^(2k)F(m-2k)$.
] <counts>
#proof[
  The row choices give $F(u)<=b^u$. For the lower bound take two independent $u slash 2 times n$ tables with independent uniform rows of weight $n slash 2$. If their column sums agree, stacking the first on the complement of the second gives a regular table. The column sums have at most $(u slash 2+1)^n$ possible vectors, so Cauchy–Schwarz gives agreement probability at least $(u slash 2+1)^(-n)$. For the second claim fix the first $2k$ rows. To complete them we need $m-2k$ rows of sum $n slash 2$ with prescribed column sums. The balancing argument after @cost, applied to columns, bounds the number of completions by the count $F(m-2k)$ for equal column sums.
]

Let $pr_(1 slash 2)$ be the law with independent fair entries. By @counts and $2^n slash b<=n+1$, the $u times n$ table is regular with probability
#eq[$ F(u)2^(-u n)>=(n+1)^(-u)(u slash 2+1)^(-n)>=(u+1)^(-2n), $] <fair-cost>
because $log(x+1) slash x$ is decreasing. The sign matrix $2X-bold(1) bold(1)^top=2Z$ has rank $rk X-1$ by the centering argument in @witness.

*Upper bound.* Let $k<=m-2$. If $D>=k$, the sign matrix has rank at most $m-(k+1)$. By @signs with $l=k+1$ and @fair-cost with $u=m$,
$ pr(D>=k)<=2^(-(1-epsilon)n(k+1))(m+1)^(2n)=2^(-(1-epsilon-o(1))n k), $
since $k slash log m arrow.r infinity$. As $b=2^(n-O(log n))$, this proves the upper bound.

*A finite lower bound.* The construction needs no estimate on the probability of full rank.

#proposition[
  At half density for all even $m<=n$ and $1<=k<=m-2$ we have
  $ pr(D>=k)>=binom(n,n slash 2)^(-k). $
] <half-tail>
#proof[
  Put $u=max(2,m-2k)$, $t=(m-u)/2$ and $j=m-k-u=2t-k$, so $0<=j<=t$. Start with _any_ of the $F(u)$ regular tables. Append $t$ complementary pairs. For the first $j$ pairs choose the first row freely among the $b$ balanced rows. For the other pairs always take the original first row and its complement.

  Each pair preserves regularity. The initial rows span the ones vector since their sum is $(u/2) bold(1)$. A free pair therefore adds at most one rank, and each prescribed pair adds none. The final rank is at most $u+j=m-k$. Distinct choices give distinct tables. By @counts with $t$ in place of $k$,
  $ pr(D>=k)>=F(u)b^j slash F(m)>=b^(j-2t)=b^(-k). $
]

For $k>(log m)^2$ and large $m$, at most $m$ switches take each such table to $D=k$ by @switch. The number of preimages is at most $(m+1)(m n)^(2m)$. Its logarithm divided by $n k$ is $O(log m slash k)=o(1)$, since $log(m n) slash n$ decreases for $n>=m>=2$. Together with @lower this proves the exact-rank bound at half density. #h(1fr)$square$

= Equal rows, complementary rows and limits of the theorem <limits>
== Which pairs of rows are the likely cause?
At half density, with only row sums fixed, equal and complementary pairs are equally likely. Fixing column sums as well favors complements. For $m>=4$ the probability of a specified complementary pair is $b F(m-2) slash F(m)>=1 slash b$ by @counts. The remaining column sums are exactly balanced. An equal pair leaves deviations of $plus.minus 1$, so the balancing argument after @cost gives no more completions. In squares the ratio tends to $e^2 approx 7.4$. The calculation below gives the weights used in @matching.

In the comparable dimensions of the next proposition, the asymptotic factors for one pair also follow from the overlap calculation of Klimošová, Reiher, Ruciński and Šileikis #cited("KRRS")[proof of Lemma 11, case $I=0$, pp. 21–22]. Take $p<=1/2$ by complementation. For rectangles use their fourth class size $n_2-2d_1+k$ in the last denominator factorial on p. 21 and as the last binomial exponent on p. 22. With these class sizes, the explicit leading terms $r_k$ have successive ratios equal to the hypergeometric ratios times $h=(1-1/(m p))(1-1/(m q))$. The counts are $(1+o(1))r_k$ uniformly in $k$. Thus the regular law of the overlap $J$ is, to relative error $o(1)$, the independent-row law weighted by $h^J$ and normalized. For independent rows, $J$ has mean $n p^2$ and variance $O(n)$. Since $log h=O(1 slash n)$, the bounded weights $h^(J-n p^2)$ tend to one in probability. Their values at $J=p n$ and, for $p=1/2$, at $J=0$ give the two factors below.

For events on a fixed number of specified rows in a square, Jain, Sah and Sawhney #cited("JSS4")[proof of Theorem 2.17, p. 10] bound the probability by a constant times that for independent uniform rows of weight $p n$. For $s<=K log n$ specified rows, Liang, Shi, Yu and Yu #cited("LSYY")[proof of Lemma 2.1, p. 5] give the factor $exp(O_(eta,K)(s^2))$. This comparison concerns the unsigned table underlying their signed model. Liang, Yu and Yu #cited("LYY")[Proposition 3.2] use the resulting bound $exp(O_(eta,K)(s^2+s log n))$ relative to independent Bernoulli entries. For fixed $s$ we need the ratio to relative error $o(1)$, which follows from the enumeration of Canfield, Greenhill and McKay.

#proposition[
  Fix $lambda,eta>0$. Let $n arrow.r infinity$, $lambda n<=m<=n$ and $eta<=p<=1-eta$, and put $b=binom(n,p n)$. The probability that two given rows of $X$ are equal is $(1+o(1))e^(-n slash m) slash b$. If $p=1/2$, the probability that they are complementary is $(1+o(1))e^(n slash m) slash b$. Moreover
  $ pr(D>=1)>=(1+o(1))binom(m,2)(e^(-n slash m)+bold(1)[p=1/2]e^(n slash m))/b. $
] <pairs>
#proof[
  Take any fixed positive integer $s$ and $0 slash 1$ vectors $x_1,dots,x_s$ of length $n$ with $p n$ ones each. Let $u_j$ be the number of ones in column $j$ of the $s times n$ table with these rows, and let $P(x_1,dots,x_s)$ be the probability that they are the first $s$ rows of $X$. The ratio to independent uniform rows of this weight depends on the imbalance they leave. Uniformly over the prescribed rows,
  #eq[$ b^s P(x_1,dots,x_s)=(1+o(1))exp(1/(2m)(n s-sigma^(-2)sum_(j=1)^n (u_j-p s)^2)). $] <few>
  For $M$ comparable to $n$, row sums $p n$ and column sums $t_j$ totaling $p M n$ with $max_j abs(t_j-p M)=o(sqrt(M))$, Canfield, Greenhill and McKay #cited("CGM")[Theorem 1, pp. 2–3] give the count
  $ binom(M n,p M n)^(-1) b^M product_(j=1)^n binom(M,t_j) dot e^(-1 slash 2+o(1)). $
  Indeed the aspect ratios and $1 slash sigma^2$ are bounded, the deviations meet the bounds $O(n^(1/2+epsilon'))$ and $O(M^(1/2+epsilon'))$ for any $epsilon'>0$, and the squared deviations sum to $o(M n)$ on each side, giving the stated correction. Apply this with $M=m$ and with $M=m-s$, $t_j=p m-u_j=p M+O(1)$. Thus the left side of @few is
  $ (1+o(1)) binom(m n,p m n)/binom((m-s)n,p(m-s)n) product_(j=1)^n binom(m-s,p m-u_j)/binom(m,p m), quad
    binom(m-s,p m-u)/binom(m,p m)=((p m)_u (q m)_(s-u))/((m)_s), $
  where $(x)_u=x(x-1)dots.c thin (x-u+1)$. By Stirling’s formula the first quotient is $(1+o(1))e^(s n H)$. This cancels the factors $p^(u_j)q^(s-u_j)$, whose product is $e^(-s n H)$ since $sum_j u_j=s p n$. The logarithm of the rest is
  $ 1/(2m) sum_j (s(s-1)-(u_j (u_j-1))/p-((s-u_j)(s-u_j-1))/q)+O(n slash m^2). $
  With $u_j=p s+w_j$ the summand is $s-w_j^2 slash sigma^2$ plus a multiple of $w_j$, and $sum_j w_j=0$. This proves @few.

  For two equal rows $sum_j (u_j-2p)^2=4sum_j (x_(1j)-p)^2=4 n sigma^2$, and the right side of @few is $(1+o(1))e^(-n slash m)$. For complementary rows with $p=1/2$ we have $u_j=1$, and it is $(1+o(1))e^(n slash m)$. In both cases there are $b$ choices of the first row. This gives the two probabilities.

  By @few the probability of any event about at most four given rows is at most a constant times its probability for independent uniform rows with $p n$ ones. So two different given pairs of rows are both equal or complementary with probability $O(b^(-2))$, also if the pairs share a row. There are at most $m^4$ such pairs of pairs. By inclusion and exclusion, the probability that at least one pair of rows is equal or, for $p=1/2$, complementary is at least the stated expression, since $m^4 b^(-2)$ is small compared with $m^2 b^(-1)$. A complementary pair $x+x'=bold(1)$ forces dependence among all the rows when $m>=3$, since their sum is $p m bold(1)$.
]

*Finite checks.* To reproduce @table, group the columns by the number of ones they still need. If $c_j$ columns need $j$, choose $x_j$ of them in the next row with $sum_j x_j=p n$. Move these columns from class $j$ to class $j-1$ and weight the continuation by $product_j binom(c_j,x_j)$. At the end count one exactly when every need is zero. For a prescribed equal pair move down two classes at once. At half density a complementary pair takes one from every column and has $binom(n,n slash 2)$ choices. This also counts the marked matchings in @link-count.

For the rank count in @intro, fix the first row by permuting columns and list the remaining seven rows as a multiset with the required column sums. A multiset with multiplicities $a_i$ has $7! slash product_i a_i !$ orders. Sorting by rank and restoring the 70 choices of the first row gives 13,479,782,400 nonsingular tables out of 116,963,796,250.

#figure(
  table(columns: 4, align: (right, right, right, right),
    tcell[$n$], tcell[Equal], tcell[Complementary], tcell[Ratio],
    [4], [0.4000], [2.4000], [6.0000],
    [8], [0.3431], [2.5501], [7.4321],
    [12], [0.3511], [2.6050], [7.4195],
    [16], [0.3555], [2.6332], [7.4073],
    [limit], [$e^(-1)=0.3679$], [$e=2.7183$], [$e^2=7.3891$],
  ),
  caption: [Squares with $n slash 2$ ones in each line. The exact probabilities that two given rows are equal or complementary, multiplied by $binom(n,n slash 2)$, and their limits from @pairs.],
) <table>

== A fixed number of rows
To see why @main needs $m arrow.r infinity$, take $m=4$, $p=1/2$ and even $n$. The six possible columns form three complementary pairs. The row sums are $n slash 2$ exactly when the two columns in each pair occur equally often. Two given rows are complementary exactly when one specified pair of columns is absent. Up to polynomial factors this has probability $(4 slash 6)^n$, much larger than $binom(n,n slash 2)^(-1)$.

For any fixed even $m>=4$ at half density, draw columns independently and uniformly with $m slash 2$ ones. Two given rows differ in every column with probability $(m slash (2(m-1)))^n$. With or without this condition, possible columns form complementary pairs. Equal frequencies within every pair suffice for the required row sums and have probability at least a negative power of $n$. Thus conditioning changes only a polynomial factor. The base exceeds $1 slash 2$ and tends to it as $m$ grows, in agreement with the factor $e^(n slash m)$ in @pairs.

== Open questions
- *The factor in front.* For $m=n$, is $pr(D>=1)$ asymptotic to $2 A_1$ throughout the dense range? The bound @outer-error gives this when $H(p)-3p(1-p)log 3<=t p(1-p)(log 3)sqrt(log n slash n)$ even for $t=3sqrt(2)-K(log log n)slash log n$ for any fixed $K>3 slash (2sqrt(2))$. At other fixed densities @fine-rate leaves a factor $O(n^0.424)$. Outside this range it suffices by @match-rate to prove $pr(D=1,S_tau^c)=o(A_1)$, where $S_tau$ tests for a sparse vector in a centered row or column space. For fixed $d>=3$, Nguyen and Pan #cited("NP")[after Theorem 1.2] expect equal rows or equal columns to account for most singular regular digraphs. Lei #cited("Lei")[Theorem 1.2] proves the analogous statement for simple undirected $d$-regular graphs.
- *Growing numbers of links.* For comparable dimensions, how far can $k$ grow in @match-rate? The proof treats fixed $k$.
- *Other models.* The upper count in @entropy allows fluctuations in the margins. We do not have the full rate theorem for those margins or for symmetric matrices.

= Counting tables of proportional rank <large>

We resume the upper bound in @main where @raising left off, with $k$ a positive fraction of $m$. At this scale an $o(m n)$ error in the exponent suffices. We can count tables directly, even allowing errors in the line sums. For a binary table $A$ with row sums $d_i$ and column sums $e_j$ put
$ E_p (A)=sum_i abs(d_i-p n)+sum_j abs(e_j-p m). $

#theorem[
  Suppose $m arrow.r infinity$, $m<=n$, $eta<=p<=1-eta$ and $nu arrow.r 0$ through nonnegative values. Uniformly for $0<=r_0<=m$, the number of $m times n$ binary tables $A$ with $E_p (A)<=nu m n$ and real rank at most $r_0$ is at most
  $ exp(n r_0 H(p)+o(m n)). $
] <entropy>

Write $N=binom(n,p n)$. The number of regular tables lies between $N^m slash (m+1)^n$ and $N^m$. Indeed there are at most $(m+1)^n$ column-sum vectors for the $N^m$ choices of rows. Equal column sums maximize the count by the two-line balancing argument after @cost. Thus the logarithm of the total is $m n H+o(m n)$. Dividing the bound at $r_0=m-k$ by this count proves the upper bound in @rate when $k slash m$ is bounded below.

*Why use blocks?* Specifying $r_0$ spanning rows and $r_0$ spanning columns determines a rank-$r_0$ table, but even at $H(p)$ per entry that can cost nearly twice too much. Given an invertible pivot square, each new row and column must together give a binary entry in the opposite corner. The count in _Beyond singularity_ uses this constraint to pay for only one side. Here we group lines into blocks, count one compatible pair in @blocks, then count lists of pairs in @block-lists. We grow the pivot square in stages in @grid so its entries are paid for only as the rank increases.

We use repeatedly the following estimate. The number of binary strings of length $N$ with number of ones within $v$ of $p N$ is at most
$ exp(N H + C_eta v), quad C_eta=log(1 slash eta). $
Every such string has probability at least the reciprocal of this bound under independent bits of parameter $p$.

== Counting both sides of a pivot together <blocks>

Here $b$ is the number of lines in a block. Fix $b>=1$ and $0<zeta<1$. A binary $b times R$ block, $R<=n$, is _balanced_ if
$ sum_(j=1)^R abs(b^(-1) sum_(i=1)^b A_(i j)-p)<=zeta n. $
Use the transpose for $R times b$ blocks. Balance survives restriction to any subset of the $R$ coordinates. Thus we can check it before choosing the pivots. There are at most $exp(b R H+C_eta b zeta n)$ balanced blocks of each shape by the string estimate above.

#lemma[
  Fix $0<theta<1$ and a prime $ell>2 dot 4^b slash theta$. Let $V$ be invertible of order $R$ over $bb(F)_ell$. Take nonempty sets $cal(X),cal(Y)$ of balanced blocks of shapes $R times b$ and $b times R$. If more than a fraction $theta$ of pairs $(X,Y)$ are _compatible_, meaning $Y V X in {0,1}^(b times b)$, then
  $ log(abs(cal(X)) abs(cal(Y))) <= b R H + (2 C_eta+1) b zeta n+O(1). $
  The error is uniform in $p,R,V$ and the two sets with the other parameters fixed.
] <joint-projection>

The point is the coefficient $b R H$. We count two blocks at the cost of one. We encode each column of $b$ bits as a single letter. The proof adapts the one-coordinate estimate and two moment bounds in §§3–4 of _Beyond singularity_. A weight on each letter will give the entropy $H(p)$ at density $p$.

#proof[
  *One pairing.* Put $c=(2^(i-1))_(1<=i<=b)$ as a column vector. The encoded words $x=X c$ and $y=c^top Y$ have letters in $A={0,dots,2^b-1}$ and determine the blocks. For each compatible pair, $y V x=c^top (Y V X)c$ lies in $T={0,dots,(2^b-1)^2}$ modulo $ell$. Expand the indicator of $T$ in characters $e_ell (u)=exp(2pi i u slash ell)$. Its constant coefficient is $abs(T) slash ell<theta slash 2$ and the sum of absolute coefficients is at most $abs(T)$. For independent uniform words from the two sets there is therefore some $j!=0$ with
  $ abs(bb(E) e_ell (j y V x)) >= lambda, quad lambda=theta slash (2 abs(T)). $

  *Weights.* If $d(a)$ counts the ones of letter $a$, put
  $ w_a=exp(-b zeta slash 2-C_eta abs(d(a)-b p)), quad W(x)=product_i w_(x_i). $
  Then $max_a w_a<=e^(-b zeta slash 2)$ and $sum_a w_a<=e^(b H-b zeta slash 2)$. For the sum, bound $w_a$ by $e^(b H-b zeta slash 2) p^(d(a)) q^(b-d(a))$ and sum the bit probabilities. For balanced words $W(x)>=e^(-B)$ with $B=(C_eta+1/2)b zeta n$.

  *One coordinate.* Set $alpha=(log ell) slash (b H)$, $h=1-alpha slash (2L)$ and $s=1 slash h$. We claim that for all large integers $L$, uniformly in $p$, and all complex $f$ on $A$,
  $ norm(sum_(a in A) w_a^(1-h) f(a)e_ell (xi a))_(2L)<= (sum_a abs(f(a))^s)^(1 slash s), $
  using the uniform probability norm in $xi in bb(F)_ell$. Since $H(eta)<=H<=log 2$, $alpha$ stays in a fixed compact subinterval of $(0,infinity)$. Take $L$ large enough that $h>1/2$ throughout. Normalize the right side to one and write $f(a)=z_a pi_a^h$ with $abs(z_a)=1$ and $pi$ a probability vector. For the sum $S_xi$ on the left apply Hölder with reciprocal exponents $2h-1,2-2h$ to $pi_a^(2h-1) (sqrt(w_a pi_a))^(2-2h)$. Since $2L(1-h)=alpha$ this gives
  $ abs(S_xi)^(2L)<=(sum_a sqrt(w_a pi_a))^(2alpha)<=(sum_a w_a)^alpha<=ell e^(-alpha b zeta slash 2). $

  If the claim fails along $L arrow.r infinity$, pass to a subsequence on which $p,pi,z$ converge, writing stars for limits. At a limiting point mass on $a$ the first bound tends to $(w_a^*)^(alpha^*)<=e^(-alpha^* b zeta slash 2)$. Otherwise $S_xi$ tends to $sum_a pi_a^* z_a^* e_ell (xi a)$ since $h arrow.r 1$ and the weights stay bounded away from zero. At most one frequency gives modulus one in the limit. Indeed equality requires the phases to agree on the limiting support, and two such frequencies would make a nontrivial character agree on two distinct letters, impossible since $ell$ is prime. All other terms tend to zero after taking the $2L$th power. Dividing the last bound above by $ell$ for the possible exceptional term gives in both cases
  $ limsup bb(E)_xi abs(S_xi)^(2L)<=e^(-alpha^* b zeta slash 2)<1, $
  a contradiction.

  *Whole words.* Write $T_R f(xi)=sum_(x in A^R) W(x)^(1-h) f(x)e_ell (xi dot x)$. Split $f$ by its last letter into slices $f_a$. Applying the one-coordinate bound in the last frequency, then the triangle inequality in $L^(2L slash s)$ and induction, gives
  $ norm(T_R f)_(2L)^s<=norm(sum_a abs(T_(R-1) f_a)^s)_(2L slash s)<=sum_a norm(T_(R-1) f_a)_(2L)^s<=sum_x abs(f(x))^s. $
  For any nonempty balanced word set $D$ take $f=bold(1)_D W^(h-1) slash abs(D)$. Its transform is $phi_D (xi)=bb(E)_(x in D) e_ell (xi dot x)$. Since $2L(s-1) slash s=alpha$,
  $ M_D:=bb(E)_xi abs(phi_D (xi))^(2L)<=e^(alpha B) abs(D)^(-alpha). $

  *Combining the bounds.* Use $cal(X),cal(Y)$ also for the word sets. Let $Z$ be a sum of $L$ independent uniform row words from $cal(Y)$ minus a sum of $L$ more. Its Fourier transform is $abs(phi_(cal(Y)))^(2L)$, so every atom has probability at most $M_(cal(Y))$ by inversion. Jensen’s inequality twice gives
  $ lambda^(4 L^2)<=(bb(E)_x abs(phi_(cal(Y)) (j V x))^(2L))^(2L)
    =abs(bb(E)_Z phi_(cal(X)) (j Z V))^(2L) $
  $ <=bb(E)_Z abs(phi_(cal(X)) (j Z V))^(2L)<=ell^R M_(cal(Y)) M_(cal(X)). $
  The last inequality uses the bijection $Z arrow.r.bar j Z V$. Taking logarithms gives $R log ell slash alpha+2B+(4 L^2 slash alpha) log(1 slash lambda)$ as the bound on the joint logarithm. This proves the lemma.
]

== Lists of mutually compatible blocks <block-lists>

#lemma[
  Let $tau>0$ be fixed. Choose $theta$ so small that $log(1 slash theta)>3b^2 slash tau$, and take $ell,V$ as in @joint-projection. For ordered lists of $u$ row blocks and $v$ column blocks, all balanced, $u,v<=n slash b$, require compatibility of every row block with every column block. Repetitions are allowed. The logarithm of the number of choices is at most
  $ b max(u,v) (R H + (2 C_eta+1) zeta n) + 3 tau n^2+o(n^2). $
] <block-count>
#proof[
  Choose the $abs(u-v)$ extra blocks on the longer side at cost at most $b(R H+C_eta zeta n)$ each and drop their compatibility conditions. Put $w=min(u,v)$. Let $K$ be the exponential of the bound in @joint-projection, with uniform nonnegative error. For any nonempty set $Z$ of balanced column blocks let $Z_Y$ be those compatible with a balanced row block $Y$. By @joint-projection at most $K slash abs(Z)$ choices of $Y$ have $abs(Z_Y)>theta abs(Z)$. For $j>=1$ we get
  $ sum_Y abs(Z_Y)^j <= (K+2^(2 b n) theta^j) abs(Z)^(j-1). $
  This also holds for empty $Z$ with $0^0=1$. Begin with all column blocks and successively intersect with the sets compatible with the $w$ row blocks. The final size to the power $w$ counts the column lists. Summing over the last row block lowers the exponent by one and costs the factor in parentheses at $j=w$. Repeat down to $j=1$. For $j>=tau n slash b$ the second term in that factor is at most one. Each remaining factor costs at most $2 b n log 2+log 2$ in addition to $log K$. This gives the estimate.
]

== Growing the pivot square <grid>

#proof(of: [@entropy])[
  If $m=o(n)$ the extra cost for columns is already negligible. Choose $t<=r_0$ spanning rows, a pivot set of $t$ columns and the entries on them of the other rows. The spanning rows together have at most $nu m n$ deviation from their expected total, so this costs at most $t n H+C_eta nu m n +O(m^2+n)$ in the logarithm. For the choices of column indices one can use $2^n$. This proves the bound in this case. By subsequences we may assume $m>=c n$ for a fixed $c>0$.

  Fix a large integer $J$, then $zeta$, $b$, $tau$, $theta$ and $ell$, in this order. Take all ranks, bases and inverses over $bb(F)_ell$. The rank can drop on reduction, so it is at most $r_0$ by the minor criterion. Counts of ones are still ordinary integers. We grow upper-left rectangles along a grid of $J$ row intervals and $J$ column intervals with endpoints $floor(i m slash J)$ and $floor(j n slash J)$. The start is an empty rectangle.

  *Ordering the lines.* Within each interval put consecutive lines in groups of $b$, leaving fewer than $b$ lines at the end. We may order the rows and columns so that both of the following hold.
  + The total number of lines in groups failing the balance test on the whole opposite side is $O(n slash (zeta sqrt(b)))+o(n)$.
  + For every prefix ending on the grid, the sum over the opposite lines of the absolute deviations of their counts in this prefix from $p$ times its length is $o(n^2)$.

  Indeed use independent uniform permutations. For a group of $b$ rows the expected absolute deviation in each column from its own mean proportion is at most $1 slash sqrt(b)$ by the variance of sampling without replacement. The sum of the differences of those proportions from $p$ in absolute value is at most $nu n$. Apply Markov's inequality and do the same for the columns. For each grid prefix the sampling error in a count has expectation in absolute value at most $sqrt(n)$, so the expected sum of the second errors over all prefixes is $O(J(n^(3 slash 2)+nu n^2))$. Both estimates hold together with a fixed factor loss. Recording the permutations takes $O(n log n)$.

  *Choosing a path.* At width $y$ and rank $R$ we aim to have spent $y R H$ in the logarithm. The obstacle is rank contributed by the new corner in @pivot-diagram.

  #figure(
    grid(
      columns: (1.42fr, 1fr), rows: (3.5em, 2.8em),
      stroke: .55pt + linecol, align: center + horizon, inset: 2pt,
      fill: (i,j) => if i+j==0 { soft } else if i+j==2 { teal },
      [#tcell[Known rectangle] \ $x times y$, rank $R$],
      [#tcell[New columns] \ $x times t$, gain $B$],
      [#tcell[New rows] \ $s times y$, gain $A$],
      [#text(fill:white)[#sans[Corner] \ $s times t$]],
    ),
    caption: [One step in the count. Each strip’s gain is measured against the old rectangle alone. The full rank increase is $A+B+gamma$. We choose a path on which the sum of the extra gains $gamma$ is small.],
  ) <pivot-diagram>

  Let $R_(i j)$ denote the rank of the rectangle ending at grid point $(i,j)$. For one step from $(i,j)$ to $(i+1,j+1)$ write
  $ R=R_(i j), quad R'=R_(i+1,j+1), quad Delta=R'-R, $
  $ A=R_(i+1,j)-R, quad B=R_(i,j+1)-R, quad gamma=Delta-A-B. $
  Here $gamma>=0$. New rows independent modulo the old rows on the old columns stay independent modulo the extended old rows on all columns. Thus $R'>=R+B+A$. As $gamma$ is the mixed difference of the ranks, its sum over all grid cells is the full rank, at most $m$.

  For one $d$ among $0,dots,floor(sqrt(J))$ the steps from $(0,d)$ to $(J-d,J)$ with both indices increasing by one have total $gamma$ at most $m slash sqrt(J)$. These candidate paths use disjoint cells. Choose this path. The starting rectangle has no rows. At the end we can give the remaining rows outright at a cost $O(n^2 slash sqrt(J)+n)$.

  *One step.* First enlarge the pivot square, then use @block-count to reconstruct the two strips. Suppose we know the old $x times y$ rectangle and add $s$ rows and $t$ columns. Choose an old rank-$R$ pivot square. Extend its row indices to a basis first among the old rows on all $y+t$ columns, then among all rows. This takes $B$ additional old rows and $A+gamma$ new rows. Independently extend the column basis by $A$ additional old columns and $B+gamma$ new columns. Together the chosen rows and columns give an invertible square of order $R'$ since both sets are bases. Record the indices at cost $O(n)$ per step.

  Record the $s times t$ corner, the selected new rows on the old columns and the selected new columns on the old rows. The latter strips have
  $ (A+gamma)y+(B+gamma)x <= (Delta+gamma) max(x,y) $
  entries. The second ordering property bounds the error in their total number of ones by $o(n^2)$, even for these adaptively chosen lines. So the cost is at most
  $ s t log 2 + H(Delta+gamma) max(x,y) +o(n^2). $
  The enlarged pivot square is now known entirely from binary entries.

  *Reconstructing the strips.* Write $I,J'$ for the enlarged pivot rows and columns and $V$ for the inverse of their intersection in the enlarged table $A'$. If $R'=0$ this table is zero. Otherwise for every position,
  $ A' [i,j]=A' [i,J'] V A' [I,j] quad "in" bb(F)_ell. $
  Record each new row on $J'$ and each new column on $I$. The necessary parts of the pivot lines on the old rectangle are already known. The identity now recovers both strips since the binary entries are determined by their residues.

  In the corner this identity makes every pair of recorded blocks compatible. Keep the pivot lines in their original groups since deleting them could destroy balance. Give the entries for bad and leftover groups outright. Summed over the path this costs
  $ O(n^2 slash (zeta sqrt(b))+J b n)+o(n^2), $
  including flags for the bad groups. Every other group is balanced on the selected positions. By @block-count their cost at this step is at most
  $ max(s,t)(R'H+(2C_eta+1)zeta n)+3 tau n^2+o(n^2). $

  *Summing.* We have $x<=y+1$ and $s<=t+2$. Apart from errors and the extra charge for $gamma$, the pivot extension costs $Delta y H$ and the two strips together cost $R't H$. These telescope because
  $ Delta y+R't=(y+t) R'-y R. $
  The additional charge from $gamma$ is at most $n^2 H slash sqrt(J)$. The corner areas sum to $O(n^2 slash J)+O_J (n)$. Including index sets, choices of path and all other costs gives a logarithm at most
  $ n r_0 H + O_eta (n^2 (J^(-1 slash 2)+zeta+1/(zeta sqrt(b))+J tau))+o(n^2). $
  The constant in the $O_eta$ term is independent of $J,zeta,b,tau$. Take $J$ large, $zeta$ small, $b$ large and $tau$ small. With these fixed choose $theta$ and the prime, then let $n$ grow. Since $m>=c n$, this proves @entropy.
]

= Constructing a table of low rank <build-low>

It remains to bound $pr(D=k)$ from below for $k>(log m)^2$. We keep a long prefix of the table and complete its column sums using few distinct new rows. The same construction bounds the least attainable rank.

The idea is to duplicate a smaller table. Doubling preserves the number of row types but supplies only even column sums. A short block of rows will correct the parities. To repeat this step we must leave enough room in the columns for the next correction.

For integer demands $t=(t_1,dots,t_n)$ on $M$ rows write
$ S_M (t)=sum_j min(t_j,M-t_j), quad C=ceil(2 slash eta), quad B_* (M)=3C+(C+1) floor(log_2 M). $

#lemma[
  Suppose $0<=t_j<=M$, $sum_j t_j=M p n$ and $p n$ is an integer. If
  $ S_M (t)>=(eta M-2)n, $
  there is a binary table with these column sums, all $M$ row sums $p n$, and at most $B_* (M)$ distinct rows. In particular this holds if $abs(t_j-p M)<=1$ for all $j$.
] <buffer>
#proof[
  *One split.* Choose the least $c in {0,dots,M}$ of the same parity as $M$ for which we can use $c$ rows and duplicate a table of height $h=(M-c) slash 2$. The $c$ rows must have column sums $r_j$ with
  $ r_j equiv t_j "mod" 2, quad max(0,t_j-2h)<=r_j<=min(c,t_j), quad sum_j r_j=c p n. $
  These conditions suffice, since the remaining demands halve to integers in $[0,h]$ of total $h p n$. For any legal column sums of total $c p n$ we can fill $c$ rows by visiting the columns in order. Give each column the next $r_j$ positions of the repeating sequence $1,dots,c,1,dots,c,dots$ of row indices. No column repeats a position and every row gets $p n$ ones. Skip this block if $c=0$. The choice $c=M$ always works.

  *How many rows must we use?* Suppose $M>3C$. Test the candidate $c=C$ or $C+1$ of the required parity, so $2c<=M$. In each column the smallest admissible value is
  $ max(t_j "mod" 2,t_j-M+c)<=1+c t_j slash M-(c slash M) min(t_j,M-t_j). $
  Summing gives at most $c p n$ since $c S_M (t) slash M>=(c eta-2c slash M)n>=n$. Complementing the demands shows that the largest values sum to at least $c p n$. Each column allows steps of two between its extremes and the parity of the total agrees because $M-c$ is even. Hence the least feasible $c$ is at most $C+1$.

  *What remains after the split?* For the chosen $c$, start each $r_j$ at a nearest admissible value to $c t_j slash M$. The proportional value lies in the real interval above, so the error is at most one. Adjust by steps of two in the required direction to reach the total $c p n$. Feasibility guarantees enough steps. The sum of the adjustments in absolute value is at most $n$. Thus for $s_j=(t_j-r_j) slash 2$,
  $ sum_j abs(s_j-h t_j slash M)<=n, quad
    S_h (s)>=(h slash M) S_M (t)-n>=(eta h-2)n. $
  The second bound uses that $x arrow.r.bar min(x,h-x)$ is 1-Lipschitz. The new demands sum to $h p n$, so we repeat with $h$ rows. Each split at height greater than $3C$ adds at most $C+1$ types and at least halves the height. Once at most $3C$ rows remain they add at most that many types in total. This proves the bound.
]

#corollary[
  If $p=a slash b$ in lowest terms and $r_*$ is the minimum rank of a regular $m times n$ table, then
  $ r_*<=B_* (b), quad b<=2^(1-r_*) sqrt(r_*) (r_*+1)^(r_* slash 2). $
] <minrank>
#proof[
  Both dimensions are multiples of $b$. Apply @buffer on a $b times b$ square and repeat each row $m slash b$ times and each column $n slash b$ times.

  Let $M_r$ bound absolute determinants of binary matrices of order $r$. For regular squares of rank $r$, Jørgensen gives $a<=M_r$ and $b<=2M_r$ (#link("https://webdoc.sub.gwdg.de/ebook/serien/e/reports_Aalborg_Univ/R-2005-18.pdf#page=8")[R-2005-18, Theorem 9, p. 7]). Repeating each row of a regular $m times n$ table $n$ times and each column $m$ times gives a regular square of the same density and rank. Thus both bounds and his density formula #cited("Jor")[proof of Theorem 2] apply to rectangles.

  To estimate $b$ directly, take a minimum-rank table with an invertible pivot $U$ of order $r_*$. The table equals its pivot columns times $U^(-1)$ times its pivot rows. Summing gives Jørgensen’s identity
  $ p m n=(p m)(p n) bold(1)^top U^(-1) bold(1). $
  Thus $1 slash p$ is, up to sign, the determinant of $U$ bordered by ones with a zero corner, divided by $det U$. The nonzero integer numerator before cancellation is divisible by $b$. Replace $U$ in the bordered matrix by $2U-bold(1) bold(1)^top$. This multiplies the determinant by $2^(r_*-1)$, by doubling the interior rows, halving the first column and subtracting the top row from each interior row. The new row norms are $sqrt(r_*)$ and $sqrt(r_*+1)$, giving the bound by Hadamard’s inequality.

  For comparison, bordering $bold(1)bold(1)^top-2U$ with ones for arbitrary binary $U$ of order $r$ gives $M_r=2^(-r)(r+1)^((r+1) slash 2)$ by Hadamard. Our bound is $sqrt(r slash (r+1))$ times $2M_r$ at $r=r_*$ for this choice of $M_r$.
]

*A coprime example.* For a square of order 1001 and line sum 499 the successive values of $c$ in @buffer are $3,3,2,3,2,3,3,3,1$. Each block occurs twice as often as the previous one. The implementation in `regular.py` gives 23 distinct rows and rank 23 by exact elimination. The determinant bound at rank ten gives $b<=2^(-9) sqrt(10) 11^5 < 995$. Since 499 and 1001 are coprime and the bound increases with rank, these estimates leave $11<=r_*<=23$.

== The cost of forcing a given rank <cost-low>

#proposition[
  Write $b=binom(n,p n)$. Take $1<=k<=m-r_*$ and any $M>k$ with $M-k>=B_* (M)$. Outside the exceptional class of @switch,
  $ pr(D>=k)>=b^(-min(m,M)), quad
    pr(D=k)>=frac(b^(-min(m,M)), (m+1)(m n)^(2m)). $
] <finite-lower>
#proof[
  If $M>=m$, use one table of minimum rank among at most $b^m$ tables. Now suppose $M<m$ and set $u=m-M$. Among all column-sum vectors let $T$ be the largest number of $u$-row prefixes with the same vector and all rows of weight $p n$.

  *Count all tables from the end.* Choose the last $M$ rows in at most $b^M$ ways. This fixes the column sums of the prefix, leaving at most $T$ choices.

  *Count low-rank tables from the beginning.* By the balancing argument after @cost we can choose a vector attaining $T$ with column sums differing by at most one. Each of its $T$ prefixes leaves demands within one of $p M$ and with the required total. Complete it by @buffer. The rank is at most $u+B_* (M)<=m-k$. Thus at least $T$ tables qualify. Dividing cancels $T$ and gives the first bound.

  In either case bring the tables to rank $m-k$ by @switch. At most $(m+1)(m n)^(2m)$ can give any one output, by specifying the number and positions of the switches in reverse. This proves the second bound.
]

*Completion of the proof of @main.* The upper bound now holds uniformly. Otherwise take a violating sequence and pass to a subsequence on which $k slash m$ tends to zero or stays bounded below. The first contradicts @goal with sufficiently small $delta$, the second contradicts @entropy and the count after it.

For the lower bound @lower settles $k<= (log m)^2$. Otherwise take $M=k+B_* (2k)<=2k$ for large $m$. Since $B_*$ is nondecreasing this choice meets the hypothesis of @finite-lower. Its bound for $D=k$ loses only $O_eta (log k)$ extra rows and the factor $(m+1)(m n)^(2m)$. The latter costs $O(m log(m n))=o(n k)$ uniformly, since $log(m n) slash n<=2 log m slash m$ here. This completes the proof with a single cutoff. #h(1fr)$square$

= Removing loops <diagonal>
To pass from unrestricted diagonals to digraphs without loops, we compare each table with its column permutations.
#proposition[
  Suppose $m=n$ and $eta<=p<=1-eta$. Let $F$ be any event invariant under column permutations. Let $Z$ require all diagonal entries to be zero, or all to be one. There is $C_eta'>0$ such that
  $ n^(-C_eta') pr(F) <= pr(F | Z) <= n^(C_eta') pr(F). $
] <loopless>
#proof[
  Permute the columns of a given table uniformly. The probability of $Z$ is the number of perfect matchings in a regular bipartite graph divided by $n!$. Use the graph of the zeros or of the ones respectively, of degree $d=n(1-p)$ or $d=n p$. By the van der Waerden permanent bound of Egorychev and Falikman and the upper bound of Brégman, as stated in #cited("KOT")[Theorem 18], this probability lies between
  $ (d slash n)^n quad "and" quad frac((d!)^(n slash d), n!) <= (d slash n)^n n^(O_eta (1)), $
  the last step by Stirling. The two bounds hold for every table. Average with the indicator of $F$ and then without it. The permutation preserves the law and the indicator, so dividing the two averages proves the result.
]

The attainable ranks are therefore the same with either diagonal prescribed or with no prescription. Both events in @rate are invariant under column permutations, so the bounds there transfer with an extra $O_eta (log n)$ in their logarithms. In particular, the singularity bound of Jain, Sah and Sawhney and the rank tail of Liang, Yu and Yu in @previous carry over to loopless digraphs for large $n$ after decreasing $c_eta$.

*Proof of @digraphs from @poly-rate.* Put $b=binom(n,d)$ and $F={D>=1}$. For unrestricted diagonals @poly-rate bounds $b pr(F)$ between $c_eta n^2$ and $C_eta n^16$. With $Z$ prescribing zeros on the diagonal, @loopless therefore gives
$ c_eta n^(2-C_eta') <= b pr(F | Z) <= C_eta n^(16+C_eta'). $
Since $log b=n H(d slash n)+O_eta (log n)$, both models give the stated estimate. #h(1fr)$square$

*Beyond the exponent.* Let $Z$ prescribe a zero diagonal. The complement $M=bold(1) bold(1)^top-X$ is a uniform regular table of density $r=1-p$. Put $W=op("per")(M) slash (n! r^n)$. For a column-invariant event $F$ of positive probability, the same averaging gives
$ frac(pr(F | Z),pr(F))=frac(bb(E)[W | F],bb(E) W). $
Greenhill and McKay #cited("GM")[Theorem 2.5, p. 10] give $bb(E) W=exp(p slash (2r)+o(1))$, since both sums of squared degree deviations vanish. Hence $W>=1$ bounds the ratio away from zero. The minimum estimate in the preprint #cited("Sheng")[Part I, (1), p. 2] applies with line sum $n r>=n^(7 slash 8)$ for large $n$. It gives $log min W=(1 slash r-1) slash 2+o(1)$ and hence a lower bound $1-o(1)$ for the ratio.

For $pr(F)>=e^(-C n)$ with fixed $C$, we can bound the ratio on both sides without using the minimum. Put $B=M slash (n r)-bold(1) bold(1)^top slash n$. The net argument in @square-spread gives $norm(B)_"op"^2=O_eta (log n slash n)$ except with probability $exp(-Omega_eta (n log n))$. The polynomial upper bound on $W$ makes the contribution of this exception $o(1 slash n)$ even to the conditional mean. On the remaining tables $norm(B)_"op"<=1/2$ for large $n$ and $abs(B_(i j))<=1 slash (eta n)$.

Apply McCullagh’s formula #cited("McC")[p. 4 of the preprint], in the uniform form proved by Divoux and Wang #cited("DW")[Proposition 3.1], to the doubly stochastic matrix $M slash (n r)$. It gives
$ W=(1+o(1)) det(I-B^top B)^(-1 slash 2). $
The eigenvalues of $B^top B$ sum to $p slash r$ and have maximum $O_eta (log n slash n)$. Hence $-1/2 log det(I-B^top B)=p slash (2r)+O_eta (log n slash n)$. Both means of $W$ are therefore $(1+o(1))e^(p slash (2r))$, so the ratio tends to one. Since $n B$ has bounded entries, the $O(1 slash n)$ relative error stated in the preprint #cited("Pou")[Theorem 1.1] gives a ratio $1+O_(eta,C)(log n slash n)$ by the same calculation.

The square equivalents in @match-rate and @square-factor and the bound in @fine-rate therefore carry over to loopless digraphs. Indeed, @main gives $pr(F)>=e^(-C n)$ for $D=k$ and $D>=k$ at fixed $k$. The intersections in Part 3 of @match-rate are also column-invariant and their stated asymptotics give the same lower bound. The event of at least one link is also column-invariant and has probability at least $c_eta n^2 slash b$ by @link-count. Applying the comparison to this event and to singularity gives the conditional bound in @fine-rate for loopless digraphs as well.

For singularity the companion _Forbidding loops in a dense regular digraph_, Corollary 1.2, gives the sharper multiplier $1+O_eta (n^(-3 slash 2))$. At the other end of the range, for rank two at half density it gives $sqrt(pi n slash (2e))$ to relative error $o(1)$. The proof of @main is independent of these refinements.

= The leading factor at fixed deficiency <matching>

Return to unrestricted diagonals and fixed $k$. Do pairs of rows account for $pr(D>=k)$ to relative error $o(1)$? Write $b=binom(n,p n)$. Call two rows _linked_ if they are equal or, at $p=1 slash 2$, complementary. A matching of $k$ links uses $2k$ distinct rows.

The falling factorial $(m)_(2k)$ counts ordered choices of the rows. Dividing by $2^k k!$ forgets the order of the pairs and the order within each pair. Giving each link its asymptotic probability from @pairs suggests the expression
$ A_k=frac((m)_(2k),2^k k! b^k)
  (exp(-n slash m)+bold(1)[p=1 slash 2] exp(n slash m))^k. $
When $m slash n$ is bounded below, the probability of at least one such matching of rows is indeed asymptotic to $A_k$. This follows from the enumeration of Canfield, Greenhill and McKay #cited("CGM")[Theorem 1] via @few and the calculation in @link-count. It remains to control rank loss without a matching. The $o(n)$ error in the exponent of @main could hide even the polynomial factor counting matchings.

For $m<n$ the excess of columns over rows supplies the saving. For a square with $k>=2$ we can instead change two rows while keeping one relation. We describe precisely the part of the singularity problem that this leaves open.

For squares put $Z=X-p bold(1) bold(1)^top$. Let $F_1$ mean that some minor of order $n-2$ of $Z$ vanishes. We also use a weaker condition at $D=1$. Fix $0<tau<eta(1-eta)$ so small that $H(tau)+tau log 2<H(eta)$. Let $S_tau$ mean that the row or column space of $Z$ contains a nonzero vector in ${-1,0,1}^n$ supported on at most $tau n$ positions.

#theorem[
  Fix $k>=1$ and $lambda,eta>0$. Let $n arrow.r infinity$, $lambda n<=m<=n$ and $eta<=p<=1-eta$.
  + If $m<n$, then $pr(D>=k) tilde.op pr(D=k) tilde.op A_k$.
  + If $m=n$ and $k>=2$, then $pr(D>=k) tilde.op pr(D=k) tilde.op 2 A_k$.
  + If $m=n$ and $k=1$, then for either $E=F_1$ or $E=S_tau$,
    $ pr(D>=1,E) tilde.op pr(D=1,E) tilde.op 2 A_1. $
  In each event above a matching of $k$ row links occurs with conditional probability tending to one in rectangles. In squares the same holds for a matching on either side.
] <match-rate>

The gap $n-m$ in Part 1 may stay bounded. Complementary rows require exactly half density, however close $p$ comes to one half.

*Why two conditions in Part 3?* At $D=1$ the centered rank is $n-2$. A minor of this order vanishes exactly when the selected rows or the selected columns are dependent as full vectors, since bases on both sides have invertible intersection. Thus $F_1$ means that some nonzero vector in a centered kernel vanishes at two positions. Each kernel is spanned by the constants and the corresponding null vector of $X$, so this is a repeated coordinate in one of the two null vectors.

Equivalently $e_i-e_j$ belongs to the corresponding centered column or row space for some $i!=j$. Thus $F_1$ implies $S_tau$ for large $n$ at $D=1$. The larger event also detects equal sums on disjoint sets of equal size in a null vector, using at most $tau n$ coordinates in all. In the range specified in @limits, @square-window handles the remaining tables by fixing all but three rows.

== A strict saving outside the link patterns <spare>
One estimate will serve twice. Fix a single normalized relation and allow more targets when there are fewer rows. At each intermediate precision $g$ the crude counts cancel the cost of the equations,
$ underbrace(g^(M-2),"arrays") dot underbrace(n g^(n-M+1),"target lists") dot underbrace(g^(1-n),"equations")=n. $
Only at the last precision do we need the actual count of allowed pairs.

#lemma(number: "B")[
  Let $M<=n=O(M)$ with $M arrow.r infinity$. Under $pr_p$ require row sums $p n$ and prescribed column sums $p M+o(M)$ uniformly. Fix $0<delta<1/2$ and put $G_*=2^floor((1-delta) M H slash log 2)$. For each power of two $g<=G_*$ prescribe a collection of pairs consisting of an array modulo $g$ and a target list of length $n$ modulo $g$, with at most $n g^(n-M+1)$ lists per array. All collections are fixed before drawing the table.

  Suppose the final collection contains at most $N_*$ pairs. The probability of these margins and a vector $v in cal(O)^M$ with two designated entries $0,1$, each parity occurring more than $floor(M^(1 slash 4))$ times and $(v,X^top v)$ in the prescribed collection modulo each $g$ is at most
  $ B(M) e^(o(n)) (N_* G_*^(1-n)+e^(-omega(n))). $
] <single-count>
#proof[
  Use @one to @raising at height $M$, with one relation, no removed rows and scales $rho'=1+log M$, $L'=floor((log_2 M) slash 16)$. The two pivots are the only fixed entries when we count exceptional arrays. A uniform layout is suitable with probability at least half for any one witness by the argument after @equations. In $I_1$ the deviation from the mean is at most $2 floor(xi M)+2+o(M)<4 xi M$ by the required column sum. Thus @atom still applies. The proof of @initial gives separation at least $c_xi M^(1 slash 4)4^(-L')$ and total error at most
  $ 2^(L'+1)e^(-c_xi M)+2^(L') exp(-c'_xi M^(1 slash 4)4^(-L'))<M^(-10). $
  For any separated good array and any target list, @inversion gives
  $ g^(-n) g integral_(bb(T)^M) (Psi(y)+2 M^(-10))^n dif y<=g^(1-n) B(M) e^(o(n)). $
  No equality of the targets or of the column sums was used here.

  Increase the precision as in @raising. At each intermediate precision use the cancellation above.
  If the first accepted bad array occurs at $2g$, count its possible predecessors at $g$. Their fraction among all $g^(M-2)$ arrays is at most $2^(M-2) exp(-D_0 M rho')$ by @most at $2g$, with $D_0$ fixed sufficiently large. If the next lift loses separation, the digit count after @tests with $r=1$ bounds the fraction of possible last arrays by $exp(-xi M L' slash 4)$. In each case we charge equations at the last good precision. Both fractions are $exp(-omega(n))$. At $G_*$ use the $N_*$ pairs instead. This proves the estimate, since the layout costs a factor two and the precisions and pivot positions have only polynomially many choices.
]

In the following lemma links may share rows. We count the overlaps in @link-count.
#lemma[
  Under the assumptions of @match-rate, outside an event of probability at most $exp(-k n H-c n)$ for some $c=c(k,lambda,eta,tau)>0$, the following hold.
  + For $m<n$ every table with $D>=k$ has a forest of $k$ row links.
  + For $m=n$ every table with $D=k$ has a forest of $k$ row links or of $k$ column links, with the additional assumption $S_tau$ when $k=1$.
] <local-gain>
#proof[
  Use the first range of @relations, with $W=O_k (m^(1 slash 4))$ and $rho=k+log m$. There are two obstacles. First we need a strict saving on relations with large support. Then we must show that the remaining parity relations lift to real relations on the same small set of rows. A relation _local to_ $U$ is supported there and has constant image under $X^top$. Its image is determined by the row sums. Subtracting one column from the others and using rational rank shows that the dimension of this space is the same over the reals and the rationals.

  *Which tables will we count first?* Take all rectangles with $m<n$. In a square with $D=k$, apply @relations on each side. If $k_1>=1$ on either side, put that side first by transposing if needed and include this square in the count. We return to the squares with $k_1=0$ on both sides after classifying the local relations.

  *If $r>0$ in @relations.* Recall $r+k_1=k$. Cases 1 and 3 of @raising cost $exp(-omega(n))$. Use $rho,L arrow.r infinity$, $m>=lambda n$ and the bound before the last simplification in Case 1, with its factor $e^(-D_0 m rho)$. In Case 2 the coefficient of $n H$ in the cost is at least
  $ k_1+(1-delta-o(1)) frac(m(n-m+k),n)-o(1). $
  The fraction is $k+(n-m)(m-k) slash n$. For $m<n$ it is at least $k+lambda slash 2$ for large $n$. For $m=n$ we have the extra $k_1>=1$. Choose the fixed $delta$ small enough for a strict gain over $k$, and use $H>=H(eta)>0$. The $e^(o(n))$ choices in @witness preserve any fixed exponential gain.

  *If $r=0$.* All $k$ parity relations lie on a set $U$ of size $s<=k W$. They need not lift on their original support. We show that, outside the stated error, $U$ also supports at least $k$ independent real relations.

  Fix the short data of @relations and draw the rows in $U$ under the independent law. Their required event, including their row sums, has probability at most $e^(-k n H)$ by @short. Condition on those rows. Take the rational span of these rows and $bold(1)$, and let $T$ be its intersection with $cal(O)^n$. By the coordinate choice in @relations its reduction modulo $g=2^t$ has at most $g^(s+1)$ elements.

  If there are fewer than $k$ independent local relations, projection of the full constant-image space onto the $M=m-s$ outside rows has dimension at least two and contains the constants. By the same coordinate choice this projection has a vector $v in cal(O)^M$ nonconstant modulo two. Writing $X'$ for the outside table, we have
  $ (X')^top v in T. $
  Indeed a lift of $v$ in the full space gives membership in the rational span, and the displayed vector has entries in $cal(O)$. The lift itself may have even denominators on the omitted rows.

  If either parity of $v$ occurs at most $W$ times, subtract a constant if necessary to use the smaller nonempty support. The sum of those rows modulo two belongs to the reduction of $T$. There are at most $2^(s+1)$ possible targets and $e^(o(n))$ supports. For a fixed target and support one row is determined by the others in the support. Its prescribed weight costs $e^(-n H)$. Expose the support and apply @cost to the remaining table with its prescribed margins. Since $s+W=O(m^(1 slash 4))$, @shift and division by the probability of regularity give a saving of $e^(-n H+o(n))$ beyond the initial cost.

  Otherwise normalize $v$ to have values zero and one at two positions of opposite parity. Translation and division by an odd unit keep $(X')^top v in T$. Both parities occur more than $W>=floor(M^(1 slash 4))$ times. The remaining column sums are $p M+O(s)$ with $s=o(M)$.

  *First use of @single-count.* At precision $g$, the sum of the targets is fixed by the row sums. Summation on the reduction of $T$ has image of size at least $g slash n$ since $T$ contains the constants. Thus the $g^(s+1)$ bound leaves at most $n g^s$ lists per array, within the allowance since $s=m-M$. At the final precision,
  $ N_* G_*^(1-n)<=G_*^(M-2) dot n G_*^s dot G_*^(1-n)=n G_*^(-(n-m+1)). $
  This saves an exponential factor since $n-m+1>=1$ and $M$ is comparable to $n$. Multiply by the initial probability on $U$, divide by $pr_p (cal(R))$ and use @shift. Thus a shortage of real relations on $U$ costs an extra exponential factor.

  *Classifying the local relations.* Center the entries by subtracting $p$. A constant-image relation is now a zero relation, since each centered row sums to zero. The span of the centered column restrictions to $U$ has codimension at least $k$. It has at most $(1+2^s)^s=e^(o(n))$ choices by recording a basis from among all possible restrictions. Choose $k$ independent equations vanishing on it and solve for $k$ pivot bits as affine functions of the remaining bits in a column.

  If one function uses two or more inputs, then in each column under the independent law it fails to give a binary value with probability at least $eta^2$. Fixing all but two inputs gives at least three distinct values, and every choice of those two inputs has probability at least $eta^2$. Thus the event costs at most $(1-eta^2)^n$ on the free rows. The prescribed pivot rows with the right weights cost at most $e^(-k n H)$ additionally. Apply @cost to the remaining rows and @shift as before.

  A constant output cannot give the required weight. A function of one input must copy or complement it, since both values occur in both rows. A complement requires $p=1 slash 2$. Each pivot is linked to one free row, giving a forest with $k$ edges.

  *What remains for squares.* So far we have used neither $S_tau$ nor a condition on minors. Outside the stated error, a square with $D=k$ and no such forest has $k_1=0$ on both sides. Every primitive integer constant-image relation with a zero entry then has both parities more than $W$ times. Otherwise its reduction or the complementary word would be short in the full space used in @relations. This conclusion includes $k=1$.

  For $k>=2$ choose the auxiliary $tau$ in terms of $eta$ alone. We count possible relations, then show that each remaining table produces many more tables with such a relation.

  *Second use of @single-count.* Write $R_k$ for the event that a regular square has a primitive integer left relation with at least $k$ zero entries and both parities occurring more than $W$ times. Its deficiency need not be $k$. Take $M=n$, mark $k$ zeros, and normalize by an odd coordinate. At every precision the row sums permit at most $n$ constant targets. At the final precision all $k$ zeros and the unit leave $G_*^(n-k-1)$ arrays for fixed positions, so
  $ N_* G_*^(1-n)<=n G_*^(-k). $
  Sum over the polynomially many choices of positions and divide by $pr_p (cal(R))=B(n)e^(o(n))$. This gives
  $ pr(R_k)<=exp(-(1-delta) k n H+o(n)). $
  The same estimate holds on the right. Each remaining original has such a relation for _any_ choice of the $k$ zeros, since the kernel of $Z^top$ has dimension $k+1$. Take a nonzero rational solution and clear denominators and common factors.

  *Excluding sparse vectors.* Suppose a nonzero vector $w in {-1,0,1}^n$ of support at most $tau n$ lies in the column space of $Z$. Choose the $k$ zeros outside this support. The resulting left relation is orthogonal to $w$. Since $w$ sums to zero, at least two entries are nonzero. Even after fixing the unit, the equation with $w$ determines one more entry modulo $g$.

  Thus at the final precision we have at most $G_*^(n-k-2)$ arrays per $w$. The number of possible $w$ is at most $exp(n(H(tau)+tau log 2)+o(n))$. Since $H(tau)+tau log 2<H(eta)<=H$, choose $delta$ so small that $(1-(k+1)delta)H(eta)>H(tau)+tau log 2$. This gives a strict saving. Earlier stops still cost $exp(-omega(n))$. Transposition treats the row space. This already proves the required assertion for $k=1$ on the stated event.

  *Changing two rows.* Suppose $k>=2$ and neither space contains such a sparse vector. Some row pair $i,j$ has at least $eta(1-eta)n$ columns of type $10$ and equally many of type $01$. Indeed the average number of columns of type $10$ over ordered pairs is $p q n^2 slash (n-1)$. In this pair choose $a=floor(tau n slash 4)$ disjoint pairs of columns of opposite type. Switching any subset gives $2^a$ different regular squares. Every one retains the same relation with $k$ zeros, since we can take two of the zeros at $i,j$. The two unchanged zero coefficients are the reason for requiring $k>=2$.

  Given the changed square and the row pair, the original is unique. Otherwise two originals would differ by $(e_i-e_j)w^top$ for some nonzero ternary vector $w$ supported on at most $4a$ positions. But $e_i-e_j$ is outside the original centered column space and $w$ is outside its row space. By the rank-one criterion in @switch the centered rank would increase, while both originals have centered rank $n-k-1$.

  Thus the number of originals times $2^a$ is at most $n^2$ times the number of squares in $R_k$. Dividing by the total number of regular squares bounds the probability of the originals by
  $ n^2 2^(-a) pr(R_k)<=n^2 2^(-a) exp(-(1-delta)k n H+o(n)). $
  Take $delta$ small enough that $delta k<tau slash 8$ as well as satisfying the earlier requirements. This yields the strict exponential saving.
]

== Summing the links <link-count>

#proof(of: [@match-rate])[
  Any forest of $k$ links gives $k$ independent relations between centered rows, by removing leaves one at a time. The all-ones relation is independent of them when $m>2k$, so $D>=k$. In a square, one link alone gives a dependence of two centered rows and hence $F_1$ for large $n$. At $D=1$ this also implies $S_tau$.

  *Discarding overlaps.* Describe a forest by its partition into components, including singletons, and the signs of the vertices relative to one representative per component. The proof of @few works for any fixed number of prescribed rows and its ratio is bounded for $m>=lambda n$. A partition into $m-k$ components prescribes $k$ rows given the others. It therefore costs $O(b^(-k))$ by comparison with independent uniform rows of weight $p n$.

  There are at most $2k$ nonsingleton indices and at most $2k-1$ outside matchings. Thus the latter contribute $O(m^(2k-1) b^(-k))$. Two different signed partitions of this size either conflict or force at least $k+1$ links in a forest. Indeed the union joins two components unless the partitions coincide, and then compatible signs must agree. Summed over all pairs their intersections contribute $O(m^(4k)b^(-k-1))$.

  *Counting matchings.* For a fixed matching with $a$ equal pairs the probability under independent uniform rows of weight $p n$ is $b^(-k)$. Given the links, one representative from each pair is still independent and uniform. In @few with $s=2k$ each equal pair contributes twice its centered representative to the vector $(u_j-p s)_j$. Each complementary pair contributes zero. The centered representatives have squared norm $n sigma^2$ and pairwise inner products $o(n)$ in probability, since the overlap of independent rows is hypergeometric with variance $O(n)$. By boundedness the conditional mean of the ratio in @few is
  $ (1+o(1)) exp((k-2a)n slash m). $
  Sum over the $(m)_(2k) slash (2^k k!)$ matchings and all allowed signs. The probability of their union is $(1+o(1))A_k$ by the intersection estimate. Together with @local-gain this proves the first assertion for the tail.

  *Both sides in a square.* The same union on the column side has the same probability. To bound intersections fix a signed row partition and a signed column partition as above. Expose the corner on the nonsingleton indices, at most $2k$ on either side. In the remaining row strip, each of the $k$ rows determined by its representative needs $p n+O(k)$ ones. Under the independent law it costs at most $e^(-n H+O_eta (k))$. The column strip is disjoint and costs the same per prescribed column. By @cost on the remaining table, transposing if needed, the cost of its margins divided by the probability of regularity is at most $e^(o(n))$. Removing a fixed number of rows and columns changes the logarithm of the normalizing factor by $O(log n)$. Thus even after summing over all partitions the intersection costs at most $e^(-2k n H+o(n))$. This counts the union on both sides. The second part of @local-gain bounds the remaining contribution with $D=k$, restricted to $S_tau$ when $k=1$.

  Finally @goal at $k+1$ with $delta<1 slash (k+1)$ gives $pr(D>=k+1)=o(A_k)$ in both shapes. This permits passage between the tail and exact deficiency in all three parts, also after intersection with either event in Part 3.
]

*Checking the factor at small sizes.* Count each table once for each matching of two links that it contains. Dividing by the number of tables gives the expected number of matchings. Its ratio to $A_2$ at half density is 1.7492, 1.2852, 1.1570, 1.1014 and 1.0718 for $m=6,8,10,12,14$ and $n=m+2$, respectively. The comparison concerns the sum in the proof. A table can contribute several matchings, so these numbers give no direct estimate of the probability of deficiency two.

== Squares outside the minor condition <exceptional-square>

Could regularity alone force the vanishing minor in Part 3 of @match-rate? Even for arbitrarily large squares the answer is no.

#proposition[
  For every integer $s>=0$ there is a regular square of density $3 slash 7$ and order $14(7s+1)$ with $D=1$ in which every minor of order $n-2$ of $Z$ is nonzero.
] <square-family>
#proof[
  We join copies of a small table so that the null vectors on successive copies differ by a factor of $-2$. Start with the following matrix $B$ of order 14. Read each line across as two consecutive rows.
  #align(center)[
    #raw("11100000000111    10001001110100\n10100010011010    00010111101000\n01001110001001    00011101100010\n00111010000101    01010100011100\n01010100110001    01100001110010\n00111001001001    11000011000011\n10100100010110    10001010101100", block: true)
  ]
  Both line sums are six. Put $y=(-13,-11,dots,11,13)^top$. Direct multiplication gives $B y=B^top y=0$. Deleting row and column 8 gives determinant $-3$ by elimination. Thus $y$ spans each kernel.

  *Separate copies.* Put $t=7s+1$. Let $Q$ be the $t times t$ matrix with a one in position $(i,j)$ when $j-i$ modulo $t$ lies in $2,dots,3s+1$, and zero elsewhere. Form $M$ with $t$ diagonal copies of $B$, blocks of ones wherever $Q$ has a one and zeros elsewhere. Each line sum is $6+14 dot 3s=6t$. On block constants $M$ acts by $6I+14Q$, invertible by reduction modulo seven. On vectors of sum zero within each block it acts by the separate copies of $B$. Thus the matrix $Y$ whose columns are the $t$ disjoint copies of $y$ gives a basis for each kernel of $M$.

  *Joining the copies.* For $1<=i<t$ let $u_i$ be the indicator of rows $1,2$ in block $i$ minus that of rows $8,13$ in block $i+1$. Define $v_i$ likewise using columns $1,12$ and $6,10$ respectively. With these columns form $U,V$ and put
  $ X=M-U V^top. $
  Each subtraction of $u_i v_i^top$ clears two all-one squares of order two in the diagonal blocks and fills the two opposite all-zero squares. These changes are disjoint and preserve both margins.

  The successive nonzero entries in each column of $Y^top U$ are $-24,-12$, and in $Y^top V$ they are $-4,-2$, at positions $i,i+1$. Both matrices are injective. If $X z=0$, multiplying by $Y^top$ gives $Y^top U V^top z=0$, so $V^top z=0$ and $z=Y a$ for some $a$. Conversely such a vector is in the kernel exactly when $a_(i+1)=-2a_i$. Transposition gives the same rule on the left. Both kernels therefore have dimension one. Within a block the coordinates are distinct, and across blocks they have different powers of two dividing them when $a_1=1$. The criterion after @match-rate gives the claim.
]

The two conditions in Part 3 genuinely differ, even at $p=3/7$ where @square-factor gives the unrestricted equivalent. In the first block $y_1+y_4=y_2+y_3$, so these tables satisfy $S_tau$ for all sufficiently large orders, although they miss $F_1$. The nonzero null vectors have distinct coordinates, so there is no link. By @local-gain such tables together with all other examples in $S_tau$ at $D=1$ without a link have exponentially smaller probability than $A_1$.

#pagebreak(weak: true)

== Singularity at all dense degrees <all-dense>

How rare can links be among singular squares? Their conditional probability is at least $c_eta n^(-14)$ by @link-count and the following bound. The further estimate in @fine raises this to $c_eta n^(-0.424)$. This includes densities such as $p=1 slash 10$, where the three-row count in @square-window gives no improvement over @main.

#theorem[
  Fix $eta in (0,1 slash 2]$. Let $m=n$, $eta<=p<=1-eta$ and $b=binom(n,p n)$. With unrestricted diagonal, for constants $c_eta,C_eta>0$ and all sufficiently large $n$,
  $ frac(c_eta n^2,b) <= pr(D=1) <= pr(D>=1) <= frac(C_eta n^16,b). $
] <poly-rate>

Part 3 of @match-rate gives the lower bound. For the upper bound and for the leading term we use the same count of one relation (@single-count) in two ways.

+ *To bound all singularities*, go to @polynomial. The modulus in @single-count falls short of $b$ by an exponential factor. Estimating two powers of a Fourier transform lets us reach a modulus of order $b slash n^16$. This proves the upper bound here and hence @digraphs by @diagonal. For the sharper bound @fine-rate continue from @polynomial to @fine.
+ *To identify the cause*, it remains by @link-count to bound singularity without any link. In @square-window we use @single-count to restrict the possible completions of three rows. When $3p(1-p)log 3-H(p)$ is bounded below by a positive constant, the proof of the equivalent ends at @square-divisors. For the endpoints and the band beyond them, @square-finish first counts using an ordinary triple. In @outer-band we use the polynomial argument and count from the column side when all the selected row triples have large common divisors.

#show: appendices

= The leading factor for squares in a density interval <square-window>
#let gcd = math.op("gcd")
#let diam = math.op("diam")

Put $s=p(1-p)$, $mu=3s log 3$, $l=log n$ and $R=sqrt(n l)$. The diagonal is unrestricted. A link may be on either side.

#theorem[
  Fix $eta>0$. There are $C,c>0$ depending only on $eta$ such that for all large $n$ the following holds uniformly for $m=n$, $eta<=p<=1-eta$ and $0<t<3sqrt(2)$ with
  $ B_t=n^(3-t^2 slash 6) slash sqrt(l)>=C l. $
  Then
  #eq[$ pr(D>=1 " and no link")<=e^(-n H-c min(n,B_t))+exp(-n mu-t s (log 3) R-c R slash l). $] <outer-error>
  If $B_t>=C R$, we have the stronger bound
  #eq[$ pr(D>=1 " and no link")<=e^(-n H-c n)+exp(-n mu-t s (log 3) R-c R slash l). $] <square-error>
  In particular, if $H-mu<=t s (log 3) R slash n$, then
  $ pr(D>=1) tilde.op pr(D=1) tilde.op 2 A_1
    =frac(n(n-1),binom(n,p n))(e^(-1)+bold(1)[2p=1]e). $
  Given singularity, the probability of a link then tends to one.
] <square-factor>

The mean number of qualifying triples near $3sqrt(2)$ has order $B_t$ by @square-far. A sufficiently large multiple of $log n$ now suffices. Every fixed $t in (0,sqrt(15))$ qualifies for @square-error, as does $t=sqrt(15)-kappa log l slash l$ for fixed $kappa>3 slash sqrt(15)$. For fixed $sqrt(15)<=t<3sqrt(2)$ the saving $c B_t$ exceeds $n^a$ eventually for every $0<a<3-t^2 slash 6$. Under the condition on $H-mu$ both terms in @outer-error are $o(A_1)$ since $A_1=Theta_eta (n^(5 slash 2)e^(-n H))$. Also $pr(D>=2)=o(A_1)$ by @main. The equivalent and conditional assertion follow since the links force singularity and their union has probability $(1+o(1))2 A_1$ by @link-count.

*Where are the endpoints?* For $x=abs(2p-1)$,
$ H slash s=4 sum_(j>=1) frac(1+x^2+dots+x^(2j-2),2j(2j-1)). $
Indeed integrate the series for $log((1+x)/(1-x))$ and use $H=0$ at $x=1$. This ratio increases strictly from $4 log 2$ to infinity. At $p=1/6$, $12(mu-H)=log(5^10 slash (2^12 dot 3^7))>0$. Thus $mu>=H$ exactly on $[p_*,1-p_*]$, with $0<p_*<1/6$. At any fixed density outside this interval the second term in @outer-error exceeds the entire probability on the scale of @main. The leading factor there remains open.

In degrees one may extend $[p_* n,(1-p_*) n]$ at each end by
$ C_* R (1-frac(log l,4l)-frac(K,l)), quad
  C_*=frac(3sqrt(2)p_* (1-p_*) log 3,3(1-2p_*)log 3-log((1-p_*) slash p_*)) $
for a sufficiently large fixed $K$. Indeed
$ t=3sqrt(2)-frac(3 log l,2sqrt(2) l)-frac(K',l)
  quad ==> quad B_t=(1+o(1)) e^(sqrt(2) K') l. $
First choose $K'$ large and then $K>K' slash (3sqrt(2))$. The denominator in $C_*$ is the derivative of $mu-H$ at $p_*$, positive by the series. The slack of order $R slash l$ in degrees absorbs the Taylor error $O(R^2 slash n)=O(l)$. Use symmetry at the other end.

*What remains from @matching?* Write $cal(E)={D=1 " and " F_1^c}$. Call a probability at most $e^(-n H-c n)$ for some fixed $c>0$ _negligible_. A link forces $F_1$, and at $D=1$ the event $F_1$ implies $S_tau$. Thus
$ 0<=pr(D>=1 " and no link")-pr(cal(E))
  <=pr(D>=2)+pr(D=1,S_tau " and no link"). $
The right side is negligible by @main and @local-gain. Below, discarding an exception on $cal(E)$ means bounding its _intersection_ with $cal(E)$ in the original regular law. We never divide by $pr(cal(E))$. Polynomial unions of these exceptions remain negligible after decreasing $c$.

*Why three rows?* Fix a triple $J$ and expose the other rows, its _exterior_. The column sums determine how many columns need one or two ones on $J$. Each such mixed column allows three choices. With $w_J$ mixed columns this gives $3^(w_J)$ fillings before imposing row sums. The product frequency of mixed columns is $1-p^3-(1-p)^3=3s$, giving exponent $mu$ per column. Two rows with $N$ disagreements have $binom(N,N slash 2)$ fillings as in Liang, Yu and Yu #cited("LYY")[proof of Lemma 2.1, pp. 5–6]. Typically $N=(2s+o(1))n$ by @few and concentration of the overlap for independent rows, giving exponent $2s log 2<H$.

We adapt the method of _What makes a dense random regular digraph singular?_, whose Appendix A gives $t<2sqrt(2)$. We include the proofs here.

+ *Counting completions.* In @square-plane the possible right null lines lie in a plane. Their angular separation leads to @refill-bound. Under @triple-gap the surviving fraction is at most $e^(O(sqrt(n))) g 3^(-w_J)$ for each fixed greatest common divisor $g$ of the left coefficient differences on $J$. Outside a negligible event most third positions give $log g=o(n)$ by @square-energy and @square-divisors. This suffices if $mu-H>=nu$ for fixed $nu>0$.
+ *Reaching the endpoints.* We seek $w_J$ above $3s n$ by order $R$. To allow larger divisors in this search, @triple-charge offsets the factor $g$ by a congruence visible in the exterior. The estimates for real phases in @square-spread supply the coefficient gap in @triple-gap and keep the short descriptions in @square-energy from giving actual relations.
+ *Finding such a triple.* The failure bound $e^(-n^(1 slash 2+c))$ in @square-far is much larger than $A_1$. In @square-finish we apply the completion bound to a first triple whose exterior determines this failure. A passing exterior supplies a better triple. We then count afresh in the original law. This already proves @square-error for each fixed $t<2+sqrt(3)$. For larger $t$ we must handle good triples whose divisors are all large.
+ *A wider band.* The sample in @sample-lemma can occupy a fixed fraction of the table. This lets us find disjoint triples even when their expected number is logarithmic. The proof of @extended-energy covers every modulus up to a small exponential, so @intermediate-divisor forces every remaining large divisor to have a prime factor above that scale. Each prime can affect only boundedly many disjoint triples. A logarithmic number then suffices to identify the null line from the other side (@opposite-count).

== Three rows and a plane <square-plane>
On $cal(E)$ write $ker Z^top=op("span"){bold(1),a}$ with $a$ integral and $gcd{a_i-a_j:i,j<=n}=1$. Take a nonzero column of the adjugate of $X^top$, translate one entry to zero and divide by the common divisor. The differences are unique up to sign. All entries are distinct by the criterion after @match-rate. Define $b'$ on the right in the same way. Their diameters, the largest absolute differences, are at most $e^(2n log n)$ by Hadamard's inequality. Count separately with $X$ and $X^top$, each under the original uniform law. Every table has $diam(a)>=diam(b')$ in at least one orientation. Impose this inequality only on the completions we count.

*Lists of vectors.* For fixed $j$ and $epsilon>0$, prescribe at most $e^((j H-epsilon)n)$ lists of $j$ independent rational vectors of sum zero. On $cal(E)$ it is negligible that the column space of $Z$ contains a whole list. Indeed both parities of $a$ occur more than $floor(n^(1 slash 4))$ times outside a negligible event by “What remains for squares” in @local-gain. Translate and divide by an odd difference to fix entries $0,1$. The list's orthogonal space contains $a$ and the constants, so these two prescriptions are independent on it. Subtract one $cal(O)$-valued solution if there is one. By the coordinate choice in @relations the resulting homogeneous space of dimension $n-j-2$ allows at most $G_*^(n-j-2)$ reductions per list at the last precision of @single-count. Allow all arrays at earlier precisions. There are at most $n$ constant targets per array by the row sums. After excluding parity failures, @single-count and @cost give probability at most
$ e^(o(n))(e^((j H-epsilon)n) G_*^(-j-1)+e^(-omega(n))), $
including the choice of pivots. Take $(j+1)delta log 2<epsilon/2$. Transposition gives the row version.

In particular any fixed number $j$ of rows or columns has every pattern frequency within any fixed tolerance $gamma>0$ of its independent Bernoulli value, outside a negligible event on $cal(E)$. Indeed the centered vectors are independent by $F_1^c$, and at most $2^(j+1)e^((j H-2gamma^2)n)$ lists of weight-$p n$ vectors fail this test by Hoeffding's inequality under $pr_p$. Apply the list bound after centering. It excludes atypical independent lists in the space even if some of their vectors come from another table.

*Completions.* Fix an ordered triple $J=(i,j,k)$, its exterior and an integer $g>=1$. Put $beta=e^(-sqrt(n))$. Write $B_(J,g)$ for the event that $cal(E)$, the orientation inequality and the pattern tests for independent lists through length four (tolerance $eta^4/3$) hold, and
#eq[$ abs(a_i-a_j)>=frac(beta diam(a),2), quad
  gcd(abs(a_i-a_j),abs(a_i-a_k))=g. $] <triple-gap>
At most $O(n^2 g slash beta)$ completions give $B_(J,g)$, as we now show.

*Separation of the lines.* By $F_1^c$ the $n-3$ fixed centered rows are independent. Their orthogonal complement inside $bold(1)^perp$ is a plane containing every possible right null line of $X$. Take completions $X,Y$ with distinct lines making angle $theta$. Write $a_X,a_Y$ for their left representatives. On the right null line of $Y$ take the integral vector
$ z_Y=n b'_Y-(sum_i (b'_Y)_i)bold(1), quad norm(z_Y)_2<=n^(3 slash 2) diam(a_Y) $
by the orientation inequality. Write $r=X z_Y$. Only $r_i,r_j,r_k$ can be nonzero. Since $bold(1)^top r=a_X^top r=0$, writing $a=a_X$ gives
$ (a_i-a_k) r_k=-(a_i-a_j) r_j. $
Thus $r_k$ is divisible by $(a_i-a_j) slash g$, and $r_k=0$ would give $r=0$, contradicting distinctness. Projecting $z_Y$ off the null line of $X$ gives the other bound,
$ frac(beta diam(a_X),2 g)<=abs(r_k)<=sqrt(n) norm(z_Y)_2 abs(sin theta). $
Interchange $X,Y$ and multiply. The diameters cancel, giving $abs(sin theta)>=beta/(2n^2 g)$. Hence there are $O(n^2 g slash beta)$ lines counting angles modulo $pi$.

*One line.* At most six completions give the same line. Fix one as the original triple. Each replacement row after centering lies in the original centered row space, being orthogonal to the constants and the line. If it extended the three centered rows to an independent list, the pattern test would require $0001$, impossible by the column sums. Thus before centering the replacement is an affine function of the three bits. All eight patterns occur. The function maps $000$ to zero, $111$ to one and each singleton to zero or one. It selects one input, and the singleton patterns show each input is used once.

*Conditioning on the exterior.* Of the $3^(w_J)$ fillings, at least $3^(w_J) slash (n+1)^2$ are regular. Indeed there are at most $(n+1)^2$ row sum vectors since their total is fixed, and equal sums maximize the count by the balancing argument after @cost. Given the exterior, all regular fillings are equally likely. Divide the bound for $B_(J,g)$ by this lower bound and average over exteriors. For any event $U$ determined by the exterior and any $L$ this gives
#eq[$ pr(B_(J,g),w_J>=L,U)<=C n^4 e^sqrt(n) g 3^(-L) pr(U). $] <refill-bound>
We may impose further tests on the left. The factor $pr(U)$ uses only that $U$ is constant over the fillings. We always fix $J$ before conditioning and sum over the possible choices afterwards.

== Real coefficient differences <square-spread>

Put $l=log n$. We will use
$ L_0=rho_0 sqrt(n), quad alpha=rho_1 sqrt(n), quad N=rho_2 n $
with sufficiently small positive constants. In either orientation call a centered real unit vector _eligible_ if it is orthogonal to all but at most twenty columns. Besides the null vector itself, we will need small spaces of eligible directions. All assertions below on $cal(E)$ hold simultaneously outside negligible events.

*Operator norm.* We have $norm(Z)_"op"<=C sqrt(n)$ except with probability at most $e^(-3n)$ in the ordinary regular law. For fixed unit vectors $u,v$ and $t>0$, weight $pr_p$ by $exp(t u^top Z v)$. Its normalizer is at most $e^(C t^2)$ by Hoeffding. The bits remain independent, with probabilities bounded away from zero and one in cells with $abs(t u_i v_j)<=1$. There are at most $t^2$ other cells. Thus by Fourier inversion and @K the new probability of the margins is at most
$ e^(C t^2) integral exp(-c sum_(i,j) norm(y_i+w_j)^2) dif y dif w
  <= e^(C t^2+O_eta (n)) n^(-n). $
Indeed integrate half the exponent in each $w_j$ by Hölder. At a best shift for $y$ choose an index with squared distance to zero at most the mean. The squared distances of the other phases from this one sum to at most four times the minimum. The remaining half thus integrates in the $n-1$ differences at cost at most $n(C slash sqrt(n))^(n-1)$. Divide by @cost and take $t=sqrt(n)$. Markov at a sufficiently large multiple of $sqrt(n)$ absorbs two $1 slash 4$-nets of sizes at most $9^n$ by volume, proving the claim by approximation. Taking $t=sqrt(n l)$ instead gives $norm(Z)_"op"=O_eta (sqrt(n l))$ except with probability $exp(-Omega_eta (n l))$, as used in @diagonal.

*Few coordinates.* Write $P$ for orthogonal projection off the constants. Fix a large integer $k$, then small constants $gamma,rho_0$ in that order. Exclude $norm(z-P x)_2<=3gamma$ for eligible $z$ and $x$ supported on at most $20 L_0^2$ coordinates. The norm of $x$ lies between $1-3gamma$ and two since projection subtracts at most $sqrt(20) rho_0 norm(x)_2$ in norm. Round in a Euclidean $gamma$-net of that ball on each such support. For any fixed $epsilon>0$ the total is at most $e^(epsilon n)$ by volume if $rho_0$ is small enough. A resulting point $y$ has $norm(y)_2>=1-4gamma$ and $norm(Z^top y)_2<=C' gamma sqrt(n)$ off the omissions. Its tail after the $k$ largest magnitudes has norm at least $c_eta>0$. Otherwise the first $k$ terms alone have image of norm $Omega_eta (sqrt(n))$, too large to cancel by the operator bound. Indeed by the pattern test in @square-plane we may require off-diagonal inner products of centered rows to have magnitude at most $s n slash (2k)$. Deleting twenty columns changes each inner product by at most twenty.

For fixed $y$ the chance under $pr_p$ that one centered column gives an inner product of magnitude at most $r=2 C' gamma$ is at most $C_eta slash sqrt(k)$. Put $w_i=min(1,y_i^2/(4r^2))$ and $W=sum_i w_i>=k$, by the tail estimate if fewer than $k$ entries reach $2r$, for small enough $gamma$. The squared sinc function $f(x)=(sin(pi x) slash (pi x))^2$ is bounded below on $[-1/2,1/2]$ and has Fourier transform $(1-abs(t))_+$. Thus the chance is at most
$ C integral_(-1)^1 product_i K(t y_i slash (2r)) dif t<=C_eta slash sqrt(W). $
Use Hölder with exponents $W slash w_i$ on nonzero coordinates. Put $b=abs(y_i) slash (2r)$. For $0<b<=1$, @K bounds the powered integrand by $exp(-kappa W norm(b t)^2 slash b^2)$. After substitution the interval $[-b,b]$ meets at most three Gaussian pieces, giving $O_eta (1 slash sqrt(W))$ for the integral. For $b>=1$ use periodicity. At least $3n/4-20$ columns must pass. Sum over subsets of $floor(2n slash 3)$ passing columns. Take $k$ large enough to make $2^n (C_eta slash sqrt(k))^floor(2n slash 3)<=e^(-3n)$. Only entries on the support have been tested. Use the untested columns on its $h<=20 rho_0^2 n$ rows to enforce their sums, at cost at most $(C_eta slash sqrt(n))^h$ by Stirling at a mode. The remaining margins and conditioning give $B(n-h)e^(o(n)) slash B(n)$ by @cost. Multiplying this by the row sum cost gives $e^(O_eta (h)+o(n))$ by the identity in @shift. Take $epsilon<1 slash 4$ and $rho_0$ small.

*Real phases.* For a fixed centered unit vector $y$ put
$ D_y (t)=min_u sum_i norm(t y_i+u)^2, quad
 cal(T)_Q=Q^(-1) integral_(-2Q)^(2Q) e^(-c_eta D_y (t)) dif t. $
For $0<r<=1$ and $Q=1 slash r$ the regular law satisfies, with the norm on any $n-20$ specified positions,
#eq[$ pr(norm(X^top y)_2<=sqrt(n) r)<=e^(O_eta (n)) Q cal(T)_Q^(n-20). $] <real-margin>
Indeed $f(x)+f(x-1/2)>=c/(1+x^2)$. The product of these tests on the retained coordinates of $X^top y slash r$ is at least $e^(-O(n))$ on the event by arithmetic-geometric means. Invert them together with the margins. Ignore the omitted columns by bounding their factors by one. For row phases $w$ the per-column bound is
$ C Q^(-1) integral_(-Q)^Q integral_bb(T) exp(-kappa sum_i norm(w_i+u+t y_i)^2) dif u dif t. $
Split the exponent into three equal parts. The first factor costs $C_eta slash sqrt(n)$ in $u$ by Hölder. For fixed $w$ choose $t_*,u_*$ minimizing the squared distance sum $S(t,u)$ in the integrand. Then $D_y (t-t_*)<=4S(t,u)$ by subtraction. Since $abs(t-t_*)<=2Q$, integrating the second factor in $dif t slash Q$ costs at most $cal(T)_Q$ with $c_eta=kappa/12$. For the last factor after taking the power $n-20$, round $t_*$ to mesh $n^(-1/2)$. The squared distance sum at most doubles plus $2 slash n$. Sum over $O(Q sqrt(n))$ grid points and the choice of an index with squared distance at most the mean at the best shift. Squared distances from this index sum to at most four times the minimum sum. Integrating the $n-1$ independent phase differences gives $(C_eta slash sqrt(n))^(n-1)$. Divide by $pr_p (cal(R))$ to get @real-margin.

*Simultaneous approximation.* Let $d(y)$ be the infimum of $t>0$ with $sqrt(D_y (t))<=min(gamma t,alpha)$. It is positive since $D_y (t)=t^2$ near zero. Every eligible $z$ satisfies
$ d(z)>e^(2N). $
Indeed $d(z)<L_0$ would give such a $t<=2 L_0$, a shift $abs(u)<=1/2$ and $w in bb(Z)^n$ with $norm(t z+u bold(1)-w)_2<=gamma t$. Then $w$ has at most $4(1+gamma)^2 t^2$ nonzeros and $P w slash t$ approximates $z$ within $gamma$, already excluded.

For $L<=d(z)<2L$ with $L=2^j L_0<=e^(2N)$ choose such a $t in [L,3L]$. Now $norm(w)_2<=C(L+sqrt(n))$, giving at most $(C(1+L slash sqrt(n)))^n$ integer choices by disjoint unit cubes and ball volume. The normalized projection of $w$ is within $O(alpha slash L)$ of $z$. For each $w$ admitting such approximations, before drawing $X$ take one centered unit vector $y$ with that approximation and $L<=d(y)<2L$. The operator bound gives $norm(X^top y)_2<=sqrt(n) r$ off the omissions with $r=C alpha slash L$. Since $2Q<L$, integration gives
$ cal(T)_Q<=C_eta slash (Q gamma)+4e^(-c_eta alpha^2)<=C_eta r slash gamma. $
Choose $rho_1$ small after $gamma,rho_0$, so $(1+L slash sqrt(n))r slash gamma$ is uniformly as small as needed. Then take $rho_2$ small compared with $rho_1^2$ for the second inequality. Multiplying @real-margin by the covering number and summing over $L$ and the omissions now costs at most $e^(-3n)$, even with an extra factor $O(Q)$ per scale by decreasing $rho_2$.

*Several directions.* We record a consequence for up to six orthonormal eligible vectors with common omissions. Write them as the columns of $Y$, with rows $Y_i$, and use $d$ for their number. For $M=sqrt(n)$ or $M$ in a fixed finite list of positive multiples of $n$ up to and including $N$, put $h_M=ceil(C n l slash M)$ for a sufficiently large fixed $C$. In dimension one we cannot have
#eq[$ abs(Y_i-Y_j)<=e^(-M) quad "on " h_M " disjoint pairs". $] <tiny-pairs>
For $M=N$, on any $h_N$ disjoint ordered triples $(i,j,k)$, the alternating products
#eq[$ (Y_i-Y_j) ∧ (Y_i-Y_k) " span " Lambda^2 bb(R)^d. $] <full-wedge>
Here $x ∧ y$ lists the two-row minors of $x,y$. In particular, for $d=2$ at most $h_N-1$ disjoint triples can have zero determinant.

To verify both assertions put $epsilon=e^(-M slash 2)$. Round all $d n$ entries to mesh $epsilon slash sqrt(n)$ in $[-1,1]$. For @tiny-pairs a pair allows only $O(1)$ values of the second rounded entry given the first. Failure of @full-wedge gives a skew matrix $B$ with largest absolute entry one such that $(Y_i-Y_j) B (Y_i-Y_k)^top=0$ on every triple. Round $B$ to mesh $epsilon$. The rounded forms are $O(epsilon)$ in absolute value. For each triple, in the box $[-2,2]^(3d)$, this restriction has volume $O(sqrt(epsilon))$ even with the implicit constant enlarged to cover whole grid cells. Indeed one coefficient on the last row is a linear form in the first two rows with a unit coefficient, up to rounding. Either its magnitude is below $sqrt(epsilon)$ or the last row is restricted to a slab of width $O(sqrt(epsilon))$. By disjointness the number of boxes to test in either case is at most
$ e^(O(n l)) epsilon^(-d n) (C sqrt(epsilon))^(h_M), $
including guesses of triples, pairs and $B$. In each box meeting the centered orthonormal frames with $d(y)>e^(2N)$ for every unit direction $y$ in their span take a fixed representative of that kind.

If the original exists the representative has image of Frobenius norm $O(sqrt(n) epsilon)$ under $X^top$ off the omissions. For one column the product of the $d$ sums of shifted squared sinc tests above, at scale $r=C_1 epsilon$, has expectation at most $(C_eta r slash gamma)^d$ under $pr_p$. Indeed the frequency box after scaling is $[-1 slash r,1 slash r]^d$. Along a unit direction use @K and $D_y (t)>=min(gamma^2 t^2,alpha^2)$ up to $sqrt(d) slash r<e^(2N)$. The Gaussian integral costs $O_eta (gamma^(-d))$ and the volume times $e^(-kappa alpha^2)$ is negligible. Multiply by $r^d$ from the change of variables. As in @real-margin the product over all tested columns is at least $e^(-O(n))$ on the event. Independence, division by $pr_p (cal(R))$ and the box count give
$ exp(O(n l)-h_M M slash 4)<=e^(-3n). $
In particular for the centered unit vector $z$ along $a$ every family of $h=h_(sqrt(n))$ disjoint pairs contains one with $abs(z_i-z_j)>beta$, implying @triple-gap with the actual common divisor.

*A common inner product.* We also need $d(z)>e^(2N)$ and @tiny-pairs for centered unit vectors $z$ with $X^top z=b bold(1)$ off at most twenty omissions. The common value $b$ need not vanish. Since the full image sums to zero and each omitted entry has magnitude at most $sqrt(n)$, we have $abs(b)<=20 sqrt(n) slash (n-20)$. Thus the sparse approximation argument still gives the required image bound off the omissions, since the extra $O(1)$ fits within $C' gamma sqrt(n)$ after slightly increasing $C'$.

For any fixed $b_*$ the bound @real-margin holds with $X^top y-b_* bold(1)$ in the test. Translating each squared sinc test only multiplies its Fourier transform by a phase. The same holds for the one-dimensional test in the proof of @tiny-pairs. In each covering argument round $b$ to $b_*$ on a grid of mesh $r$ in $[-1,1]$, with $r$ the test radius per coordinate at that scale. This adds at most $sqrt(n) r$ to the error in norm. Allow this constant in the choices above. The $O(1+1 slash r)$ choices per scale were allowed for in the simultaneous approximation argument, and their logarithm is $O(M+l)$ for @tiny-pairs.

For these common-value vectors even a sufficiently large *constant* number $r_"eq"$ of disjoint exactly equal pairs is impossible. For fixed pairs cover the unit ball of the subspace of the equalities, of dimension at most $n-r_"eq"$ before centering, at mesh $epsilon=e^(-N slash 2)$ with at most $(3 slash epsilon)^(n-r_"eq")$ balls. In each ball meeting the centered unit vectors with $d(y)>e^(2N)$ choose a representative from that set before drawing the table. At $r=C_1 epsilon$ the preceding integral bound gives $cal(T)_(1 slash r)<=C_eta r slash gamma$. Including the grid of common values, @real-margin and the net cost at most
$ exp(O_eta (n)) epsilon^(r_"eq"-22). $
The exponential constant is independent of $r_"eq"$. Choose $r_"eq"$ large, then sum over the polynomially many pairs and omissions. This argument uses the margins in @real-margin to save the logarithmic factor in $h_N$.

== A modular estimate for the null vector <square-energy>
Write $A=n slash l^60$ and $lambda_0=l^(-2)$. For residues $v=(v_i)$ modulo $g>=2$ put
$ E(z)=min_(u in bb(T)) sum_i norm(u+z v_i slash g)^2, quad
  T_g (v)=frac(1,g)sum_(z mod g) e^(-lambda_0 E(z)). $
Adding a common residue to the entries leaves these quantities unchanged. When $g<=e^(2A)$ we need $g T_g<=2$ to count tables with prescribed congruences. Above this range it suffices to bound $T_g$ itself, to test one column at a time. The choice of $lambda_0$ will allow us to isolate one Fourier term in @triple-charge.

#lemma[
  For the primitive representative $a$ on $cal(E)$, outside one negligible event the following holds simultaneously for every integer $g>=2$,
  #eq[$ T_g (a)<=max(2 slash g,e^(-2A)). $] <square-anti>
] <square-atom>

Put $T=sqrt(n) l^(7 slash 10)$. We prove the same bound for every nonconstant vector modulo a prime $g>e^T$ with constant inner product on all but at most six columns, also in the transposed table. Call these vectors admissible. We give the common argument, with no omissions when treating $a$ itself.

*Two preliminary bounds.* First, the probability under $pr_p$ of a specified inner product modulo $g$ of a column with $v$ is at most $T_g (v)$ by @K and Fourier inversion. For $n/2<=M<=n$ independent columns, imposing all their margins and a prescribed inner product on each costs at most
#eq[$ g n (C_eta slash sqrt(n))^(M+n-1) T_g (v)^M. $] <rough-margin>
Indeed for row phases $y$, put $D_z=min_u sum_i norm(y_i+u+z v_i slash g)^2$ and take $z_*$ minimizing $D_z$. Subtraction gives $E(z-z_*)<=4D_z$. As in @inversion we integrate the $M$th power of
$ frac(1,g)sum_z Psi(y+z v slash g). $
Split the exponential bound in @K into three equal factors. Integrating the first in the column phase costs $C_eta slash sqrt(n)$ by Hölder. The second averaged over $z$ costs at most $T_g (v)$ since $kappa/3>=4lambda_0$ eventually. The last gives $e^(-kappa D_(z_*)/3)$. After taking the power, sum over $z_*$ and an index whose squared phase at the minimizing shift is at most the mean. Squared distances from that phase sum to at most $4D_(z_*)$. Integrate the $n-1$ independent differences to obtain @rough-margin.

Second, fix the omitted columns, if any. Write $Y$ for the matrix with rows the transposed differences of the retained columns from a base among them. For each integer matrix $F$ with entries in ${-1,0,1}$ and $m_0=O(n slash l^40)$ columns, having an identity among its rows and a zero row, $Y F$ has full rational column rank. Otherwise some $F u$ with $u!=0$ is nonconstant in $ker Y$. Normalize $P F u$ to length one by scaling $u$, so $z=P F u$ has a common inner product on the retained columns. The last part of @square-spread therefore gives $d(z)>e^(2N)$. The identity and zero rows give $abs(u_i)<=2$. By dividing the unit $m_0$-cube into boxes of side $n^(-4)$ and comparing multiples of $u$ modulo one, some integer $1<=t<=n^(4 m_0)<e^N$ satisfies $max_i norm(t u_i)<=n^(-4)$. Hence $sqrt(D_z (t))<=sqrt(n)m_0 n^(-4)<gamma$, contradicting @square-spread.

Also for $a$ every residue modulo every prime misses at least $l^8$ positions. This holds for admissible vectors at their own prime too. For two use the parity bound. Otherwise a violation gives a nonzero constant-image relation modulo an odd prime $P$ on $h<=l^8$ rows by translation and nonconstancy. For bounded $h$ the zero and singleton patterns exclude this. In general some $h$ retained column differences from the base have nonzero determinant on these rows by the preceding rank test for coordinate vectors. It is divisible by $P$, so naming the support, prime, coefficients and target costs $e^(O(h^2 log n))$. For a fixed guess the independent cost per column is at most
$ frac(1,P)sum_(z mod P) K(z slash P)^h<=frac(1,P)+C_eta slash sqrt(h) $
by Fourier inversion, Hölder and @K. This is below $5/12$ above a fixed threshold for $h$. Apply the pattern test through that threshold, noting that each required pattern occurs on more than six columns. The cost bound above applies to at least $n-6$ columns. The remaining margins and conditioning cost at most $B(n-h)e^(o(n)) slash B(n)=e^(o(n))$, proving the claim.

#proof(of: [@square-atom])[
  Consider a table passing both preliminary tests. If @square-anti fails, choose one offending modulus and vector, also fixing a set of $b<=6$ omissions. Take $b=0$ for $a$. Write $v$ for its residues. Then $T_g (v)>e^(-2A)$ and $g T_g (v)>2$. We will encode its residues using a short list, then recover the possible moduli by exposing columns. This avoids summing a probability bound over all integers.

  Weight the frequencies proportionally to $e^(-lambda_0 E(z))$. Translate the chosen residues by an entry at position $b_0$ so the weighted mean of $(sum_i norm(z v_i slash g)^2) slash E(z)$ is at most four, with $0 slash 0=0$. Indeed averaging the anchor works by the triangle inequality at the minimizing shift. Write $T=T_g (v)$.

  *A short list.* Let $xi_i$ be independent differences of two independent Bernoulli bits of mean $1/4$. For a set $I$ put $S_I=sum_(i in I) xi_i v_i$ modulo $g$,
  $ P(I)=pr(S_I=0)=frac(1,g) sum_z product_(i in I)(1-3/4 sin^2(pi z v_i slash g)), quad
    E_I (z)=sum_(i in I) norm(z v_i slash g)^2. $
  Each product is at least $e^(-C E_I (z))$, since each factor is positive and differs from one by at most a constant times the squared distance. Starting with $I$ empty, call an unused position bad if adjoining it multiplies $P(I)$ by less than $13/16$. While more than $n slash l^40$ are bad, add one minimizing the weighted mean increase of $E_I slash E$. The sum of all available increases is at most four in mean. Through $ceil(20A)$ steps the mean ratio is $O(A l^40 slash n)=O(l^(-20))$. Hence frequencies of at least nine tenths of the weight have $E_I<=l^(-8) E$.

  Throughout these steps $P(I)>=c l T$. If at least a tenth of the weight satisfies this ratio bound and $E>l^4$, the products there gain a factor at least $e^(l^2 slash 2)$ over the weights before normalization. Otherwise the symmetric set $S$ satisfying the ratio bound and $E<=l^4$ contains zero and has size at least $0.8 g T>1$. For $j=floor(l)$ the sumset $j S$ has $E<=l^6$ and $E_I<=l^(-2)$ by subadditivity of the square roots. It contains no nonzero subgroup. Indeed on a subgroup of prime order $P$ the mean of $E$ is at least $l^8/64$, since
  $ 4n E(z)>=sum_(i,k) norm(z(v_i-v_k) slash g)^2 $
  and at least $n l^8$ ordered pairs differ modulo $P$. Each contributes at least $1/16$ in mean by summing on the grid of size $P$. In the group generated by $S$ take a shortest path with steps in $S$ from zero to a point outside $j S$. The translates of $S$ at every third vertex through distance $j-1$ are disjoint in $j S$. Thus $abs(j S)>=j abs(S)/4$ and the products there are at least $1/2$, as required.

  Since $(13 slash 16)^(20A)<e^(-2A)$ the procedure stops earlier. At every remaining good position, symmetry gives
  $ frac(5,8)P(I)+frac(3,8)pr(S_I=v_i)>=frac(13,16)P(I), quad pr(S_I=v_i)>=c l T/2. $

  *Random descriptions.* Let $J_0$ record $b_0$, the list $I$ and the remaining bad positions. The last two sets together have $m_0=O(n slash l^40)$ positions. They exclude the anchor $b_0$ since its residue is zero. For each possible $J_0$, independently of $X$, draw an integer matrix $F$ of size $n times m_0$. Put the identity on the listed positions and zero at the anchor. On each of the other $M=n-m_0-1$ rows put independent copies of the $xi_i$ in the columns for $I$ and zeros elsewhere. With $w$ the listed residues, the last bound gives
  $ pr_F (F w=v " modulo " g)>=(c l T/2)^M. $
  This is a lower bound for one fixed violating table and one fixed witness chosen before drawing $F$.

  *Recovering the modulus.* Include the omitted positions in $J_0$ and take the first retained column as base. By the preliminary rank test some square of $Y F$ of order $m_0$ has nonzero determinant.

  For fixed $J_0,F$ sum over sets $L$ of $m_0+1$ retained column positions including the base. Expose $X_L$ and let $U$ be the square of $Y F$ on the resulting $m_0$ differences. Use only $L$ with $det U!=0$. On success $U w=0$ modulo $g$, and $w$ has additive order $g$ because $F w=v$ has that order by primitivity for $a$, or nonconstancy over the prime field otherwise. Thus $g$ divides $det U$ by the adjugate identity. The kernel of $U$ modulo $g$ has size at most $abs(det U)$, since $w arrow.r.bar U w slash g$ embeds it in $bb(Z)^(m_0) slash U bb(Z)^(m_0)$. By Hadamard's inequality, $g,w$ together have at most $abs(det U)^2=e^(O(m_0 log n))$ choices.

  *The weighted sum.* For fixed $J_0,F,L,X_L$ let $cal(W)$ consist of the pairs $g>=2$, $w$ of order $g$ with $U w=0$ modulo $g$, taking $cal(W)$ empty for singular $U$. For a guess put $v=F w$ modulo $g$, $T=T_g (v)$ and let $C_(g,w)$ mean that all retained columns have the same inner product with $v$ modulo $g$. The base fixes that target. Let $cal(B)$ be failure of @square-anti on $cal(E)$ after removing the preliminary exceptions. With $bb(E)_X$ under the regular law,
  #eq[$ pr(cal(B))<=sum_(J_0) bb(E)_F sum_L bb(E)_X
    sum_((g,w) in cal(W)) frac(bold(1)[C_(g,w)],(c l T/2)^M). $] <weighted-choices>
  Indeed for each $X in cal(B)$ use the $J_0,g,w$ of its chosen witness. Whenever the random description succeeds there is at least one nonsingular choice of $L$, possibly depending on $F$. Its summand compensates for the success probability, giving expected weight at least one.

  For the upper bound write $bb(E)_X$ as expectation under $pr_p$ with indicator of $cal(R)$ divided by $pr_p (cal(R))$. Now condition on $X_L$ under $pr_p$. For each guess, @rough-margin on the remaining $M-b$ retained columns after conditioning also on the omitted ones gives
  $ frac(pr_p (cal(R) inter C_(g,w) | X_L),pr_p (cal(R)))
    <=frac(g n (C_eta slash sqrt(n))^(M-b+n-1),pr_p (cal(R))) T^(M-b)<=e^(O_eta (n))T^M. $
  Here $T^(-b)<=g^b$, $log g=O(m_0 log n)$ and $pr_p (cal(R))=n^(-n)e^(O_eta (n))$. In @weighted-choices the powers of $T$ cancel. There are $e^(o(n))$ choices of $J_0,L$ and at most $e^(o(n))$ guesses for each exposure, since $m_0 log n=o(n)$. The estimate is uniform in $F$, which we average. This leaves $e^(O_eta (n)) l^(-n+o(n))$ in all.
]

== A fixed exponential range of moduli <extend-energy>

Use
$ D(z)=n^(-1)sum_(i,j)sin^2(pi z (v_i-v_j) slash g), quad
  B_c (g)=sum_(z mod g) e^(-c D(z)), quad W=B_c (g) slash g. $
Averaging over shifts by individual coordinates and using the triangle inequality at the best shift gives $4 E(z)<=D(z)<=4 pi^2 E(z)$. The function $e^(-c D(z))$ has nonnegative Fourier coefficients by expanding exponentials of positive multiples of cosines. Its sum on any coset of a subgroup is therefore largest on that subgroup.

#lemma[
  For any sufficiently small fixed $c>0$ there is a $delta_0>0$ such that on $cal(E)$, outside a negligible event, both assertions hold.
  + For $a$, simultaneously at all $2<=g<=e^(delta_0 n)$,
    #eq[$ B_c (g)<=2, quad D(z)>l^(3 slash 2) " for " z!=0. $] <extended-test>
  + For every prime $P>e^(delta_0 n slash 3)$, every admissible vector at $P$ has fewer than $r_0$ disjoint pairs of equal entries, for a fixed $r_0$. This includes $a$ reduced modulo $P$.
] <extended-energy>

The short list in @square-energy now has room for a positive fraction of the coordinates. We can afford this by choosing a lift on revealed columns that is certain to work on the others if the true witness exists. This is the spanning argument in the section _A version of the triangular count_ of the paper _A strict exponential gap for sign matrix singularity and a finite expansion for corank_.

#proof[
  *Counting a fixed witness.* Take $4 pi^2 c<kappa slash 12$. Use the notation of @rough-margin. At any modulus, even larger than the determinant bound, the probability under $pr_p$ of the required margins and inner products on $n slash 2<=M<=n$ columns is at most
  $ n (C_eta slash sqrt(n))^(M+n-1) W^(M-1). $
  In that proof, after integrating the first third in the column phase, put $h_z=e^(-kappa D_z slash 3)$. Its average in $z$ is at most $W$ by subtraction at $z_*$. By Hölder,
  $ (g^(-1) sum_z h_z^2)^M <= W^(M-1) g^(-1) sum_z h_z^(M+1). $
  Integrate each last term in the row phases as there. The average replaces the factor $g$ of @rough-margin at the cost of one power of $W$. For one column with its sum but no row margins the same proof before taking powers gives at most $C_eta W slash sqrt(n)$.

  *Two tests.* Begin with the inequality for $B_c$. At the smallest violating modulus write $g=h P$ with $P$ prime, allowing $h=1$. Then $W>2 slash g$ and $W<=2 slash h$ by the coset bound and the test at $h$. For the second assertion fix $r_0>=r_"eq"$ disjoint equal pairs at a violating prime $g=P$. First treat $W>e^(-delta_0 n slash 6)$, hence again $W>2 slash g$. In both tests $W>=e^(-delta_0 n)$ and every nontrivial prime reduction misses at least $l^8$ positions in each class by @square-energy.

  *Description.* Fix a large constant $K_1$ before taking $delta_0$ small. As in @square-energy translate by an anchor, now weighting frequencies by $e^(-c D(z))$. In the second test keep just one position of each pair, keeping the anchor if necessary. Write $a_0=0$ or $r_0$ for the number of discarded copies. Use the same list $I$ and probability $P(I)$, adding a minimizing bad position while more than $n slash 10$ are bad among the retained positions.

  Through $ceil(10 delta_0 n)$ steps the weighted mean of $E_I slash E$ is $O(delta_0)$ since the sum of available increases has mean at most four. Hence $P(I)>=2 K_1 W$ throughout. Here are the constants for this version of the short-list argument. Choose a fixed integer $j>40 K_1$, then $L$ so large that $e^(2c L)>20 K_1$. Take $delta_0$ small enough that at least nine tenths of the weight has $E_I<=epsilon E$ with $C epsilon<=2c$ and $C epsilon j^2 L<=log 2$, where the products in $P(I)$ are at least $e^(-C E_I)$. If at least a tenth of the weight has this bound and $E>L$, the products gain a factor $e^(2c L)$ there. Otherwise the symmetric set $S$ with this bound and $E<=L$ has size at least $0.8 g W>1$. On $j S$ we have $E<=j^2 L$, so it contains no nonzero subgroup by the same prime-order average as in @square-energy. Thus $abs(j S)>=j abs(S) slash 4$ and its products are at least $1 slash 2$, proving the claim.

  Since $(13 slash 16)^(10 delta_0 n)<e^(-delta_0 n)$, the procedure stops earlier. The list and remaining bad positions have total size $r<=n slash 4$. Take their sets without recording their order. Draw $F$ as in @square-energy, repeating any discarded rows from their retained partners. For the translated witness $v$ with recorded values $w$,
  $ pr_F (F w=v " modulo " g)>=(K_1 W)^(n-r-1-a_0). $
  This follows from the good-position bound $pr(S_I=v_i)>=P(I) slash 2$. The anchor and the two sets together cost $e^(O(n))$. The pairs cost only a polynomial for fixed $r_0$.

  *A first failure at a bounded modulus.* Fix $g,h,F$ and a dyadic level $u<=W<2u$. Expose a base column and $j<=r$ further columns chosen by indices fixed in advance. We sum over choices covering one for which these $j$ rows of $Y F$ span all its rows modulo $P$, where $Y$ consists of the transposed differences from the base. For each of at most $h^r$ choices of $w$ modulo $h$, require $B_c (h)<=2$ for the corresponding array, and test the $j$ differences modulo $h$. Each exposed column must have its sum. By the one-column bound their joint cost including the base is at most
  $ (C_eta slash sqrt(n))^(j+1) (2 slash h)^j. $
  Now choose any lift of these recorded values modulo $g$ passing the $j$ equations and the level test, skipping if none exists. It works on every column if the true witness did and the spanning choice was made. Indeed the two lifts differ by $h$ times a vector killing the selected rows modulo $P$, hence killing them all modulo $P$. We drop the spanning condition before testing the unexposed columns.

  Impose their margins and inner products by the first bound of this proof, with $M=n-j-1$ and the base fixing the target. Divide by $pr_p (cal(R))$ and by the description probability, as in @weighted-choices. Including the guesses of recorded values leaves at most
  $ e^(O_eta (n)) h^(r-j) u^(n-j-2) (K_1 u)^(-(n-r-1))
    <= e^(O_eta (n)) K_1^(-(n-r-1)) u^(-1), $
  since $h u<=2$. The constants in this exponential are independent of $K_1$. The modulus and $u^(-1)$ each cost at most $2e^(delta_0 n)$, with $O(n)$ levels. The remaining choices of indices cost $e^(O(n))$. Taking $K_1$ large proves the bound for $B_c$.

  For the second part of @extended-test, test each character at a modulus equal to its order. At order two use the disjoint parity pairs. Orders from three through $e^(2A)$ have $E>=l^2 log 2$ by @square-anti, using the equal contributions at opposite frequencies. At higher order a violation puts at least half the phases within $O(l slash sqrt(n))$ of some shift. Under independent uniform residues this costs $e^(-Omega(n l))$ even after rounding the shift and summing over frequencies. Indeed the phases are uniform on a grid with more than $e^(2A)$ points. For each array satisfying $B_c<=2$ the probability bound above with $M=n$ costs at most $e^(O_eta (n)) g^(-n)$ after conditioning and summing over targets. Summing over arrays and moduli proves the claim.

  *An unknown large prime.* Fix the at most six omissions, say $b_0$ of them. The matrix $Y F$ has full rational column rank $r$. Otherwise $F$ gives a nonconstant vector with common inner products on the retained columns and $r_0$ disjoint equal pairs, contrary to @square-spread. Here $F$ has an identity and a zero row. Choose $r$ rows of $Y F$ with nonzero determinant of minimum valuation at $P$. Cramer’s rule expresses every row as a combination of those rows. The ratios of minors have denominators prime to $P$ after cancellation, by minimality of the valuation. Thus any solution of the chosen equations modulo $P$ solves all of them. The prime divides that determinant since the recorded values give a nonzero solution.

  Sum over the base and the $r$ indices before exposing those columns. Their column sums cost at most $(C_eta slash sqrt(n))^(r+1)$. Skip zero determinants. Each other determinant gives $O(n l)$ prime candidates by Hadamard since $F$ has bounded entries. For each choose one nonconstant solution array meeting the level test at $P$, if possible. Reveal the omitted columns as well, then test the remaining $n-b_0-r-1$ columns without the minimum-valuation requirement. Dividing as above gives
  $ e^(O_eta (n)) u^(n-b_0-r-2) (K_1 u)^(-(n-r-1-r_0))
    <=e^(O_eta (n)) K_1^(-(n-r-1-r_0)) $
  for $r_0>=7$, since $u<=1$. Again choose $K_1$ large. A single witness can be fixed before drawing $F$ in both tests, so the division costs no union over its choices.

  It remains to treat $W<=e^(-delta_0 n slash 6)$. Use the same minimum-valuation argument directly on the entire space with the $r_0$ equalities and one zero anchor, using its indicator basis for $F$. It has dimension $n-r_0-1$. Expose the base and that many columns. Their row sums lie between $d-r_0$ and $d$, with $d=p n$. By @cost the probability of these ranges and the exposed column sums, divided by $pr_p (cal(R))$, is at most
  $ (1+r_0)^n B(n-r_0) e^(o(n)) slash B(n)=(1+r_0)^n e^(o(n)). $
  For each candidate prime choose a nonconstant solution with $W<=e^(-delta_0 n slash 6)$, if any. The remaining $r_0-b_0$ retained columns must each hit the prescribed inner product, at cost at most $W$ per column by @K. Take $r_0$ so large that $(r_0-6) delta_0 slash 6>log(1+r_0)+3$. This absorbs the displayed loss and polynomial unions. We may choose $r_0$ last since it is fixed as $n$ grows and the preceding gains are exponential uniformly for each such choice.
]

== How many third positions cost too much? <square-divisors>

For each pair $i!=j$ write $g_(i j k)=gcd(abs(a_i-a_j),abs(a_i-a_k))$. On $cal(E)$ outside one negligible event we show simultaneously for all pairs that
$ sum_(k in [n] without {i,j}) log g_(i j k)=O(n l^91). $
Thus at most $O(l^151)$ third positions have $log g_(i j k)>2A$. We use @square-anti for the true vector. In each probability estimate we test only guesses based on the data exposed so far.

For $P>e^A$ no residue class has $l^90$ positions. Above $exp(delta_0 n slash 3)$ this follows from @extended-energy. At smaller $P>e^A$, a class of $r=ceil(l^90)$ positions allows at most $P^(n-r+1)$ arrays for fixed positions. With $B_c<=2$ the probability per array is at most $e^(O_eta (n)) P^(-n)$ including targets by the proof of @extended-energy. Thus even summing over positions and primes gives a negligible exception. Write $r_3=ceil(l^90)$.

*Summing over the third positions.* For $r=r_3,2r_3,4r_3,dots<=n$ put $V=n l^8 slash r$. Let $Q_P$ be the largest power of $P$ admitting a class of size at least $r$ (allow one). Powers $Q_P<V$ contribute at most $V log V$ to $sum_P log Q_P$. If the rest contribute at least $V$, form an integer $g$ from them, stopping when $log g$ first reaches $V$. Start each prime with its least power at least $V$, then add single factors. Here $V<=n slash l^82<=A$. Each step adds at most $A$ to the logarithm by the preceding exclusion and $V^2<=e^A$. Thus $V<=log g<=2A$.

Each prime factor gives $r$ positions equal modulo its full power in $g$. Choosing these sets costs at most
$ binom(n,r)^(log g slash log V)<=g^(r(1-1 slash l)) $
since $log(e n slash r)<=(1-1 slash l)log V$ eventually. By the Chinese remainder theorem there are then at most $g^(n-r+1)$ arrays. For each satisfying @square-anti the columns cost at most $(2 slash g)^n$ for a fixed constant target, with $g$ targets. Including conditioning, the probability is at most
$ e^(O(n log n)) sum_(g>=e^V)g^(2-r slash l)<=e^(-Omega(r V slash l)). $
Thus outside negligible events $sum_P log Q_P<=V(1+log V)$ for every band.

Now expand the logarithm of each common divisor as a sum of $log P$ over common prime powers. When the class of $a_i$ has size below $r_3$, the total over $k$ is at most $r_3 log abs(a_i-a_j)$. For class sizes in $[r,2r)$ it is at most $2r V(1+log V)$ per band. This gives $O(n l^91)$ in all, as claimed.

*Shortcut for the interior.* Suppose $mu-H>=nu$ for a fixed $nu>0$. Take $i,j$ attaining the diameter and any $k$ with $log g<=2A$, which exists by the preceding bound. By the pattern test through length three, for any fixed $gamma>0$ we can require $w_J>=(3s-2gamma)n$ simultaneously for all triples outside a negligible event. Indeed the two constant patterns have total product probability $p^3+(1-p)^3=1-3s$. Sum @refill-bound with $U$ certain over both orientations, all triples and $g<=e^(2A)$. This gives
$ exp(-n mu+2gamma n log 3+4A+sqrt(n)+O(log n)), $
negligible for $2gamma log 3<nu/2$. Thus the leading factor, in particular at $p=1/2$, already follows in the interior. This argument uses the general proof of @main and needs no independent-sign estimate from @half. We continue for the sharper bound @square-error.

== Counting the congruence left by the triple <triple-charge>
Fix $J=(i,j,k)$ and any $2<=g<=e^(delta_0 n)$. Let $V_(J,g)$ mean that some array $v$ modulo $g$ vanishes at all three positions, has $X^top v$ constant modulo $g$, has additive order $g$ and satisfies @extended-test.

On $cal(E)$ with the preceding tests and @triple-gap we have $V_(J,g)$ by taking $v=a-a_i bold(1)$ modulo $g$. The three zeros preserve this congruence under every filling, even if the rank changes. Thus $V_(J,g)$ depends only on the exterior. We will use it as $U$ in @refill-bound. The three zeros and the unit scalings together give a summable bound after multiplication by $g$. We estimate this probability in the full regular law before conditioning on an exterior.

We need greater accuracy than in @integral. We give a bound to within a constant factor, which will also serve in @polynomial. The extra factor $n$ below comes from the freedom to shift all phases together.

#lemma[
  For $M=n$ we have
  $ pr_p (cal(R))=n B(n) exp(O_eta (1)), quad
    integral_(bb(T)^n) (Psi(y)+2n^(-10))^n dif y <= C_eta n B(n). $
] <sharp-normalization>
#proof[
  The first estimate follows from the enumeration in the proof of @pairs. With $d=p n$ and $b=binom(n,d)$, the number of regular squares is $b^(2n) binom(n^2,n d)^(-1) exp(O_eta (1))$. Apply Stirling's formula with relative error $O_eta (1 slash n)$ in $b$.

  For the integral put $A_0=2pi^2 s$. By @K we can retain the exact quadratic coefficient in the exponent at the cost of a quartic term. For any fixed $C>0$, taking $epsilon>0$ sufficiently small,
  $ integral_(-5epsilon)^(5epsilon) exp(-A_0 m x^2+C m x^4) dif x
    <=sqrt(pi slash (A_0 m))(1+O_(eta,C) (1 slash m)). $
  Indeed the excess over the Gaussian is bounded by integrating $C m x^4 exp(-A_0 m x^2 slash 2)$. Take $epsilon$ small enough for all the fixed quartic coefficients below.

  Suppose $Psi(y)>n^(-10)$. As in @integral there is a shift $u_0$ for which the representatives $x_i in (-1 slash 2,1 slash 2]$ of $y_i+u_0$ satisfy $sum_i x_i^2=O_eta (log n)$. Keep $S={i:abs(x_i)<=2epsilon}$, with $N=abs(S)=n-j$ and $j=O_eta (log n)$. For $norm(u-u_0)>epsilon$ the product in $Psi$ is at most $e^(-Omega_eta (n))$, since all but $O_eta (log n)$ of the $x_i$ are within $epsilon slash 2$ of zero. For $norm(u-u_0)<=epsilon$ take the representative of $u-u_0$ nearest zero. Then the omitted factors cost $e^(-kappa j epsilon^2)$.

  Write $z_i=x_i-overline(x)$ for $i in S$, taking the mean on $S$, and $t=u-u_0+overline(x)$. Since $sum_(i in S) z_i=0$, the remaining product is at most
  $ exp(-A_0 sum_(i in S) z_i^2+C sum_(i in S) z_i^4)
    exp(-A_0 N t^2+C N t^4) $
  by @K and $(z_i+t)^4<=8(z_i^4+t^4)$. Here $abs(t)<=3epsilon$. Integrating the second factor and raising to power $n$ costs at most $C_eta (pi slash (A_0 N))^(n slash 2)$.

  To integrate the first factor at power $n$, vary a common shift $v=u_0-overline(x)+a$ over $abs(a)<=1 slash n$. The representatives $w_i=z_i+a$ of $y_i+v$ on $S$ satisfy $abs(w_i)<=5epsilon$,
  $ sum z_i^2=sum w_i^2-N a^2, quad sum z_i^4<=8sum w_i^4+8N a^4. $
  Replacing $z_i$ by $w_i$ and enlarging $C$ thus costs at most a constant since $n N a^2<=1$. Average this bound over the interval for $v$, then extend its integral to the full circle with the factor $n slash 2$, keeping the restrictions $abs(w_i)<=5epsilon$. We can now sum over fixed sets $S$ and integrate first in $y$, coordinate by coordinate. For each $S$ this gives at most $C_eta n (pi slash (A_0 n))^(N slash 2)$ by the same quartic estimate.

  The contribution for $j$ omitted coordinates, before the additive errors, is therefore at most
  $ C_eta n binom(n,j) e^(-kappa n j epsilon^2)
    (pi slash (A_0 N))^(n slash 2)(pi slash (A_0 n))^(N slash 2). $
  Relative to $n B(n)=n (pi slash (A_0 n))^n$ this is $O_eta (1) exp(O_eta (j log n)-kappa n j epsilon^2)$. Sum over $j$. The additive errors, including the region $Psi<=n^(-10)$, increase the $L^n$ norm by $O(n^(-10))$ by Minkowski, negligible even after taking the power since $B(n)^(1 slash n)$ has order $1 slash n$.
]

*One character.* For each nonzero frequency we have $D(z)>l^(3 slash 2)$ by @extended-test. Hence as in @rough-margin, denoting the minimum shifted energy at $y+z v slash g$ by $D_z$,
$ sum_(z!=z_*) Psi(y+z v slash g)<=sum_(z!=z_*) e^(-kappa D_z)
 <=2 exp(-(kappa slash (16pi^2)-c)l^(3 slash 2))<=n^(-10). $
Indeed $D(z-z_*)<=4pi^2 E(z-z_*)<=16pi^2 D_z$.

Keep $z_*$ in the inverted integral, sum over it after taking the $n$th power and translate $y$ as in @system. This gives $C_eta g^(1-n) n B(n)$ per array and target under $pr_p$ by @sharp-normalization. There are $g^(n-3)$ arrays before the tests and at most $n$ constant targets per array by the row sums. Each witness gives $phi(g)$ distinct witnesses by multiplying by units, permuting the frequencies, where $phi$ is Euler's totient. The $j$th smallest distinct prime factor is at least $j+1$, so $g slash phi(g)<=1+log_2 g$. Divide by the multiplicity and by $pr_p (cal(R))$ to get
#eq[$ pr(V_(J,g))<=C_eta g^(n-3) n g^(1-n) slash phi(g)<=n^C g^(-3). $] <three-zero>

This bound is uniform in the fixed $J,g$. For $g=1$ let $V_(J,1)$ be certain.

== Disjoint triples of rows far apart <square-far>

Call rows $i,j$ far at level $x$ when
$ W_(i j)=-⟨Z_i,Z_j⟩ slash s>=x R. $
They disagree in $2s n+2s W_(i j)$ columns. Each mixed column gives two disagreements across the three pairs, so
$ w_((i,j,k))=3s n+s(W_(i j)+W_(i k)+W_(j k)). $
The codegree of rows $i,j$ is their overlap $p^2 n-s W_(i j)$. Cook #cited("CooD")[Theorem 1.5(1)] bounds all such deviations in a regular digraph. For dense simple undirected regular graphs Isaev and Zhukovskii #cited("IZ")[Theorem 1.1] give the joint limit of the normalized extreme codegrees. We need disjoint triples with a large _sum_ of three scores.

Call a triple in which all three pairs are far at level $x$ a _triangle_. For a bound uniform near the endpoint we allow the three levels to vary, keeping their sum fixed. We adapt the idea of testing rows against a collection of anchors in _Rank distance in regular binary matrices_, §§7–8. Comparing with a sequential law lets us test one new row at a time.

#lemma[
  For a sufficiently small fixed $xi>0$ let $f=floor(xi n)$ and $x>0$ with $lambda=x^2 slash 2 in [0.81,1]$. Put $B=B_(3x)=n^(3-3lambda) slash sqrt(l)$. In the ordinary regular law the first $f$ rows contain at least $c B$ disjoint triples with $w_J>=3s n+3x s R$ except at cost $C e^(-c B)$. For triangles at level $x$ the same holds with $B slash l$ in place of $B$. The constants are uniform in $x$, depending only on $eta,xi$.
] <triangles>

*The law of a sample.* Fix an ordered sample $Y$ of $f<=xi n$ rows of weight $d=p n$, and write $b=binom(n,d)$, $m=n-f$. Let $w_i$ be the excess over $p f$ in column $i$. Put
$ q_i=p-w_i slash m, quad theta_i=log frac(q_i (1-p),p (1-q_i)), quad
  z(x)=sum_i theta_i (x_i-p), quad B_theta=bb(E)_p e^(z(x)) $
for one independent Bernoulli row $x$. Weighting by $e^(z(x)) slash B_theta$ gives independent bits of means $q_i$. Take $xi$ small enough that $q_i in [eta slash 2,1-eta slash 2]$ and assume $sum_i (q_i-p)^2<=1$. The ratio to independent uniform rows satisfies
$ b^f pr("sample"=Y)<=C_eta R_f (w), quad
  R_f (w)=(n slash m)^(n slash 2) exp(theta dot w) B_theta^m. $
The reverse bound holds with a factor $C_eta n$. We use the upper bound here and the reverse bound, transposed, in @sample-rows.

Indeed, let $cal(R)_w$ prescribe the remaining margins, rows of weight $d$ and columns of sums $m q_i$. The remaining rows have total centered vector $-w$, so
$ b^f pr("sample"=Y)
  =pi_d^f frac(pr_p (cal(R)_w),pr_p (cal(R)))
  =pi_d^f exp(theta dot w) B_theta^m frac(pr_q (cal(R)_w),pr_p (cal(R))), $
where $pi_d=b e^(-n H)=(2 pi s n)^(-1 slash 2)(1+O_eta (1 slash n))$ and $pr_q$ uses the probabilities $q_i$ by column. Under this law each column sum is prescribed at its mean. Since $sum_i (q_i-p)=0$ and $sum_i (q_i-p)^2<=1$, Stirling gives the product of their binomial probabilities within constants of $(2 pi s m)^(-n slash 2)$. Condition on these sums. The rows have the prescribed sums with probability at least $pi_d^m$ by the argument for the lower bound of @cost. Thus $pr_q (cal(R)_w)>=c_eta B(m)$, enough for the reverse estimate.

For the upper bound put $Psi_q (y)=integral_bb(T) product_i abs(1-q_i+q_i e(y_i+u)) dif u$. As in @sharp-normalization,
#eq[$ pr_q (cal(R)_w)<=integral Psi_q^m <=C_eta n (2 pi s n)^(-m slash 2)(2 pi s m)^(-n slash 2)=C_eta n B(m). $] <varying-integral>
Indeed center the small phases at their mean weighted by $A_i=2pi^2 q_i (1-q_i)$. With $j$ omissions the common phase gives $(pi slash sum_(i in S) A_i)^(m slash 2)$ and the others $O(n) product_(i in S) (pi slash (m A_i))^(1 slash 2)$. Replacing $A_i$ by $2 pi^2 s$ costs $exp(O(1+j))$ by the sum and sum of squares of $q_i-p$. The quartic estimates are uniform and the omitted factors cost $exp(-Omega(m j))$. The ratio bounds now follow by @sharp-normalization since $pi_d^f B(m) slash B(n)=(n slash m)^(n slash 2) exp(O_eta (1))$.

#proof(of: [@triangles])[
  *Sequential law.* After $j<f$ rows draw the next row with the probabilities $q_i$ computed for that prefix, conditioning on weight $d$. For each prefix of a regular table the operator bound of @square-spread gives
  $ sum_i (q_i-p)^2<=C n f slash (n-f)^2<=1 $
  by applying the transposed centered matrix to the prefix indicator and taking $xi$ small. For each sample satisfying these prefix bounds, including the final one, the sequential probability is within constants of $b^(-f) R_f (w)$. Thus an upper bound in the sequential law transfers to the regular law on these histories.

  Indeed multiplying the transition probabilities before imposing the weights gives, with $q_i$ at the end,
  $ product_i frac(binom(m,m q_i),binom(n,d))
    =e^(-n f H) product_i frac(pr("Bin"(m,p)=m q_i),pi_d)
    =e^(-n f H) R_f (w) exp(O_eta (1)). $
  The last step uses the same change to $q_i$ and Stirling at the means. At each step conditioning divides by $pi_d (1+O_eta (1 slash n))$, since $sum q_i (1-q_i)=s n+O(1)$. To see this, invert the centered characteristic function at the mean. On a small fixed interval about zero its logarithm has quadratic term $-2 pi^2 sum q_i (1-q_i) t^2$, imaginary cubic term of size $O(n abs(t)^3)$ and remainder $O(n t^4)$. On taking real parts the error is bounded by $C(n t^4+n^2 t^6)e^(-c n t^2)$, of integral $O_eta (n^(-3 slash 2))$. Outside this interval use @K.

  *One row.* Let $r$ be the new row and $i$ range over $j<=4$ distinct earlier rows. Require the prefix square bound and all pattern frequencies on at most four past rows within $n^(-1 slash 10)$ of product frequencies. Also require
  $ abs(⟨Z_i,w⟩)<=n sqrt(n slash l) $
  at every prefix and past row $i$, with $w$ the prefix imbalance. For levels $x_i$ in any fixed compact subinterval of $(0,infinity)$, put
  $ I(y)=[y R,(y+1 slash l)R), quad Q(y)=n^(-y^2 slash 2) slash sqrt(l). $
  Uniformly on such histories,
  #eq[$ pr(W_(i r) in I(x_i) " for all " i | "history")=Theta(product_i Q(x_i)), $] <group-test>
  also with each interval extended to infinity.

  Before conditioning on weight the score means are $⟨Z_i,w⟩ slash (s m)=O_eta (sqrt(n slash l))$, with $m$ the current number of rows left. Their covariance matrix is $n I+O_eta (n^(9 slash 10))$ entrywise by the pattern bounds and $sum_i abs(q_i-p)<=sqrt(n)$. Their covariances with the total are $O_eta (sqrt(n))$ since the earlier rows have weight $d$. Tilt the independent bits by $exp(sum_i t_i W_(i r))$ with $t_i=x_i sqrt(l slash n)$. Taylor expansion with error $O_eta (n max_i abs(t_i)^3)$ gives logarithmic normalizer $l sum_i x_i^2 slash 2+O(1)$. The new score means are $x_i R+O(sqrt(n slash l))$ and the total has mean $d+O(l)$ by the same expansion through first order for the means.

  In the tilted law every atom of the total and the $j$ overlaps with the earlier rows costs at most $C n^(-(j+1) slash 2)$, and at least a constant times this within $O(sqrt(n))$ of their means. Indeed group positions by the earlier bits. The counts in the zero and singleton groups are independent sums of $Theta(n)$ bits with probabilities bounded away from zero and one. Conditional on the other counts they are determined by the total and overlaps via an integer matrix of determinant one. Each atom costs $O(n^(-1 slash 2))$ by @K and at least $c n^(-1 slash 2)$ within $O(sqrt(n))$ of its mean, by tilting to that integer at parameter $O(n^(-1 slash 2))$ and using the mean estimate above. For the lower bound keep the other counts within $C sqrt(n)$ of their means at probability at least half by Chebyshev.

  With total $d$ each score is an affine function of its overlap with slope $-1 slash s$. Thus the box in @group-test and the prescribed total have tilted probability of order $n^(-1 slash 2) l^(-j slash 2)$. Undoing the tilt costs $exp(-l sum x_i^2 slash 2+O(1))$. For the tails, successive boxes have the same upper bound before undoing the tilt and contribute a geometric series afterwards. Divide by the original weight probability to get @group-test.

  *Enough pairs.* Split the sample into three consecutive parts of comparable size. The operator and pattern bounds fail at cost $exp(-Omega(n^(4 slash 5)))$ by @few, Hoeffding and @square-spread. The new inner product test fails with probability at most $exp(-n^(0.575))$ apart from these exceptions. Indeed permute the rows of a fixed table passing the operator and pattern tests. For row $i$ the numbers $a_j=⟨Z_i,Z_j⟩ slash n$ have sum zero, squared sum $O(1)$ and $abs(a_j)=O(n^(-1 slash 10))$ for $j!=i$. Remove $i$. At either signed parameter $L=n^(0.09)$ the exponential moment of a sample sum without replacement is at most $exp(O(L+L^2))$ by Maclaurin's inequality and Taylor expansion. Markov at $sqrt(n slash l)-1$ pays for the diagonal and all choices of prefixes and anchors. This proves the assertion by exchangeability. In the sequential comparison impose the bounds only on the past. Continue a lower bound on success by declaring every future test successful after a failed history, and an upper bound by declaring none successful. Conditional indicators coupled with independent uniforms then give ordinary binomial tail bounds on surviving histories.

  For integers $abs(h)<=2sqrt(l)$ write $x_h=x+h slash l$ and $Q_h=Q(x_h)$. We require at least $c f^2 Q_h$ edges with score in $I(x_h)$ between the first two parts, for every $abs(h)<=sqrt(l)$. Partition the first part into groups of size $a$ comparable to $min(f,1 slash Q_h)$ with $a Q_h$ sufficiently small, ignoring a remainder of at most half the part. For each group a new row in the second part makes an edge to it with probability at least $c a Q_h$ by @group-test and subtraction of pair intersections. Thus except at cost $exp(-Omega(f a Q_h))$ there are at least $c' f a Q_h$ such rows. Here $f a Q_h>=n^(1-o(1))$. Sum over groups.

  We may also require maximum degree at most $n^(3 slash 5)$ across these intervals together, except at cost $exp(-Omega(n^(0.575)))$ including the prefix exceptions. For each vertex put it first by exchangeability of the regular law and use @group-test for a tail with one anchor. The mean bound is $n^(1-lambda+o(1))$. The binomial upper tail costs $exp(-Omega(n^(3 slash 5)))$ before adding those exceptions.

  *Matching greedily.* Keep $floor(c f^2 Q_h)$ edges in each interval by a fixed rule. When a new row of the third part completes a desired triple, take one and delete both endpoints from the edge lists. Through $B$ successes this removes at most $2 B n^(3 slash 5)=o(f^2 Q_h)$ edges, since $8 slash 5<2 dot 0.81$. For an edge in interval $h$, accept scores at the two ends in $I(x_k),I(x_(-h-k))$ for any integer $abs(k)<=sqrt(l)$. The sum of the three scores is at least $3 x R$. By disjointness in $k$ and @group-test, the sum of the success probabilities over the edges has order
  $ f^2 sum_(abs(h),abs(k)<=sqrt(l)) Q_h Q_k Q_(-h-k)
    =Theta(f^2 n^(-3lambda) slash sqrt(l))=Theta(B slash f). $
  Indeed the linear terms in $h,k$ cancel in the exponent and the quadratic terms are bounded.

  Two distinct edges cost at most $n^(-4lambda+o(1))$ if disjoint and $n^(-3lambda+o(1))$ if meeting, by @group-test. Relative to the sum just found the pair corrections are at most
  $ n^(2-3lambda+o(1))+n^(3 slash 5-lambda+o(1))=o(1). $
  Thus until $c B$ successes each new row succeeds with probability at least $c' B slash f$. Taking $c$ small, the conditional binomial lower tail gives the first claim, since $B<=n^(3 slash 5)$. Keeping only $h=k=0$ divides the mean bound by order $l$ and gives the triangle claim.
]

*Scale of the maximum.* In the ordinary law $3sqrt(2)$ can be recovered directly from the enumeration of Canfield, Greenhill and McKay #cited("CGM")[Theorem 1]. For up to six rows expand the square in @few. The density ratio to independent uniform weight-$d$ rows is $(1+o(1)) exp(sum_(i<j) W_(i j) slash n)$. It is bounded, and $1+o(1)$ when every $abs(W_(i j))<=sqrt(n) l$. The complement costs $e^(-Omega(l^2))$ under either law by sampling without replacement and the bounded ratio.

For $t=3x$ near $3sqrt(2)$ a fixed triple passes the threshold $t R$ with probability $Theta(n^(-t^2 slash 6) slash sqrt(l))$. Use independent bits first. Each column contributes a bounded variable of mean zero and variance three, uncorrelated with each bit, by orthogonality of the three centered products. Tilt by $x sqrt(l slash n)$ times the score sum. The log normalizer is $t^2 l slash 6+o(1)$ and the new means of the sum and the three row totals are $t R+O(l)$ and $d+O(l)$.

Each joint atom of the row totals and the sum of the overlaps costs at most $O(n^(-2))$ in the tilted law and at least $c n^(-2)$ within $O(sqrt(n))$ of their means. Indeed expose the counts outside $000,100,010,001,110$. Except at exponentially small cost the remaining number is of order $n$. The five counts are multinomial with probabilities bounded below. Their overlap sum fixes the count of $110$ and the row totals then fix the singletons. For the lower bound keep the exposed counts within $C sqrt(n)$ of their means, at probability at least half for large $C$. The five required counts then lie within $O(sqrt(n))$ of their conditional means. Apply Stirling's formula. With the prescribed row totals, the score interval $[t R,t R+R slash l)$ admits $Theta(sqrt(n slash l))$ such atoms. Undoing the tilt costs $Theta(n^(-t^2 slash 6))$ there and geometrically less in successive intervals. Divide by the original probability $Theta(n^(-3 slash 2))$ of the totals and apply the ratio above.

For $t=3sqrt(2)-a log l slash l$ with $a>=0$ fixed, the expected count among all rows is thus $Theta(l^(sqrt(2) a-1 slash 2))$. Below $a=1 slash (2sqrt(2))$ a union bound excludes passing triples on either side with high probability. Above it the mean diverges. Disjoint triples have joint probability asymptotic to the product by the six-row comparison. For two triples sharing one or two rows the combined score has variance six or eight per column, respectively, since only a shared pair contributes covariance. If both triples pass, their combined score is at least $2t R$. Tilting at $2 t sqrt(l slash n)$ divided by this variance gives joint upper bounds $O(n^(-t^2 slash 3))$ and $O(n^(-t^2 slash 4))$. The row conditioning costs only a constant factor here since under either tilt the $r=5$ or $4$ row totals have atom bound $O(n^(-r slash 2))$ by leaving the zero and singleton patterns last. Intersecting pairs contribute $O(n^(5-t^2 slash 3)+n^(4-t^2 slash 4))=o(1)$ to the second moment. Above the threshold the count divided by its mean therefore tends to one in probability, and the passing triples are disjoint with high probability.

In the sample of $f$ rows the expected count has order $B_t$. We need the exponential failure estimate of @triangles and a separate argument to bound failure _together with singularity_.

== Counting first with an ordinary triple <square-finish>

On $cal(E)$ after the negligible exceptions above, in the orientation $diam(a)>=diam(b')$ there is an ordered triple $J_0$ with
$ w_(J_0)>=3s n-O(l^151), quad g_(J_0)<=e^(2A), quad
  abs(a_i-a_j)>=beta diam(a) slash 2 $
for its first two positions. Indeed each column is mixed on a fraction $3s n slash (n-1)$ of ordered triples, giving mean $3s n+O(1)$. The large divisors remove only $O(n^2 l^151)$ triples by @square-divisors. For the gap, a maximal matching of pairs with normalized difference at most $beta$ has fewer than $h=ceil(sqrt(n) l^2)$ edges by @tiny-pairs. A triple with all three differences this small has at least two vertices among the endpoints, leaving at most $O(n h^2)$ such triples. Use $w_J<=n$ and reorder a surviving triple at its largest difference.

Suppose for each fixed $J_0$ there is an event $U_(J_0)$ determined by its exterior with probability at most $e^(-c T)$ in the ordinary regular law. Its intersection with the tables just described, requiring that $J_0$ pass these three tests, has probability at most $exp(-n mu-omega(R))$, even after summing over $J_0$. Indeed apply @refill-bound with $U_(J_0) inter V_(J_0,g)$ and the order requirement of @three-zero. Apart from $exp(-n mu+O(sqrt(n)+l^151))$ and polynomial factors the cost is at most
$ sum_(g>=1) g min(e^(-c T),g^(-3))=O(e^(-c T slash 3)), $
by splitting at $e^(c T slash 3)$. Here $T=sqrt(n) l^(7 slash 10)$ dominates $R$.

*A direct bound for fixed $t<2+sqrt(3)$.* In this range @square-error follows without @polynomial or counting from the other side. Choose $sqrt(2)<u<sqrt(3)$ and $1 slash sqrt(2)<v<1$ with $u+2v>t$. Within a fixed sample of $f=floor(xi n)$ exterior rows require $2h$ disjoint pairs far at $u$, and for every $h$ disjoint pairs more than $h l^152$ choices of a pair and a third row outside the family far from both members at $v$.

To check these properties use the sequential comparison of @triangles. For the first, failure allows deletion of $4h$ positions leaving no far pair. Put half the remaining rows first. By @group-test and subtraction of pair intersections, the probability per later row of a far pair with an earlier row of this half is at least $n^(1-u^2 slash 2+o(1))$, since $u^2 slash 2>1$. For the second, guess the $h$ pairs in the sample and put them first. The corresponding lower bound is $h n^(-v^2+o(1))$, since $h n^(-v^2+o(1))=o(1)$. The calculation of @group-test applies at any fixed positive level. In both tests the mean bound exceeds $n^(1 slash 2+c)$ for some $c>0$. The same conditional tail argument pays for the threshold and $exp(O(h l))$ guesses, taking the saving exponent $c<0.07$ so that failures of the prefix tests are affordable in each order.

The first count therefore applies. By @tiny-pairs at least $h$ of the $2h$ pairs meet the real gap. Of their extensions at most $O(h l^151)$ have $log g>2A$ by @square-divisors. Count at a surviving triple with $w_J>=3s n+(u+2v)s R$ by @refill-bound and @three-zero. Only moduli up to $e^(2A)$ occur, where @extended-test follows directly from @square-anti and the two-parity test. Summation gives @square-error in this range.

= A polynomial bound for singularity <polynomial>

We prove the upper bound in @poly-rate. Keep $m=n$, $d=p n$, $b=binom(n,d)$ and the diagonal unrestricted. From @square-window we need only @sharp-normalization. We repeat two elementary estimates from @square-energy in @poly-masks, so the argument can be read independently of the three-row count.

A congruence modulo $g$ admits $b slash g$ column words of weight $d$ on average under the law below. At the last step of @single-count this number is still exponential. We continue until it lies between $n^16$ and $2 n^16$. Each new bit replaces a Fourier transform by the sum of two translates. We need the integral of its absolute $n$th power to grow by little more than a factor of two.

For independent entries uniform on a fixed finite set $S subset.eq bb(R)$ with $abs(S)>=2$, Hu, Song and Wu #cited("HSW")[pp. 5–6, Theorem 4.2 and §§4.2, 4.4] use growing moments in Fourier inversion to reach coefficient scales within a polynomial factor of $abs(S)^n$. Here we average over several new bits at once. A growing moment counts short lists of admitted words (@poly-masks) and controls one translate at a fixed phase (@poly-lift). A second integral at a smaller power controls phases where both translates are large (@poly-integrate).

A singular table need not give a uniform congruence. In @poly-count we reduce the theorem to @continuation by counting at the final modulus or just before the first exceptional congruence.

== From congruences to tables <poly-count>

Write $p=a slash c$ in lowest terms. If $X^top v=t bold(1)$, then $n t=d sum_i v_i$. Cancel over the rationals to get $a sum_i v_i=c t$ before reducing modulo a power of two $g$. Set
$ u=(a bold(1)^top,-c), quad cal(H)_g={ (v,t) in (bb(Z) slash g bb(Z))^(n+1): a sum_i v_i=c t }. $
Since $u$ has an odd entry, $cal(H)_g$ has $g^n$ points and uniform measure reduces to uniform measure at every lower precision. For a point and its reductions write
$ C_g={x in {0,1}^n: sum_i x_i=d, v dot x=t " modulo " g}, quad
  F_g (y)=frac(g,b) sum_(x in C_g) e(y dot x), quad y in bb(T)^n. $
For every weight-$d$ word $x$ the row $(x^top,-1)$ and $u$ are independent modulo two since $x$ has both bits. Thus membership has probability $1 slash g$ at a uniform point and $bb(E) abs(C_g)=b slash g$.

Let $pi_d=pr_p (sum_i Y_i=d)=(2pi s n)^(-1 slash 2)(1+O_eta (1 slash n))$ for a Bernoulli column $Y$, where $s=p(1-p)$. Independent uniform columns of weight $d$ give all row sums $d$ with probability
$ P=pr_p (cal(R)) slash pi_d^n=n (2pi s n)^(-n slash 2) exp(O_eta (1)) $
by @sharp-normalization. For $j>=1$ put
$ I_j (g)=frac(1,g P) integral_(bb(T)^n) abs(F_g (y))^j dif y. $
Under the regular law, Fourier inversion in the row sums gives
#eq[$ pr("all columns in " C_g)
    =frac(g^(-n),P) integral_(bb(T)^n) e(-d sum_i y_i) F_g (y)^n dif y
    <=g^(1-n) I_n (g). $] <slice-integral>
The factor $g$ in the normalization allows for the common character in @system. At the last modulus $G$, each point with $I_n (G)=O(1)$ costs $O(G^(1-n))$. There are at most $G^n$ points, but translation and odd scaling give at least $G^2 slash 2$ such points per remaining table, leaving $O(1 slash G)$ in all.

*Starting bounds.* Take a small fixed $delta>0$. The starting and final moduli are
$ g_0=2^floor((1-delta)n H slash log 2), quad
  G=max{2^t:t in bb(N), 2^t<=b slash n^16}. $
For large $n$ we have $g_0<G$. Put $r=floor(0.17 n)$ and choose a large constant $C_0>=1$ depending only on $eta$. Along the unmarked sequences of @continuation we seek
#eq[$ F_g (0)<=2, quad I_j (g)<=Lambda_j quad (j=r,n), quad
  Lambda_n=C_0, quad Lambda_r=e^(C_0 n). $] <two-powers>

Whenever $v$ is a separated good array of @single-count with $M=n$, we have
#eq[$ F_g (0)<=1+C_0 slash n, quad I_j (g)<=Lambda_j slash 2 quad (j=r,n). $] <initial-powers>
Indeed a column of weight $d$ passes the truncation $cal(T)$ of @one. Extract this weight by integrating in the column phase as in @inversion, then divide by $pi_d$. The same character works for every column phase, so for each $y$ some $z$ modulo $g$ gives
$ abs(F_g (y))<=(Psi(y+z v slash g)+2n^(-10)) slash pi_d. $
Hölder gives $Psi(y)<=Psi(0)$. By @K and the quartic integral in @sharp-normalization,
$ Psi(0)=integral_bb(T) K(u)^n dif u <= (2pi s n)^(-1 slash 2)(1+O_eta (1 slash n)). $
This proves the mass bound. For $I_n$ take the power, sum over $z$ and translate $y$. Then @sharp-normalization gives $I_n (g)<=C_eta n B(n) slash (P pi_d^n)=O_eta (1)$.

For $I_r$ use
$ integral Psi^r <= n (C_eta slash sqrt(n))^r (C_eta slash sqrt(r))^(n-1). $
Indeed split the exponential in @K in half. Integrate one half in the column phase by Hölder. For the other take the best shift, then an index whose squared distance to zero after shifting is at most the mean. The squared distances from this index sum to at most four times the minimum sum. Sum over the index and integrate the $n-1$ differences. As before, Minkowski absorbs the additive $2 n^(-10)$ since the $r$th root of the displayed bound has order $n^(-1 slash 2-(n-1) slash (2r))$. Thus $I_r (g)<=e^(O_eta (n))$. In particular $C_0$ can be fixed before $delta$.

#lemma[
  There is a fixed power of two $Q>=2$ such that for sufficiently small fixed $delta>0$ the following holds for all large $n$. For each power of two $g$ with $g_0<g<=G$ one can mark at most $e^(-4n)g^n$ points of $cal(H)_g$. For any point at such a $g$, suppose its reductions satisfy @initial-powers from $g_0 slash Q$ through $g_0$ and no point from $2g_0$ through $g$ on this sequence is marked. Then @two-powers holds at $g$.
] <continuation>

*Proof of @poly-rate given @continuation.* By @main at deficiency two and the link count in @link-count we can discard $D>=2$ and all links at cost $O_eta (n^2 slash b)$. For the remaining tables with $D=1$ choose a nonconstant rational relation, translate to give a zero entry and clear denominators and common factors. By “What remains for squares” in the proof of @local-gain, outside an event of probability at most $e^(-n H-c' n)$ both parities occur more than $floor(n^(1 slash 4))$ times. Divide by an odd entry. We now have $v in cal(O)^n$ with entries zero and one at two positions and $X^top v=t bold(1)$ with $t in cal(O)$.

Use the proof of @single-count up to $g_0$ with this fixed $delta$. The constant targets at every precision satisfy $n t=d sum_i v_i$ modulo $g$, giving at most $n$ choices per array. For the chosen relation at least half the layouts are suitable. With each layout fixed, the two early failures bounded there cost $e^(-omega(n))$ after division by $pr_p (cal(R))$, including the polynomially many choices of pivots. Hence the probability of having no successful suitable layout is at most twice this bound. On success the same relation is separated and good at every precision from $g_0 slash Q$ to $g_0$, since $Q$ is fixed. This supplies @initial-powers.

*First mark.* If the first marked point occurs at $g$, charge the column conditions at $g slash 2$. There @two-powers holds by @continuation or the starting bounds. By @slice-integral, summing even over repeated predecessors costs at most
$ e^(-4n) g^n (g slash 2)^(1-n) C_0 <= e^(-2n) $
since $g<=b<=2^n$. Over the $O(n)$ steps this is $o(1 slash b)$. We have used uniform counts of points, with no assumption on the distribution of a table's relation.

*No mark.* At $G$ count all points with $I_n (G)<=C_0$. Each remaining table gives at least $G^2 slash 2$ such points,
$ (alpha v+beta bold(1), alpha t+beta d), quad
  alpha " odd modulo " G, quad beta " modulo " G. $
They belong to $cal(H)_G$ since $a n=c d$, and the entries zero and one distinguish them. They have the same $C_G$, hence the same integral. Counting incidences by @slice-integral gives probability at most
$ frac(2,G^2) G^n G^(1-n) C_0=frac(2C_0,G)<=frac(4 C_0 n^16,b). $
This finishes the count. #h(1fr)$square$

== Short lists of admitted words <poly-masks>

To prove @continuation at $g$ we average over lifts from $h=g slash Q$. Independently of @single-count fix a power of two $Q$ so large that
$ L=frac(10,11) log Q>500, quad 0.003 L>C_0+log 2+10. $
Since $r≤0.17 n$, the margins for the list count and @lift-tail are
$ n log Q-(1+1 slash 16)L n=0.0375 L n, quad 0.19 L n-r log Q>=0.003 L n. $
Put $Delta=log(b slash g)$, $M=b slash h=Q e^Delta$ and $k=2 floor(L n slash (2 Delta))$.
Here $M$ is the expected number of words at $h$. The moment of order $k$ averages over lifts at a fixed phase, whereas the powers $r,n$ in @two-powers integrate over phases at a fixed lift. We have $16 log n<=Delta<=delta n$ by $g<=G$, $g>=2g_0$ and $b<=e^(n H)$. Rounding costs less than $2 Delta$ in $k Delta$, so for $2delta<0.001 L$ we have
$ k Delta>0.999 L n, quad k log n<=L n slash 16, quad k=O_L (n slash log n). $
Choose the fixed thresholds $S,J,T$ below before $delta$, then take $max(J,T S) delta<0.01 L$ as well. Thus $k$ can exceed all three thresholds uniformly.

The moment will involve sums of the rows $(x^top,-1)$ for $x in C_h$ with odd multipliers. A word occurring just once will have an odd coefficient. We first limit how many such coefficients are possible in a relation.

#lemma[
  For a sufficiently large fixed $J$, outside a fraction at most $e^(-0.01 L n)$ of $cal(H)_h$, one can split $C_h$ into a bounded number of classes so that within each class no list of at most $k$ distinct words admits
  $ lambda_0 u + sum_x lambda_x (x^top,-1)=0 " modulo " Q $
  with at least $J$ odd coefficients $lambda_x$. The number of classes is bounded independently of $n,g,p$.
] <odd-relations>
#proof[
  Call words independent when their centered versions $x-p bold(1)$ are linearly independent over the rationals. This means that the rows $(x^top,-1)$ together with $u$ are independent, as we see by subtracting $u slash c$ from each row other than $u$. For $l$ independent words the chance of simultaneous membership in $C_h$ is at most
  #eq[$ n(l+1)^((l+1) slash 2) h^(-l). $] <mask-minor>
  Indeed fix the coordinates off a nonsingular minor $U$ of these $l+1$ rows, in $h^(n-l)$ ways. The solutions on the minor, if any, form a coset of its kernel modulo $h$. The map $z arrow.r.bar U z slash h$ embeds this kernel in $bb(Z)^(l+1) slash U bb(Z)^(l+1)$ of size $abs(det U)$. Apply Hadamard with $a,c<=n$ and divide by $h^n$.

  We use @mask-minor to bound the expected number of forbidden lists. To count ordered lists of $l$ words satisfying a test, start with $b^l$ times the probability of the test in $l$ independent draws from the uniform law on words of weight $d$. We may use independent Bernoulli bits instead at cost $pi_d^(-l)<=(C_eta sqrt(n))^l$. In these counts regard words as rows, so different coordinates of the words form different columns.

  We use one estimate twice. For a linear form in independent Bernoulli bits of mean $p$ with at least $j>=1$ coefficients invertible modulo $N>=2$, the probability of any given value modulo $N$ is at most
  $ frac(1,N) sum_(z mod N) K(z slash N)^j<=1 slash N+C_eta slash sqrt(j). $
  Indeed invert in characters, keep those $j$ factors and apply Hölder, since each unit permutes the residues. Then use @K.

  *Long minimal dependences.* Exclude a minimal rational dependence of $l$ centered words with $S<=l<=k$, where $S$ is a large fixed integer. The first $l-1$ are independent. Guess $l-1$ columns giving a nonsingular minor of their centered rows and the bits of the last word there. This fixes the linear combination for the last centered word. All coefficients are nonzero by minimality. On every remaining column the combination must hit one of two values.

  Under independent bits this costs at most $C_eta slash sqrt(l-1)$ per column. Clear denominators, reduce modulo arbitrarily large primes retaining all nonzero coefficients, and apply the preceding estimate with $j=l-1$ to each value. Choose $S$ so large that $C_eta slash sqrt(S-1)<=1 slash Q$. Applying @mask-minor only to the first $l-1$ words gives the bound
  $ M^(l-1) n l^(l slash 2) binom(n,l-1) 2^(l-1) (C_eta sqrt(n))^(l-1) Q^(-(n-l+1)). $

  *Modular relations on independent words.* For $l<=k$ independent words, include $u$ and take a nonsingular minor of order $l+1$ whose determinant has least two-adic valuation. By Cramer's rule as in @relations, every column is a combination of the selected ones with coefficients in $cal(O)$. Hence every linear combination of the rows vanishing modulo $Q$ on those columns vanishes everywhere.

  Sum over fixed sets of $l+1$ column positions. Reveal only these columns, keeping the last coordinate of each row deterministic. Choose by a fixed rule one combination vanishing on the revealed columns with at least $J$ odd coefficients on the words, if one exists. Test it on the others. By the preceding argument, if a forbidden relation exists this test succeeds for at least one choice of positions. We never condition on the choice having minimum valuation. On each remaining random column under independent bits, apply the same estimate with $N=Q$ and $j=J$, since odd coefficients are units. Take $J$ so large that $1 slash Q+C_eta slash sqrt(J)<=2 slash Q$. The resulting bound is
  $ M^l n(l+1)^((l+1) slash 2) binom(n+1,l+1) (C_eta sqrt(n))^l (2 slash Q)^(n-l-1). $

  In both counts $k log M<=L n+o(n)$. The determinant and weight factors together cost at most $k log n+o(n)<=L n slash 16+o(n)$ in the logarithm. The binomial factors and the sum over lengths cost $e^(o(n))$ since $k=o(n)$. Thus the logarithm of the total is at most
  $ -0.0375 L n+n log 2+o(n)<=-0.02 L n $
  for large $L$.

  *Short dependences.* A single short dependence can be much more likely. We group the words so that each class avoids them. Start with the zero subspace $V$ of centered vectors. Whenever the nonzero images modulo $V$ admit a minimal dependence of size three through $S$ among distinct directions, choose one. Adjoin all but its last centered word to the current basis and enlarge $V$ to their joint span with the old basis. This preserves independence. The last word is an affine function of the basis bits in each column with at least two new inputs of nonzero coefficient.

  The probability of $T$ such steps is at most
  $ O_(S,T) (1) max_(l<=T S) M^l n(l+1)^((l+1) slash 2) (C_eta sqrt(n))^l (1-eta^2)^(T n). $
  To see this, order the $l$ basis words by steps. At each step record the subset of bit patterns of the current basis on which the indicated function gives a binary value. There are boundedly many choices since $S,T$ are fixed. For any earlier bits, fix all new inputs but two with nonzero coefficients. At least one of their four assignments fails since the four outputs take at least three values. Thus for each fixed record under independent bits the success probability per column is at most $(1-eta^2)^T$ by successive conditioning. Impose the weights and apply @mask-minor. Choose $T$ with $-T log(1-eta^2)>0.04 L$, then $delta$ with $T S delta<0.01 L$. Since $log M<=delta n+log Q$, this gives at most $e^(-0.02 L n)$.

  At termination the inverse image of each quotient line has dimension at most $T S+1$. Projection on that many coordinates distinguishes its centered words, so it contains at most $2^(T S+1)$ of them. Color the words in each such direction differently, reusing the colors across directions. Give the at most $2^(T S)$ words in $V$ separate singleton colors. In each color any $k$ or fewer distinct words are independent. Indeed a dependence of size at most $S$ would project to one containing a minimal dependence of size three through $S$, since the images in a nonsingleton color are nonzero and pairwise nonparallel. Longer minimal dependences through size $k$ have been excluded. The modular test now applies within each color. Adding the two exceptional fractions proves the lemma.
]

== Lifts at one phase <poly-lift>

Fix $(v_0,t_0) in cal(H)_h$ satisfying @odd-relations with $F_h (0)<=2$. Choose a uniform lift $(v,t) in cal(H)_g$. All averages below use all $Q^n$ lifts. Write
$ U(y)=F_(g slash 2) (y), quad V(y)=e(-t slash g) U(y+v slash g). $
To see that $F_g=U+V$, expand in characters on $C_h$,
#eq[$ F_g (y)=sum_(z mod Q) e(-z t slash g) F_h (y+z v slash g). $] <lift-sum>
Indeed the summand at $z$ is
$ frac(1,M) sum_(x in C_h) e(y dot x+z (v dot x-t) slash g). $
For each $x$ the characters in $z$ sum to $Q$ if $x in C_g$ and to zero otherwise. The terms with even $z$ sum to $U$, and those with odd $z$ to $V$.

For every fixed $y$ we claim
#eq[$ pr(abs(V(y))>e^(-0.256 Delta))<=e^(-0.19 L n). $] <lift-tail>
Write $(v,t)=(v_0,t_0)+h w$ using integer representatives. Then $w$ is uniform on a translate of the kernel of $u$ modulo $Q$. Fix the colors of $C_h$ before drawing $w$. Within one color expand the $k$th absolute moment of the odd sum using $k slash 2$ factors and their conjugates. A term with words $x_i$ and signed odd frequencies $z_i$ depends on $w$ only through the character with coefficient $sum_i z_i (x_i^top,-1)$ modulo $Q$. Averaging gives zero unless that coefficient lies in the span of $u$ modulo $Q$. This follows by eliminating an odd coordinate of $u$ and averaging over the remaining free coordinates. Group repeated words in this relation. Each word appearing once has odd coefficient, so fewer than $J$ appear once by @odd-relations. Thus $l$ distinct words require $k>=2l-J$.

There are at most $2M$ available words since $F_h (0)<=2$. With $l$ distinct words, recording the places of first occurrence gives at most $2^k (2M)^l k^(k-l)$ ordered choices. Including at most $Q^k$ frequency choices and the normalization $M^(-k)$ gives $(2Q)^k 2^l (k slash M)^(k-l)$. Since $k<M$ and $k-l>=(k-J) slash 2$, summing over $l$ and applying the triangle inequality in $L^k$ over the bounded number of colors gives
$ bb(E) abs(V(y))^k <= C^k (k slash M)^((k-J) slash 2) $
for a fixed $C$. Here $log(M slash k)>=Delta-log n>=15 Delta slash 16$. Markov's inequality bounds the logarithm of the probability in @lift-tail by
$ -(15 slash 32-0.256)k Delta+(15 slash 32) J Delta+o(n). $
Indeed $k log C=o(n)$. Since $k Delta>0.999 L n$ and $J Delta<0.01 L n$, the saving in units of $L n$ before the error is at least
$ (15 slash 32-0.256) dot 0.999-(15 slash 32) dot 0.01>0.207>0.19. $

== Integrating the two powers <poly-integrate>

#proof(of: [@continuation])[
  At step $g$ mark all lifts of points failing @odd-relations. At the other points of $cal(H)_h$ we need only treat $F_h (0)<=2$ and $I_r (h)<=Lambda_r$, as we will check by induction. Mark any lift failing
  $ F_g (0)<=F_(g slash 2) (0)+e^(-0.256 Delta). $
  This costs at most the fraction in @lift-tail at $y=0$. Starting from @initial-powers, the allowed increments sum to $o(1)$ since $Delta$ decreases in steps of $log 2$ down to at least $16 log n$. Thus it will suffice to treat lifts with $F_g (0)<=2$.

  For each lift and phase $y$ choose the least index $z$ attaining the largest modulus in @lift-sum. Put $y'=y+z v slash g$. The summands are periodic in the index modulo $Q$, since $v dot x-t$ is divisible by $h$ on $C_h$. Reindexing at $z$ therefore gives
  $ abs(F_g (y))<=Q abs(F_h (y')), quad
    abs(F_g (y))<=abs(U(y'))+abs(V(y')). $
  In particular $abs(U(y'))$ equals $abs(U(y))$ for even $z$ and $abs(V(y))$ for odd $z$. We use the first bound on two exceptional regions and the second elsewhere.

  *Small maximum.* If $abs(F_h (y'))<e^(-0.19 Delta)$, either power $j=r,n$ is bounded by
  $ (Q e^(-0.19 Delta))^r <= n^(-0.51 n) $
  eventually, since $0.19 dot 0.17 dot 16>0.51$. This contributes at most $e^(-4n)$ to $I_j (g)$ by the estimate for $P$.

  *Large odd sum.* Where $abs(V(y'))>e^(-0.256 Delta)$, use
  $ abs(F_g (y))^j<=2^n Q^r abs(F_h (y'))^r $
  by bounding $j-r$ factors by $F_g (0)<=2$. The maximizing index depends on the lift, so we cannot apply @lift-tail directly at $y'$. For a fixed lift split the integral according to $z$. On each piece translate by $z v slash g$, then extend the domain to the whole torus, retaining just $abs(V(y'))>e^(-0.256 Delta)$. This costs a factor $Q$. Now average over all lifts, counting zero contribution on the left if $F_g (0)>2$. On the right $F_h$ is fixed and the remaining indicator has mean at most $e^(-0.19 L n)$ at every $y'$ by @lift-tail. Thus the average is at most
  $ frac(2^n Q^(r+1),g P) e^(-0.19 L n) integral abs(F_h (y'))^r dif y'
    = 2^n Q^r e^(-0.19 L n) I_r (h)<=e^(-10 n). $
  Indeed the logarithm is at most $(log 2+C_0-0.003 L)n < -10n$ by @poly-masks. Using power $n$ on the right would cost too much. Mark lifts with contribution above $e^(-4 n)$ at either power. By Markov this costs at most a fraction $2e^(-6n)<=e^(-5 n)$ in each fiber tested. Including the earlier marks, uniform reduction to $h$ bounds the marked fraction at $g$ by
  $ e^(-0.01 L n)+e^(-0.19 L n)+e^(-5 n)<=e^(-4 n). $

  *Remaining phases.* Put $epsilon=e^(-(0.256-0.19) Delta)$. Here $abs(V(y'))<=epsilon abs(F_h (y'))$. The gap $0.066>1 slash 16$ makes even $n epsilon$ summable with total $o(1)$ below. Convexity with weights proportional to $1,2epsilon$ gives
  $ abs(F_g (y))^j <= (1+2 epsilon)^(j-1)
      (abs(U(y'))^j+2^(1-j) epsilon abs(F_h (y'))^j). $
  For the first term use $abs(U(y'))^j<=abs(U(y))^j+abs(V(y))^j$ by parity. Its integral is thus at most $2 integral abs(U)^j$, since $V$ is a translate up to phase. For the second term sum over the $Q$ translations. The factors $2$ and $Q$ cancel upon normalization since $2(g slash 2)=Q h=g$. Thus on an unmarked sequence
  $ I_j (g)<= (1+2 epsilon)^(j-1)
      (I_j (g slash 2)+2^(1-j) epsilon I_j (h))+2 e^(-4n). $

  *Induction.* When $h<g_0$ we have @initial-powers at $h$. Starting at $1 slash 2$, a common upper bound for all ratios $I_j slash Lambda_j$ so far therefore need only increase by a factor $1+O(n epsilon)$ at each step, since $Delta<=delta n$. The sum of $n epsilon$ is $O(n^(1-16 dot 0.066))=o(1)$ by geometric summation. Thus the ratios stay below one, justifying the bounds at $h$ throughout. Together with the mass increments this proves @two-powers.
]

= A larger band of degrees <outer-band>

Take $delta_0$ small enough for @extended-energy and @intermediate-divisor. For each admissible $t$ put
$ u=max(t,sqrt(14.7)), quad x=u slash 3+1 slash l, quad
  H_0=ceil(C_1 l), quad L=3s n+3x s R. $
Choose $C_1$ large enough for @opposite-count, independently of $t$. We seek $H_0$ disjoint triples on each side with at least $L$ mixed positions. Apply @triangles at $x+1 slash l$, since
$ B_(3x+3 slash l)=e^(-2u-6 slash l) B_u, quad
  B_u=min(B_t,n^(0.55) slash sqrt(l)). $
For the constant $C$ in @square-factor sufficiently large this is a large enough multiple of $l$ to supply $H_0+3$ triples and $lambda$ lies in $[0.81,1]$. The slack in $L$ over the threshold at $u$ will pay for all our choices of indices.

+ When $B_t>=C R$ use the ordinary first triple $J_0$ of @square-finish. Test for row triples disjoint from $J_0$ and count mixed positions of column triples only outside $J_0$. Both tests use just the exterior. Deleting $J_0$ spoils at most three disjoint row triples and costs each column triple at most three positions, less than the slack $3s R slash l$. By @triangles failure costs $exp(-Omega(B_u))$ in the ordinary law. The split sum in @square-finish with $B_u$ replacing $T$ gives $exp(-n mu-Omega(B_u))$ on $cal(E)$ even after summing over $J_0$, since $sqrt(n)+l^151=o(R)$. Take $C$ large enough that this is at most $exp(-n mu-10 R)$.
+ When $B_t<C R$ we have $u=t$. Test the first $f=floor(xi n)$ columns for the required column triples. Failure has probability $exp(-Omega(B_t))$. Absence of the family in the full table forces this failure under every permutation of columns. Thus @sample-bound below and its transpose give a cost $exp(-n H-Omega(B_t))$ on $cal(E)$, since $B_t>=C l$ absorbs the polynomial by increasing $C$.

In either case we now work in the original regular law. The families may depend on the whole table.

== Testing a sample of columns <sample-rows>

We work with columns here to use the notation of @polynomial. The conclusion applies equally to rows by transposition. Recall $cal(E)={D=1 " and " F_1^c}$.

#lemma[
  For sufficiently small fixed $xi>0$ let $1<=f<=xi n$ and let $U$ be any event determined by the first $f$ columns. For some $C,c>0$ depending only on $eta$,
  #eq[$ pr(cal(E) " and " U " under every column permutation")
    <=e^(-n H-c n)+frac(n^C,b) pr(U). $] <sample-bound>
] <sample-lemma>

Here $b=binom(n,d)$. For $m=n-f$ remaining columns absolute Fourier inversion loses $(n slash m)^(n slash 2)$. Keeping the same tilt throughout @continuation turns this loss into the density ratio $R_f (w)$ of @square-far, so averaging over independent uniform samples recovers the regular law.

#proof[
  *Choosing an independent sample.* Fix a small $xi>0$. If necessary increase $f$ to $ceil(log n)$, ignoring extra columns in $U$. Outside a negligible event the first $2f$ columns, augmented as in @poly-count, have rank at least $2f-J$ modulo two in the quotient by the span of $u$, for some fixed $J$. Indeed the probability of any ordered sample under the regular law is at most $b^(-2f)e^(O_eta (n))$ by @cost on the remaining margins, since $2f<=n slash 2$. If the rank is smaller, choose at most $2f-J$ words as a basis. Under independent uniform weight-$d$ draws each other word must belong after augmentation to their span together with $u$. This costs at most $2^(2f+1) slash b<=e^(-n H slash 2)$ per word for small enough $xi$. Sum over basis indices and choose $J$ large. By exchangeability and Markov, except on a negligible event at least half the ordered samples of $2f$ columns from a table pass. In such a sample a uniform subset of size $f$ avoids the at most $J$ nonbasis positions with probability bounded below by a positive constant. Thus a uniform ordered sample of $f$ columns has its augmented words independent with $u$ modulo two with probability bounded below.

  Take a table on the left of @sample-bound passing this test and the operator bound of @square-spread. Permute its columns uniformly. Write $Y$ for the first $f$ columns in order and $w_i$ for row $i$’s excess over $p f$. As in @square-far use
  $ q_i=p-w_i slash m, quad theta_i=log frac(q_i (1-p),p(1-q_i)), quad
    z(x)=sum_i theta_i (x_i-p), quad B_theta=bb(E)_p e^(z(x)). $
  Uniformly in the table, with probability $1-o(1)$ over the permutation,
  $ max_i abs(w_i)<=3sqrt(f l), quad z(x)<=T_0=C_eta l slash log l " for every remaining column " x. $
  The first assertion follows by sampling without replacement. For the second, fix one column $x$ and form the population $a_j=⟨x-p bold(1),Z_(dot j)⟩ slash n$. Then $sum a_j=0$, $abs(a_j)<=1$ and $sum a_j^2<=C$. At $L=(log l) slash 2$, Maclaurin's inequality bounds the exponential moment of either signed sample sum by
  $ (1+C L^2 e^L slash n)^f<=exp(o(l)). $
  Markov's inequality and a union bound give absolute sample sums at most $6l slash log l$ for all $n$ columns with probability $1-o(1)$. For sampled indices $J$ we have
  $ z(x)=-frac(n,s m) sum_(j in J) a_j + O_eta (norm(w)_2^2 slash m^2), quad
    norm(w)_2^2 slash m^2<=norm(Z)_"op"^2 f slash m^2=O(xi), $
  by Taylor expansion of $theta$ and the operator bound. Every permutation preserves the event on the left of @sample-bound. Thus at a constant factor we may require $Y in U$ passing these tests, including the bound on $norm(w)_2$ and independence modulo two with $u$.

  *The tilted transform.* Fix $Y$ for the count. Its words prescribe $w,q,theta$ and the remaining margins. Keep the same weights at every modulus up to $G$ of @poly-count, with $L$ now the constant in @poly-masks. Write $F_(g,q)$ for $F_g$ with the extra weight $W(x)=min(exp(z(x)),exp(T_0))$ on each word. In addition to @two-powers we seek $F_(g,q)(0)<=2$ and bounds at powers $r,m$,
  #eq[$ frac(1,g P) integral abs(F_(g,q) (y))^r dif y<=e^(C_0 n), quad
    frac(1,g P) integral abs(F_(g,q) (y))^m dif y <= C B_theta^m (n slash m)^(n slash 2). $] <sample-integral>
  We first check the bounds with half the constants at the starting levels from $g_0 slash Q$ to $g_0$, allowing $3 slash 2$ for the mass. Enlarge $C_0$ for both the weighted and unweighted bounds before choosing $L,Q,delta$ as in @poly-count.

  *Starting levels.* Multiplying by $exp(z) slash B_theta$ changes the bit probabilities to $q_i$. We use @good both for these probabilities and for those obtained by replacing $theta$ by $l^(1 slash 3) theta$. Since $norm(theta)_2^2=O_eta (xi)$, Hoeffding gives $B_theta<=4 slash 3$ for small $xi$, and the larger tilt has normalizer at most $exp(O_eta (l^(2 slash 3)))$. Both vectors of bit probabilities are uniformly $p+o(1)$. The proof of @most therefore applies with the same slack in @atom for large $n$ and the common bound @K with $eta slash 2$. Indeed the truncation is still about $p$, with an $o(n)$ change in the mean and in the upper bound on the logarithms of atom probabilities. The factors on the middle block now use the individual probabilities. All other bounds use only these atom, truncation and Fourier estimates. At these starting levels we need uniformity even if the imbalance list is chosen from the table. There are at most $2(n+1)^n$ tilts from the possible lists. Take this union only for separated arrays failing goodness, testing the three laws together. Failure of separation is a single event independent of the tilt. Increase $D_0$ in @most and then the separation constant to absorb the union factor. Choose the layout fraction and separation threshold separately from the sample fraction and lift modulus. Thus early failures still cost $e^(-omega(n))$ by charging at the preceding unweighted good level as in @single-count. The initial test @initial works uniformly by the same estimates.

  Write $F'_(g,q)$ for the transform using the full exponential weight. As in @initial-powers,
  $ abs(F'_(g,q) (y))<=B_theta (Psi_q (y+j v slash g)+2n^(-10)) slash pi_d $
  for some frequency $j$, with $Psi_q$ using probabilities $q_i$. At zero use $j=0$ since the product at the zero shift is one. The corresponding zero bound for the tilt $l^(1 slash 3) theta$ is $exp(O_eta (l^(2 slash 3)))$ by @K and the bound on its normalizer. Capping therefore changes the transform uniformly by at most $exp(O_eta (l^(2 slash 3))-(l^(1 slash 3)-1)T_0)=n^(-omega(1))$, since on $z>T_0$ we have $exp(z)<=exp(l^(1 slash 3) z-(l^(1 slash 3)-1)T_0)$. Now $Psi_q (0)<=(2 pi s n)^(-1 slash 2)(1+O_eta (1 slash n))$ by the quartic estimate in @sharp-normalization, since $sum q_i (1-q_i)=n s+O(1)$. The bound at $r$ follows from the two-factor estimate for $I_r$ in @poly-count. At $m$ use @varying-integral for $integral Psi_q^m$, summing over the $g$ translates after taking the power. Minkowski absorbs the errors as in @initial-powers. This gives the claimed starting bounds.

  *Lifting with the sample fixed.* Take the unweighted marks and exclusions from @poly-count first. At a step $g$ use $h=g slash Q$ and assume the required bounds at $h$. At a fixed phase the weighted odd sum has the same tail @lift-tail. Indeed the moment proof only picks up $exp(k T_0)=e^(o(n))$ since $k=O(n slash l)$. The word count still uses $F_h (0)<=2$. Over each lower point restrict to lifts admitting $Y$, meaning that all $f$ sample words lie in $C_g$. If possible, these lifts form a coset of the kernel of a map from $(bb(Z) slash Q bb(Z))^n$ to $(bb(Z) slash Q bb(Z))^f$, one congruence per word. Their fraction is at least $Q^(-f)$. Thus the fixed-phase bound loses at most $Q^f<=e^(xi n log Q)$ under this restriction. Fix $C_0$ uniformly for all sufficiently small $xi$, then $Q$ as in @poly-masks, then decrease $xi$ so $xi log Q<1$.

  Apply @poly-integrate to the fixed weighted transform at powers $r,m$ on these lifts. The two-translate identity and the $Q$-term expansion still hold word by word. Mark failures of the mass increment and of the two exceptional integral bounds there. The small-maximum estimate uses only $m>=r$. For a large odd sum, summing over translations and changing variables before averaging still gives at most
  $ 2^n Q^r e^(-0.19 L n+xi n log Q) e^(C_0 n)<=e^(-10 n), $
  increasing $L$ at the outset to leave this unit of slack.
  The remaining convexity recurrence at each of the two powers is unchanged, with the same geometrically summable errors. The target bound at $m$ is independent of the step and at least one since $B_theta>=1$. Hence @sample-integral holds at $G$ on sequences without additional marks. The additional marks occupy at most an $e^(-4n)$ fraction of points admitting $Y$ in each fiber over $h$, since we test only lower points satisfying the inductive hypotheses and @odd-relations.

  *Charging these marks.* Draw all columns independently and uniformly at weight $d$. Impose the remaining margins and divide once by $P$ from @poly-count. At a uniform point of $cal(H)_g$ all sample words lie in $C_g$ with probability exactly $g^(-f)$ by the odd minor from independence with $u$. For a first additional mark charge the remaining columns at $g slash 2$ where @two-powers holds. With $alpha=(n-m) slash (n-r)=O(f slash n)$, Hölder gives $I_m<=I_r^alpha I_n^(1-alpha)<=e^(O(f+1))$ there. Thus as in @slice-integral the probability for independent uniform remaining words of membership and the remaining margins, divided by $P$, is at most $(g slash 2)^(1-m)e^(O(f+1))$. Summing over marked points gives
  $ e^(-4n+O_eta (f+1)) g^(n-f)(g slash 2)^(1-m)<=e^(-2n). $
  Here $xi$ is sufficiently small after fixing $C_0$. Average over $Y$ with its original mass $b^(-f)$ per list. Thus no union bound over samples is needed for the additional marks. The $O(n)$ steps give a negligible error.

  *No additional mark.* Fix the first words and a point at $G$ satisfying @sample-integral. Under the law $pr_0$ of $m$ independent uniform weight-$d$ columns let $L_0$ require the remaining margins and membership in $C_G$. The remaining centered columns sum to $-w$ on $L_0$. Thus if each remaining $z(x)<=T_0$, the caps are inactive and the weights multiply to $exp(-theta dot w)$. Positivity and Fourier inversion give
  $ frac(pr_0 (L_0 " and all " z(x)<=T_0),P)
      <= frac(exp(theta dot w),P) bb(E)_0 [bold(1)_(L_0) product_(j=f+1)^n W(X_(dot j))]
      <= C G^(1-m) R_f (w). $
  For these samples $R_f (w)<=C_eta n b^f pr("sample"=Y)$ by @square-far. Hence the sum of $b^(-f) R_f (w)$ over them is at most $C_eta n pr(U)$ in the original regular law. The fraction of points at $G$ admitting each such sample is $G^(-f)$. Sum over the $G^n$ points and divide by the multiplicity $G^2 slash 2$ from @poly-count. Translation and odd scaling preserve the weighted transforms for the fixed sample. This gives at most
  $ C n G^(n-2) G^(1-m) G^(-f) pr(U). $
  This gives @sample-bound since $G>b slash (2 n^16)$.
]

== Paying for small coefficient differences <outer-gaps>

The $H_0$ triples might have gaps smaller than $e^(-sqrt(n))$. Apply @tiny-pairs at $M=N_1=rho_3 n$ with $0<rho_3<rho_2$ small enough below. Then $h_M=O(l)$, but the loss $e^M$ in @refill-bound exceeds $e^R$. We test the exterior of the triple as well.

*Real frequencies on a subset.* Fix $0<c_0<eta(1-eta)$. For $I subset.eq [n]$ put $D_(y,I)(t)=min_u sum_(i in I) norm(t y_i+u)^2$. With sufficiently small constants $gamma',rho_4,rho_3$ chosen in that order, put $alpha'=rho_4 sqrt(n)$. For eligible $y$ as in @square-spread we may impose, outside negligible exceptions,
#eq[$ D_(y,I)(t)>=min((gamma' t)^2,(alpha')^2) quad
  (abs(I)>=c_0 n, quad abs(t)<=2e^(N_1)). $] <subset-phases>

Fix $I$ of size $d_0>=c_0 n$. A violation gives $0<t<=2e^(N_1)$, $abs(u)<=1/2$ and an integer vector $w$ on $I$ with
$ norm(t y_I+u bold(1)-w)_2<=min(gamma' t,alpha'). $
For $t<L_0$ the vector $w$ has support at most $20 L_0^2$ as before. Thus $y$ is within $epsilon=gamma'$ of a subspace of dimension at most $n-d_0 slash 2$, allowing arbitrary entries off $I$ and on this support, and a constant elsewhere. Take $20rho_0^2<c_0 slash 3$ from the outset. For $L<=t<=2L$ on the remaining dyadic scales, $norm(w)_2<=C(L+sqrt(n))$. Ball volume gives at most $(C_(c_0) (1+L slash sqrt(n)))^(d_0)$ choices. For each, $y$ is within $epsilon=alpha' slash L$ of a space of dimension at most $n-d_0+2$, allowing the span of $w$ and the constants on $I$.

Cover the unit ball of each such space of dimension $j$ at mesh $epsilon$ in $(C slash epsilon)^j$ balls. In each enlarged ball meeting the centered unit vectors with $d(y)>e^(2N)$ take a fixed representative of that kind. At $r=C epsilon$ we have $2 slash r<e^(2N)$ and $cal(T)_(1 slash r)<=C_eta epsilon slash gamma$ as before. By the operator bound and @real-margin with omissions the total per space is at most
$ exp(O_eta (n)) epsilon^(n-j), $
including the net and the lost powers since $log(1 slash epsilon)<=2N$ eventually. The implicit constant is independent of the three new parameters. For $t<L_0$ take $gamma'$ small. On the dyadic scales take $rho_4$ so small that $C_(c_0) (1+L slash sqrt(n)) epsilon$ is as small as needed. This absorbs the choices of $w$ and all $e^(O(n))$ remaining choices, proving @subset-phases. Take $rho_3$ also small compared with $rho_4^2$.

*An exterior test.* Return to the orientation $diam(a)>=diam(b')$. Write
$ g=g_(i j k), quad d_J=max_(r,s in J) abs(a_r-a_s) slash diam(a) $
for a triple $J=(i,j,k)$, ordered to attain the maximum at its first pair. Its common divisor is unchanged by reordering. We consider $e^(-N_1) slash 2<=d_J<=1$ and $g<=e^(delta_0 n)$. Put $j_0=floor(-log d_J)$. We construct an event $U_(J,j_0)$ depending only on the exterior, required for this value of $j_0$ after the preceding exclusions.

There are two exterior rows $r,s'$ with $abs(a_r-a_(s'))>=diam(a) slash n$. Otherwise subtracting one exterior entry makes the vector supported on $J$ up to an error of norm at most $diam(a) slash sqrt(n)$. After projecting and normalizing this contradicts the sparse exclusion in @square-spread. For each exterior pair form a three-dimensional space $V$ orthogonal to the constants, the other $n-5$ exterior rows and the sum of the pair. These are at most $n-3$ constraints. Choose $V$ by a fixed rule from these data alone. Let $I$ be the disagreement positions of the pair. We can require $abs(I)>=c_0 n$ by the pattern test, and @subset-phases for every unit vector in $V$ on this $I$, since these vectors are eligible. Also
$ norm(op("proj")_V X_r)_2<=3n^2 e^(-j_0). $
Indeed the relation with coefficients $a-a_i bold(1)$ has constant image. Project it onto $V$. Apart from $(a_r-a_(s'))op("proj")_V X_r$, only the terms on $J$ remain. Their total norm is at most $3 sqrt(n) diam(a) d_J$. Let $U_(J,j_0)$ require some pair passing the size, frequency and projection tests. These tests omit the condition on $a_r-a_(s')$, which served only to prove necessity.

Estimate the union over fixed pairs. For each, condition on all other rows, including $J$, and on the sum of the pair. This fixes $V,I$ and the frequency test using only data outside $J$. On $I$ row $r$ is uniform with half its bits one, so we may use independent fair bits at polynomial cost. Apply the squared sinc test of @square-spread in three orthonormal coordinates of $V$ at radius $r_0=6 n^2 e^(-j_0)$. Its product is bounded below by a positive constant on the required ball. Fourier inversion bounds the probability under independent bits by
$ C r_0^3 integral_(norm(xi)_2<=sqrt(3) slash r_0)
    exp(-c min((gamma' norm(xi)_2)^2,(alpha')^2)) dif xi <= C_eta r_0^3. $
Indeed a nonzero frequency $xi$ uses the unit vector in its direction in $V$, so @K and @subset-phases apply at $t=norm(xi)_2$. The frequencies have norm at most $2e^(N_1)$ and the volume times $exp(-c (alpha')^2)$ tends to zero. Summing over pairs gives
$ pr(U_(J,j_0))<= n^C e^(-3j_0). $

Return to the exterior of $J$ alone. For each fixed bin and divisor both $U_(J,j_0)$ and $V_(J,g)$ are now known. Apply @refill-bound to their intersection, using the smaller of the last bound and @three-zero. In @square-plane the line count is proportional to the reciprocal of the gap threshold, so for this count replace $beta$ there by $e^(-j_0-1)$. For fixed $J$ with $w_J>=L$ the resulting probability, summed over the indicated bins and divisors, is at most
#eq[$ n^C 3^(-L) sum_(0<=j_0<=N_1+1) e^(j_0)
   sum_(g>=1) g min(e^(-3j_0),g^(-3)) <= n^(C+2) 3^(-L). $] <outer-refill>
Split the inner sum at $e^(j_0)$ to get $O(e^(-j_0))$. The power three in each of the two estimates is important. No independence of the tests was assumed.

== Intermediate divisors <intermediate-divisor>

We discard any triple for which $g_(i j k)$ has a divisor $h_0$ in $[exp(delta_0 n slash 3),exp(2 delta_0 n slash 3)]$. This costs a negligible probability on $cal(E)$. Thus
#eq[$ g_(i j k)>e^(delta_0 n) quad ==> quad
  "some prime" P>e^(delta_0 n slash 3) " divides " g_(i j k), $] <large-prime>
by multiplying factors until the product first reaches $exp(delta_0 n slash 3)$.

To count tables with a divisor $h_0$ in this interval use @extended-test and adjoin binary digits to that modulus. The three equal coefficients modulo $h_0$ save a factor $h_0^2$ at the last step. We sum over fixed $h_0$ and triples, without conditioning on divisibility. We count the points of @poly-count along $g=h_0 2^j$, beginning at $h_0$, and require the three coefficients equal modulo $h_0$ in the final count. The primitive vector $a$ in @square-plane, translated by one entry, has integer constant image. Before reduction it satisfies the equation defining $cal(H)_g$. The coefficient row $u$ in @poly-count is primitive, so the sizes of the groups and uniform reductions there follow by unimodular elimination. For a weight-$d$ word the augmented word row and $u$ are independent modulo every prime since both bits occur. Thus the membership probability still follows by a unit minor at each prime power.

*Starting at $h_0$.* Use the single relation layout with two reserved entries of opposite parity, leaving them free in the count. We require both parities to occur $Omega(n^(1 slash 4))$ times on $I_2$ as in @single-count. We may also require that this block retain a fixed fraction of $E(z)$ for every nonzero frequency at $h_0$. Indeed for any fixed shift the squared distances have sum at least $E(z)-1$ off the two reserved positions and lie in $[0,1]$. By Maclaurin's inequality as after @equations the probability that the block sum is below $c_xi E(z)$ is at most $exp(-c_xi E(z))$ for suitably small $c_xi>0$. Sum over shifts on a mesh of step $n^(-2)$, which changes the total by $O(1 slash n)$. Since $D(z)<=4pi^2 E(z)$, take $8pi^2 c<c_xi$ in @extended-test. Summing over the mesh and all nonzero frequencies then costs at most $O(n^2) e^(-c l^(3 slash 2)) B_c (h_0)=o(1)$. The parity test succeeds with probability tending to one as before. Hence a fixed layout suffices for a factor two.

We then have separation at $h_0$ for any fixed threshold in @single-count. For goodness suppress all but one character at each phase vector as in @triple-charge. Restoring the truncation costs $O(h_0 e^(-c_xi' n))$. First choose $C_0,L,Q$ and the thresholds of @odd-relations, then $delta$ and the layout fraction $xi$, then $c$ as above. Finally take $delta_0$ sufficiently small for @extended-test, $delta_0<c_xi' slash 2$ and $delta_0<(1-delta)H(eta) slash 2$. This makes the truncation error exponentially small and leaves room for all starting levels of @continuation. Use the same $g_0,G$ as in @poly-count rounded down along the new progression. Up to $g_0$ proceed as in @single-count with these details for the two early stops.

+ In @masks require independent binary masks modulo every prime divisor of $g$. Each span of fewer than $j$ previous masks has at most $2^j$ binary points by coordinate projection. There are at most $O(n)$ primes, so the mass requirement holds with this extra factor by taking $c_1$ slightly smaller. Surjectivity at each prime power follows by a unit minor there, and hence simultaneously by the Chinese remainder theorem. This proves @most with the same conclusions since the proof uses no other property of the group. It is uniform in the two reserved entries. At a first accepted bad array count its predecessors with the loss $2^n$ as in @single-count. Even allowing all $g^n$ arrays, each with at most $n$ targets, costs only an extra $e^(O(n))$ against the $e^(-Omega(n l))$ fraction, by @inversion.
+ If separation first fails at $2g$, the offending frequency is odd and has order a power of two times an odd divisor of $h_0$. Its order cannot divide $h_0$, by the initial test. In particular it is even. At order at most $n^(1 slash 16)$ the disjoint parity pairs give energy $Omega(n^(1 slash 8))$ at every shift. Otherwise doubling the phases gives a frequency of order at least $n^(1 slash 16) slash 2$ at $g$ with shifted energy $O(l)$. For uniform independent entries, each phase is uniform on a grid of that order. After rounding the shift to mesh at most $n^(-1 slash 16)$ all but $O(l n^(1 slash 8))$ phases must be within twice this distance of zero. Each costs $O(n^(-1 slash 16))$. Even including all exceptional sets, shifts and frequencies this gives fraction $e^(-Omega(n l))$. Charge at $g$ as in the first stop.

*Continuing.* The bounds @initial-powers hold throughout the required starting levels. In @continuation the proof of @mask-minor works for every modulus. The small lift factor $Q$ is still a power of two. The only additional detail concerns the proof of @lift-tail. Given a point at the lower modulus, the free lift variables there still satisfy one equation modulo $Q$, with coefficient row $u$ having an odd entry. Thus the powers, marked fractions and first-mark costs hold unchanged. In particular all early failures and first marks cost at most $e^(-2n)$ per step.

At $G$ there are at most $n G^n slash h_0^2$ points with the prescribed equalities by the row-sum constraint. Translation and unit scaling preserve these equalities and the word sets. The primitive differences distinguish all $G phi(G)$ resulting points, where $phi$ is Euler's function and $G slash phi(G)<=1+log_2 G$ as in @three-zero. Dividing the incidence bound @slice-integral by this multiplicity gives at most $n^C slash (b h_0^2)$. Since $sum_(h_0>=D) h_0^(-2)=O(1 slash D)$, summing over the interval, positions, steps and both orientations costs $O(n^C exp(-delta_0 n slash 3) slash b)$ as claimed.

== Large primes seen from the other side <opposite-count>

Fix a column triple $K$. Its exterior determines the two-dimensional space $T_K$ orthogonal to the exterior centered columns, modulo constants. For each row triple $J=(i,j,k)$ write
$ pi_J (v)=(v_i-v_j,v_i-v_k). $
We also use these definitions over prime fields of characteristic greater than $n$ where the indicated columns are independent. If $P$ divides $g_(i j k)$ then $a$ gives a nonzero direction in $T_K$ over that field, killed by $pi_J$. If $pi_J$ vanishes on the whole plane, the test gives no information about the direction. We first bound how often this happens. This step uses only the first exterior from @square-finish. Recall $r_0$ from @extended-energy.

#lemma[
  On $cal(E)$, except at cost $e^(-n H-c n)+exp(-n mu-omega(R))$, the following holds in the orientation $diam(a)>=diam(b')$. Take the ordinary first triple $J_0$ in @square-finish. Fix any row triple $J$ disjoint from $J_0$, and a prime $P>e^(delta_0 n slash 3)$ not dividing $g_(J_0)$ at which the rank of $Z$ is $n-2$. Among disjoint $K$ with independent exterior columns over $bb(F)_P$, the number with $pi_J (T_K)=0$ is less than $h=ceil(C_2 l)$, with $C_2$ fixed sufficiently large.
] <rare-collapse>

#proof[
  We will exhibit an event depending only on the exterior of $J_0$, of probability at most $exp(-c T)$ in the regular law for some $c>0$. First suppose the asserted bound on the number of triples fails. We use the whole table to show that some choice of triples and row differences works. For the probability estimate fix their indices and signs in advance and sum over them at the end. Applying @square-finish to the resulting exterior event will give the lemma.

  Use column coefficient vectors modulo constants. Let $V$ consist of those orthogonal over $bb(F)_P$ to the centered rows outside $J_0 union J$. These $n-6$ rows are independent. Indeed the left kernel is spanned by the constants and $a$, whose reduction is nonconstant by primitivity. It is nonconstant even on $J_0$ since $P$ does not divide $g_(J_0)$. Hence $dim V=5$.

  *What the failed tests imply.* Take a family $cal(K)$ of $h$ disjoint triples failing the test, with $h>=h_N$ from @full-wedge. By @extended-energy every nonzero vector in $V$ has nonzero image under $pi_K$ on all but at most $r_0$ of these triples.

  Define $D(x,y)$ as the list of determinants of $pi_K (x),pi_K (y)$, one for each $K in cal(K)$. Since $pi_J (T_K)=0$, both $e_i-e_j,e_i-e_k$ belong to the span of the exterior centered columns of each $K$. Fix one pair of solutions of $Z x=e_i-e_j$, $Z y=e_i-e_k$. For each $K$ compare them with solutions supported outside $K$. The differences lie in $ker Z=op("span"){bold(1),b'}$ by rank and primitivity. Thus $pi_K (x),pi_K (y)$ are both multiples of $pi_K (b')$, even though the exterior solutions may vary with $K$. Hence $D$ vanishes on pairs from the three-dimensional subspace
  $ W=op("span"){b',x,y} subset.eq V. $

  We next arrange to recover a subspace containing $b'$ after hiding one additional row equation, with the prime initially unknown. For a list $u$ on the $n-6$ row positions let $w(u)$ solve the equations on those rows with prescribed image $u$, using a fixed linear right inverse. Write $D(V,V)$ for the span of the lists from pairs in $V$. Define
  $ L_u : V arrow.r bb(F)_P^(cal(K)) slash D(V,V), quad v arrow.r.bar D(w(u),v) mod D(V,V). $
  We can take $u$ to be a sum of at least one and at most five disjoint differences $e_r-e_s$ with $L_u$ injective. We will choose several such supports to cover the columns.

  *Choosing the differences.* For $0!=v in V$, as $w$ varies freely we can prescribe the pairs $pi_K (w)$ independently by disjointness. Thus the rank of $w arrow.r.bar D(w,v)$ is the number of $K$ with $pi_K (v)!=0$. Passing to the quotient loses at most $binom(5,2)=10$ dimensions and makes the map factor through the image $u$ on the $n-6$ rows. If $a_0$ positions are already used, the remaining differences span a space of codimension $a_0+1$ there, since their sum of coordinates is zero.

  When $a_0<=8$ the images $L_u v$ of the remaining differences span at least $h-r_0-10-a_0-1>20$ dimensions.

  Choose disjoint differences $u_1,dots,u_5$ and linear functionals $f_j$ on the target of $L_u$ so that $f_j L_(u_i)=0$ for $i<j$ and the five forms $f_j L_(u_j)$ on $V$ are independent. At step $j$ take a nonzero $v$ killed by the preceding forms, possible since $dim V=5$. The preceding maps have images spanning at most $5(j-1)<=20$ dimensions. By the bound above some available difference $u_j$ sends $v$ by $L_(u_j)$ outside that span. Choose $f_j$ killing the span but not $L_(u_j) v$. This gives the required independence.

  In a basis of $V$ form the determinant with rows
  $ f_j L_(sum_(i=1)^5 t_i u_i)=sum_(i=j)^5 t_i f_j L_(u_i), quad j=1,dots,5. $
  The coefficient of $t_1 dots.c t_5$ is the nonzero determinant with rows $f_j L_(u_j)$, since only row one can supply $t_1$, then only row two can supply $t_2$, and so on. Inclusion and exclusion over the binary choices of the $t_i$ extracts this coefficient since the degree is five. Thus some nonempty subset sum gives an injective map.

  *Covering the columns.* For such a sum $u$ let $I_u$ consist of columns whose bits on its support are exactly the indicator of its positive or negative positions. We can arrange that $O_eta (l^5)$ injective choices have sets $I_u$ covering every column. Outside the ten endpoints and $J_0 union J$, choose five disjoint pools of $O_eta (l)$ rows so each column sees both bits in every pool. Random disjoint samples work with positive probability by density and a union bound.

  For any column, orient each of the five chosen differences from a one to a zero, allowing sign reversal. If its endpoints agree, first write it as a sum of two differences via a row of the opposite bit in the corresponding pool, and orient the two separately. The coefficient of $t_1 dots.c t_5$ above is multilinear in the five differences. Thus some choice of one oriented difference per index retains a nonzero coefficient. Their supports are disjoint. By inclusion and exclusion some nonempty subset sum $u$ has $L_u$ injective and the given column lies in $I_u$. The number of possibilities for these sums over all columns is $O_eta (l^5)$ by the sizes of the pools.

  *Hiding an equation.* Fix $J_0,J,cal(K)$ and one possible signed sum $u$ of disjoint differences. Expose all rows outside its support, including $J_0,J$, and the projections off $u$ of the columns on its support. We do not condition on $u$ having passed the injectivity test. With $J_0,J$ omitted, the projected equations define
  $ V^+=V+op("span"){w(u)} $
  of dimension six at the true prime. Indeed the image on the $n-6$ rows must lie in the line of $u$. Projection uses a denominator $u^top u<=10$, invertible since $P>n$. Its real analogue also has dimension six by real independence. The alternating map $D$ on this real space has rank fifteen by @full-wedge, since after centering its directions are orthogonal to all but at most sixteen rows. Over $bb(F)_P$ it has smaller rank since $D(W,W)=0$.

  Thus these projected equations supply only polynomially many candidates for the prime. Indeed fix one coordinate to zero to remove constants. Clear denominators and solve the independent equations over the rationals by a maximal minor, multiplying through to obtain six integral basis vectors over the rationals. The minor and the entries of the vectors are bounded by $e^(O(n log n))$ by Hadamard. Unless the prime divides the minor the vectors still give a basis over the field. It must then divide a nonzero determinant of order fifteen for their alternating map, also bounded by $e^(O(n log n))$. Both integers use only the projected equations and the triples in the family.

  Recompute the projected space at each candidate prime. When it has dimension six compute the kernel of $D$ on $Lambda^2 V^+$. For the true prime and an injective $L_u$ this kernel lies in $Lambda^2 V$. Indeed writing an element as $B+w(u) ∧ v$ with $B in Lambda^2 V$ and $v in V$, its vanishing forces $L_u v=0$. The kernel also contains $Lambda^2 W$. Thus contracting its elements with all linear functionals gives a known span contained in $V$ and containing $W$. Here contraction sends $x ∧ y$ to $f(x)y-f(y)x$. Thus the span can be computed before testing the hidden equation. For the successful choice it contains $b'$ and the hidden equation holds throughout the span.

  *Testing one of the concealed equations.* On the support of $u$ the two possible fillings in each unfixed column are the indicators of the positive and negative supports of $u$, since they must differ by a multiple of $u$. Let $I_u$ be the set of such columns. Conditional on the data the choices are independent fair bits conditioned to have a prescribed total. The total is fixed by any one of the row sums on this support. Conversely it suffices, since both alternatives have the same column sum and the data come from an actual table.

  We may require the frequencies of all patterns on at most twenty rows of the exterior of $J_0$ to be within $l^(-80)$ of product frequencies. Failure is an exterior event of probability $exp(-Omega(n slash l^160))$ by @few and Hoeffding. These frequencies imply $abs(I_u)>=c_eta n$ with the two alternatives used in proportions $1 slash 2+o(1)$, since $u$ has equally many positive and negative entries. For the hidden test require only this size bound and a proportion in $[1 slash 3,2 slash 3]$, both visible from the projections and row sums. Use independent bits of that proportion and condition on the total at polynomial cost by Stirling. Testing a fixed nonconstant vector $v$ in the known span on any one row with nonzero coefficient in $u$ costs at most a polynomial times
  #eq[$ B_u (v)=frac(1,P) sum_(z mod P) exp(-c sum_(i in I_u) norm(z v_i slash P)^2) $] <partial-mod>
  by @K with fixed small $c>0$. Here and below one may use any fixed representative of the vector, since the row totals are prescribed.

  For @partial-mod some injective choice allows $B_u (b')<=exp(-n slash l^66)$. Indeed use the same representative of $b'$ throughout. Partition all the coordinates among the covering sets, with parts $S_u subset.eq I_u$. Let $rho(S)$ be the return probability for a sum on $S$ weighted by $b'$ with independent bit differences as in @square-energy. Each Fourier factor is bounded below by $exp(-C c norm(z b'_i slash P)^2)$ for fixed large $C$. Thus $rho(S_u)>=B_u (b')^C$ by inclusion and Jensen. Independence and @K give
  $ product_u B_u (b')^C<=product_u rho(S_u)<=rho([n])<=T_P (b')<=e^(-2A) $
  by @square-anti, proving the claim since $A=n slash l^60$.

  For fixed $J_0,J,cal(K),u$ omit $J_0,J$ when listing candidate primes and computing the spans from the projected data. For each candidate select by a fixed rule a nonconstant vector in the computed span meeting the $B_u$ bound, allowing all translates. Skip the candidate if none exists. Here $b'$ proves existence for one choice but plays no part in the selection. Reveal the hidden bits and test one centered row of the support for orthogonality to the chosen vector. The event uses $J_0,J$ only as indices. Their entries were exposed solely to fix the conditional law of the bits. Its conditional probability is at most $n^C exp(-n slash l^66)$ per candidate. Summing over polynomially many candidates and $exp(O(l^2))$ choices of indices and signs, then adding the exterior pattern failure, gives $exp(-Omega(T))$ as required.
]

*Filling three rows.* Take families of $H_0=ceil(C_1 l)$ disjoint triples on each side with $w>=L=3s n+3x s R$. Work on $cal(E)$ in the orientation $diam(a)>=diam(b')$ after all preceding exclusions. Order each row triple $J$ at its largest difference and use $d_J$ from @outer-gaps. If any row triple satisfies both
$ d_J>=e^(-N_1) slash 2, quad g_J<=e^(delta_0 n), $
then @outer-refill and summation over the triples give probability at most $n^C 3^(-L)$.

*Filling three columns.* Otherwise we claim the remaining probability is at most
#eq[$ exp(O_eta (l^2)) 3^(-L). $] <opposite-refill>
We will choose one column triple $K$ and
$ h_*=ceil(18 l slash delta_0)+1 $
row triples, each providing a distinct prime. The product of the chosen primes exceeds $exp(6 n l)$.

*Choosing the triples.* Discard row triples meeting $J_0$ or failing the gap. This removes at most $3+h_(N_1)=O_eta (l)$ by @tiny-pairs applied to the centered unit vector along $a$. For each survivor choose a prime $P>e^(delta_0 n slash 3)$ dividing $g_J$ by @large-prime. Each prime occurs on fewer than $r_0$ disjoint triples by @extended-energy. Thus we may keep an arbitrarily large fixed multiple of $l$ triples with distinct primes by choosing $C_1$ large. Discard those whose primes divide $g_(J_0)$ or a fixed nonzero minor of order $n-2$ of $n Z$. This costs $O_eta (l)$ more by Hadamard.

For each remaining row triple, @rare-collapse excludes fewer than $h$ column triples with independent exterior over its field but $pi_J (T_K)=0$. Choose $C_1>2C_2$. By averaging choose a column triple $K$ avoiding this exclusion on at least half the remaining row triples. A nonzero maximal minor of the exterior columns of $n Z$ eliminates at most $O_eta (l)$ more of their primes, leaving independent exteriors over their fields. Finally, for this $K$, fewer than $h_N=O_eta (l)$ row triples fail to give a map $pi_J$ of rank two over the rationals by @full-wedge. All these implicit constants are independent of $C_1$. Keep $h_*$ of the surviving row triples.

*Recovering the line.* Fix the indices of $K$ and those row triples before conditioning on the columns outside $K$. The exterior determines $w_K$ and the equations for the centered plane. Use as equations the transposed exterior columns of $n Z$ and the row $bold(1)^top$, of joint rank $n-2$. By maximal minors compute two integral vectors spanning the plane over the rationals. For each named $J$ the determinant $D_J$ of their images under $pi_J$ is nonzero by the rational rank test, and $abs(D_J)<=e^(O(n l))$ by Hadamard.

The prime supplied by $J$ divides $D_J$. Indeed over its field both integral vectors are in the plane by reduction. There $pi_J$ has rank exactly one, since it is nonzero but kills the reduction of
$ z=n a-(sum_i a_i)bold(1), $
which is nonzero by primitivity and $P>n$. Thus $D_J$ gives $O_eta (l)$ prime candidates. Fix any one tuple of distinct such primes. Two completions passing these tests give proportional vectors $z$ modulo each of them, since the kernel of $pi_J$ on the plane is a line. Every two-row minor of the two vectors is divisible by their product, yet has magnitude at most $e^(6 n l)$ by @square-plane. All vanish. Thus the real lines agree. Each gives at most six completions by the transposed one-line argument of @square-plane.

Divide by the lower bound $3^(w_K) slash (n+1)^2$ on regular fillings. Average over exteriors and sum over the at most $n^(3+3h_*)$ choices of indices and $(C_eta l)^(h_*)$ prime guesses per exterior. This proves @opposite-refill.

== Using the two counts <outer-finish>

#proof(of: [@square-error and @outer-error])[
  With both families present the losses in the two counts have logarithm $O_eta (l^2)=o(R slash l)$. Thus their sum over both orientations, including the $exp(-n mu-omega(R))$ errors of @square-finish and @rare-collapse and the $exp(-n mu-10R)$ term in @outer-band, is at most
  $ exp(-n mu-t s (log 3) R-c R slash l), $
  since $3x>=t+3 slash l$ and $s>=eta(1-eta)$.

  The cost in @intermediate-divisor is negligible. All other exclusions cost at most $exp(-n H-Omega(n))$ except when $B_t<C R$, where missing families cost $exp(-n H-Omega(B_t))$ by @sample-bound. These prove @square-error and @outer-error.

  At $n(H-mu)<=t s (log 3) R$, dividing by the leading pair probability $2 A_1=Theta_eta (n^(5 slash 2) e^(-n H))$ bounds the relative error from tables without links by
  $ O_eta (n^(-5 slash 2)) (e^(-c min(n,B_t))+e^(-c R slash l))=o(1). $
]

= Beyond the polynomial estimate <fine>

#theorem[
  Under the hypotheses of @poly-rate, for any fixed
  $ frac(1,2(2-sqrt(e)))<beta<=1.5 quad "we have" quad
    pr(D>=1)<=C_(eta,beta) n^(1+beta) slash b. $
  At every dense degree the conditional probability of a link given singularity is at least $c_(eta,beta) n^(1-beta)$. For example $beta=1.424$ works.
] <fine-rate>

We resume the count at $G$ of @poly-count. The remaining $O(log n)$ binary digits allow two changes to the proof. First we bound the fraction of short lists with a modular relation. This lets us take a higher moment. Second, we keep the volumes of level sets of the Fourier transform. Following a large value back through the lifts, we can bound the cost of adding two large terms as a function of their size. At the last step we bound the integral on average.

Use $l=log n$. Choose $0.95<rho<1$ close enough to one, then $0<tau<0.001$ small enough that
$ beta(1+rho-e^(rho slash 2))>1 slash 2+6 tau beta. $
This is possible precisely because of the strict bound on $beta$. All constants may depend on $eta,beta$. Run from $G$ to
$ G'=max{2^t:t in bb(N), 2^t<=b slash n^(1+beta)}. $
We call a point at a modulus $g$ surviving if the tests so far pass at its reductions. At $G$ start afresh, requiring only @two-powers from $G slash Q$ through $G$, where $Q$ is a new fixed power of two with $L=log Q>=100 slash tau$. These levels are covered by @continuation since $G slash Q>g_0$ eventually. We charge the earlier exclusions separately, so no invariance of the old layout or marks is needed. Above $G$ we will mark a fraction at most $e^(-4n)$ at each step, under uniform measure on all of $cal(H)_g$. Survival, defined by avoiding those marks as well, will depend only on the word sets at the relevant levels.

== Lists at polynomial sizes <fine-lists>

At a lower power of two $h$ between $G slash Q$ and $G'$ put
$ M=b slash h, quad D_h=log M, quad k=2 floor(frac(L n,D_h-l)). $
Then $(1+beta)l<=D_h<=17 l$, $k=O_L (n slash l)$ and
$ k(D_h+l)<=2 L n(beta+2) slash beta<5 L n. $
Use the word row $r_x=(x^top,-1)$ and the row $u$ of @poly-count. As in @poly-masks, independence means rational independence of the centered words. Outside a fraction at most $e^(-9n)$ of points at $h$, the set $C_h$ can be colored with a bounded number of colors with the following properties.

+ Any $k$ or fewer distinct words in one color are independent.
+ For each $j<=k$ the number of ordered lists of $j$ distinct words of one color with
  $ lambda_0 u+sum_x lambda_x r_x=0 " modulo " Q $
  for some coefficients with at least $J$ odd $lambda_x$ on the words is at most $M^j e^(-(1-tau) L n)$, with $J$ fixed and sufficiently large.
+ In each color, after removing $O(k_0)$ words, every set of at most $k_0=2 floor(c_0 n slash l)$ distinct remaining words has its rows independent with $u$ modulo two. Here $c_0>0$ is a sufficiently small constant.

*Rational independence.* Use the proof of @odd-relations through the long minimal dependences, with $S$ so large that the test on each remaining column costs at most $Q^(-12)$. The determinant and weight factors in @mask-minor and the list count, together with $M^j$, cost at most $exp(k(D_h+l)+o(n))$ even at $j=k$. Thus long minimal dependences through size $k$ cost at most $e^(-6L n)$. The short-dependence coloring in @odd-relations works unchanged. For fixed $S,T$, $M^(T S)=e^(o(n))$, so choosing $T$ large makes failure cost at most $e^(-12n)$.

*An index bound.* To keep the loss in @mask-minor small we need the following observation. Outside a fraction at most $e^(-6 L n)$ of points at $h$, for every independent list of $j<=k$ admitted words, the matrix with their rows and $u$ has all its Smith factors of two-adic valuation bounded by a fixed constant $A$. For a fixed list passing this test the probability of admission is at most $2^(A(j+1)) h^(-j)$, by diagonalizing the equations and dividing by $h^n$ as in @mask-minor.

Indeed take $q=Q^12$, choose $J'$ with $C_eta slash sqrt(J')<=1 slash q$ for the character bound in @poly-masks, and take $A$ so large that $2^A slash q>(J')^(J' slash 2)$. If the index test fails, there is a combination of the rows vanishing modulo $2^A$ with an odd coefficient, necessarily odd on some word since $u$ is primitive. At least $J'$ word coefficients have additive order at least $q$. Otherwise reduce modulo $2^A slash q$ and subtract the first of the $n$ bit columns from the others. This kills the constant row. The restricted word rows remain rationally independent, since centering subtracts their means. The coefficient of at least one word is odd. A nonsingular square minor on the surviving rows has absolute determinant at most $(J')^(J' slash 2)$, yet the modulus divides it by the adjugate identity and the odd coefficient.

For each fixed combination and independent Bernoulli bits the chance of its congruence in each bit column is at most $2 slash q$. In the Hölder proof of @poly-masks each chosen coefficient gives a grid of size its additive order, so the bound is $1 slash q+C_eta slash sqrt(J')$. The choices of coefficients cost $2^(A(j+1))=e^(o(n))$. Impose the weights and use the original @mask-minor, at total cost including the choices of words at most $exp(5 L n+o(n))$ against $(2 slash q)^n$. This gives the claimed exception.

*Few modular relations.* Count independent lists passing the index test. In independent draws of weight-$d$ words, the chance of the second condition's relation for a fixed list length $j$ is at most
$ Q^(j+1) (2 slash Q)^floor((1-0.1 tau)n) e^(o(n)). $
Indeed for each choice of coefficients test the first $floor((1-0.1 tau)n)$ columns of independent bits at cost $2 slash Q$ each by taking $J$ large. Impose the weights using the remaining columns at cost at most $(C_(eta,tau) slash sqrt(n))^j$ by Stirling at a mode. Dividing by $pi_d^j$ then loses just $e^(o(n))$. Multiply by $b^j$ and the improved admission bound. The expected count is at most $M^j e^(-(1-0.2 tau) L n)$. Markov at the stated threshold costs at most $e^(-0.8 tau L n)$ per length.

*Independence modulo two.* Fix an integer $A_0$ with $A_0 H(eta)>40$ and then $c_0$ so small that $A_0 k_0<=k$ and $k_0 log M<=n H(eta) slash 4$. Exclude $A_0$ disjoint nonempty lists, each of length at most $k_0$, whose union is independent over the rationals and passes the index test but with the sum on each list lying in the span of $u$ modulo two. For independent draws each sum condition costs at most $2 slash b$, since the last word is determined up to two choices. At total length $j$ the expected count is at most $e^(o(n)) M^j (2 slash b)^(A_0)$ including the divisions into lists. Concatenate the lists in order and record the cut positions. Within one color any such union has size at most $k$, so the preceding independence and index tests apply. This costs at most $e^(-20n)$ summed over lengths. In each color remove the union of a maximal family of disjoint such lists. The first two assertions concern the original colors, before the removals. All the exceptional fractions together are below $e^(-9n)$.

== The measure of the large phases <fine-levels>

Fix $G<g<=G'$, set $h=g slash Q$, $Delta=log(b slash g)$ and take a passing lower point at $h$ with $F_h (0)<=3$. Draw a uniform lift to $g$ and use $U,V$ of @poly-lift. At every fixed phase $y$,
$ bb(E) abs(V(y))^k<=e^(-(1-2 tau) L n). $
Indeed expand within a color as in @poly-lift. If fewer than $J$ words occur once, the contribution is at most $C^k (k slash M)^((k-J) slash 2)$ by the same count with $3M$ available words. Its logarithm is at most $-L n+o(n)$ since $log(M slash k)>=D_h-l$. Otherwise any contributing list has a relation with at least $J$ odd coefficients. For $j$ distinct words choose their order of first appearance using the second bound of @fine-lists. Including the locations of first occurrences, repetitions, frequencies and normalization, this costs at most
$ (2Q)^k (k slash M)^(k-j) e^(-(1-tau) L n). $
Summing over $j$ and using the triangle inequality in $L^k$ for the colors costs only $e^(o(n))$.

Put $epsilon=n^(-tau)$ and use $t$ for a real level. Since $D_h=Delta+L$, Markov gives for $0<=t<=3l$ and all large $n$
#eq[$ pr(abs(V(y))>epsilon e^(-t))
  <=exp(-L n (1-4 tau-frac(2t,Delta-l))). $] <fine-tail>
Indeed $k(t+tau l)<=L n(2t slash (Delta-l)+2 tau slash beta)$. For each point write
$ H_g (t)=frac(1,g P) integral bold(1)[abs(F_g (y))>=e^(-t)] dif y. $

*Tests at one step.* Mark lifts whose point at $h$ or $g slash 2$ fails @fine-lists. When $F_h (0)<=3$, also mark failures of $F_g (0)<=F_(g slash 2)(0)+epsilon$, at cost at most @fine-tail with $t=0$. Thus surviving points have mass at most three, since there are only $O(l)$ increments from a starting mass at most two.

At $0<=t<=3l$ split the level set of $F_g$ according to whether
$ min(abs(U(y)),abs(V(y)))>epsilon e^(-t). $
Where this fails one translate has magnitude at least $(1-epsilon)e^(-t)$. The two translates contribute at most $H_(g slash 2)(t+2epsilon)$ after normalization. On the other part choose a maximizing index in @lift-sum and translate to $y'$ as in @poly-integrate. Then $abs(F_h (y'))>=e^(-t) slash Q$ and both translates still exceed $epsilon e^(-t)$ in modulus, since translation only interchanges the two moduli. Sum over the $Q$ translations before averaging as in @poly-integrate. Since $g=Q h$, the normalized volume of this part is at most
$ frac(1,h P) integral bold(1)[abs(F_h (y))>=e^(-t) slash Q] bold(1)[abs(V(y))>epsilon e^(-t)] dif y<=H_h (t+L). $
Its expectation over all lifts is at most $H_h (t+L)$ times the right side of @fine-tail. No conditioning on the maximizing index is needed.

For each $t$ on the mesh $1 slash n$ in this interval, and for any one extra fixed value used below, mark lifts for which this volume exceeds
#eq[$ exp(-L n (1-5 tau-frac(2t,Delta-l))_+) H_h (t+L). $] <fine-charge>
Where the exponential is one the bound is deterministic. Elsewhere Markov costs at most $e^(-tau L n)$ per test. We apply these tests only with $F_h (0)<=3$ and passing lower points. The total fraction marked is at most $e^(-4n)$ by uniform reduction. The tests depend only on word sets since $V=F_g-U$. In particular at the tested levels every surviving point satisfies
$ H_g (t)<=H_(g slash 2)(t+2epsilon)+exp(-L n (1-5 tau-frac(2t,Delta-l))_+) H_h (t+L). $

*Following a level back.* We claim on surviving sequences
#eq[$ H_g (t)<=exp(C_1 n+rho n t) quad (t>=0), $] <fine-volume>
and with $0.17$ replacing $rho$ for every fixed $t$ and sufficiently large $n$. We can fix $C_1$ independently of $L$. At the initial levels $G slash Q$ through $G$ the latter estimate for all $t$ follows from @two-powers. At every level the trivial bound is $1 slash (g P)<=exp(0.5 n l+O_eta (n))$, so we may start at $t=x l$ with $0<=x<=0.6$.

Iterate the two bounds for the split level, rounding $t$ up to the mesh at every step. The first term goes back one digit. The second, @fine-charge, goes back $log_2 Q$ digits. Stop at an initial level or when $j L>=beta l$ for the number $j$ of uses of the second term. There are $O(l)$ steps and $e^(O(l))$ paths. After $j$ such uses the argument is at most $x l+j L+o(1)$ since $l(epsilon+1 slash n)=o(1)$. All tests are therefore within the indicated interval. Also $Delta>=(1+beta)l+j L$. Thus at $z=j L slash l$ the next second term costs at least $L n$ times
$ f_x (z)=max(0,frac(beta-2x-z,beta+z)-6 tau). $
This function is nonincreasing. Hence the total negative logarithm paid along a path with $j$ second terms is at least $n l integral_0^z f_x (v) dif v$ by left sums.

At $z=beta$ this integral is at least
$ J(x)-6 tau beta, quad J(x)=2(beta-x)log(2-2x slash beta)-beta+2x $
by integrating the positive part before subtracting $6 tau$. Thus even with the trivial terminal bound the exponent in units of $n l$ is at most $0.5+6 tau beta-J(x)+O_eta (1 slash l)$. We have
$ min_(0<=x<=0.6)(J(x)+rho x)=beta(1+rho-e^(rho slash 2))>0.5+6 tau beta $
by differentiation, with equality in the minimum at $x=beta(1-e^(rho slash 2) slash 2)$. For paths stopping earlier at an initial level the corresponding exponent, apart from $O_eta (1 slash l)$, is at most
$ 0.17(x+z)-integral_0^z f_x (v) dif v. $
This is convex in $z$ on $[0,beta]$. At zero it is $0.17x$, and at $beta$ the trivial terminal estimate applies since $0.17(x+beta)<0.5$. This proves @fine-volume. For fixed $t$, $x$ tends to zero and the latter endpoint gives a strictly negative exponent, so the bound with $0.17$ follows too.

== The last average <fine-average>

We first obtain $I_n (g)<=e^(o(n))$ uniformly on surviving sequences. We then bound its average over all points, assigning zero to the others.

Choose a fixed large $t_0$ and put $a=e^(-t_0)$. The contribution of $abs(F_g)<a$ is at most $e^(-5n)$ by @fine-volume, summing the intervals from $t_0+j$ to $t_0+j+1$ in the negative logarithm of the modulus. Indeed their total is at most
$ sum_(j>=0) exp(C_1 n+rho n-(1-rho)n(t_0+j)). $
For $abs(F_g)>=a$ with both translates above $epsilon a$ use the extra test at $t_0$. By @fine-charge and the fixed-argument estimate at $t_0+L$ their contribution is at most
$ 3^n exp(-0.99 L n) exp(C_1 n+0.17 n(t_0+L))<=e^(-5n) $
for large $L$. The order of choice is $C_1,t_0,L$, then sufficiently large $n$. For the fixed-argument estimate at $h$ only the mesh tests at earlier levels were used.

On the rest keep the larger translate. The shift $y arrow.r.bar y+v slash g$ preserves $abs(F_g)$ and interchanges the two moduli. We may therefore keep $abs(U)>=abs(V)$ and multiply the integral by two. Here $abs(U)>=a slash 2$ and $abs(V)<=epsilon$. The factor two cancels in the normalization, leaving
#eq[$ I_n (g)<=2 e^(-5n)+frac(1,(g slash 2)P)
  integral abs(U)^n bold(1)[abs(V)<=epsilon] e^(2 n abs(V) slash a) dif y. $] <fine-last>
Using $e^(2n epsilon slash a)$ at every step proves the uniform bound asserted above, since $l epsilon=o(1)$.

*One binary digit.* Now fix the point at $g slash 2$ passing @fine-lists and with mass at most three. Under a uniform one-digit lift, at each fixed phase we have
$ bb(E) [bold(1)[abs(V)<=epsilon] e^(2 n abs(V) slash a)]
   <=1+O_(eta,beta) (n^((1-beta) slash 2)). $
Indeed put $M'=2b slash g>=n^(1+beta)$. As in @lift-sum for $Q=2$, $V$ is a sum over $C_(g slash 2)$ with fixed weights of modulus $1 slash M'$ and random signs. In each color after the removals in @fine-lists those signs are independent fair signs on every set of at most $k_0$ distinct words. This follows by averaging characters on the affine space of lifts modulo two, using independence with $u$. The removed words in all cost $O(k_0 slash M')$ deterministically.

For $1<=j<=k_0$ the $L^j$ norm of the remaining sum is at most $C sqrt(j slash M')$. Indeed round $j$ to the next even integer, expand as for independent signs and pair equal words in at most $j^(j slash 2)$ ways at even order $j$. There are at most $3M'$ choices per pair. Sum over colors by the triangle inequality. Hence the same moment bound holds for $V$ after enlarging $C$, since $k_0<=sqrt(M')$. On the truncated event the Taylor polynomial through $k_0$ for the exponential leaves an error at most $2(2e n epsilon slash (a k_0))^(k_0)=o(1 slash n)$ as $n epsilon=o(k_0)$. Using $j!>=(j slash e)^j$, the positive-degree terms have expectation at most
$ sum_(j=1)^(k_0) (C n slash sqrt(j M'))^j=O_(eta,beta) (n^((1-beta) slash 2)). $

In @fine-last assign zero to nonsurviving children. At a surviving parent failing @fine-lists there are no surviving children. Otherwise drop the child survival indicator on the nonnegative right side, average over all one-digit lifts with $U$ fixed and use the last estimate. Uniform reduction shows that the average of $I_n$ on survivors, with zero elsewhere, increases by a factor at most $1+O_(eta,beta) (n^((1-beta) slash 2))$ plus $2e^(-5n)$ per step. Over $O(l)$ steps this is bounded by a constant, starting at $G$.

Finally count as in @poly-count. Summing @slice-integral at the predecessor of the first new mark gives a bound per step of $e^(-4n)g^n (g slash 2)^(1-n) e^(o(n))<=e^(-2n)$. We already charged the earlier exceptions, links and higher deficiencies in the proof of @poly-rate, at total cost $O_eta (n^2 slash b)$. The translates and odd multiples of a surviving witness give the same word sets at all tested levels and thus also survive. Sum @slice-integral at $G'$ using the average just proved and divide by the multiplicity $(G')^2 slash 2$. This gives $O_(eta,beta) (1 slash G')=O_(eta,beta) (n^(1+beta) slash b)$, proving the probability estimate. A row link forces singularity. The probability of at least one row link is asymptotic to $A_1>=binom(n,2) e^(-1) slash b$ by @link-count. Division proves the conditional bound in @fine-rate. #h(1fr)$square$

*Repeated words in the absolute integral.* A bounded mean of $I_n$ at the final modulus gives a bound of order $M slash b$ by the count above, where $M=b slash g$. To obtain $o(n^2 slash b)$ from this bound alone would require $M=o(n^2)$. But for any power of two $g<=2^n$, even after setting $I_n$ to zero on a fraction at most $e^(-2n)$ of the points, we have $ bb(E) I_n (g) >= (c_eta n^2 slash (M+n))^(n slash 2). $

Indeed put $j=floor(n slash 2)$ and let $N=abs(C_g)$ on retained points, zero elsewhere. Then $bb(E) N>=M-b e^(-2n)>=(1-o(1)) M$. At a retained point with $N>0$, group the $N^j$ ordered lists of $j$ admitted words by their multisets. A pair in the same group contributes one to the integral of $abs(M F_g)^(2j)$, and all other terms integrate to zero or one. Cauchy–Schwarz therefore bounds this integral below by $ frac(N^(2j),binom(N+j-1,j)) >= (frac(j N^2,e(N+j)))^j. $ By monotonicity of the norms on the probability torus, $ I_n (g)>=frac(1,g P) (frac(j N^2,e M^2 (N+j)))^(n slash 2), $ also with zeros on the discarded points. The function $x arrow.r.bar x^2 slash (x+j)$ is increasing and convex for $x>=0$. Apply Jensen's inequality and use $1 slash (g P)>=(c_eta n)^(n slash 2)$ from @poly-count.
This diverges for $M=o(n^2)$. The argument concerns the absolute moment. Cancellation in @slice-integral remains possible.

#verification[
  #lean-intro All 24 comparisons for this paper are in the release.

  *Switches.* In #comparison("RegularSwitch", public: true), `move_bound` proves preservation of both margins and an increase of at most one. In @switch, `raise_one` excludes only rank three in the exceptional class. Outside that class, `shortest` gives the minimum distance to the set of tables of each higher rank. Within the class, `four_exception` excludes rank four.

  *The rate.* #comparison("MarginRate", public: true) proves @main in full, including both statements on $r_*$. One cutoff depending only on $eta$ and $epsilon$ gives the bounds for the tail and for exact rank at every attainable $k$.

  *Digraphs.* For $b=binom(n,d)$, #comparison("MarginDigraphFull", public: true) bounds the singularity probability between $b^(-(1+epsilon))$ and $b^(-(1-epsilon))$ for each fixed $epsilon>0$ and all sufficiently large $n$, uniformly over the degrees of @digraphs. This gives error $o(n)$ in the logarithm, with or without loops. #comparison("MarginLoopsFull", public: true) gives both polynomial comparisons of @loopless, including proofs of the permanent bounds. In the earlier #comparison("MarginDigraph", public: true) and #comparison("MarginLoops", public: true) the loopless arguments take these bounds as a hypothesis.

  *Line sums.* #comparison("MarginCost", public: true) proves both parts of @cost, the estimate $pr_p (cal(R))=B(m)e^(o(n))$ and @integral. For equal row sums $p n$ and feasible column sums it also gives a lower bound in every size by the product of the individual binomial probabilities. In a regular square that product has order $B(n)$. The square estimates of @sharp-normalization require order $n B(n)$ for regularity and an upper bound of the same order for the integral.

  *Upper bound.* #comparison("MarginRelations", public: true) proves @relations and #comparison("MarginSystem", public: true) proves @system and @initial. #comparison("MarginMost", public: true) proves @most on the $M$ rows outside $U$. The remaining $abs(U)-k_1$ free entries multiply the count by $g^(abs(U)-k_1)$. #comparison("MarginMasks", public: true) proves @masks. #comparison("MarginEntropyBlocks", public: true) proves @joint-projection by the weighted character argument of @blocks and uses it for @block-count. #comparison("MarginEntropy", public: true) proves @entropy and #comparison("MarginEntropyRate", public: true) the upper tail bound in @main for $k>=c_1 m$ with any fixed $c_1>0$. The asymptotic bounds use explicit tolerances and size thresholds.

  *Half density.* #comparison("MarginHalf", public: true) proves @signs, @counts, @fair-cost, @half-tail and the rate for $(log m)^2<k<=m-2$. The upper tail bound in @signs comes from #release-file("Challenge.lean")[`rectangular_exact_and_tail`] in the public Lean project for _Beyond singularity_. Its separate `Signs` comparison is outside the count below.

  *Low rank.* #comparison("MarginLowRank", public: true) proves @buffer, the first inequality of @minrank, @finite-lower and the step from a tail to one rank in @lower. It also bounds $r_*$ by $B_* (m)$. #comparison("MarginMinRank", public: true) proves both inequalities of @minrank. Without using the upper bound in @main, #comparison("MarginLower", public: true) proves the lower bounds for $D>=k$ throughout its range and for $D=k$ when $k>=(log m)^2$.

  *Pairs of rows.* #comparison("MarginPairs", public: true) proves @pairs with the display @few. It assumes the enumeration of Canfield, Greenhill and McKay #cited("CGM") for nearly equal line sums, as a hypothesis named `DenseEnumeration`.

  *The leading factor.* #comparison("MarginSingle", public: true) proves @single-count and #comparison("MarginSquareFamily", public: true) proves @square-family. #comparison("MarginLocalGain", public: true) proves both parts of @local-gain, without a hypothesis. #comparison("MarginMatchRate", public: true) proves @match-rate under `DenseEnumeration`.

  *Differences.* In @raising the Lean proof keeps the number of digits constant and sums over all layouts in place of averaging over them. Its walk through the profiles also covers tables much wider than high. It does not use the estimate of Canfield, Greenhill and McKay. The bounds for perfect matchings follow Schrijver’s proof and Gurvits’s. In @match-rate the Lean proof bounds two different matchings by the probability of $D>=k+1$, and a row matching together with a column matching by exchanging two columns. The stronger bounds for these two events in the text are not in Lean. For the exact-rank lower bound in @half, Lean uses the general construction of @build-low.

  *The polynomial factor.* #comparison("MarginPolyFull", public: true) checks the slice integral, simultaneous admission, the tail estimate for lifts at a fixed phase and the transfer to digraphs, without an external hypothesis. Its other four statements assume `DenseEnumeration`. They give the two starting powers, the dyadic moment bounds, @poly-rate and the $O_eta (log n)$ error in @digraphs with or without loops.

  *Proved only on paper.* The leading term for singular squares in @square-window, including @outer-error and the sampling argument of @sample-lemma, and the sharper polynomial bound @fine-rate have written proofs only. The four companions list their own comparisons, including the separate three-row calculation in the square paper.

  *Computed.* No proof depends on these programs. The program #release-file("papers/fixed-margins/code/scripts/small_tables.cpp")[`small_tables.cpp`] counts regular tables by rank for $2<=m<=n<=8$ and $0<p<=1/2$, using row and column symmetries. It confirms @switch in these sizes. The only deficient tables without a switch raising the rank are the 72 tables of rank three in the class $4 times 4$ with line sum two. It also gives the figure of 88% in @intro (103,484,013,850 of 116,963,796,250 tables) and checks the irregular example after @switch. The program `pairs.py` computes @table by an exact recursion. The extension `matching.py` counts tables with a marked matching. This gives the expected number of matchings. A table with several matchings contributes several times.

  The program #release-file("papers/fixed-margins/code/scripts/regular.py")[`regular.py`] implements @buffer, @switch and a column permutation avoiding loops. Its rational elimination checks the coprime example. `square_case.py` constructs @square-family. The tests check the seed cofactor, all 8,281 maximal centered minors of the seed and the two null vectors and rank at orders 14, 112 and 210. On two-bit letters `test_grid.py` checks the implication from binary compatibility to a small encoded product, including failure of the converse. It also checks pivot extensions, reconstruction and mixed rank increments in @grid on the binary squares of order three over three small fields. The check in `test_row_splits.py` starts from a square of order 40 and rank 38 with every maximal centered minor nonzero. Each of 16 choices of switches in the same two rows preserves one relation as in @local-gain. No computation verifies the asymptotic assertions.

  #lean-checks(statements: 63, "RegularSwitch", "MarginCost", "MarginMasks", "MarginLowRank", "MarginLower", "MarginRelations", "MarginMost", "MarginEntropyBlocks", "MarginEntropy", "MarginEntropyRate", "MarginRate", "MarginDigraph", "MarginLoops", "MarginSystem", "MarginHalf", "MarginMinRank", "MarginDigraphFull", "MarginLoopsFull", "MarginPairs", "MarginSingle", "MarginSquareFamily", "MarginLocalGain", "MarginMatchRate", "MarginPolyFull")
]

#pagebreak(weak: true)
#ai-disclosure(
  read: 3, of: 63,
  written: [The leading term for singular squares in @square-window, the sampling argument of @sample-lemma and the upper bound with exponent $2.424$ in @fine-rate have written proofs only.],
  assumed: [In Lean the leading terms in @pairs and @match-rate, the bound in @poly-rate and the error $O(log n)$ in @digraphs assume the enumeration theorem of Canfield, Greenhill and McKay #cited("CGM"). The project’s full search for earlier work is not complete for this paper.],
  open: [It is also not recorded who prepared the first draft and the research notes.],
)

#references()

#import "../../template/article.typ": *
#let rank = math.op("rank")
#let diag = math.op("diag")
#let col = math.op("col")
#let buk = "https://arxiv.org/pdf/1508.00145v5#page="
#show: article.with(
  title: "Low rank at fixed edge density and prescribed entry counts",
  short: "Low rank at fixed edge density",
  category: "Random matrices and enumerative combinatorics",
  series: "Companion to Paper 11",
  issued: datetime(year: 2027, month: 1, day: 1),
  version: 4,
  status: "published",
  keywords: ("random graphs", "rank", "edge count", "symmetric matrices", "large deviations"),
  msc: ("05C80", "15B52", "60F10", "05A16"),
  abstract: [
    How many labelled graphs have both a prescribed edge count and a prescribed adjacency rank? We determine the leading exponent uniformly for densities bounded away from zero and one and ranks above a constant. At rank fraction $3/5$ the exponent stays constant from density $0.255$ to $0.745$. We pair the edges needed for rank with edges that can take the opposite value. For finite alphabets we obtain an entropy formula for prescribed entry counts. For i.i.d. entries above a zero diagonal, Bukh’s primitive linear relations characterize when the largest atom gives the exponential rate at every positive rank fraction. The upper bounds use Paper 11.
  ],
)

= Introduction <intro>

#opening[
  How many graphs of low rank do we lose by fixing the edge count? Take adjacency rank equal to three fifths of the number of vertices. At edge densities of 30 and 50 percent the counts have the same leading exponent. In fact it stays level from 25.5 to 74.5 percent. We can sample about 51 percent of the positions independently, aiming for an equal split between edges and nonedges, and adjust the rest to meet the total.
]

Let $M=binom(n,2)$ and let $G(n,m)$ be uniform on the graphs with vertex set $[n]$ and exactly $m$ edges. The rank of a graph is the real rank of its adjacency matrix. Let $N(n,m,diamond t)$ count the graphs of rank $diamond t$, with $diamond in {=,<=}$. Put
$ F(n,t)=max(t^2/2,n t/2-t^2/8), quad f=min(M,F(n,t)), quad mu=m/M. $
Write $H$ for entropy in bits and $H_2 (x)=H(x,1-x)$, with $0 log_2 0=0$. Logarithms are natural unless a base is shown. Let $T_t=log_2 (t+2)$ and $omega_t=sqrt(frac(log_2 (2 T_t),T_t))$.

#theorem(name: "a fixed number of edges", main: true)[
  Fix $0<eta<1/2$. There is a constant $t_0 (eta)$ for which the following holds uniformly over $eta<=mu<=1-eta$, $t_0 (eta)<=t<=n$ and either rank relation. Put
  #eq[$ E=f H_2 (min(1/2,m/f,(M-m)/f)). $] <binary-E>
  Then $log_2 N(n,m,diamond t)=E+O_eta (n t omega_t)$. In particular,
  $ -log_2 pr(rk G(n,m) diamond t)=M H_2 (mu)-E+O_eta (n t omega_t). $
] <main>

#caveats[
  The error is $o(n t)$ as $t$ grows. Even a zero leading cost allows a small probability. We give no numerical cutoff, leading multiplicative factor or ratio of exact to cumulative probabilities.
]

== Where edge density matters <plateau>

At $t/n->rho in (0,1]$ write
$ g=max(rho^2,rho-rho^2/4)=lim_(n->infinity) f/M. $
For limiting densities in $[g/2,1-g/2]$ the count tends to $g$ bits per possible edge. At other limiting densities in $(0,1)$ the scarcer of edges and nonedges runs out. Divide its density by $g$, take binary entropy and multiply by $g$. Complementation can change rank despite this symmetry.

#let rate-figure() = {
  let pts = 180
  let h(x) = if x <= 0 or x >= 1 { 0 } else {
    -x * calc.log(x, base: 2) - (1-x)*calc.log(1-x, base: 2)
  }
  let w = 362pt
  let height = 116pt
  let x(t) = 40pt + w*t
  let y(v) = 125pt - height*v
  let mark(t, v, body, color: aside, dx: 0pt, dy: 0pt) = place(
    top + left, dx: x(t)+dx, dy: y(v)+dy,
    text(font: "Liberation Sans", size: 8.7pt, fill: color, body),
  )
  let path(fn, color) = {
    let xy = range(pts+1).map(i => (x(i/pts),y(fn(i/pts))))
    for (u,v) in xy.windows(2) {
      place(top + left, line(start: u, end: v, stroke: (paint: color, thickness: 1.55pt, cap: "round")))
    }
  }
  block(width: 100%, height: 166pt, breakable: false, {
    place(top+left, dx: x(.255), dy: y(1), rect(width: w*.49, height: height, fill: soft))
    for z in (0,.51,1) {
      place(top+left, line(start: (x(0),y(z)), end: (x(1),y(z)), stroke: .6pt + linecol))
      mark(0,z,str(z), dx: -26pt, dy: -5pt)
    }
    for t in (0,.255,.5,.745,1) {
      mark(t,0,str(t), dx: if t in (0,1) {-2pt} else {-10pt}, dy: 6pt)
    }
    mark(.5,0,[Edge density], dx: -25pt, dy: 23pt)
    path(h, aside)
    path(t => .51*h(calc.min(.5,t/.51,(1-t)/.51)), teal)
    mark(.5,.78,[All graphs], dx: -21pt, dy: -5pt)
    mark(.5,.36,[Rank fraction 0.6], dx: -33pt, dy: -5pt, color: teal)
  })
}

#figure(
  rate-figure(),
  caption: [Logarithmic counts in bits per possible edge at rank fraction $3/5$. The upper curve is the entropy of the edge density. The lower curve counts graphs of the required rank. The vertical difference is the cost in the probability exponent. The endpoints are limiting values of the curves.],
) <rates-fig>

At $rho=0.6$, $g=0.51$. Raising the density from $0.1$ to $0.5$ raises the count per edge from about $0.36415$ to $0.51$ bits and the cost from $0.10485$ to $0.49$. More graphs qualify, but they form a smaller fraction of all graphs.

== Previous work <previous>

Paper 11 #cited("RSR")[Theorem 1.1, Proposition 9.1] counts without prescribing density and gives a weighted upper bound. Its constructions leave edges free within $t$ vertices or incident to about $t/2$ vertices. The challenge is to meet the edge count with the remaining entries. Conditioning an independent-edge law at its mean gives no assurance of enough low-rank mass there.

Han #cited("Han")[preprint v2, Theorems 1.1 and 1.3] and Liang, Yu and Yu #cited("LYYS")[Theorem 1.1] give bounds on large rank deficiencies for random symmetric matrices. The latter allow independent entries above the diagonal with a common upper bound below one on their largest atoms, and an independent diagonal vector. Bukh #cited("Buk")[#link(buk+"5")[Theorem 3]] characterized alphabets allowing hollow matrices of order superlinear in rank. We use his obstruction and symmetric constructions to study counts and probabilities at prescribed order and rank. We make no priority claim.

== Outline of the proof

@entropy[Section] bounds entropy and @graphs attains the bound for graphs, completing @main. For several symbols we state results in @colours, fix rank in @padding and meet all quotas in @types. @laws[Section] treats independent entries at smaller ranks.

= Paying for the prescribed counts <entropy>

The $f$ free positions would have highest entropy if they could share all symbols equally. What if some symbols run out? The weighted bound answers this even without specifying which positions are free.

Take $L={l_1,dots,l_k} subset CC$, $k>=2$ fixed. Prescribe multiplicities $m_i$ summing to $M$ above the diagonal. Reflect symmetrically with diagonal in a fixed finite pool, or by negative transpose with zero diagonal. Count each matrix once.

#lemma(name: "optimal weights")[
  Suppose $2<=t<=n$ and $m_i>=eta M$ for fixed $eta>0$. Choose the least $lambda>=0$ with
  #eq[$ sum_i min(m_i,lambda)=f, quad x_i=min(m_i,lambda), quad E=f H(x/f). $] <cut>
  Then the number of such matrices of rank at most $t$ is at most
  $ 2^(E+O_(L,eta)(n t omega_t)). $
  The constant also allows for a fixed diagonal pool. Among $y$ with $sum_i y_i=f$ and $0<=y_i<=m_i$, the maximum of $f H(y/f)$ is $E$.
] <upper>

#proof[
  Give symbol $l_i$ weight $w_i=x_i/lambda$, totalling $a=f/lambda$ per position. Some weight is one and all are at least $eta$ since $lambda<=M$. Thus $1+eta<=a<=k$.

  By #cited("RSR")[Proposition 9.1], for either transpose rule and any fixed finite complex pool, weights at most one with sum at most $a$ at each position above the diagonal give total product weight at most $a^(F(n,t)+O(n t omega_t))$ at rank at most $t$. Constants are uniform on compact subintervals of $1<a<infinity$. Since $0<=F-f<=n/2$, replacing $F$ by $f$ costs $O(n)$ bits.

  The product is constant on the prescribed counts. After division, the leading exponent is
  $ f log_2 a - sum_i m_i log_2 w_i = f log_2 a - sum_i x_i log_2 w_i = E. $
  The first equality uses $m_i=x_i$ whenever $w_i<1$. For any feasible $y$, nonnegativity of relative entropy against $(w_i/a)_i$ gives
  $ f H(y/f)<=f log_2 a-sum_i y_i log_2 w_i<=E, $
  with equality at $x$. The first inequality follows from $log u<=u-1$.
]

For graphs the feasible edge count among $f$ positions lies in $[0,f] inter [m-(M-f),m]$. The value nearest $f/2$ gives @binary-E. Divide by $binom(M,m)$ for probabilities, using Stirling’s estimate $log_2 binom(M,m)=M H_2 (mu)+O(log_2 n)$.

= A direct construction for graphs <graphs>

The rank condition and the edge count compete for the last few free positions. We will pair each edge needed for rank with an edge which can absorb the opposite choice. Every pair then contributes one edge.

#proposition(name: "a finite family")[
  Take $2<=t<=n$ and put $N_0=n-2$, $r=t-2$. Use a complete $h$-partite graph on $b=N_0-a$ vertices, with $h>=2$ nonempty parts. There are two choices for the $a$ active vertices.
  + *Internal.* Take $a=r-h>=3$. Each active vertex is joined to all $b$ vertices or to none, by any fixed rule. The $f'=binom(a,2)$ internal positions are free.
  + *Incident.* Take $a=(r-h)/2$ a positive integer. All $f'=binom(a,2)+a b$ positions meeting an active vertex are free.

  Let $z$ be the number of prescribed edges among the $N_0$ vertices. With out-of-range binomials interpreted as zero,
  $ N(n,m,=t)>=binom(W,y), quad W=f'+N_0-2a, quad y=m-z-1-a. $
] <edges>

== Positions that can be filled last <gain>

*The general principle.* Suppose a function on a finite product is nonzero somewhere and a sum of terms, each depending on at most $d$ positions. There is a fixed set of at most $d$ positions which can be filled last to give a nonzero result, however we fill the others. Even two fixed options at each selected position suffice.

Take a longest sequence of single-coordinate differences giving a function that is nonzero somewhere, allowing the empty sequence. A difference evaluates at two fixed values of one coordinate and subtracts. Every surviving term loses one coordinate, so the length is at most $d$. By maximality the final function is a nonzero constant. For every choice elsewhere, some term in this iterated difference must therefore give a nonzero value of the original function.

An order-$d$ minor is such a sum whenever each entry is fixed or depends on one position. This includes reflected entries. Starting at a matrix of maximum attainable rank $d$, keep the corresponding minor nonzero. This fixes at most $d$ positions to fill last. We call them _pivotal_. In the two graph constructions we can specify them explicitly.

== A hub with one private leaf <adjust>

#proof(of: [@edges])[
  On the first $N_0$ vertices we claim that the maximum rank is $r$ and $a$ pivotal positions suffice. First see why this will finish the count. Append a hub joined to a private leaf, giving
  $ mat(P,w,0;w^T,0,1;0,1,0). $
  For every neighborhood vector $w$ the kernel consists of $(v,0,-w^T v)$ with $P v=0$. Thus we gain two ranks whatever the $N_0$ bits of $w$.

  Pair each pivotal bit with a different bit of $w$. Among the $W$ unpaired positions choose $y$ ones. Complete the pivotal bits for rank $r$, then give each partner the complementary value. The final edge count is $z+y+a+1=m$. Reading the unpaired positions recovers the choice, so the construction is injective.

  *Internal positions.* Collapse each part to one representative, deleting duplicate rows and columns. The inactive matrix $J_h-I_h$ is invertible. Its Schur complement is the active adjacency matrix plus a fixed symmetric matrix. In its determinant take differences between one and zero on the edges of a cycle through the $a$ active vertices. Only the two orientations use all the edges. The result is $2(-1)^(a-1)$, so these $a$ positions suffice for rank $a+h$.

  There is a short way to choose the bits. Number the cycle in order. For $i=1,dots,a-2$ choose edge $(i,i+1)$ to make the minor on rows $1,dots,i$ and columns $2,dots,i+1$ nonzero. Its slope is the preceding minor, initially one. The mixed difference in the last two edges of the full determinant is, up to sign, twice the last of these minors. The two orientations of the path through vertex $a$ give these terms. Try the four settings.

  *Incident positions.* Adding $a$ vertices can raise rank by at most $2a$. Besides one representative per part, choose $a$ extra inactive vertices, possible since $b-h>=a$. Subtract each extra vertex’s representative row and column from its own. The extras now meet only the active vertices, by an $a times a$ matrix of differences. Its diagonal incidence bits can make it invertible, one leading minor at a time. The block on the active vertices, representatives and extras is then nonsingular. In a kernel vector the extra rows first force the active coordinates to vanish, then the representatives force their own coordinates to vanish, and finally the active rows force the extras to vanish. This gives rank $h+2a$.
]

#note[*A graph at a chosen index.* On 100 vertices prescribe 1,485 edges and rank 60. Take 29 active vertices and $K_(4,67)$ on the other 71. In the incident construction the active internal edges have no effect on the difference matrix. Use 29 of them as partners, dispensing with the hub and leaf. Of 2,465 free positions, $2,407$ are unpaired and need $1,485-268-29=1,188$ ones. Thus $binom(2407,1188)>2^2400$ labelled graphs can be selected by index using `rank_edges.py`.]

== What the construction costs <direct-edges>

#proposition(name: "loss in the lower construction")[
  Fix $0<eta<1/2$ and $eta<=m/M<=1-eta$. Put $d=n-t$. For some $t_0 (eta)$ and all $t_0 (eta)<=t<=n$,
  $ log_2 N(n,m,=t)>=E-O_eta (n+d sqrt(n)). $
  For $m<=M-f/2$ the loss improves to $O_eta (n+d^(4/3))$. It is $O_(eta,tau)(n)$ if $m<=M-f/2-tau M$ for fixed $tau>0$, and $O_eta (n)$ if $m<=f/2$.
] <better>

#proof[
  Let $x$ be the feasible free count nearest $f/2$, as after @upper. Then $0<=m-x<=M-f$, $eta<=x/f<=1-eta$ and $E=f H_2 (x/f)$. Use the branch of @edges attaining the maximum in $F$, taking $h$ of the parity of $r$ in the incident case.

  *Controlling the two errors.* Direct substitution gives $0<=f-f'<= (h+3)n$, so $abs(W-f)<= (h+4)n$. To vary $z$, start with $h-1$ singleton parts. Move one vertex at a time from a largest part to a smallest until balanced. Each increase is the difference of the sizes minus one, at most $n$. In the internal branch next add the complete joins one at a time. The endpoints are
  $ z_0=(h-1)b-binom(h,2), quad z_1=binom(N_0,2)-f'-D, quad 0<=D<=b^2/(2h), $
  where $D$ counts the missing pairs inside balanced parts. In the internal branch $b=d+h$, and in the incident branch $t<=4n slash 5$, so $b<=5d$. Thus $D=O(d^2/h+h)$. Choose $z$ nearest $m-x$. Since $z_0<=h n$ and $z_1>=M-f-2n-D$,
  $ abs(y-x)=O(n h+D). $
  We can omit $D$ here when $m-x<=M-f-D$.

  *Converting to bits.* We use $log_2 binom(W,y)>=W H_2 (y/W)-log_2 (W+1)$ from the mass of a binomial mode. When $f<=eta M$ take $h>=4/eta$ bounded. Then $m-x<=M-f-eta M/2$ and $D<=eta M/2$. Because $f>=3n t slash 8$, a sufficiently large constant cutoff on $t$ keeps $y/W$ in $[eta/2,1-eta/2]$. Bounded entropy derivatives give loss $O_eta (n)$.

  Now $f>eta M$, so $t$ is linear in $n$. For $m<=f/2$ use the smallest $h$ and $z=z_0$. Up to $M-f/2-tau M$ choose bounded $h$ large enough that $D<=tau M$. The same argument gives the two linear estimates. A threshold depending on $tau$ in this last estimate can be absorbed in its constant by the general bound below.

  + On the plateau $f/2<=m<=M-f/2$, take $h=2+ceil(d^(4/3)/n)$, adjusting parity. Here $x=f/2$. Since $1-H_2 (u)<=4(u-1/2)^2 slash log 2$ by $log u<=u-1$, the loss is $O_eta (n h+D^2/n^2)=O_eta (n+d^(4/3))$.
  + Above the plateau take $h=2+ceil(d/sqrt(n))$, again adjusting parity. Bounded derivatives give loss $O_eta (n h+D)=O_eta (n+d sqrt(n))$.

  In both cases $n h+D=o(f)$, so the required integer $y$ is in range for large $n$.
]

When $f<=eta M$ the linear loss is absorbed by $O_eta (n t omega_t)$. Otherwise $t$ is linear in $n$ and the same holds even for $O_eta (n^(3/2))$. Together with @upper this proves @main.

= Prescribed multiplicities and independent entries <colours>

How can we meet every quota when zero is unavailable for unused positions? Keep the conventions of @upper. The hollow and alternating diagonals vanish and the free symmetric diagonal ranges over $L$. Only strict upper entries count toward quotas.

Call an integer vector $(z_1,dots,z_k)$ a _primitive linear relation_ on $L$ if
#eq[$ sum_i z_i=1, quad sum_i z_i l_i=0. $] <primitive>
This is Bukh’s terminology #cited("Buk"). The relation is automatic if $0 in L$. For example $(2,-1)$ works for ${1,2}$, while ${1,3}$ has no relation, by reduction modulo two.

#theorem(name: "prescribed entry counts")[
  Consider any one of the following models.
  + Symmetric, free diagonal, with any $L$.
  + Symmetric, zero diagonal, with @primitive.
  + Alternating with $0 in L$.

  Take $m_i>=eta M$ for all $i$, $t>=eta n$, $t<=n$ and $eta>0$ fixed. Write $N$ for the number of matrices of the given multiplicities and rank $diamond t$, with $diamond in {=,<=}$. Exclude exact odd alternating rank. Then uniformly for $n>=n_0 (L,eta)$, with $E$ from @cut,
  #eq[$ E-O_(L,eta)(n^(19/10)) <= log_2 N <= E+O_(L,eta)(n^2 omega_t). $] <types-rate>
  In particular the exponential cost in bits for a uniformly random assignment of the prescribed counts, with independent uniform diagonal in the free case, is
  $ M H((m_i/M)_i)-E+O_(L,eta)(n^2 omega_t). $
] <given>

Stirling’s formula gives the second assertion after division by $M! slash product_i m_i !$ and, for free diagonal, by $k^n$. The upper bound follows from @upper and the lower from @types. For odd cumulative alternating thresholds decrease $t$ by one. This changes $f$ by $O(n)$, so scaling down an optimal allocation loses $O(n log_2 k)$ bits. We can thus take even alternating thresholds.

The threshold $n_0$ must grow as $eta$ decreases. For $L={0,1}$ and zero diagonal, a matrix with a nonzero entry has rank at least two. So no matrix has rank at most $t=1$, a value allowed with balanced multiplicities for $3<=n<=1/eta$.

#theorem(name: "independent entries")[
  In the same three models take the strict upper entries i.i.d. with fixed support $L$ and masses $p_i>0$, and let the free diagonal have independent entries of the same law. Write $q=max_i p_i$. For every fixed $eta>0$ there is $n_0 (L,p,eta)$ such that uniformly for $n>=n_0 (L,p,eta)$ and $eta n<=t<=n$, with the same parity qualification,
  #eq[$ -log_2 pr(rk A diamond t)=(M-F(n,t)) log_2 (1/q)+O_(L,p,eta)(n^2 omega_t). $] <mass>
  For the hollow symmetric model, validity of this conclusion at every fixed positive rank fraction is equivalent to @primitive.
] <iid>

#proof[
  Apply #cited("RSR")[Proposition 9.1] directly with weights $p_i/q$ and $a=1/q$. Multiplying by $q^M$ bounds the probability from above, since the probability of each diagonal choice is at most one. For the reverse bound use the original law on the free positions and a most likely symbol elsewhere. Choose $j$ with $p_j=q$ and round
  $ f p_i+(M-f) bold(1)_(i=j) $
  to counts summing to $M$ with individual errors at most one. For large $n$ all fractions stay bounded away from zero. Clip $(f p_i)_i$ at these caps and redistribute the bounded discrepancy. Thus $E>=f H(p)-O_(L,p)(1)$ by @upper. Every matrix counted in @given has probability at least
  $ 2^(-f H(p)) q^(M-f) 2^(-O_(L,p)(n)), $
  including a possible diagonal cost. Multiplication gives the lower probability bound because $n^(19/10)=O(n^2 omega_t)$ in this range.

  For necessity, if $0 in.not L$ and @primitive fails, Bukh #cited("Buk")[#link(buk+"5")[Theorem 3]] gives $n<=k(t+1)$ for every hollow matrix of rank at most $t$ with off-diagonal entries in $L$, even without symmetry. At a fixed rank fraction less than $1/k$ there are eventually no such matrices. This proves the equivalence.
]

In particular if $t/n->rho>0$, the limiting cost in @mass per $n^2$ is
$ log_2 (1/q) min((1-rho^2)/2,(1-rho/2)^2/2). $
The support criterion is for the entire range of positive fractions. It need not decide the law at a single larger fraction where Bukh’s obstruction no longer applies.

*Small orders.* For $L={1,2}$ and zero diagonal every matrix of order three has nonzero determinant, twice the product of its upper entries. So rank at most two has probability zero, and @mass needs a threshold. With a free diagonal, or with $0 in L$ and $t>=2$, it needs none. There the event in @mass has positive probability at every order, by @independent or a constant nonzero matrix if $t=1$. The finitely many orders below $n_0$ then change only the constant.

= Making the rank exact <padding>

Without a zero symbol even the joins to a reserve block affect rank. A few constant joins set the parity. Further vertices then add two ranks each, leaving their internal entries free for the last adjustment.

== Low rank within groups <background>

For every order $b$ there is an allowed matrix of rank $O_L (b^(2/3))$ in any model in @given, without count restrictions. If zero is available take the zero matrix, and for the free diagonal take any constant matrix. Otherwise use Bukh #cited("Buk")[#link(buk+"16")[Theorem 25]]. His symmetric construction under @primitive has order at least a constant times the $3/2$ power of its rank parameter. Taking principal submatrices gives the claim for every $b$. For rational $L$ we can scale to integers. The same argument using #cited("Buk")[#link(buk+"15")[Theorem 22 and Corollary 24]] then gives $O_L (sqrt(b))$.

For example, for $L={1,2}$ assign a vertex to each two-element subset of $[d]$ and use the entry $2-|S inter T|$. The resulting matrix is hollow and has rank at most $d$ since the constant vector lies in the column span of the set versus element incidence matrix. For $L={1,3}$ every allowed hollow matrix reduces modulo two to $J-I$, of rank at least $n-1$. More generally, for rational $L$ excluding zero first scale to integers of greatest common divisor one. Then @primitive holds precisely when the differences have greatest common divisor one. Indeed a relation is equivalent to expressing $-l_1$ in their integer span. If the condition fails, reduction at a prime divisor of their common divisor leaves a nonzero multiple of $J-I$.

== Joining a few vertices <join>

When the joining entries all equal $c$, the rank already visible on the old rows includes the constant joining column. Choose $c=0$ if available, and any $c in L$ otherwise. In the symmetric cases let
$ h(P)=rk [P-c J, c bold(1)] $
for a square matrix $P$, using horizontal concatenation. Adding the last column to each earlier one gives $[P,c bold(1)]$. In the alternating case put $c=0$ and $h(P)=rk P$. Appending one vertex to $P$ increases $h$ by zero, one or two. This follows by deleting the added row and column.

#lemma(name: "a short completion")[
  In a symmetric model join $u>=3$ new vertices to $P$ with all crossing entries equal to $c$. The rank is at most $h(P)+u$. One can choose the new principal block to attain this bound. With a zero symbol, the alternating case needs only the identity $h(P)=rk P$, and we add no vertices in this step.
] <complete>

#proof[
  For $c=0$ use a nonzero multiple of $J_u-I_u$ as the new block. Otherwise put $B=P-c J$ and write the joined matrix as
  $ diag(B,C)+c J, quad C=A-c J_u, $
  where $A$ is the new block. Restricting all columns to the old rows gives the upper bound.

  The rank-one term $c J$ could lower the rank by one. To avoid this we exhibit two invertible choices for $C$ with distinct values of $bold(1)^T C^(-1) bold(1)$. Choose $d in L$ different from $c$.
  + For a hollow matrix start with $C=-c I$. Change a clique of size $j=2$ or $3$ in $A$ from $c$ to $d$. The changed block of $C$ has eigenvalue $-d$ on the zero-sum subspace and eigenvalue $(j-1)d-j c$ on the constant vector. The latter is nonzero for at least one of these two $j$. Use that $j$. Its contribution to the inverse sum changes from $-j/c$ to $j/((j-1)d-j c)$, a different value.
  + For a free diagonal use $C=(d-c)I$. In the second choice replace its leading two-by-two block by $(d-c) mat(0,1;1,1)$. The contribution to the sum changes from $2/(d-c)$ to $1/(d-c)$.

  If $bold(1) in.not col B$, then the all-ones vector is outside the column space of $D=diag(B,C)$. The new kernel is $ker D inter bold(1)^perp$. This intersection has codimension one in $ker D$ by symmetry, so the rank rises by one.

  If $B x=bold(1)$, all solutions have the same sum of coordinates, again by symmetry. With $z=(x,C^(-1) bold(1))$ we have $D z=bold(1)$. Multiplication on the right by $I+c z bold(1)^T$ gives the joined matrix. This factor is invertible when $1+c bold(1)^T z!=0$. At most one of our choices fails that test. This proves attainment in both cases.
]

== Leaving the last edges undecided <hubs>

If $P$ has nullity $D>=H$, append $H$ vertices. Choose their columns on the old rows independently with all entries uniform in $L$, using the prescribed transpose sign. Modulo $col P$, their images are independent with probability at least
$ product_(j=0)^(H-1) (1-k^(-(D-j)))>=product_(j>=1)(1-k^(-j))>0. $
Project onto pivot coordinates of the subspace before exposing the remaining independent entries. At codimension $d$ their $d$ required values cost at most $k^(-d)$. If the images are independent, rank increases by $2H$ *whatever the entries inside the new block*. Indeed the new columns add $H$ ranks even on the old rows. In any dependence among rows, projection onto the quotient by the old row space after restriction to the old columns forces all new row coefficients to vanish. The old rows themselves have rank $rk P+H$ on the enlarged set of columns. This last freedom will let us prescribe all remaining multiplicities.

= Hitting all multiplicities simultaneously <types>

To prove @given we use the maximum rank of a large core to choose the hub count. Many fillings reach that rank and approach the quotas. The hubs absorb the errors. Constants may depend on $L,eta$.
#align(center)[
  #table(columns: (170pt,80pt,150pt), align: left,
    tcell[Choice], tcell[Order], tcell[What it controls],
    [Vertices set aside], [$n^(9/10)$], [The last rank changes],
    [Group size], [$n^(3/4)$], [The rank of a prescribed array],
    [Error in a symbol count], [$n^(7/4)$], [Rounding and grouping],
    [Positions among the last hubs], [$n^(9/5)$], [Any remaining errors],
  )
]
We need $7/4<9/5$ so the triangle has room for the errors. Take an even $B=n^(9/10)+O(1)$ for the number of vertices set aside. The core has order $N=n-B$ and target rank $r=t-B>0$ for large $n$. Set the group size to $b=ceil(n^(3/4))$.

== Allocating the free positions <alloc>

On the first $N$ vertices choose one of two sets of free positions in the strict upper triangle. Take the larger.
+ All positions within the first $r$ vertices.
+ All positions meeting the first $floor(r/2)$ vertices.

Call the first $r$ or $floor(r/2)$ vertices active, respectively. The number $f'$ of free positions satisfies $f'=f+O(n B)$ and $f'=Theta(n^2)$, directly from the two counts in @edges. In a free-diagonal model prescribe a fixed allowed symbol on the active diagonal.

Budget $a_0=B/2$ hubs to supply the missing $B$ units of rank. Allow symbol $c$ from @join at all positions added between orders $N$ and $n-a_0$, then a uniform split among the $k$ symbols. The core quotas become
$ m'_i=m_i-bold(1)_(l_i=c)(binom(n-a_0,2)-binom(N,2))
   - frac(1,k)(M-binom(n-a_0,2)). $
These real numbers sum to $binom(N,2)$ and are at least $eta M/2$ for large $n$.

Choose $0<=x'_i<=m'_i$ summing to $f'$ and satisfying $sum_i |x'_i-x_i|=O(n B)$. Indeed clip the optimal allocation of @cut at the new caps, then distribute or remove the discrepancy, which is $O(n B)$. The caps have sufficient total. Each $x_i$ is at least $min(eta M,f/k)$, hence the vector $p'=x'/f'$ stays in a fixed compact subset of the open probability simplex. Entropy has bounded derivatives there, so
#eq[$ f' H(p')=E+O(n B). $] <loss>

== Prescribing the background <groups>

To approximate $z_i=m'_i-x'_i$, partition the active and inactive vertices separately into consecutive groups of size $b$ except possibly the last of each kind. Each rectangle between groups is entirely free or entirely prescribed. Use one symbol per prescribed upper rectangle, @background inside inactive groups and the chosen transpose sign below the diagonal.

Line up the prescribed rectangles followed by the remaining individual positions inside groups. Mark intervals of lengths $z_i$. Rounding each cut to a rectangle boundary changes at most $b^2$ entries. Internal positions affect at most $N b$ more. Thus each error is $O(n b)=O(n^(7/4))$.

Setting free entries and the active diagonal to zero for this rank calculation, the resulting array has rank $O(n^(3/4))$. The constant rectangles together give at most the number of groups in rank. The internal blocks contribute at most
$ O_L ((n/b+1)b^(2/3))=O_L (n^(3/4)). $
*Maximum rank before imposing counts.* We claim that the largest rank of a filled core is $r+O(n^(3/4))$. For the upper bound, a matrix supported on rows or columns meeting $a$ vertices has rank at most $2a$. For the first choice of free positions the support is a principal $r$-block, of rank at most $r$.

For the matching lower bound in the first case fill the active block with one off-diagonal symbol distinct from the fixed diagonal, of rank at least $r-1$. For alternating matrices use a nonzero matching there, covering all but at most one vertex.

In the second case put $a=floor(r/2)$. The free $a$ by $(N-a)$ rectangle can have rank at least $a-1$, by using two different symbols on and off the diagonal of its first $a$ columns. With a zero inactive block this gives rank at least $2(a-1)$ by row and column independence, regardless of the active block. Restoring the inactive block costs at most $O(n^(3/4))$ ranks.

== Choosing the number of hubs <tune>

On the $B$ extra vertices take a fixed sequence of further groups as above, putting the same symbol $c$ between all different new groups and between them and the core. The alternating case uses $c=0$. Consider all initial segments of this extension. For $0<=a<=B$, let $h_a$ be the largest $h(P)$ of @join over all fillings of the core, with $P$ the table of order $n-a$ on the corresponding initial segment.

Uniformly, $h_a=t-B+O(n^(3/4))$. Indeed the new internal groups contribute at most the same rank bound as in @groups, the crossing block is constant, and passing to $h(P)$ changes rank by at most one. Each filling gives a nested sequence as $a$ decreases. Each extension raises $h$ by zero, one or two, and taking maxima preserves both bounds. Thus
$ g(a)=2a+h_a=t+2(a-a_0)+O(n^(3/4)) $
is nondecreasing with jumps at most two. In the symmetric case choose the first $a$ with $g(a)>=t+3$, so $u=g(a)-t$ is three or four. Giving $u$ vertices one unit of rank each instead of two corrects this overshoot. In the alternating case the sequence is even, so choose $g(a)=t$ and put $u=0$. Both choices exist for large $n$ since $B$ dominates the error. In either case
$ H_*=a-u=a_0+O(n^(3/4)). $

Fix one filling attaining $h_a$. Join $u$ vertices by @complete if $u>0$, choosing their entries to attain rank $h_a+u$ for this witness. Fix those entries for *every* filling. The resulting rank is always at most $h_a+u$ and equals it for at least one filling. This fixes the positions of all vertices except the last $H_*$ hubs. Moreover
#eq[$ h_a+u+2H_*=t. $] <target>

== Many fillings attain the maximum <many>

We need the rank maximum to occur more often than large fluctuations in the symbol counts. On the original $f'$ free positions use independent draws with distribution $p'$. Some minor of order $h_a+u$ is nonzero at the witness. Its determinant is a polynomial of degree at most $n$ in these entries, even with reflected entries. It is nonzero with probability at least $exp(-O(n))$.

To see this last fact, suppose a polynomial of degree $d$ is nonzero at a given assignment and every designated value has probability in $[delta,1-delta]$. Independently draw an alternative in each position conditional on avoiding the designated value. With these alternatives fixed, use independent bits to select either the designated value or the alternative with the appropriate probabilities. The polynomial on this binary cube has a nonzero multilinear representative of degree at most $d$. A highest-degree monomial keeps its coefficient however the other variables are fixed. At least one assignment of the variables in that monomial works. Its probability is at least $delta^d$. This argument of #cited("RSR")[Appendix B.6] works over $CC$.

With probability $1-exp(-Omega(n^(6/5)))$, all symbol counts on the free positions are within $n^(8/5)$ of their means $x'_i$. Indeed for an indicator $Z$, the second derivative of $log bb(E) exp(u Z)$ is a variance at most $1/4$. Centering gives the moment bound $exp(u^2/8)$. Multiply over the $f'$ trials and optimize the exponential Markov bound in either tail. The failure probability is at most $2k exp(-2 n^(16/5)/f')$.

The count failure probability is negligible compared with the rank success probability. The two requirements hold together with probability at least $exp(-O(n))$. Any filling in the indicated count range has probability at most $2^(-f'H(p')+O(n^(8/5)))$. By @loss there are at least
$ 2^(E-O(n B)) $
different successful core fillings.

== The final adjustment <last>

For each successful filling, the nullity before adding the $H_*$ hubs is $n-H_*-(h_a+u)=n-t+H_*>=H_*$. Choose the crossing entries independently and uniformly. By @hubs a positive fraction of these choices give rank $t$ for *every* filling inside the hub block, using @target.

Each crossing count differs from $frac(H_* (n-H_*),k)$ by at most $n^(8/5)$ with high probability by the same estimate. Fix a choice satisfying both.

Changing the hub count by $O(n^(3/4))$ shifts the budgets for $c$ and the crossing by $O(n^(7/4))$. Group interiors affect $O(n b)$ positions and the $u$ special vertices $O(n)$ more. Including rounding and sampling, each remaining quota is
$ frac(1,k) binom(a_0,2)+O(n^(7/4)). $
The main term has order $n^(9/5)$. The quotas are nonnegative integers summing to $binom(H_*,2)$, so we can realize them in the last triangle. Different labelled core fillings stay distinct. Since $n B=O(n^(19/10))$, this proves @given.

= Independent entries at smaller ranks <laws>

At smaller ranks the fractions used in @iid can vanish. How much must we pay above the cost of prescribing a most likely symbol outside the free set? A direct construction also recovers @iid at positive rank fractions.

Put $L_q=log_2 (1/q)$, $I=-log_2 pr(rk A diamond t)$ and $I_0=(M-F(n,t))L_q$. Throughout, #cited("RSR")[Proposition 9.1] with weights $p_i/q$ gives $I>=I_0-O_(L,p)(n t omega_t)$. We state the other direction separately. Keep the conventions and parity restriction of @iid.

#proposition(name: "cost of grouping")[
  In the free symmetric model, or with a zero of maximum probability in the other models, $I<=I_0+O_(L,p)(n)$ for $2<=t<=n$. If zero is present but has smaller probability in the hollow or alternating model, then
  $ I<=I_0+O_(L,p)(n h+n^2/h) $
  for any $2<=h<=t$ with $t-h$ even when exact rank is sought. In the alternating case take $h$ even.

  In the hollow symmetric model with $0 in.not L$ and @primitive, put $e=1/3$, or take $e=1/2$ if $L$ consists of rationals. For a sufficiently large $C_L$ and $C_L n^(1-e)<=t<=n$,
  #eq[$ I<=I_0+O_(L,p)(n^((2+e)/(1+e))+n (n/t)^(1/e)). $] <cost>
] <independent>

#proof[
  For cumulative alternating rank with odd $t$, first decrease $t$ by one. This changes $I_0$ by $O_(L,p)(n)$ and keeps every allowable even $h$ in range.

  Choose a most likely symbol $c$, taking zero in a tie when available. Prescribing a strict upper entry as $c$ costs $L_q$ bits. Any change from this prescription costs at most an additional constant depending on the fixed law. Prescribing an entire diagonal costs $O_(L,p)(n)$. In each case we need enough free entries and a probability at least $2^(-O_(L,p)(n))$ of reaching the exact rank given the prescriptions.

  *A zero of maximum probability.* Use the two constructions of #cited("RSR")[Appendix B.6]. In the first, put zeros outside the $t$-block. An assignment of nonzero edges to a matching, together with one triangle if the rank is odd, witnesses an invertible minor. Apply the polynomial argument of @many. In the second, add $t/2$ hubs to zeros at even rank. At odd rank take $(t-3)/2$ hubs and one triangle in the old block. The projection argument of @hubs gives probability at least $product_(j>=1)(1-q^j)$ of the required gain, with any independent columns whose entries have maximum atom at most $q$.

  *Free diagonal and $c!=0$.* For the first branch leave a principal block of order $t-1$ free with all remaining entries $c$. Collapse the identical outside vertices to one. After Schur complementation the free block is shifted by $-c J$. Setting the entries on its diagonal to a second symbol and all other entries to $c$ witnesses invertibility, so @many applies. For the second branch choose $h=1$ at odd $t$, $h=2$ at even $t$. Put $c J$ on the complementary block, changing just one diagonal entry to a second symbol for $h=2$. This block has rank $h$. Use $(t-h)/2$ hubs. In these first two cases the two numbers of free strict upper entries differ from the corresponding branches of $F$ by $O(n)$.

  *A less likely zero with prescribed zero diagonal.* Use $h$ balanced consecutive parts on the vertices outside the active set. Put zeros within the parts and $c$ above the diagonal between different parts. The block has rank $h$. For symmetry collapse to $c(J_h-I_h)$. For the alternating rule the collapsed matrix has $c$ above the diagonal, $-c$ below it and zero diagonal. Consecutive equations for a kernel vector force successive coordinates to be opposite, and the first equation forces zero in even order.

  On the first branch take $t-h$ active vertices first in the order, joined to the rest with symbol $c$ above the diagonal. The active edges are free. Assign them all $c$ to get the same nonsingular collapsed matrix of order $t$. Repetition bounds rank by $t$ on every assignment. On the second branch take $floor((t-h)/2)$ hubs. These constructions and the exposure estimates give the claim, since the number of forced zeros is at most $n^2/(2h)$ and the free counts lose $O(n h)$. If $t-h$ is odd on the symmetric second branch, the unpaired unit of rank is unused for cumulative rank.

  *Zero absent from the hollow alphabet.* Choose group size $b$ and form a fixed order-$n$ matrix with the groups of @background, using $c$ between groups. Write $P_m$ for its first $m$ vertices. Use $h_m=h(P_m)$ of @join with the modal $c$. Uniformly for $0<=m<=n$ we have
  $ 0<=h_m<=C n b^(-e), $
  since the shifted matrix is block diagonal. There are at most $n b$ strict upper entries within groups. Require $C n b^(-e)<=t/4$.

  For the first branch choose $m$ with $m-h_m=n-t$. This is possible because the left side starts at zero, reaches at least $n-t$ and increases by at most one per step. Take $u=n-m=t-h_m>=3$ free vertices joined with $c$ to $P_m$. By @complete rank is at most $t$, and a witness of rank $t$ exists. The argument of @many applies to a witnessing determinant.

  For the second branch choose the least $a$ with $2a+h_(n-a)>=t+3$. This expression increases by zero, one or two per step, from at most $t/4$ to $2n$. Thus $u=2a+h_(n-a)-t$ is three or four. For large $n$ we have $a>=u$. Complete $P_(n-a)$ by $u$ fixed vertices using @complete and add $a-u$ hubs. Their gain reaches $t$ with probability bounded below as before.

  Both free counts are within $O_L (n+n^2 b^(-e))$ of the indicated branches, as $h_m=O_L (n b^(-e))$. The total extra cost is $O_(L,p)(n b+n^2 b^(-e))$. Take
  $ b=ceil(max(n^(1/(1+e)),(4C n/t)^(1/e))). $
  The hypothesis on $t$ ensures $b<=n$ for sufficiently large $C_L$. Substitution proves @cost.
]

*Square-root groups.* Bukh’s general construction gives error $O_(L,p)(n^(7/4)+n^4/t^3)$ in @cost. The rational improvement extends to every hollow symmetric alphabet satisfying @primitive with zero absent. OpenAI Codex and Davis #cited("CoDa") construct symmetric hollow matrices of every order $b$ with entries off the diagonal in $L$ and rank $O_L (sqrt(b))$. See also Hossain’s Lean proof #cited("HosF"). After subtracting $c J$ each group has rank at most one more. Thus $h_m=O_L (n/sqrt(b))$ for every prefix, including a possible partial group and the extra column. Taking $e=1/2$ in the proof gives error $O_(L,p)(n^(5/3)+n^3/t^2)$ for $C_L sqrt(n)≤t≤n$. This is $o(n^2)$ when $t/sqrt(n)→infinity$. The weighted estimate of Paper 11 controls the other side.

= Scope and further questions <questions>

*Sparse histograms.* The lower bound of @given uses a positive proportion of every symbol. At small multiplicities, the correction on the last vertices could require more copies of a symbol than exist. The upper bound is still useful after removing unused symbols, but uniformity as a weight base approaches one would need separate estimates.

*Other supports.* For a hollow alphabet without @primitive one can ask for the exponent at higher rank fractions where matrices exist. For the alternating rule with zero absent, the order of the vertices matters for assigning signs. No criterion for all such alphabets is asserted.

*Finer probabilities.* The gap between the two error bounds in @types-rate leaves open the leading correction in most cases. Neither the relative sizes of the contributing families near $t/n=4/5$ nor the ratio of exact and cumulative probabilities follows from this calculation.

#verification[
  #lean-intro

  *Finite steps.* In #comparison("SymmetricRepair"), `repair_sum`, `repair_det` and `repair_rank` give the fixed sets of positions in @gain. The last statement restores at least the rank of any witness, hence exactly the maximum for a maximizing witness. The statement `attach_rank` proves the increase by two in @adjust. #comparison("SymmLawsCompletion") proves @complete, over every field of characteristic zero.

  *Graphs with a fixed number of edges.* #comparison("SymmLawsEdges") proves @edges and #comparison("SymmLawsLoss") proves @better, both without a hypothesis. #comparison("SymmLawsMain") proves @main in both directions and for both rank relations. It assumes the theorem of Gowers, Green, Manners and Tao at one prime, as the hypothesis `FreimanRuzsa` of the Lean proofs for #cited("RSR").

  *Other multiplicities and independent entries.* #comparison("SymmLawsWeights") proves @upper for every finite complex alphabet, #comparison("SymmTypesCount") proves @given and #comparison("SymmLawsIid") proves @iid in both directions, all three under `FreimanRuzsa`. #comparison("SymmLawsGroup") proves @independent without a hypothesis.

  *Differences.* The Lean proof of @given uses one fixed set of positions that repairs the rank of every filling. It does not need the random hubs in @hubs or the count in @many. The groups come from the companion “A square-root rank bound for prescribed off-diagonal entries”, which gives rank $O(sqrt(b))$ for every alphabet with a primitive relation. The Lean theorem `SymmLawsGroup.no_zero` allows every $0<e≤1/2$ in @cost under the same alphabet hypotheses. The necessity in @iid has a direct proof, without #cited("Buk").

  #lean-checks(statements: 21, "SymmetricRepair", "SymmLawsCompletion", "SymmLawsEdges", "SymmLawsLoss", "SymmLawsMain", "SymmLawsWeights", "SymmTypesCount", "SymmLawsIid", "SymmLawsGroup")

  *Written proofs.* The probability estimate for random hubs in @hubs, the count in @many and the remarks between the results have written proofs only. In the text the upper bounds use #cited("RSR")[Proposition 9.1] including its uniformity in the weight base. The direct graph lower bound is independent of this estimate. The necessity in @iid and the general nonzero hollow constructions use #cited("Buk").

  *Examples.* The curves in @rates-fig evaluate @binary-E. The accompanying `entry_counts.py` computes the optimal allocation with rational arithmetic. It also gives a finite lower bound for one placement of a graph and searches for individual matrices. The tests in `test_rank_edges.py` check the count of more than $2^2400$ graphs after @edges, decode examples and check entire smaller families. The two test suites use separate rational elimination for rank. They also test @complete on small matrices over ${1,2}$ with each diagonal convention. None of the asymptotic assertions depends on those computations.
]

#ai-disclosure()

#references()

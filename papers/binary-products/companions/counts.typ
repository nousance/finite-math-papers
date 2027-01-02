#import "../../template/article.typ": *
#let named(name, body) = block(width: 100%, above: .85em, below: .8em)[#text(weight: "bold", fill: teal, name)#h(.3em)#body]
#let proofend = [#h(1fr)#sym.wj#box[$square$]]
#let deep = rgb("#133c55")
#let tbl(cols, ..cells) = {
  set text(size: 10.65pt)
  set par(leading: .45em, justify: false)
  table(columns: cols, align: horizon + center, inset: (x: 7pt, y: 4.15pt), ..cells)
}
#let fixed(n) = (..) => n // the template has no lettered figures or tables in appendices

#let small(body) = text(size: 9.55pt, fill: aside, body)
#let data(name, body) = release-file("papers/binary-products/enumeration/" + name, body)
#let grig = "https://arxiv.org/pdf/2612.20979v1"
#let oeis = "https://github.com/oeis/oeisdata/blob/b5f459a426058137534dafd7641a5a414e40e758/seq/A401/A401077.seq"
#let bms = "https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21"
#show: article.with(
  title: "Counting low-rank sign matrices by their row and column types",
  short: "Sign matrices   /   Counts and column spans",
  category: "Enumerative combinatorics",
  issued: datetime(year: 2027, month: 1, day: 1),
  version: 1,
  status: "published",
  series: "Companion to “Equality cases for binary scalar products and two-level polytopes”",
  keywords: ("binary scalar products", "real rank", "sign matrices", "extremal combinatorics"),
  msc: ("05A15", "05B20", "15A03"),
  abstract: [
    We count sign matrices through real rank seven by their observed row and column types up to sign. At ranks six and seven, given more types than the rank on both sides, when does a majority have just one extra type on at least one side? We give the exact threshold for every rectangle. Two enumerations agree on all 490 size pairs at rank seven. Recording the available sign columns gives 3,111 entries and both sixth Whitney numbers of the resonance arrangement in every dimension. We determine what square counts recover. At every rank we give the support, its asymptotic size with a periodic factor on the logarithmic scale, and labelled counts at maximal pairs and under the first column deletions.
  ],
)

= Introduction <intro>

#opening[
  When does a random sign matrix of low rank use very few different rows or columns? Count a row and its negative as one type, and likewise for columns. Suppose the rank is seven and we see at least eight types on each side. Among such $52 times 52$ matrices fewer than half have exactly eight types on at least one side. Among $52 times 54$ matrices a majority do. For every shorter side at ranks six and seven we determine the first gap giving a majority.
]

Draw an $m times (m+g)$ sign matrix uniformly, with $m>=r+1$ and $g>=0$. Condition on real rank $r$ and more than $r$ observed types on each side. Let $pi_r (m,g)$ be the conditional probability that the smaller type count is $r+1$.

#theorem(number: "A", name: "computer-assisted", main: true)[
 At rank six on squares the probability exceeds one half precisely at $7<=m<=10$ and $62<=m<=93$. At rank seven on squares only $8<=m<=10$ survives. With two extra columns a second interval returns at $36<=m<=72$. At either rank and every shorter side $m$ there is an integer $g_m$ such that a strict majority occurs exactly for $g>=g_m$. There are no ties. This uses the #data("inputs/upstream/coefficients.txt")[rank-five] and #data("checks/next_coefficients.txt")[rank-six] binary counts $C_5,C_6$. Lean proves the first table. The second is computed outside Lean.
] <thmA>
#caveats[We compare type counts at a fixed shape and rank, subject to the two restrictions on types. The probability of the rank itself is a separate question.]

*Why count repetitions exactly?* Each type must occur. On an $18 times 18$ square of rank seven, replacing each surjection count $a! S(18,a)$ by $a^18$ gives 99.20% in place of *14.42%*. At large sizes two exponential terms locate the transition. We give a strict comparison even when their crossing lies close to an integer.

#figure(
  image("../data/enumeration/majorities.svg", width: 100%),
  kind: image,
  caption: [Each point is a ratio of two integer counts. At rank seven the second square peak reaches only $0.42817$ at $m=52$. @majority[Section] gives the thresholds for all gaps, including the final exception to each rounding rule.],
) <fig-majority>

== Previous work <previous>

The comparisons with earlier counts stand beside the results. @whitney[Section] compares the Whitney numbers with the values of Chroman and Singhal #cited("CS") and of Grigoryants #cited("Gri"), and the expansions with Kühne #cited("Kuh") and Zuev and Bludov #cited("ZB"). @squares[Section] compares the square counts with Živković #cited("Ziv") and with a formula in the OEIS. @capacity[Section] points to Groenland and Johnston #cited("GJ") on intersection sizes. @rankfive[Section] compares our rank-five table with the certificate of Grigoryants.

== Outline <outline>

For @thmA start with the weights in @three. Sections @growing[]–@finite[] compute the counts twice and check them. Continue to @majority for the thresholds and @allsizes for the rounding proof.

The same counts give Whitney numbers (@whitney) and the constraints from squares (@squares). @capacity[Section] treats large row counts and @rankfive compares multiplicities. For the support and the counts at maximal pairs go directly from @three to @support-shapes and @maximal-counts.

= Three counts from one matrix <three>

Keep one representative per row and column type. Count these _reduced_ sign tables in binary coordinates, then restore the labels and signs.

Let $C_d (i,j)$ count _basic_ $i times j$ zero-one matrices of real rank $d$ on fixed labels. Their rows are distinct and nonzero, and so are their columns. Passing to binary coordinates removes one rank and one type on each side. For sign tables, rank $r$ and type counts $a,b$ correspond to $d=r-1$, $i=a-1$, $j=b-1$.

Write $J_d (a,b,q)$ for the part of $C_d (i,j)$ with exactly $q$ zero-one vectors in the column span, including zero. This _capacity_ $q$ depends on which side we call the columns.

#theorem(number: "B", name: "finite enumeration")[
 The table $C_6$ has 490 positive entries, 251 up to transposition. Its #data("checks/next_joint.txt")[refinement] $J_6$ has 3,111. The multiplicities in $C_6$ give 189 distinct nonzero exponential terms for the rank-six binary square count. Those in $J_6$ give 37 for each of the two sixth Whitney numbers. Sections @growing[]–@finite[] give the computer-assisted proof and checks. @whitney[Section] derives the Whitney numbers. The enumeration is not in Lean. The numbers of terms are derived there from the tables. The identities of @three, @normal and @whitney are.
] <thmB>

#named[Label partitions.][
 Write $S(m,a)$ for a Stirling number of the second kind. Let $B_d (m,n)$ count all $m times n$ zero-one matrices of rank $d$. On each side group equal lines into blocks. Add a fresh index to the zero block, creating it if necessary. Order the remaining blocks by their least labels to index the basic matrix. This reversible construction gives
 $
  B_d (m,n) = sum_(i,j) C_d (i,j) S(m+1,i+1) S(n+1,j+1).
 $
 Repeating a coordinate or inserting a zero coordinate preserves the number of binary vectors in the span. Duplicating or adding zero columns preserves the span itself.
]

#named[Border normalization.][
 For a sign matrix with $m,n>=1$, flip rows and columns until the first row and column are positive. Each normalized array has $2^(m+n-1)$ preimages. Subtract its first column from every other column, delete the first row and column and divide by $-2$. The rank drops by one. Equality up to sign has become equality, with both distinguished types corresponding to zero.
]

Each projective sign column in the span has a unique orientation with top entry positive. Subtract the positive first column and divide by $-2$. This gives a bijection of projective sign columns in the span with its binary counterpart after the border is removed. Consequently the number of rank-$r$ sign matrices of capacity $q$ with $a,b$ observed types is
#eq[$
       2^(m+n-1) J_d (a,b,q) S(m,a) S(n,b).
$] <border>
Sum @border over $q$ and cancel $2^(2m+g-1)$. For @thmA this gives
$
 omega(a,b)=C_(r-1) (a-1,b-1) S(m,a) S(m+g,b), quad
 pi_r (m,g)=frac(sum_(min(a,b)=r+1) omega(a,b),sum_(min(a,b)>r) omega(a,b)).
$
In @majority we compare the numerator with the rest of the denominator.

Why keep $q$? We have $q>=b$, sometimes strictly even without repetitions. One enumeration uses observed pivot columns. The other allows every basis of available columns.

#note[*A missing column.* The two columns of the order-two identity matrix span four binary vectors. After bordering, there are three observed types on each side and four possible column types. The extra one corresponds to the sum of the binary columns.
#align(center)[
 $ mat(1,0;0,1) quad ==> quad
 mat(+1,+1,+1;+1,-1,+1;+1,+1,-1)
 quad "with a fourth possible type" quad vec(+1,-1,-1). $
]
Three unordered pairs of binary vectors form bases of the span. Only one occurs in the matrix.]

= Growing the set of observed rows <growing>

Choose $r$ independent columns of a reduced sign matrix. In these coordinates the rows give a spanning set $P$ of sign vectors up to reversal. Use the cube $U$ of $2^(r-1)$ representatives with last coordinate positive.

To grow $P$ one row at a time, allow deficient sets too. Let $Q(P)$ be the linear forms on $op("span")(P)$ taking sign values on $P$, up to reversal. Restricting to the span keeps $Q(P)$ finite. The _completion_
$
 D(P) = {x in U ∩ op("span")(P) : |f(x)|=1 " for all " f in Q(P)}
$
contains $P$ and satisfies $Q(D(P))=Q(P)$, so completing twice has no further effect.

#named[One more row.][
 Every form accepting $P$ also accepts $D(P)$ by restriction. Thus to adjoin $x$ we need only $D(P)$. Inside the span, retain only forms that accept $x$ and take their common domain. Outside the span the new completion is exactly $D(P) union {x}$. Indeed, every $f$ extends with either sign on $x$. For a putative new point $u+c x$, with $u$ in the old span and $c!=0$, both $f(u)+c$ and $f(u)-c$ must be signs. Thus $f(u)=0$ and $|c|=1$. The coordinate forms force $u=0$.
]

Work up to signed coordinate permutations. For a representative completion $D$ let $L_a (D)$ count unordered $a$-sets whose completion is in its orbit. Let $m(E,D)$ count the points outside one representative $E$ that extend it into the orbit of $D$. Starting with the $2^(r-1)$ singleton choices, distinguish the last point to obtain
$
 a L_a (D) = (|D|-a+1) L_(a-1)(D)
             + sum_(|E|<|D|) m(E,D) L_(a-1)(E).
$
An unused point already in the completion gives the first term. Every other extension increases its size. Equivariance justifies using representatives with these multiplicities even for deficient sets.

#named[Ordering the columns.][
 In full rank mark the columns encountered by scanning from left to right and retaining each increase in rank. Take these pivots as the coordinate axes, in any assignment. For an axis set $K$, let $e(K)$ count tests of $Q(D)$ supported on $K$ other than its axes. Let $A(K,t)$ count ordered lists of distinct projective tests whose pivots are precisely $K$ and that have $t$ dependent steps. Then
 $
 A(K,t) = sum_(j in K) A(K without {j},t) + (e(K)-t+1)A(K,t-1).
 $
 Start with $A(emptyset,0)=1$, using zero for $t$ outside $[0,e(K)]$. The last step either adds axis $j$ or chooses one of the unused dependent tests. Support in $K$ detects dependence on the pivots already seen.
]

#note[*Why the completion suffices.* Both the single-point extensions and the test supports depend only on $D$. Its size and test count alone lose information. For example, let $r=4$. The four points of $U$ with at most one minus sign form a completion with eight tests, and adding the point with three minus signs leaves four of them. Replace $(-1,1,1,1)$ by $(-1,1,-1,1)$. This again gives a completion of four points with eight tests, but now every further point leaves six.]

= Two normalizations and an inversion <normal>

Put $G=2^(r-1) r!$ and $[r]={1,dots,r}$. For $a$ rows and $b-r$ dependent steps, sum over full-rank completion orbits with $|Q(D)|=q$ to get
#eq[$
       J_d (a,b,q)= a!/G sum_D L_a (D) A_D ([r],b-r).
$] <pivots>
Indeed each row set has $a!$ orders and $2^a$ orientations. These fix the pivot entries. Give the other columns $2^(b-r)$ orientations. A reduced labelled matrix has one list of pivots and $r!$ assignments to the axes. Divide by $r!$ and the border factor $2^(a+b-1)$ of @border. This first count marks observed pivots only.

== Marking any basis

For a spanning configuration $T$ let $N_j (T)$ count its spanning $j$-subsets. In a second count mark an ordered, oriented basis among _all_ compatible columns of the span. Each reduced matrix is marked $2^r r! N_r (Q)$ times. Conversely order and orient the rows of $P$, choose a spanning $b$-subset of $Q=Q(P)$, then order and orient the chosen columns. The change to basis coordinates preserves all linear dependences. Cancelling the multiplicities gives
#eq[$
       J_d (a,b,q) = (a! b!)/G
 sum_(|P|=a, |Q|=q) frac(N_b (Q),N_r (Q)).
$] <bases>
Count all spanning $P$, weighting representatives by orbit size. The denominator depends on $P$ and stays inside the sum.

== Keeping only the shorter side

Enumerate only $P$ with $|Q|>=|P|$. Formula @bases gives $J_d (a,b,q)$ for $q>=a$. Since $q>=b$, transposition suffices to recover all of $C_d$. But it changes which span defines capacity. We still need $b<=q<a$.

For $b<=k<=a$, count extensions to $k$ observed columns. Appending $k-b$ ordered columns to a reduced sign matrix, keeping rank and distinct types, gives $2^(k-b) (q-b)_(k-b)$ choices, using a falling factorial. Now transpose and mark a basis as in @bases. Of the $k$ points the first $b$ must span. They and the remaining points can be ordered in $N_b (P)b!(k-b)!$ ways. Cancelling orientations and $(k-b)!$ gives
#eq[$
       sum_(q>=k) binom(q-b,k-b) J_d (a,b,q)
   = (a! b!)/G sum_(|P|=k) (N_b (P) N_a (Q))/(N_r (Q)).
$] <inversion>
Every nonzero term on the right has $|Q|>=a>=k$, so we have already enumerated it. At $k=a$ the left side is also known from @bases, an independent check. Descend one $k$ at a time. The sole new value $J_d (a,b,k)$ has coefficient one. At $k=b$ the left side sums over all capacities and recovers the count with roles interchanged. Direct marking gives 2,187 entries of $J_6$, inversion the other 924.

= Finite verification <finite>

== Orbit coverage

The #data("arguments/Next.md")[first enumeration] groups row sets by completion. It processes 617,608 full-rank orbits of completions and 9,475 deficient ones at $r=7$. To assign an orbit key, take a point to the all-positive point, sort axes by their incidence with the distance shells and try all permutations in the remaining ties. Keep the least mask over the eligible origins. Restricting to origins with lexicographically maximal counts at projective distances one and two preserves equivariance. Every trial is a signed permutation, so a common key proves equivalence. As checks, $L_(|D|) (D)$ is the orbit size, and the total at each size $a$ is $binom(64,a)$.

The #data("arguments/Dual.md")[second enumeration] visits 12,988,838 orbits of actual spanning sets with $|Q|>=|P|$ at $r=7$. From a larger set remove any point whose deletion preserves rank. The number of tests cannot fall, so the smaller configuration remains eligible. Reversing this operation from spanning bases reaches every eligible set. Each spanning $j$-set survives exactly $|P|-j$ deletions. This computes $N_j (P)$ by recurrence, starting at $N_(|P|) (P)=1$.

For $Q$, express each test by its signs on a row basis. The resulting points lie in a projective cube. Its hyperplanes come from cofactor vectors of independent rows. Intersections generate every flat because a basis of the flat extends to a basis of the cube. With $mu(U)=1$ and $mu(F)=-sum_(L ⊋ F) mu(L)$ we have
$
 N_j (Q) = sum_F mu(F) binom(|F ∩ Q|,j).
$
Indeed the total weight of the flats containing a given subset vanishes unless it spans. For $j>=7$ one can discard flats of size below seven. At rank seven the retained proper flats number 128,786, 92,064 and 2,800 in ranks six, five and four respectively.

== Arithmetic and independent checks

For a basis of $k$ rows chosen from the support, take $k$ independent coordinates to obtain a square sign matrix $B$. Assign a sign vector $y$ on those rows. The value on a further row $u$ is a prescribed sign $z$ exactly when the bordered determinant
$
 det mat(B,y;u,z) = det(B) (z-u B^(-1)y)
$
vanishes. By row subtraction and Hadamard's inequality a sign determinant of order $h<=8$, divided by $2^(h-1)$, is an integer of absolute value at most 32. Thus arithmetic modulo 37 detects vanishing exactly, also for the bordered test. Cramer's rule gives the same check for zero coefficients. The implementations use integer counts and exact fractions. The alternate runs change the primes to 41 and 43 respectively.

#note[*Checks and their limits.* Two further programs, one enumerating the smaller side and one ordering the pivots, agree on all 490 entries of $C_6$. A #data("arguments/Dual.md")[maximal-system calculation] checks 61 ordered counts and 247 capacity entries. A separate search recovers all 490 and 3,111 occupied positions. A classification of the equality cases checks the multiplicities at three extremal sizes and their transposes. The two further programs and these last two checks are not among the files that accompany the paper. The arithmetic checks assume the tables are complete and the multiplicities correct. The labelled counts in #comparison("ProductCounts"), a Lean comparison of the main paper, concern a special family above a product threshold.]

= Which hyperplanes contain a flat? <whitney>

Capacity has a geometric meaning in the resonance arrangement in $RR^n$, whose normals are the nonzero binary vectors. Rank-$d$ flats correspond to $d$-dimensional spans of normals by orthogonal complementation. Write $w_d (n)$ for their total absolute Möbius weight and $f_d (n)$ for their number. A flat in the stratum $q$ lies on exactly $q-1$ hyperplanes. There are
$
 S(n+1,a) frac(J_d (a,b,q), (b-1)!)
$
sets of $b-1$ distinct normals of rank $d$ in this stratum with $a$ row types, counting the distinguished zero block. We divide by column orders. Summing with alternating signs gives the first weight. Indeed the alternating sum over all subsets of each nonempty flat of the normal matroid vanishes, giving the Möbius recursion. The second weight uses just $b=q$ since a span has a unique saturated set. Hence
$
 w_d (n) &= sum_(a,b,q) S(n+1,a) (-1)^(b-r) frac(J_d (a,b,q), (b-1)!), \
 f_d (n) &= sum_(a,q) S(n+1,a) frac(J_d (a,q,q), (q-1)!) .
$
Keeping $q$ in either answer refines the weight by incidence count.

#figure(
  tbl(3,
 tcell[$n$], tcell[First kind $w_6 (n)$], tcell[Second kind $f_6 (n)$],
 [6],[371,909],[1],
 [7],[169,824,305],[4,793,733],
 [8],[30,623,870,732],[2,244,857,503],
 [9],[3,829,831,100,340],[523,095,824,475],
 [10],[391,868,440,890,003],[83,929,022,113,167],
),
  kind: table,
  caption: [Chroman and Singhal #cited("CS")[#link("https://arxiv.org/pdf/2106.09940v2#page=2")[Theorem 1.3]] give the first-kind values for $n=8,9$. Brysiewicz, Eble and Kühne #cited("BEK")[Table 5] computed all of them for $n<=9$ independently, and those for $n<=7$ are already in Kamiya, Takemura and Terao #cited("KTT")[Lemma 5.3]. The value for $n=10$ and our $w_6 (11)=35,316,830,041,947,300$ agree with Grigoryants #cited("Gri")[#link(grig+"#page=2")[Theorems 1 and 2]].],
) <tab-whitney>

Kühne #cited("Kuh")[#link("https://arxiv.org/pdf/2008.10553#page=3")[Theorem 1.4]] gives the Stirling form for the first kind. Applying inclusion and exclusion in $S(n+1,a)$ gives the #data("checks/next_powers.txt")[full coefficients]. The first terms are
$
 w_6 (n) &= 64^n/720 - 48^n/24 + (29 dot 40^n)/288 + O(36^n), \
 f_6 (n) &= 64^n/720 - (5 dot 48^n)/48 + (157 dot 40^n)/288 + O(36^n).
$
In particular $frac(w_6 (n),f_6 (n))=1+45(3/4)^n+O((5/8)^n)$. The first two terms of $w_6$ are already in Zuev and Bludov #cited("ZB")[#link("https://arxiv.org/pdf/2611.41486#page=12")[Theorem 22]], who give the leading term and the first correction at every fixed rank. Each list has exactly 37 nonzero bases. By Vandermonde independence this is the minimal order of a homogeneous recurrence with constant coefficients, even if it starts only eventually.

#note[*Two arrangements.* This table gives both kinds for one arrangement, resonance. @capacity[Section] shows how to retain enough information to obtain both kinds for the threshold arrangement as well.]

= What can be inferred from squares? <squares>

#let sizebar(x,n) = {
  let w = 184pt
  let h = 8.2pt
  let t = w * x / n
  box(width:w,height:h,fill: rgb("#e3eaed"), rect(width:t,height:h,stroke:none,fill:if x==n {teal} else {deep}))
}
#let key(a,b) = grid(columns:(146pt,184pt,64pt),gutter:8pt,align:(left+horizon, left+horizon, right+horizon),small(a),sizebar(b,251),small([#b / 251]))
Which entries can the counts recover? Fix the occupied cells of $C_d$ and vary their values over symmetric rational tables. Put $D_g=(B_d (n,n+g))_n$ and $W=(w_d (n))_n$. Each map’s rank counts the independent linear constraints it supplies.

#figure(
  block(fill:rgb("#f6f9fa"),inset:(x:11pt,y:10pt),width:100%,above:8pt,below:3pt)[
  #set par(spacing:6pt)
  #key([Squares alone],169)

  #key([Squares and $W$],196)

  #key([Squares and gap one],247)

  #key([Squares, gap one and $W$],250)

  #key([Gaps one and two],251)
],
  kind: image,
  caption: [Ranks of five observation maps at $d=6$. The last pair determines the joint table. Recovering the directional capacities is a separate problem.],
) <fig-maps>

#theorem(number: "C")[
 For $d=5$ the maps $D_0$, $(D_0,W)$ and $(D_0,D_1)$ have ranks $65,76,82$ on the 82-dimensional space. For $d=6$ the ranks are as in @fig-maps. Gaps zero and two together have rank 249.
] <thmC>

#proof[
  Make the invertible change of polynomial coordinates
$
 F(x,y) = sum_(i,j) frac(C_d (i,j),i!j!) (x-1)^i (y-1)^j
        = sum_(u,v>=1) A_(u v) x^(u-1) y^(v-1).
$
Expanding the Stirling numbers gives
$ D_g (n)=sum_(u,v) A_(u v) (u v)^n v^g, quad W(n)=(-1)^d sum_u A_(u 1) u^n. $
Squares combine terms with the same $u v$. A gap $g$ weights them by $v^g$. Distinct products are independent bases. This gives a finite matrix with rows indexed by observation and base. The #data("checks/projections.py")[rational elimination] computes its rank and records explicit dependences. At $d=5$ even fixing all cells with one index five leaves two degrees of freedom for $(D_0,W)$. The #data("Projections.md")[example] preserves positivity and both factorial divisibilities. Realizability of another table would be a stronger assertion.
]

For any finite support let $M$ be the maximum number of possible unordered factor pairs at one product $p$. Gaps zero through $M-1$ suffice. For fixed $p=u v$, the quantities $u^g+v^g$ are polynomials of successive degrees in $u+v$ by the recurrence $H_g=(u+v)H_(g-1)-p H_(g-2)$ with $H_0=2$ and $H_1=u+v$. Distinct unordered pairs have different sums. Vandermonde inversion recovers every $A_(u v)$ after the diagonal multiplicity is accounted for.

#named[Square specialization.][
 For $d=6$ the full #data("checks/next_square.txt")[square formula] starts with
 $
 B_6 (n,n) = (16 dot 448^n+99 dot 396^n+288 dot 384^n+561 dot 374^n)/5760 + O(363^n).
 $
 Its 189 nonzero bases give minimal recurrence order 189. The first nonzero values at orders 6, 7 and 8 agree with Živković #cited("Ziv")[#link("https://arxiv.org/pdf/math/0511636#page=19")[Table 3]]. At $d=5$ all 94 coefficients agree with Vladeta Jovovic's formula of 6 December 2026 for #link(oeis)[OEIS A401077], a sequence by Firdous Ahmad Mala.
]

= The majority boundary in every rectangle <majority>

Sum $omega(a,b)$ after @border over $min(a,b)=r+1$ for $U$ and $min(a,b)>r+1$ for $V$. Scale both by $L=23,040$ at rank six or $2,903,040$ at rank seven.

Can a majority $U>V$ disappear as $g$ increases? We rule this out by comparing successive probabilities. The leading terms have ratio $B C^g slash A^m$. With natural logarithms the crossing is
$
 x_m = (m log A - log B)/(log C) = alpha m - beta.
$
#align(center, tbl(6,
 tcell[Rank], tcell[$A$], tcell[$B$], tcell[$C$], tcell[Valid from],tcell[Exceptions],
 [6],[$85/84$],[$10/3$],[$24/17$],[394],[134],
 [7],[$33/32$],[$5$],[$16/11$],[163],[60],
))
#theorem(number: "A", name: "continued")[
 From the indicated shortest side onward $g_m=floor(x_m)+1$. The start is best possible at each rank. Below it, use $max(0,floor(x_m)+1)$ with the following exceptions. All intervals include both endpoints.
]

#figure(
  {
  tbl(6,
   tcell[Rank six, $m$],tcell[$g_m$], tcell[$m$],tcell[$g_m$], tcell[$m$],tcell[$g_m$],
   [11],[3],[53–61],[1],[242–247],[6],
   [12–14],[4],[94–101],[1],[274–276],[7],
   [15–21],[5],[111–130],[2],[304–305],[8],
   [22–30],[4],[142–160],[3],[334],[9],
   [31–40],[3],[176–189],[4],[393],[11],
   [41–52],[2],[210–218],[5],[],[],
  )
  v(2pt)
  tbl(6,
   tcell[Rank seven, $m$],tcell[$g_m$], tcell[$m$],tcell[$g_m$], tcell[$m$],tcell[$g_m$],
   [11],[3],[22–27],[4],[73–76],[3],
   [12],[4],[28–35],[3],[88],[4],
   [13–21],[5],[36–64],[2],[162],[9],
  )
},
  kind: table,
  supplement: [Tables],
  numbering: fixed("2–4"),
  caption: [The last exception goes in opposite directions. At rank six on side 393 the leading terms suggest ten extra columns and eleven are necessary. At rank seven on side 162 they again suggest ten and nine suffice.],
) <tab-gaps>

== Proof of the threshold property

Expand both Stirling factors by inclusion and exclusion. For $1<=i<=a$, $1<=j<=b$, the cell $(a,b)$ contributes $p^m j^g$ at $p=i j$ with coefficient
$
   L frac(C_(r-1) (a-1,b-1),a!b!) (-1)^(a+b-i-j) binom(a,i) binom(b,j).
$
Cross-multiply $pi_r=U/(U+V)$ at successive gaps. The increment has the sign of
$ U(m,g+1)V(m,g)-U(m,g)V(m,g+1). $
Pairing terms of $U,V$ at $(p,j),(q,k)$ therefore multiplies their coefficients by $j-k$ at base $(p q,j k)$.

= From finite tests to all sizes <allsizes>

Group terms by the second-base ranges below. In each range a positive term has both bases maximal. At $(m_0,1)$ it dominates the absolute sum of negative terms by the #data("checks/boundary.py")[rank-six] and #data("checks/transition7.py")[rank-seven] checks. Divide by that term. Every negative contribution can only shrink in magnitude as either variable increases. This proves positivity for $m>=m_0$, $g>=1$.

#align(center, tbl(5,
 tcell[Rank],tcell[$m_0$],tcell[Gap bases],tcell[Maximal pair],tcell[Coefficient],
 [6],[58],[1–408],[(28560, 408)],[840],
 [6],[58],[409–432],[(27216, 432)],[3600],
 [6],[58],[433–480],[(26880, 480)],[4800],
 [7],[60],[1–1584],[(152064, 1584)],[297675],
 [7],[60],[1585–1632],[(143616, 1632)],[1666980],
 [7],[60],[1633–1920],[(138240, 1920)],[3175200],
))
At gap zero combine by first base. The largest terms, with coefficients 960 and 436,590, dominate from the same $m_0$.

Below $m_0$ combine by second base. The largest term dominates from gap six or seven respectively, except at the smallest side where the probability is one. Compare earlier gaps directly. The few decreases at gaps zero or one never cross down through a half. These checks give the short-side thresholds and square intervals.

== Why rounding eventually becomes exact

The two leading terms $P,Q$ in $U,V$ are
#align(center, tbl(3,tcell[Rank],tcell[$P$],tcell[$Q$],
 [6],[$20 dot 168^m 24^g$],[$6 dot 170^m 17^g$],
 [7],[$315 dot 384^m 48^g$],[$63 dot 396^m 33^g$],
))
Since $P/Q=C^(g-x_m)$, monotonicity leaves two tests, $U<V$ at $floor(x_m)$ and $U>V$ one step later. We bound the correction $U-V-P+Q$ there and compare it with $|P-Q|$ in @separation.

*Rank six.* For $m>=4000$ the relative error $|(U-V-P+Q)/Q|$ is at most $3(10/17)^g+2 dot 10^10 (27/28)^m$. Bound the two transposed terms separately and every remaining product by 162.

*Rank seven.* For $m>=162$ the correction $U-V-P+Q$ lies strictly between $(2T)/3$ and $(4T)/3$ for $T=63 dot 384^m 32^g$. This can advance the first winning gap. The coefficient in $V$ at $(384,32)$ is $2016-33 dot 63=-63$ after including the next larger cell.

To prove this estimate, use $g>=9$ and $g<m/12$ at the adjacent gaps. After removing the leaders and their transposes together with the two negative terms of product 384 in $V$, every remaining product is at most 374. Bound each absolute term relative to $T$ by
$
 frac(|c_(p j)|,63) (p/384)^156 cases((j/32)^9 & j<=32, (j/32)^13 & j>32).
$
For $j>32$ use $p^12 j<384^12 dot 32$ to reduce $m$ to 156 after replacing $g$ by $m/12$. The combined bound is below $1/4$. The other terms in $(U-V-P+Q)/T$ are $1+(3/8)^g+5(1/4)^g-(Q/T)(4/11)^g$, with the final subtraction smaller than $1/24$. This proves both strict inequalities.

The prime 17 or 11 respectively prevents $P/Q=1$. We still need to know how close this ratio can come to one.

== A strict separation from equality <separation>

At rank six we must compare $|P/Q-1|$ with the relative error at $g=floor(x_m)$ and the next integer. The #data("checks/rounding.py")[finite check] evaluates both sides of the actual threshold below 4000. At rank seven the positive correction reinforces $P>Q$ at the upper gap whenever $m>=162$. At the lower gap it suffices to show
$
 (Q-P)/T = 5 (3/2)^g (Q/P-1)>3.
$
For $163<=m<1600$ and each possible $g$ it suffices to check the first $m>=163$ with $33^(m+g)>5 dot 32^m 48^g$. There the integer comparison is $33^(m+g)>32^m (5 dot 48^g+3 dot 32^g)$ and it persists with $m$. At 162 direct comparison gives $0<Q-P<(2T)/3$, explaining the last exceptional side.

*Through $10^20$.* Let $norm(x)$ denote distance to the nearest integer. Starting at 4000 or 1600 respectively, choose $w$ with $w alpha$ close to an integer and $w beta$ far from one.
#align(center, tbl(4,tcell[Rank],tcell[$w$],tcell[Upper bound for $norm(w alpha)$],tcell[Lower bound for $norm(w beta)$],
 [6],[9124123008845976162137],[$2 dot 10^(-22)$],[$0.29$],
 [7],[560469449745968458334],[$5 dot 10^(-22)$],[$0.36$],
))
They give $w norm(x_m)>=norm(w beta)-m norm(w alpha)$, strictly above $0.27$ and $0.31$ respectively. To check the logs of the rational arguments put $z=(a-b)/(a+b)$ for $a>b>0$. Use
$
 0 < log(a/b)-2 sum_(i=0)^(199) frac(z^(2i+1),2i+1)
       <= frac(2 z^401,401(1-z^2)).
$
At rank six $g>=125$ and $|P/Q-1|>10^(-24)$ by the mean value theorem, while the stated relative error is below $10^(-25)$. At rank seven $g>=125$, $x_m-g>5 dot 10^(-22)$ and $log C>1/3$, giving $5(3/2)^g (Q/P-1)>3$.

*Beyond $10^20$.* For $m>=10^20$ apply Matveev's real-field estimate as given by Bugeaud, Mignotte and Siksek #cited("BMS")[#link(bms)[Theorem 9.4]]. Use the three rational bases $B,1/A,C$ with exponents $1,m,g$ for $P/Q$, and their reciprocals for $Q/P$. Modified heights are bounded by $(3,5,4)$ at rank six and $(2,4,3)$ at rank seven. With $H$ the product of these bounds, the logarithm of the absolute difference from one exceeds
$
 -1.4 dot 30^6 dot 3^(4.5) H (1+log m).
$
This exceeds $-m/128$ and $-m/80$ respectively, first at $10^20$ and then by monotonicity of $m/(1+log m)$. At rank six use $g>m/32$ to bound the error by $3 exp(-m/64)+2 dot 10^10 exp(-m/28)<exp(-m/128)$. At rank seven $g>m/13$ gives $5 exp(m/39-m/80)>3$. This proves @thmA together with the finite checks. #proofend

= The capacity calculation at every rank <capacity>

We now leave the fixed ranks of @thmA. For many observed row types we can compute the contribution of an entire domain at once. The identity in @thmD gives both the large-row part of the count and four Whitney expansions. It needs no classification of the domains.

To evaluate the identity we use the classification in the #data("Independent.md")[observed pivots note], proved by a finite enumeration, and the families in the #data("Capacity.md")[capacity note]. #comparison("ProductCapacity") proves the part with at least five extra forms. The rest is outside Lean and enters only the finite calculation at the end of this section. See Groenland and Johnston #cited("GJ")[#link("https://arxiv.org/abs/1810.02729")[Theorems 1–2]] on possible intersection sizes.

Let $r>=2$, $N=2^(r-1)$, $G=N r!$. Write $I$ for the coordinate tests. Let $F$ range over sets of other projective linear forms whose common sign domain $D_F subset.eq U$ spans. These are finite in number since the values of a form on a basis chosen from its domain determine it. Write $h_F$ for the number of pair equalities $x_i=plus.minus x_j$ whose entire half-cube lies in $D_F$. Put
$
 P_T (z) &= sum_(u=0)^(|T|) N_(r+u) (I union T) z^u, \
 Delta(F) &= sum_(T subset.eq F) (-1)^(|F|-|T|) y^(|T|) frac(P_T (z),P_T (0)).
$
The exponent of $y$ records how many extra types are _available_. The exponent of $z$ records how many of them are _observed_.

#theorem(number: "D")[
 For $a>=(15N)/32$, $0<=u<=t$,
$
 frac(G J_(r-1) (a,r+u,r+t),a! (r+u)!) =
 [y^t z^u] sum_F Delta(F) (binom(|D_F|,a)-h_F binom(N/2,a)).
$
Only domains of size at least $(15N)/32$ need be included.
] <thmD>

#proof[
  Fix a spanning $a$-set of rows with extra forms $E$. Formula @bases uses its normalized spanning polynomial $y^(|E|) frac(P_E (z),P_E (0))$. This is precisely $sum_(F subset.eq E) Delta(F)$ by subset inversion. Interchange sums. We must count spanning $a$-subsets of each $D_F$.

Every nonspanning set that large lies in a unique pair hyperplane. Indeed a hyperplane involving at least three coordinates meets at most $3/8$ of the cube. Condition on all but three involved bits, flip signs to make the three coefficients positive and use the antichain bound on three elements. Two different pair hyperplanes meet in at most a quarter. On a pair hyperplane the remaining bits are free. A form failing somewhere on it accepts at most three quarters of it, by fixing all but two nonzero coefficients and checking four sums. A form supported on a single axis has constant absolute value. Thus a pair hyperplane contributes precisely when it lies wholly in $D_F$. This proves the correction and the identity.
]

Write $L_x (y,z)$ for the coefficient of $binom(x,a)$ in this sum, including the subtraction at $x=N/2$, and $L_(x,t) (z)=[y^t]L_x (y,z)$. This convention keeps each number of incident hyperplanes separate.

== Two arrangements and two weights

The threshold arrangement has projective sign normals in $RR^(n+1)$. In the following table take its rank-$r$ flats incident with $q=r+t$ hyperplanes and divide the counts by $2^n$. For resonance take rank $r-1$ and $q-1$ hyperplanes, with no rescaling. For every $x>=(15N)/32$ write $L=L_(x,t)$.

#align(center, tbl(3,tcell[Coefficient of $x^n$],tcell[First kind],tcell[Second kind],
 [Resonance],[$x/G (r L(-1)-L'(-1))$],[$(q x)/G [z^t] L(z)$],
 [Rescaled threshold],[$x/G L(-1)$],[$x/G [z^t] L(z)$],
))
For threshold, order the chosen normals and orient their signs. The divisor for order is $(r+u)!$ and the residual orientation factor is $2^n$. For resonance the divisor is $(r+u-1)!$ as in @whitney[Section]. Both first-kind signs are $(-1)^u$ and both second-kind counts take only the saturated set $u=t$. Now use $sum_a binom(x,a) a! S(n+1,a)=x^(n+1)$. The omitted small indices cannot affect the claimed bases since $S(n+1,a)$ has no base larger than $a$.

== When at least five extra columns are available

The classification leaves just a star for $t>=5$. Up to signed permutations its extra forms are $x_1+x_2+x_i$ on distinct leaves $i$. Thus $5<=t<=r-2$ and at $r>=7$ the maximum capacity over $a>=(15N)/32$ is $2r-2$. Each spanning subset of tests uses at least one member of each of $t+1$ pairs, with both members in at least one pair. Pair the two core coordinates, then each leaf with its test. Modulo the core sum these pairs give independent directions. A doubled pair restores the sum. Thus $z P_T (z)=(2+z)^(t+1)-2^(t+1)$, omitting compulsory unused axes.

For $h=N/2$, the number of spanning $a$-sets with exactly $t$ extra forms is
$
 A_t = 2^(t+1) binom(r,2) binom(r-2,t)
 sum_(j=0)^(r-2-t) (-2)^j binom(r-2-t,j)
 (binom(h+h/2^(t+j),a)-binom(h,a)).
$
A star on $t+j$ leaves gives $binom(t+j,t)$ subfamilies of size $t$. Its domain has the main deficient half and a further $h/2^(t+j)$ points. Inverting the count of contained subfamilies gives the expression. Consequently the left side of @thmD equals $A_t frac(binom(t,u),(u+1) 2^u)$.

When $t=r-2>=5$, every leaf is used. The exceptional slice of the star is then a single projective point, and the main half cannot span without it. Thus an $a$-set attaining this capacity has at most $h+1$ points. The complete domain realizes that bound. In rank seven $h=32$, so twelve compatible types can occur on at most 33 observed rows up to sign. In the stipulated large-row range those sizes are 30, 31, 32 and 33.

#note[*Finite calculation.* The companion note #data("Capacity.md")[#mono("enumeration/Capacity.md")] gives the full list, including smaller extra counts. The terms on four, five and six active axes were computed by two methods. All 37 nonzero boundary coefficients agree. At $r=7$ the result predicts all 183 positive triples at $a>=30$ and every zero in this range before comparison to the rank-seven table.]

= A direct comparison with prior results at rank five <rankfive>

An alternate way of marking observed points yields a binary support $S$ and a set of compatible nonzero binary-valued linear forms. For a spanning support write $n_j$ for the number of spanning $j$-subsets of these forms. If the rank is $d$, the basis correction is $B=n_d$ and the absolute Möbius weight is $mu=sum_j (-1)^(j-d) n_j$. This construction gives
$
 frac(C_d (i,j),i! j!) = 1/(d!) sum_(|S|=i) frac(n_j (S),B(S)).
$
Here $S$ ranges over spanning subsets of the nonzero binary cube. Indeed one orders the $i$ points and $j$ forms and then divides out the $d! B(S)$ ordered bases in the entire compatible column space. The #data("Pointed.md")[marked calculation] gives the contraction from sign coordinates.

Grigoryants #cited("Gri")[#link(grig+"#page=12")[Theorem 4 and Section 4]] uses greedy bases, compatible forms and a distinguished zero block. At $d=5$ the #link("https://github.com/vardang/resonance-counts/tree/1c3c1276262efee4c952b62c29334bb5a8560df8")[direct certificate] and our recomputation agree in all 509 occupied histogram cells, with 128 pairs $(mu,B)$. All 27 Stirling coefficients agree as well. Exactly one pair combines two spanning profiles. It occurs at $i=11$ with $(mu,B)=(25,69)$.

#align(center, tbl(6,tcell[Supports],tcell[$n_5$],tcell[$n_6$],tcell[$n_7$],tcell[$n_8$],tcell[$n_9$],
 [3,105],[69],[70],[34],[9],[1],
 [8,280],[69],[71],[35],[9],[1],
))
All later counts vanish. The profiles differ by one at each of two adjacent indices, so the alternating sum cancels their difference. Once the remaining profiles and the two possibilities are known, transposition $C_5 (11,6)=C_5 (6,11)$ recovers the split. This example explains the value of retaining the observed sizes.

= Which entries can be nonzero at higher ranks? <support-shapes>

There are two questions even when we cannot compute the whole table. Which positions can be positive? How many labelled matrices occupy a position on the boundary? Theorem S of the main paper gives the sizes for the first question and the entries for the second. Neither needs the enumerations in @finite.

== The support and the largest capacity <largest-cap>

Begin with $(1,1)$. At each of $d$ steps replace a pair $(a,b)$ by both $(2a,b+1)$ and $(a+1,2b)$, keeping the coordinatewise maximal pairs of the new list. Call the final list $cal(F)_d$ and put
$ B(a)=max {q:(u,q) in cal(F)_d, u>=a} quad (d+1<=a<=2^d). $

#theorem(number: "E")[
  For $d>=1$ the positive entries $C_d (a-1,b-1)$ are exactly those with $d+1<=a<=2^d$ and $d+1<=b<=B(a)$. At each such entry, the largest $q$ with $J_d (a,b,q)>0$ is $B(a)$. If $(a_i,q_i)$ are the members of $cal(F)_d$ in increasing order of $a_i$ and $a_0=d$, the number of positive entries is
  $ N_d=sum_(i>=1) (a_i-a_(i-1))(q_i-d), $
  summing over the list.
] <all-support>
#proof[
  The first part is Corollary 4 of the main paper. Adjoining every available column type preserves the rank. This gives the upper bound on $q$. Conversely, take a basic matrix of size $(a-1) times (B(a)-1)$ and rank $d$. Keep a basis of columns and enough other columns to reach $b-1$ before bordering. Every omitted column is a linear combination of those kept. Thus the rows remain distinct and nonzero, and the capacity is unchanged. Finally $B(a)=q_i$ for $a_(i-1)<a<=a_i$ in the required range.
]

#align(center, table(columns:(74pt,)+(38pt,)*9,align:center,inset:(x:2pt),
  [$d$], [4], [5], [6], [7], [8], [9], [10], [11], [12],
  [$N_d$], [46], [157], [490], [1,431], [3,948], [10,421], [26,648], [66,307], [161,919],
  [$abs(cal(F)_d)$], [8], [14], [22], [34], [52], [72], [104], [140], [178],
))

For example, sign matrices of rank eight have 1,431 possible ordered pairs of type counts. To estimate how quickly this number grows, interpret the sum in @all-support as an area.

== The leading coefficient varies with rank <area>
#theorem(number: "F")[
  Put $l=2^(floor(log_2 (2d slash 3))) slash d$, so $1 slash 3<l<=2 slash 3$. Then
  $ frac(N_d,d^2 2^d) = frac(3,8) + frac((1-2l)^2,24l) cases(
    7l-2 & "if" l<=1 slash 2,
    4-5l & "if" l>=1 slash 2
  ) + O((log d) slash d). $
  In particular the limits along $d=2^j$ and $d=3 dot 2^j$ are respectively $3 slash 8$ and $41 slash 108$.
] <support-profile>
#proof[
  *Replacing graphs by two runs.* Give each pair $(a,b)$ the rectangle $[0,a] times [0,b]$. The union for $cal(F)_d$ has area $N_d+O(d 2^d)$, since the first $d$ rows and columns are omitted from $N_d$. A graph obtained by adding $k$ isolated and then $d-k$ universal vertices has pair $((k+1)2^(d-k),2^k+d-k)$. Its complement reverses the pair. These are the two-run rectangles.

  Every maximal pair has $a b>=d 2^d slash 4$. Indeed let $a>=b$ and $k=ceil(log_2 a)$. Then $k>=d slash 2$, since otherwise the two-run pair with $ceil(d slash 2)$ initial isolates would dominate both coordinates strictly. The reversed two-run pair at $k$ gives $b>=(k+1)2^(d-k)$ by maximality. Use $a>2^(k-1)$.

  Lemma 13 of the main paper now puts the full union inside the two-run union dilated about the origin by $1+O((log d) slash d)$, and the reverse inclusion holds without dilation. Simplify the two-run pairs and their reversals to
  $ (2^k,k 2^(d-k)), quad (k 2^(d-k),2^k), quad 1<=k<=d. $
  The sum of the areas removed is $O(d 2^d)$, by $sum_(k>=0) (k+1)2^(-k)=4$. Each simplified family has union area $O(d^2 2^d)$, by summing the areas in vertical strips for the first and transposing for the second. Hence the error so far is $O(d (log d) 2^d)$.

  *One vertical strip.* The two families overlap, so we need the larger of their heights at each point. Let $2^(j-1)<x<=2^j$, $1<=j<=d$, $t=d-j$, and $z=x slash 2^j$. The first family has height $j 2^t$. In the second, the rectangle with $k=t+r$ contributes height $2^(t+r)$ when $2^r z<=t+r$. Let $L=ceil(log_2 (2d))$. When $j,t>=L$, $r=0$ is feasible and the largest feasible $r$ is at most $L$. Replace $t+r$ in the test by $t$. For any $0<=r<=L$ this changes the eligible interval of $z$ by at most $r 2^(-r)$, costing at most $r 2^d$ in area. A loss needs $t<=2^r<=2(t+L)<=4t$, so there are at most three such indices. The end strips with $j<L$ or $t<L$ cost $O(d 2^d)$ each because the area of each rectangle is at most $d 2^d$ and the union height at $x$ is at most $d 2^d slash x$. The strip $x<=1$ costs at most $2^d$.

  *Integrating.* The largest admissible power of two in the new test can drop at most once within a strip. Put $u=t slash d$ and $w=2^(ceil(log_2 (d u))) slash d$. The new second height, divided by $d 2^t$, is $w$ up to $z=u slash w$, then $w slash 2$. Thus the strip contributes $d 2^d g(u)$ where
  $ g(u)=(u slash w-1 slash 2) max(1-u,w)+(1-u slash w) max(1-u,w slash 2). $
  For $u<=1 slash 3$ this is $(1-u) slash 2$ and for $u>=2 slash 3$ it is $u slash 2$, since $u<=w<=2u$. Use the limiting value at zero. On the middle third $w$ changes from $l$ to $2l$ at $u=l$. Simplifying, $g(u)$ equals $(1-u) slash 2$ up to $min(l,1-l)$ and $u slash 2$ from $max(l,1-l)$ on. Between those two points its formula is
  $ cases(
    (1-u) slash 2 + (u slash l-1 slash 2)(u+l-1) & "if" l>=1 slash 2,
    u slash 2 + (1-u slash (2l))(1-l-u) & "if" l<=1 slash 2.
  ) $
  These pieces join continuously and their slopes are bounded independently of $d$. Replacing the average over strips by the integral from zero to one costs $O(1 slash d)$, with a further $O(L slash d)$ to restore the end strips. The integral of $max(u,1-u) slash 2$ is $3 slash 8$. Integrating the difference on the middle interval gives the displayed correction. The two subsequences have $l=1 slash 2$ and $l=2 slash 3$.
]

= Counting at a maximal pair <maximal-counts>
Counting positions used only the sizes of a maximal table. Keeping the labels requires its symmetries. Fix $(a,q) in cal(F)_d$, $d>=1$. A word $w$ of length $d$ builds a threshold graph $H$ by adding isolated vertices for $I$ and universal vertices for $U$. Take all words giving $(c(H),i(H))=(a,q)$. The first letter has no effect. To count once, make it the same as the second letter for $d>=2$ and take $I$ for $d=1$. The word is then determined by the isomorphism class. Indeed, with at least two vertices the graph has isolated or universal vertices, never both. All choices of the last vertex are interchangeable. Delete one and repeat.

For each word let $r_1,dots,r_k$ be the lengths of its consecutive constant runs. Set
$ A(w)=2^d (r_1+1)! product_(j=2)^k (r_j)!. $
Let $L_w (b)$ count the unordered choices of $b$ stable sets $D$ for which the vectors $(1,bold(1)_D)$ span $RR^(d+1)$, with $bold(1)_D$ the incidence vector.

#theorem(number: "G")[
  For $d+1<=b<=q$,
  $ J_d (a,b,q)=a! b! sum_w frac(L_w (b), A(w)), quad
    C_d (a-1,q-1)=a! q! sum_w frac(1,A(w)). $
] <boundary-formula>
#proof[
  *The complete table.* A binary matrix counted on the left gives a reduced sign table on $a,b$ types by the border normalization in @three. Adjoin all available projective column types. Its shape is now the maximal pair $(a,q)$. Theorem S of the main paper identifies it, up to signs and permutations, with the table of a threshold graph $H$. The entry in row $C$ and column $D$ is $1-2 abs(C inter D)$, for cliques $C$ and stable sets $D$. By the empty row and the singleton rows the spanning condition on columns is exactly that defining $L_w (b)$. The other rows are linear combinations of these. Conversely retaining any such choice preserves all row distinctions, and the capacity is $q$ since a further type would violate maximality.

  *Symmetries.* Use the realization in the proof of Theorem D of the main paper. The row vectors with both signs are the vertices of a sequentially Hanner polytope, and the column forms with both signs are the facet normals at right hand side one. This holds for the segment and is maintained by the prism and bipyramid operations, which exchange roles for the normals. See also Freij et al. #cited("FHSZ")[#link("https://arxiv.org/pdf/1201.5790v1#page=3")[proof of Theorem~3.3]]. Different words give inequivalent tables because the sign table determines the graph up to isomorphism, as shown in “Recognizing the graph” in the proof of Theorem S. Every linear symmetry of the polytope permutes the two lists up to signs. Conversely two full rank factorizations of the same matrix differ by an invertible map. Hence the signed permutations preserving the table are exactly these symmetries.

  The first run gives a cube or cross-polytope of dimension $r_1+1$, with $2^(r_1+1)(r_1+1)!$ symmetries. Each further run of length $r$ multiplies the order by $2^r r!$. To see this for a prism run, the base $Q$ is then a bipyramid of dimension at least three. It cannot be a prism, by the degree comparison of the main paper. In $Q times [-1,1]^r$ the only pairs of translated facets covering all vertices are the $r$ coordinate pairs. Any other such pair would project to a pair of translated facets covering the vertices of $Q$, making it a prism. A symmetry acts by a signed permutation on these $r$ coordinates. After undoing that permutation it has the form $(x,t) mapsto (B x+C t,t)$, since the centre is fixed. Varying $t$ cannot translate a bounded base into itself, so $C=0$. All the indicated symmetries occur. For bipyramid runs take polars. The order obtained is $2 A(w)$.

  *Labels.* We must divide by the symmetries of the complete table even when we observe only $b$ columns. Order the $a$ rows and the $b$ chosen columns, normalize the first row and column, and delete the border. An equality of the resulting labelled arrays gives a signed equivalence of the restricted sign tables. It extends to the full tables because the chosen columns span and the complete set is exactly the sign columns in that span up to sign. The underlying permutations of the full table have order $A(w)$ as a group, since simultaneous negation is the only nonidentity switch fixing every entry. The action of this permutation group on the ordered choices is free. A stabilizer fixes all the rows and the chosen columns. One fixed column already forces all row signs equal, so the remaining projective columns are fixed as well. Dividing $a! b! L_w (b)$ by $A(w)$ and summing gives the first formula. Take $b=q$ for the second, since at this maximal pair no larger capacity can occur.
]

== How many columns may be omitted? <first-loss>
Deleting columns is harmless until the remaining indicators cease to span affinely. We will find the first deletion size $lambda$ where this can happen and the number $e$ of ways it happens. For the word of all $I$ set $lambda=2^(d-1)$ and $e=d(d+1)$. Otherwise write the word as $w' U^r I^t$ with $r>=1$, $t>=0$ and $w'$ empty or ending in $I$. Set $lambda=2^t$ and let $e=r$ when $w'$ is nonempty, $e=r+1$ otherwise.

#corollary[
  For $0<=j<=lambda$ we have
  $ L_w (q-j)=binom(q,j)-cases(0 & j<lambda, e & j=lambda). $
] <deletion-count>
#proof[
  The stable set indicators are built by taking a product with ${0,1}$ at $I$ and adjoining an apex in a fresh coordinate at $U$. The rank drops when the retained indicators lie in an affine hyperplane. For the full cube a largest hyperplane intersection has half the points. Solving for a coordinate shows that equality requires an affine function that is binary on the whole smaller cube. These functions are the constants zero and one, the coordinates and their complements, by varying one coordinate at a time. The distinct hyperplanes are $x_i=0,1$, $x_i=x_j$ and $x_i=1-x_j$, giving $e=d(d+1)$.

  In the other case the set just after the final run of $U$ has size $q_0>=3$. Its largest hyperplane intersections omit a single point. The $r$ apices can be omitted this way, and if the word begins with that run the whole set is an affine basis. Otherwise the preceding product has at least two points in each layer. Each of its points lies on a parallelogram and hence in the affine span of the others. This proves the count $e$. In each of the $t$ product steps a hyperplane involving the new coordinate contains at most one point per fibre. Lifting a largest intersection from the base gives strictly more than half and doubles its size. Thus only the lifts are largest, so the minimum loss doubles and the number of ways to attain it stays $e$.
]

*Example.* At $d=6$, $(a,q)=(18,20)$ comes from $U^4 I^2$. Here $A(w)=2^6 dot 5! dot 2! = 15360$, $lambda=4$ and $e=5$. Thus $C_6 (17,19)=18! thin 20! slash 15360$. Omitting three columns allows all $binom(20,3)$ choices. Omitting four leaves $binom(20,4)-5$. Both answers refer to unordered choices before applying the label factor in @boundary-formula.

#verification[
#lean-intro None of these folders is in the public repository.

*Checked in Lean.* #comparison("ProductSpanning") has twelve statements. Six lead to @thmD: formula @bases, two on finiteness, the count of spanning sets in one domain, and the theorem with and without the restriction to large domains. Six are about @squares: all ranks in @thmC from exact integer certificates, the two degrees of freedom at $d=5$, the two maps as counts of matrices and Whitney numbers, and that gaps zero through $M-1$ suffice.

#comparison("ProductTables") has eighteen. Nine are identities at every rank: the symmetry and refinement of $C_d$, label partitions, @border, @inversion, and the formulas for $w_d (n)$ and $f_d (n)$ with their refinements by $q$. One says that the Möbius function used there exists and is unique. Seven are about @thmA: the intervals on squares and with two extra columns, a threshold $g_m$ for every $m$, and its exact value for $m<=406$ at rank six and $m<=207$ at rank seven, without ties there. This includes all exceptions in @tab-gaps. One gives the positions of the positive entries in the two tables.

#comparison("ProductCapacity") has seventeen, at every rank and without a table: the coefficients of $x^n$ for the two arrangements in @capacity, and the case of at least five extra columns with its classification.

#comparison("ProductSequences") has seventeen. Fourteen are about $B_5 (n,n)$, $B_6 (n,n)$, $w_6$ and $f_6$: their exponential terms, first terms and values, the recurrence orders except that of $B_5 (n,n)$, and the ratio of $w_6$ to $f_6$. The others are the least recurrence order of any such sum of powers, the numbers of listed terms, and the example with positive entries at $d=5$ in @squares.

#comparison("ProductGrowing") has seven statements about the method of @growing, at every rank: the completion, one more row, the orbits, both recurrences, and formula @pivots. #comparison("ProductTableFive") has six: the table $C_5$ for all sizes, its refinement $J_5$ with 567 positive entries, the positions of the positive entries, and three parts of @thmA at rank six without a hypothesis. These are the intervals on squares, a threshold for every $m$, and its exact value for $m<=406$. The proof checks a list of 1,547 completions with all their extensions by one point. A program outside Lean wrote this list, but the proof does not rely on the program.

#comparison("ProductRounding") has eight statements, about long sides. Two give the rule $g_m=floor(x_m)+1$ from side 394 or 163 on, the numbers 134 and 60 of exceptional sides, and that the start is best possible. Two prove for every side up to $10^20$ that this $g_m$ is the first gap with a strict majority, and that there are no ties. One gives the two integer witnesses in @separation. Two extend this to all longer sides, from Matveev's estimate, and one gives the bounds on logarithms behind its modified heights.

Three more cover @support-shapes and @maximal-counts. #comparison("ProductSupport") has five statements: @all-support in three parts, that the maximum $B(a)$ exists for $a<=2^d$, and the table after it. #comparison("ProductProfile") has five about @support-profile: that there are finitely many positive entries, the range of $l$, the leading term with its error, and the two limits. #comparison("ProductBoundary") has six: that each isomorphism class of graphs at a maximal pair has exactly one word, the two formulas of @boundary-formula, that every word has the numbers $lambda$ and $e$ of @first-loss, @deletion-count, and the example after it.

The four statements of `ProductTables` and the two of `ProductRounding` about majorities at rank seven have the table $C_6$ as a hypothesis. For sides beyond $10^20$, Matveev's estimate for $P/Q$ with the bases $B,1/A,C$ is a hypothesis at both ranks. The form for $Q/P$ in @separation is not used in Lean. Those of `ProductSequences` about $B_6$, $w_6$ and $f_6$ assume $C_6$ or the 389 entries of $J_6$ with $b=q$. The statements of `ProductTables` about rank six and that of `ProductSequences` about $B_5$ are written with $C_5$ as a hypothesis, which `ProductTableFive` proves. The Lean files list all these values, and they equal the output of the enumeration. @thmC uses only the positions of the positive entries.

*Proved only on paper.* The order of the group of symmetries in the proof of @boundary-formula, the error estimates in @allsizes, the two formulas for $N_j$ and the argument for arithmetic modulo 37 in @finite, the expansion in the numbers $A_(u v)$ in the proof of @thmC, and the formula for $C_d (i,j)$ with $n_j slash B$ in @rankfive. No comparison states that the two enumerations in @finite reach every case.

*Differences.* Lean proves the rounding rule with other bounds than those in @allsizes.

*Computed.* The program `boundary_counts.py` evaluates the formulas in @support-shapes and @maximal-counts. Its tests compare every position of $C_d$ and the entries at maximal pairs through $d=6$. For $J_6$ they check the largest capacity at all 490 positions, 108 entries by @deletion-count and 33 more by direct tests of spanning. The general proofs use no computation.

The tables $C_6$ and $J_6$ in @thmB, and the lists of coefficients and triples in the note at the end of @capacity, come from the enumerations. The percentages in @intro, the peak in @fig-majority and the comparison with the certificate of Grigoryants in @rankfive are computed as well. The program for the percentages is #data("checks/surjections.py")[#mono("enumeration/checks/surjections.py")].

Run #mono("bash replay.sh new-build") in the accompanying #mono("enumeration") directory with Python 3.10 or later and a C++20 compiler supporting 128-bit integers. The #data("README.md")[data and comparison guide] gives the file formats and the optional comparisons to earlier work. The #data("replay.sh")[replay script] rebuilds both tables before comparing the entries and includes the tests for @thmD. The #data("arguments/Rounding.md")[rank-six] and #data("arguments/SevenBoundary.md")[rank-seven] notes give the complete estimates underlying @thmA. The finite checks are part of the arguments.

#lean-checks(statements: 101, "ProductSpanning", "ProductTables", "ProductCapacity", "ProductSequences", "ProductGrowing", "ProductTableFive", "ProductRounding", "ProductSupport", "ProductProfile", "ProductBoundary")
]

#ai-disclosure()

#references()

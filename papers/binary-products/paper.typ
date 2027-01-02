#import "../template/article.typ": *
#let release-file = release-file.with(tag: release)
#let comparison = comparison.with(tag: release)
#let apricot = rgb("#b44e1e")
#let named(name, body) = block(width: 100%, above: .85em, below: .8em)[#text(weight: "bold", fill: teal, name)#h(.3em)#body]
#let proofend = [#h(1fr)#sym.wj#box[$square$]]
#let deep = rgb("#133c55")
#let mild = rgb("#eff3f7")
#let tbl(cols, ..cells) = {
  set text(size: 10.65pt)
  set par(leading: .45em, justify: false)
  table(columns: cols, align: horizon + center, inset: (x: 7pt, y: 4.15pt), ..cells)
}
#let fixed(n) = (..) => n // the template has no lettered figures or tables in appendices

// A caption beside the picture, which the template's own caption cannot do.
#let side-caption(n, body) = align(left)[
  #set text(size: 9.8pt, fill: aside)
  #set par(justify: false, leading: .48em)
  #text(weight: "bold")[Figure #n.]#h(.3em)#body
]
#let lean-proof(name, body) = release-file("Review/BinaryProductProof/" + name + ".lean", body)
#let kw = "https://arxiv.org/pdf/2008.07153v1"
#let kt = "https://arxiv.org/pdf/2404.17933v1"
#let bohn = "https://vissarion.github.io/publications/2L_enum.pdf"
#let bohnfull = "https://arxiv.org/pdf/1703.01943v2"
#let lists = "https://mmacchia90.bitbucket.io/data.html"
#let ffm = "https://vissarion.github.io/publications/2L-prescribed-facet-ISCO.pdf"
#let eg = "https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i1p42/pdf/"
#let fmp = "https://arxiv.org/pdf/1806.06011v1"
#let fhsz = "https://arxiv.org/pdf/1201.5790v1"
#let gpth = "https://arxiv.org/pdf/0809.3480v3"
#let hp = "https://journals.uwyo.edu/index.php/ela/article/download/1151/1151/1151"
#let pu = "https://zenodo.org/records/24889045/files/parnas-shraibman-real-rank-5.pdf"
#let parnas = "https://arxiv.org/pdf/2609.30203v2"
#let af = "https://web.math.princeton.edu/~nalon/PDFS/Publications/Covering%20the%20cube%20by%20affine%20hyperplanes.pdf"
#let csi = "https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p182/pdf"
#let dc = "https://combinatorialpress.com/article/jcmcc/Volume%2011/vol-11-paper%205.pdf"
#let acf = "https://arxiv.org/pdf/1702.03187v2"
#let indk = "https://arxiv.org/pdf/2105.07470v2"
#let yi = "https://github.com/edisonymy/binary-scalar-products-stability/blob/v1/PROOF.md"
#show: article.with(
  title: "Equality cases for binary scalar products and two-level polytopes",
  short: "Binary scalar products   /   Equality and two-level polytopes",
  category: "Extremal combinatorics",
  issued: datetime(year: 2027, month: 1, day: 1),
  version: 2,
  status: "published",
  keywords: ("binary scalar products", "two-level polytopes", "real rank", "cliques and stable sets"),
  msc: ("05D05", "52B12", "15A03"),
  abstract: [
    Which sizes can a zero-one matrix of given real rank have if its rows are distinct and its columns are distinct? We give an exact recursion for both sizes by comparing them with cliques and stable sets of one graph. A rank drop of $s$ modulo two leaves room to increase both sizes by $s$. At a maximal pair a threshold graph determines the entries up to signs and permutations, and a triangular minor certifies full rank over every field. We obtain the largest square order and its oscillating leading term. We determine all maximal vertex-facet pairs of two-level polytopes and classify the polytopes attaining them. When the dimension exceeds the level by at least 32 we bound the product for tables with no split graph completion of the same rank and the vertex-facet product without central symmetry. Both bounds are sharp whenever the standard examples qualify. We give an independent proof of the binary scalar-product bounds conjectured by Kupavskii and Tsarev and proved by Edison Yi for integer levels. We classify equality at every level.
  ],
)

= Introduction <intro>
#opening[
  How many rows can a table of zeros and ones have if its rows are distinct, its columns are distinct and its rank is four? The answer depends on how many columns we want. Five columns allow sixteen rows. Require at least six columns and the maximum falls to twelve rows. At eight columns it falls to nine. Kupavskii and Tsarev #cited("KT")[#link(kt+"#page=3")[p.~3]] list these sizes. We give a rule at every rank. Start with a single cell. At each step double one dimension and add one to the other. Keep a pair if neither dimension can be increased without decreasing the other.
]

Order pairs coordinatewise. Put $cal(F)_0={(1,1)}$. For $m>=1$ let $cal(F)_m$ consist of the maximal pairs among
$ (2a,b+1), quad (a+1,2b), quad (a,b) in cal(F)_(m-1). $
A graph is _threshold_ if it is built by adding vertices one at a time, each adjacent to all earlier vertices or to none. Write $c(G),i(G)$ for the numbers of cliques and stable sets, including the empty set in both.

#theorem(number: "S", name: "all sizes", main: true)[
  For positive $m$, the possible numbers of rows and columns of a zero-one matrix of real rank $m$, with neither repeated rows nor repeated columns, are exactly the pairs $(a,b)$ with $a,b>=m$ lying below some pair in $cal(F)_m$, equality allowed. If the rank modulo two is $m-s$, then even $(a+s,b+s)$ lies below some pair in $cal(F)_m$.

  At a maximal pair the table contains a zero row, a zero column and an $m times m$ upper triangular submatrix with ones on the diagonal. Its rank is $m$ over every integral domain. Change each entry $p$ to $1-2p$. Up to permutations and sign changes of rows and columns, the resulting table is
  $ ((-1)^(abs(C inter D)))_(C,D), $
  where $C,D$ run through the cliques and stable sets of a threshold graph on $m$ vertices. Conversely every such graph with $(c(G),i(G)) in cal(F)_m$ gives a maximal pair.
] <all-sizes>

#caveats[
  The classification of entries concerns maximal pairs. The sizes alone need not specify a single graph. Requiring every row and column to be nonzero lowers both maximal sizes by one (@all-shapes). Lean checks the size rule in both directions, the simultaneous increase, the triangle, the rank over every integral domain and the classification of entries.
]

A universal vertex doubles the clique count and adds one stable set. An isolated vertex does the reverse. For graphs the size rule thus follows from the compression results in @graphs. When the matrix contains the identity of order $m$, the proof of Aprile, Cevallos and Faenza #cited("ACF")[#link(acf+"#page=28")[Lemma~37]] already embeds the rows and columns as stable sets and cliques of one graph. In that case @graphpairs gives the classification too. At a maximal pair all those sets must occur, the graph is threshold and the entries are the sizes of the intersections.

For an arbitrary matrix, @all-pairs counts independent coordinate products modulo two. A quadratic pivot common to both sides consumes one lost rank (@common-edges). At a maximal pair there are none. The resulting complementary threshold graphs give a cut in the original table (@fold-halves). We join the halves in @outline.

*Maximizing the product.* In rank four with at least six rows and six columns, both $9 times 8$ and $6 times 12$ attain the maximum product 72, up to transposition (@fig-equality). A rank factorization writes the entries as scalar products between two spanning sets.

#theorem(number: "A")[
 Let $A,B subset.eq RR^d$ each span $RR^d$, with $⟨x,y⟩ in {0,1}$ for all $x in A$ and $y in B$. For every integer $0<=k<=d$,
 $
  min(|A|,|B|)>2^(k-1) dot (d-k+2)
   quad ==> quad |A| thin |B| <= (2^(d-k)+k) 2^k dot (d-k+1).
 $
 At $k=0$ the conclusion holds without a size condition.
] <thmA>

#note[At levels $k>=1$ the condition on the smaller set matters. Below it the bound can fail (@strict). In dimension eight no pair passes the level-four test (@tab-eight).]

#let swatch(s,k,w) = {
  let h = calc.pow(2,s - 1)
  let z = calc.pow(2,k)
  let b = s*z
  let neg(n,i) = calc.rem(calc.quo(n,calc.pow(2,i)),2) == 1
  let cells = ()
  for x in range(h+k) {
    for y in range(b) {
      let i = calc.quo(y,z)
      let bit = if x < h { i > 0 and neg(x,i - 1) } else { neg(y,x - h) }
      cells.push(rect(width:w, height:w, stroke:none, fill: if bit {
        if x < h { deep } else { apricot }
      } else {
        if x < h { rgb("#d4e1e9") } else { rgb("#f7dcce") }
      }))
    }
  }
  grid(columns:(w,)*b, gutter:1.1pt, ..cells)
}
#figure(
  block(width:100%, above:10pt, below:2pt, inset:(x:10pt,y:8pt), fill:rgb("#f6f9fa"))[
  #grid(columns:(1fr,1fr), gutter:10pt, align:center+horizon,
    swatch(4,1,11pt), swatch(3,2,11pt),
    tcell[$9 times 8 = 72$],tcell[$6 times 12 = 72$])
],
  kind: image,
  placement: auto,
  caption: [The two equality tables in dimension four at level one, up to orientations, permutations and transpose. Dark cells represent $-1$ after changing a pairing $p$ to $1-2p$. Blue rows are sign words and orange rows are isolated points. Each group of two or four columns reads the same coordinate of the words.],
) <fig-equality>

#theorem(number: "B")[
 Put $s=d+1-k$. Under the hypotheses of @thmA, equality forces both sets to contain the origin. Up to independent row and column sign changes, relabelling and transposition, the sign table is the model $M(s,k)$ of @signtable. At $(s,k)=(4,1)$ the model $M(3,2)$ also occurs. Conversely every eligible model gives equality after a pivot row and column are made positive.
] <thmB>

Kupavskii and Weltge #cited("KW")[#link(kw+"#page=1")[Theorem~1]] proved level zero. Kupavskii and Tsarev #cited("KT")[#link(kt+"#page=2")[Theorem~3]] proved level one. #link(kt+"#page=3")[Conjecture~1] of Kupavskii and Tsarev asks for the general bound. We take the levels to be integers, as in their #link(kt+"#page=4")[Example~5]. Their dimension-four enumeration already gives both size pairs in @fig-equality. Tsarev’s earlier formulation #cited("Ts")[Conjecture 2, p. 20] specifies natural numbers $d,k$ and assumes $2^(d-k)+k>2^k (d-k+1)$.

Edison Yi #cited("Yi")[#link(yi)[Theorem and §1]] proved @thmA at every integer level in a preprint released on 23 December 2026. He observes that Example~5 attains the bound whenever eligible. In #link(yi)[§1, (2)] he shows that the two moves defining $cal(F)_d$ preserve the numerical bounds, including the caps $2^d$ on each size. He uses the moves in #link(yi)[§2 after (3)] for certain cuts and handles the remaining cases by a second projection. The product bounds alone allow $(27,27)$ in dimension seven. The size rule excludes it, as does a further argument using Yi’s projections (@seven).

Yi does not state a classification of equality. We prove @thmB by following the last vertex of the threshold graph in @product-from-pairs. Both Yi’s proof and our independent projection proof in @closest cut along a smallest level set and induct on a smaller table. In @reconstruct we also derive the sign models by keeping track of equality in Yi’s induction. The choice of origins is a separate question (@origin).

At level zero the sizes in #cited("KT")[#link(kt+"#page=8")[Theorem~5]] determine the table. At level one the equality patterns of Esmailian and Ghorbani #cited("EG")[#link(eg+"#page=7")[Theorem~10]], already in #link("https://arxiv.org/pdf/2103.13489v1#page=7")[Theorem~7 of their 2021 preprint], combine with Yi’s level two to give both choices of origin. We give a direct proof of the patterns in @explicit and the deduction in @origin.

A polytope is _two-level_ if for each facet all vertices lie in the facet or in a single parallel hyperplane.

#theorem(number: "C")[
 Let $v,f$ count the vertices and facets of a $d$-dimensional two-level polytope. For integers $0<=l<d$ put $s=d-l$. If $l=0$ or $min(v,f)>(s+1)2^l$, then
 $ v f <= 4s(2^(s-1)+l) 2^l. $
 Equality forces central symmetry. @polytopes[Section] gives the full list. At level one in $d>=4$ the size test is automatic at equality outside the cube and cross-polytope (@levelone).
] <thmC>
#note[Lean checks Theorems @thmA[] and @thmB[], at level zero without a size test, and @thmC for polytopes with its loss estimate, the full list at equality and the remark on level one. @signtable[Section] explains the level-zero extension.]

The loss estimate for @thmC follows from Yi’s theorem by keeping both factors in the passage to a facet in #cited("KW")[#link(kw+"#page=9")[§4]] and #cited("KT")[#link(kt+"#page=15")[§3.3, (18)]]. For a parallel pair they are the larger facet’s vertex count and the number of facet directions (@polytopes). Equality forces central symmetry. We use @thmB to identify the affine types.

@thmC bounds the product $v f$. The maximal pairs $(v,f)$ themselves have a simple description. A _sequentially Hanner polytope_ #cited("FFM")[#link(ffm+"#page=1")[Definition 2]] arises from the segment $[-1,1]$ by repeated steps of two kinds. One replaces $Q$ by the prism $Q times [-1,1]$, the other by the bipyramid that is the convex hull of $Q times {0}$ and ${0} times [-1,1]$.

#theorem(number: "D")[
 With $cal(F)_m$ as in @all-sizes, let $P$ be a $d$-dimensional two-level polytope with $v$ vertices and $f$ facets, $d>=1$. Then $(v,f)<=(2a,2b)$ for some $(a,b) in cal(F)_(d-1)$. Every pair $(2a,2b)$ with $(a,b) in cal(F)_(d-1)$ occurs. If $(v,f)$ is one of these pairs, then $P$ is affinely equivalent to a sequentially Hanner polytope.
] <thmD>

Here “maximal” means that neither count can be increased without reducing the other. For $d=5$ the maximal pairs $(v,f)$ are $(32,10)$, $(24,12)$, $(20,14)$, $(18,16)$ and their reversals. @tab-maximal lists them for $d<=6$. To ask for the most vertices with at least a given number of facets, see @queries. To maximize the smaller count, see @balance and @fast-balance.
#note[Lean checks @thmD, the first two statements in #comparison("ProductMaximalPairs", public: true) and the last one in #comparison("ProductExtremalPolytopes", public: true). The finite calculation at the end of @hanner, separate from this check, finds one affine class per maximal pair through dimension 25 and a tie in dimension 26.]

*What remains below equality?* A _split graph_ has a partition into a clique and a stable set. For $s=d+1-k>=32$, suppose the sets in @thmA attain at least five sixths of its bound. After adjoining the origins and passing to signs, their table embeds in the full table of a split graph on $d$ vertices. @near-table bounds the number of stable vertices that can miss a neighbour across the partition. Its error term is valid for all $s>=34$ and can fail at $s=33$. At positive levels @near-obstruction gives the exact product cost of the first missing edge whenever the model is eligible. Under the same size test with $|A| thin |B|>=((3s)/4)2^d$, any table without such a completion embeds in #link(<higher-split>)[one of two exceptional tables], the first available from $k=2$ and the second from $k=3$.

For $d>=32$ the largest $v f$ without central symmetry is $3(2d-1)2^(d-2)$, attained only by a triangle times a cube up to affine equivalence. Above that value the polytope is affinely equivalent to the Hansen polytope of a split graph (@central-bound). This is the convex hull of the stable set indicators at height one and their negatives. Under the positive-level test of @thmC with $s=d-l>=32$, the #link(<positive-central>)[corresponding bound] is $3s 2^(l-1) (2^s+2l-1)$. We give both possible extremizers. These stability results are proved on paper.

== Previous work on two-level polytopes <previous>

Bohn et al. #cited("BF")[#link(bohn+"#page=11")[p.~201]] asked whether $v f<=d 2^(d+1)$ and whether only cubes and cross-polytopes attain equality. See also #cited("ACF")[#link(acf+"#page=3")[Conjecture 1]]. Kupavskii and Weltge #cited("KW")[#link(kw+"#page=2")[Theorem~2]] proved the bound. Kupavskii and Tsarev #cited("KT")[#link(kt+"#page=1")[p.~1]] announce the equality cases. Their Theorem~2 bounds all other products by $(d-1)(2^(d+1)+8)$ for $d>1$. The gap $2^(d+1)-8(d-1)$ is positive for $d>=4$ and #link(kt+"#page=15")[zero at $d=2,3$]. In both small dimensions @polytopes at $l=0$ identifies the polar pair directly from $M(d,0)$. In dimension one the polytope is a segment.

For the two extreme pairs $(2^d,2d)$ and $(2d,2^d)$ in @thmD both maximality and the classification of the polytopes were known in every dimension. A two-level $d$-polytope has at most $2^d$ vertices, with equality only for a cube, and at most $2^d$ facets, with equality only for a cross-polytope. Bohn et al. #cited("BF")[#link(bohn+"#page=11")[p.~201]] state this and refer to Gouveia, Parrilo and Thomas #cited("GPTh")[#link(gpth+"#page=19")[Theorem~4.7] and #link(gpth+"#page=20")[Remark~4.8]].

For $d<=8$ the maximal pairs can be read off from #link(lists)[Marco Macchia’s lists] of two-level polytopes. They credit #link("https://github.com/ulb/tl")[`github.com/ulb/tl`] for all dimensions through eight. For dimensions three through six the counts agree with those reported by Bohn et al. #cited("BF")[#link(bohn+"#page=9")[Table~2]]. Fiorini, Fisikopoulos and Macchia #cited("FFM")[#link(ffm+"#page=1")[p.~285]] study two-level polytopes with a given facet. Sequentially Hanner polytopes come from this work. Their #link(ffm+"#page=11")[enumeration] of 27,291 polytopes in dimension seven misses one. The full version of Bohn et al. #cited("BFF")[#link(bohnfull+"#page=4")[p.~4] and #link(bohnfull+"#page=20")[Table~1]] gives the corrected number 27,292, as does the list.

Kupavskii and Tsarev #cited("KT")[#link(kt+"#page=3")[p.~3] and #link(kt+"#page=4")[Figure~1]] enumerated the spanning pairs of @thmA through dimension five. They list $cal(F)_4$ and plot the possible sizes in dimension five. Pullagurla #cited("Pu")[#link(pu+"#page=9")[Computational Result~6]] lists the seven maximal basic sizes at real rank five up to transpose, and both $9 times 16$ classes at level-one equality (#link(pu+"#page=12")[p.~12], @fig-pivot). Adding the two origins and including reversals gives $cal(F)_5$.

== The sign table and the equality model <signtable>

A sign matrix has entries $plus.minus 1$. A _type_ is a row up to sign or a column up to sign. Call the matrix _reduced_ if it has just one representative of each observed type on each side. Retaining representatives preserves rank and preserves all type distinctions on the other side. Rank is real unless another field is indicated. In @all-pairs and @all-equality we will also need rank modulo two.

A rank factorization writes rows as points and columns as linear forms, each family spanning its space. A point is determined by its signs on a basis of forms. In rank $r>=1$ each side therefore has at most $U=2^(r-1)$ types. More generally, the types lying in any $p$-dimensional subspace number at most $2^(p-1)$ for $p>=1$, by restricting the forms to this subspace.

#named[Sign formulation.][
 For a nonempty reduced $a times b$ sign matrix of rank at most $r$, let $r=s+k$, $s>=1$ and $k>=0$ be integers. Set
 $ H=2^(s-1), quad L=(s+1) 2^(k-1), quad Q=s(H+k) 2^k. $
 Then $a b<=Q$ if $k=0$ or $min(a,b)>L$. Under these hypotheses equality is equivalent to the model below or its dimension-four alternative, up to sign changes, permutations and transposition.
]

#named[The model $M(s,k)$.][
 Write a point as $(v,z) in RR^s times RR^k$. The points are
 $ (epsilon,0) quad (epsilon in {plus.minus 1}^s, epsilon_1=1), quad (0,e_j) quad (1<=j<=k). $
 The forms are $v_i+sigma^top z$ with $1<=i<=s$ and $sigma in {plus.minus 1}^k$. All evaluations are signs. The points span, as do the forms by averaging and differencing. No two points or forms agree up to sign. The sizes are $H+k$ and $s 2^k$. The alternative at $(4,1)$ is $M(3,2)$, which passes the threshold $5$ at the original parameters.
]

#named[Passing between the problems.][
 The sets in @thmA are finite. Pairing with a basis on the other side embeds each into $attach({0,1},t:d)$. Adjoin the origin to both sets if necessary. Their pairing matrix $C$ has rank $d$ by spanning, with distinct rows and columns and a zero row and column. Write $J$ for the all-ones matrix. Subtracting the all-ones row of $J-2C$ from the others gives rank $d+1$, and the positive border excludes opposite types. Apply the sign result at $r=d+1$. Equality precludes any increase in size on adjoining the origins. At $k=0$ the sign bound is unconditional. For $d>0$ the enlarged sets have at least $d+1$ elements. This clears the level-zero threshold but only meets the level-one threshold. In dimension zero the unique maximizing pair is $({0},{0})$.
]

Conversely choose a row and a column of a reduced sign matrix $M$ of actual rank $R$ and make them positive by sign changes. Then $(J-M)/2$ has rank $R-1$ and distinct rows and columns. A rank factorization gives spanning families of the same sizes in dimension $R-1$. This uses the actual rank even when the sign theorem is stated with an upper bound.

#figure(
  tbl(5,
 tcell[Level $k$],tcell[Threshold $L$],tcell[Model sizes],tcell[Bound $Q$],tcell[Attained],
 [0],[5],[256 and 9],[2304],[yes],
 [1],[9],[129 and 16],[2064],[yes],
 [2],[16],[66 and 28],[1848],[yes],
 [3],[28],[35 and 48],[1680],[yes],
 [4],[48],[20 and 80],[1600],[no],
),
  kind: table,
  caption: [Dimension eight. At each displayed step after the first, the previous smaller size is excluded by the new strict threshold. At level four even $49^2>1680$ precludes a qualifying pair.],
) <tab-eight>

#note[*Why integer levels matter.* We interpret $k in [0,d]$ in #cited("KT")[#link(kt+"#page=3")[Conjecture~1]] as $k in {0,...,d}$. Extending the assertion to real $k$ would make it false. In dimension six, $M(5,2)$ gives sizes 18 and 20. At a hypothetical level $k=5/2$ they both exceed $11 sqrt(2)$, yet the proposed expression would be $(9/2)(64+10 sqrt(2))<360$. Yi #cited("Yi")[#link(yi)[last section]] has a simpler example in dimension four. The full cube and the origin with the four unit vectors have sizes 16 and 5. At $k=1/2$ both exceed $11/(2 sqrt(2))$, but their product 80 exceeds $72+9 sqrt(2)/4$.]

== Outline of the proof <outline>

At a maximal pair @fold-halves finds, after transposition if needed, a column dividing the rows equally. On its zero half only that column and the zero column merge, leaving a maximal table in rank $m-1$ by @apex-parity. The following bound determines the missing half.

#named[Fixing a coordinate.][
 Let $V$ be the real row space of the sign table in @all-sizes for a threshold graph with $u$ cliques. In any translate $z+V$ at most $u$ sign vectors have a specified coordinate $p$ equal to one. Equality requires $z in V$ or $z in 2e_p+V$. At equality these are the graph rows oriented positively at $p$, possibly reversed off $p$.
] <fixed-coordinate>
#proof[
 Indeed the two stated slices contain these $u$ distinct vectors, interchanged by $x mapsto 2e_p-x$. The bound implies at most $2u$ sign vectors in total, with equality only for $V$. Equality on the negative slice requires $z in V$ or $z in -2e_p+V$, and $4e_p in V$ implies $e_p in V$.

 Induct from $V=RR$, $u=1$, writing $V_0,u_0$ for the preceding space and count. Adding a universal vertex gives $V=V_0 times RR$, $u=2u_0$. Apply the preceding total bound when $p$ is free, the fixed-coordinate bound otherwise.

 An isolated vertex gives $u=u_0+1$ and $V={(f,f+t bold(1)):f in V_0, t in RR}$ by doubling the stable sets. Put $p$ in the first block by symmetry. Write $z=(z_1,z_2)$ and $delta=z_2-z_1$. Candidates have form
 $ (x,x+delta+t bold(1)), quad x in z_1+V_0, quad x_p=1. $
 Each of at most $u_0$ first blocks allows at most one second block unless $x+delta$ is constant. This allows two but determines $x=x^*$ since the constant must be $1+delta_p$. Thus the bound holds.

 At equality all $u_0$ first blocks occur, including $x^*$. Since $x^*+delta$ is constant, every $x-x^*$ shifts by a constant to a sign vector. It cannot take both $2$ and $-2$, so $x$ and $x^*$ are comparable coordinatewise.

 By induction the first blocks are the smaller oriented graph rows, possibly reversed off $p$. Every sign vector in their column span occurs as a column up to sign. Indeed this property survives row and column negations. On the original graph table each column in the span is affine on clique indicators. Thus normalizing a sign column at the empty clique gives $1-2|K inter I|$ on clique $K$, with $I$ recording the negative singletons. An edge in $I$ would give $-3$, so $I$ is stable.

 Orient the columns positively at $x^*$ by putting $c_j (x)=x_j x^*_j$. Each $c_j$ with $j!=p$ is negative somewhere since it differs from $c_p=bold(1)$. By comparability its negative entries lie entirely on one side of $x^*$, at $x<=x^*$ if $x^*_j=1$ and at $x>=x^*$ if $x^*_j=-1$.

 If $x^*_j,x^*_k$ are opposite off $p$, the two negative sets are disjoint. Thus $c_j+c_k-c_p$ is a sign vector negative exactly on their union. It lies in the column span and is positive at $x^*$, so equals some $c_l$. Yet it is negative on both sides of $x^*$.

 Hence $x^*=bold(1)$ or $2e_p-bold(1)$. Since $x^* in z_1+V_0$ and $x^*+delta$ is constant, $z$ lies in $V$ or $2e_p+V$ respectively.
]

*Joining.* Induct from the single positive entry at rank zero. Pass to signs and identify the smaller table by induction, applying its column operations also to the other half and treating the merged columns $p,p'$ alike. Orient rows positively at $p$. At $p'$ the signs are positive on the first half and negative on the second.

The first half spans the smaller row space $V$ with coordinate $p$ duplicated. Its dimension $m$ is one below full rank by @signtable. Thus it is precisely the hyperplane $x_p=x_(p')$ in the full span and contains all differences of second-half rows. Deleting $p'$ puts the second half in a translate of $V$ with $a/2$ distinct vectors positive at $p$. By the #link(<fixed-coordinate>)[bound] these are the first-half rows, possibly reversed off $p$. In that case negate the second half and exchange $p,p'$. Undo the orientation at $p$ on both copies of each row. The two extensions now differ only at the new coordinate, exactly a universal vertex. Complementation undoes transposition. #proofend

= Comparing both counts with a graph <maximal>

As in @intro, $c(G)$ and $i(G)$ count cliques and stable sets, both including the empty set. Thus $i(G)=c(overline(G))$ for the complement $overline(G)$. Write $G[S]$ for an induced subgraph and $G-v$ for deletion of one vertex.

A pair _lies below_ $cal(F)_m$ if some member of $cal(F)_m$ dominates it coordinatewise, allowing equality. Distinct members are incomparable, so
#eq[$ (a,b) in cal(F)_m, quad (a,b)<=(a',b'), quad (a',b') "lies below" cal(F)_m quad ==> quad (a',b')=(a,b). $] <antichain>
The maps $(a,b) mapsto (2a,b+1)$ and $(a,b) mapsto (a+1,2b)$ preserve the order, and reversing the pairs exchanges them. So $(b,a) in cal(F)_m$ if $(a,b) in cal(F)_m$, and
#eq[$ (a,b) "lies below" cal(F)_(m-1) quad ==> quad (2a,b+1) "and" (a+1,2b) "lie below" cal(F)_m. $] <frontstep>

A _binary pair_ $(A,B)$ in $RR^m$ consists of finite sets $A,B subset.eq RR^m$ that both contain $0$, with $⟨x,y⟩ in {0,1}$ for all $x in A$ and $y in B$.

== Standard monomials <monomials>

Let bit-valued functions $z_1,...,z_m$ separate the points of a finite set $X$. For $I subset.eq {1,...,m}$ put $z_I=product_(j in I) z_j$, including $z_emptyset=1$. This covers every monomial since $z_j^2=z_j$.

Order sets by increasing size. Within each size use lexicographic order (the smallest index of the symmetric difference comes first with its set), colexicographic order (the largest comes last with its set), or their reverses. All four satisfy
#eq[$ I<J, quad K inter J=emptyset quad ==> quad I union K<J union K. $] <monotone>
Indeed $|I union K|<=|I|+|K|<=|J union K|$, and equality preserves the symmetric difference.

Keep each $z_I$ independent of its predecessors. Call such $I$ _standard_, as in the standard monomials of Gröbner basis theory. Write $cal(P)_k (X)$ for the functions given by polynomials of degree at most $k$ in the $z_j$.

#lemma(number: "1")[
 (a) The functions $z_I$ with $I$ standard are a basis of the space of all functions on $X$, so there are $|X|$ standard sets. The number of standard sets with at most $k$ elements is $dim cal(P)_k (X)$. \
 (b) Every subset of a standard set is standard. \
 (c) If $X' subset.eq X$, then a set that is standard for $X'$ is standard for $X$. \
 (d) If $z_j$ is on $X$ a linear combination of $1$ and of functions $z_k$ with ${k}<{j}$, then no standard set contains $j$.
] <standard>

#proof[
 (a) Each point indicator is a product of factors $z_j$ or $1-z_j$, chosen to equal one there. Greedy selection preserves the span of every initial segment and keeps an independent list. Stop after degree $k$ for the dimension assertion.

 (b) Multiply a dependence of $z_J$ on predecessors by $z_(I without J)$ for $J subset.eq I$. By @monotone this expresses $z_I$ in predecessors too.

 (c) Relations restrict. (d) The singleton is nonstandard, so use (b).
]

Join $i,j$ in $G(X)$ on $1,...,m$ when the pair is standard. By @standard all $|X|$ standard sets are cliques. Thus

#eq[$ |X|<=c(G(X)). $] <cliquebound>

Yi #cited("YiGap")[#link("https://github.com/edisonymy/boolean-matrix-rank-gap/blob/v1/PROOF.md")[“Greedy bases and graphs” and “The quadratic pairing”]] uses this greedy basis and clique bound on both sides of a zero-one matrix. At rank $m$ over a field of characteristic different from two, the symmetric square gives $e_1+e_2<=binom(m,2)$ for the two edge counts. This sum bound allows common edges. For example, even together with the product tests it leaves $(27,27)$ possible numerically at $m=7$. Take two copies of a five-clique with two isolates. Each has 34 cliques, and the total of twenty edges is below 21. We use opposite orders to control the common edges, over the field of two elements in @common-edges and over the reals with a prescribed triangle in @twoorders.

== Cliques and stable sets of one graph <graphs>

Adjoining an _isolated_ vertex, with no neighbours, changes $(c,i)$ to $(c+1,2i)$. Adjoining a _universal_ vertex, adjacent to all earlier ones, changes it to $(2c,i+1)$. Starting at $(1,1)$ these steps build all threshold graphs. Hence @frontstep puts their pairs below $cal(F)_m$, and every member of $cal(F)_m$ occurs. To handle arbitrary graphs we need a move towards a threshold graph that never lowers either count.

#lemma(number: "2")[
 Let $G$ be a graph on $m$ vertices. Then $(c(G),i(G))$ lies below $cal(F)_m$. If $(c(G),i(G)) in cal(F)_m$, then $G$ is a threshold graph.
] <graphpairs>

The compression in the proof is well known, also under the name Kelmans transformation. Csikvári #cited("Csi")[#link(csi+"#page=11")[Theorem~5.10]] proves that it lowers neither the number of cliques nor the number of stable sets of any size, and states that repeated compressions lead to threshold graphs #cited("Csi")[#link(csi+"#page=4")[Theorems~2.6(a) and~2.7]]. Huang, Linial, Naves, Peled and Sudakov #cited("HLNPS")[Lemma~2.1, Corollary~2.2 and Lemma~2.4] use the same shifts for cliques and independent sets of given sizes and reduce their problem to threshold graphs in this way. Bal, Cutler and Pebody #cited("BCP")[Lemmas 11 and 14, Theorem 15] also prove that it lowers neither number, referring to Cutler and Radcliffe #cited("CR"), and use the two size moves to bound the product. We prove both assertions directly. The exact gains below show why incomparable neighbourhoods force a strict increase already on triples.

#proof[
  *One compression.* Choose vertices $u,w$. Among the other vertices let $P$ be the neighbours of $u$ alone, $Q$ those of $w$ alone, and $C$ their common neighbours. Move the edges from $u$ to $P$ over to $w$, giving $G_1$. Then
  #eq[$
   i(G_1)-i(G) &= "number of stable sets of" G-u-w-C "that meet both" P "and" Q, \
   c(G_1)-c(G) &= "number of cliques of" G[C union P union Q] "that meet both" P "and" Q.
  $] <compress>
  Sets using neither vertex are unaffected. Those using both are unchanged too, since the edge status of $u w$, their common neighbours and their common nonneighbours are unchanged. For either line fix a set in the indicated subgraph and count ways of extending it by one of these vertices. A set avoiding both $P,Q$ keeps two choices. A set meeting just one keeps one choice. Meeting both changes zero choices to one. Outside the indicated subgraph no extension is possible.

  On triples the gains sum to $|P| thin |Q|$, since each pair across $P,Q$ is an edge or a nonedge. Repeat while both sets are nonempty for some $u,w$. The sum strictly increases and is bounded. The final graph is _nested_, meaning that any two neighbourhoods are comparable after excluding the two vertices.

  In a nested graph let $u$ have maximum degree. For every $t!=u$, all neighbours of $t$ other than $u$ are neighbours of $u$ by comparability and degree. Hence any nonneighbour of $u$ other than itself is isolated. Thus there is a universal or isolated vertex. Nesting passes to induced subgraphs, so the final graph is threshold. Its pair dominates the original one. At a maximal pair @antichain excludes even one strict increase.
]

= Both sizes from a factorization modulo two <all-pairs>

== Parity coordinates <parity>

Let $T$ be a zero-one matrix of size $a times b$ without repetitions and with both zero types. Write $m="rank"_RR T$ and $ell="rank"_F T$ over the two-element field $F$. An odd minor gives $ell<=m$. Factor over $F$ to label rows and columns by spanning sets $X,Y subset.eq F^ell$, each containing zero, so $T_(x y)=x dot y$ in $F$.

Use @standard on the coordinates, in colexicographic order on $X$ and its reverse within each degree on $Y$. This gives graphs $G_X,G_Y$ with $a<=c(G_X)$ and $b<=c(G_Y)$.

Write $X_1,X_2$ for the matrices with rows $x^top,(x_i x_j)_(i<j)$ respectively, similarly $Y_1,Y_2$ in the same physical order. Take for the rows of $U$ a basis of the affine dependencies $sum_x mu_x=0$, $sum_x mu_x x=0$ over $F$. Its kernel consists exactly of affine functions on $X$. Thus the pivot columns of $U X_2$ give the edges of $G_X$. With $V$ defined likewise, take pivots of $V Y_2$ in the opposite order.

#lemma(number: "3")[
  The number of common edges satisfies
  $ abs(E(G_X) inter E(G_Y)) <= "rank"_F ((U X_2)(V Y_2)^top) <= m-ell. $
] <common-edges>
#proof[
  *The two pivot orders.* A common pivot gives a nonzero pairing, and we need all these pairings to contribute independently. Choose an echelon basis of each row space. For every common pivot take the two rows starting there in their respective orders. In the common column order the first is supported at or after the pivot, the second at or before it. Their matrix of scalar products, with both lists sorted by increasing pivot, is upper triangular with diagonal one. This proves the first inequality.

  *The first carry.* Take integer representatives zero and one. For an integer $n$, $n(2-n)=1-(n-1)^2$ equals its parity bit modulo four. Expanding at $n=sum_i x_i y_i$ gives
  $ T equiv X_1 Y_1^top - 2 X_2 Y_2^top mod 4. $
  *The extra columns.* Since $V Y_1$ is even, $Z=T V^top/2$ is an integer matrix. Multiplying the congruence on both sides and using that $U X_1$ is also even gives
  $ U Z equiv (U X_2)(V Y_2)^top mod 2. $
  Over $F$, $U$ kills every column of $T$. So any columns of $Z$ independent after applying $U$ are independent modulo the span of $T$. But over the reals every column of $Z$ already lies in this span. Thus
  $ ell+"rank"_F (U Z) <= "rank"_F mat(delim: "[", T, Z) <= "rank"_RR mat(delim: "[", T, Z)=m. $
  This gives the second inequality.
]

== Removing the common edges <remove-edges>
#proof(of: [the size bound of @all-sizes])[
 Put $s=m-ell$. Delete one endpoint of each common edge from both graphs, $t<=s$ distinct vertices by @common-edges. Each surviving clique has at most $2^t$ preimages, and every surviving clique of the second graph is stable in the first. Thus for the first graph's remaining counts $u,v$,
 $ 2^t u>=a, quad 2^t v>=b, quad (u,v) "lies below" cal(F)_(ell-t) $
 by @graphpairs.

 Double the first count $t$ times, then the second $t$ times, adding one to the other each time. By @frontstep this places
 $ (2^t u+t,2^t (v+t)) >= (a+t,b+t) $
 below $cal(F)_(ell+t)$. Each remaining step adds at least one to both, proving the simultaneous increase of #comparison("ProductSizes", public: true), possibly for a different table.

 Adjoin missing zero types before the argument, preserving both ranks. For spanning sets in @thmA adjoin the origins, giving distinct rows and columns of rank the ambient dimension.

 Conversely use the clique and stable set indicators of a threshold graph realizing a frontier pair. Cross products are bits. Retaining all units preserves rank and distinctions, allowing deletion down to the necessary minimum $m$ on either side, or $m+1$ with origins required.
]

*Edge replacement.* For the bound without simultaneous increase, replace each common edge $i j$ in $G_X$ by a new vertex joined just to their current common neighbours. This move of Erdős and Erné #cited("EE")[pp.~236–237] preserves clique count. The lost cliques use $i,j$, the replacements use the new vertex, both with any clique of the common neighbourhood. Add isolated vertices to reach order $m$, possible by @common-edges. Every clique of $G_Y$ is now stable, as is each new singleton. Thus $c>=a$, $i>=b+m-ell$.

For example, border $110,101,011$ by zeros. The ranks are three and two. Both parity label sets are full squares and the graphs share one edge. Endpoint deletion and restoration give $(5,6) in cal(F)_3$ dominating $(5,5)$. Edge replacement gives the empty graph with counts $(4,8)$ dominating $(4,4)$.

#corollary(number: "4")[
  For $m>=1$, a basic zero-one matrix of real rank $m$ and size $a times b$ exists exactly when $a,b>=m$ and $(a+1,b+1)$ lies below $cal(F)_m$. A reduced sign matrix of rank $m+1$ and size $a times b$ exists exactly when $a,b>=m+1$ and $(a,b)$ lies below $cal(F)_m$.
] <all-shapes>
#proof[
  Adjoin a zero border for basic matrices. For a reduced sign matrix make a pivot row and column positive and use @signtable. In the reverse direction use the clique and stable set construction just given, keeping both origins for signs and deleting both for basic matrices.
]

*Few columns.* For any pair obtained by $m$ frontier steps,
#eq[$ (a-2^(m-1)) 2^b <= 2^(2m). $] <stepbound>
For $m=0$ equality holds. Otherwise write the first step as $(1,1) mapsto (2,2)$ by doubling the second count, and let step $u$ be the last such doubling. The first count just before it is at most $2^(u-1)$. If smaller, adding one and then doubling $m-u$ times gives $a<=2^(m-1)$. If the first count was $2^(u-1)$, every preceding step doubled it (the first step works either way). Then
$ a=2^(m-1)+2^(m-u), quad b=2u+m-u=m+u, $
giving equality in @stepbound.

Thus a reduced sign table with $r+j$ columns at rank $r>=1$, $j>=0$, has at most $2^(r-2)(1+2^(-j))$ rows. Rank one is immediate. Otherwise take $m=r-1$ and $b>=r+j$ by @all-shapes. For $0<=j<=r-2$ the construction with $u=j+1$ attains it. For $r>=2$, $j>=1$ pivoting gives the bound of Esmailian and Ghorbani #cited("EG")[#link(eg+"#page=7")[Theorem~10]] as in @explicit. The separate proof in #comparison("ProductEnvelope", public: true) allows rank at most $r$.

= Which tables attain a maximal pair? <all-equality>

The size argument constructed a new table. Equality asks about the entries of the given one. The same cut will give both a triangle, an upper triangular submatrix of full rank with diagonal ones, and the smaller table needed to join the halves as in @intro.

For example, in
$ T=mat(0,0,0,0; 0,1,1,0; 0,1,0,1) $
the pair $(3,4)$ is maximal at rank two. The last column will not do. It vanishes on two rows and columns 2 and 3 agree there. Transpose and cut by the column corresponding to original row 2. Its zeros are at original columns 1 and 4. On these positions original rows 1 and 3 remain distinct. The proof finds such a cut on one side or the other at every step.

== What maximality forces <tight-parity>

Suppose $T$ has real rank $m$, no repetitions and size $(a,b) in cal(F)_m$. Either missing zero type could be adjoined without changing rank, and a parity rank drop would improve both counts by @remove-edges. Thus both zero types occur and the ranks agree.

In any parity coordinates, @common-edges and @graphpairs force equality in
$ a<=c(G_X), quad b<=c(G_Y)<=i(G_X). $
Thus $G_X,G_Y$ are complementary threshold graphs (even one missing complementary edge costs a clique). On either side the standard sets are exactly the cliques, whose monomials therefore form a basis.

These graphs do not depend up to isomorphism on the coordinates. Indeed the number $c_j$ of $j$-cliques is the increase in polynomial function dimension at degree $j$ by @standard, starting from zero at degree $-1$. Invertible affine substitutions preserve these dimensions. The polynomial $C(t)=sum_j c_j t^j$ recovers a threshold graph. Starting at $1+t$ for one vertex, a universal step multiplies by $1+t$ and an isolated step adds $t$. Thus for at least two vertices $C(-1)$ is zero or negative respectively. Undo the indicated operation and repeat.

== Which side to cut <direction-space>

#lemma(number: "5")[
 For $m>0$, after transposing if necessary, take any basis of actual columns of $T$ over $F$. Label every column by its coordinates in this basis and each row by its entries in the basis columns. The column graph $G_Y$ has an isolated vertex.
] <plane-directions>
#proof[
 A last vertex is isolated in the graph or its complement. Put that side on the right. Transposition can change the monomial order but preserves the degree counts, and any two full rank labelings differ by dual changes of basis. Thus the isolated vertex persists.
]

Fix such an $i$, universal in $G_X$. Write $p_j (x),q_j (y)$ for the two lists of coordinates. Thus $p_i$ is an actual column with label $e_i$ and $T_(x y)=sum_j p_j (x) q_j (y)$ over $F$.

== The two halves <folding>

#lemma(number: "6")[
  Keep just the rows where column $e_i$ vanishes. Exactly half the rows remain. The only two columns that become equal are $0$ and $e_i$.
] <fold-halves>

#proof[
  *Counting rows.* Since $i$ is universal in $G_X$, its cliques come in pairs $C,C union {i}$ with $i in.not C$. On either half $p_i=0,1$ the monomials for $C$ alone still span all functions. Indeed each function extends to $X$, and on restriction the second monomial of every pair either vanishes or equals the first. Thus each half has size at most $a slash 2$. Both have this size and the remaining monomials are independent on each.

  *Counting columns.* In particular the coordinates $p_j$ with $j!=i$ are independent on the zero half. So two columns agree there precisely when their labels agree outside $i$. On $Y$, the only clique containing $i$ is the singleton. Hence deleting coordinate $i$ leaves $b-1$ linearly independent functions of the projected labels, the remaining clique monomials. There must be at least $b-1$ different projections. The labels $0,e_i$ already coincide under projection. This accounts for the entire loss.
]

*A cut at $(8,9)$.* Take cliques as rows and stable sets as columns in the star with three leaves. The column indexed by the centre alone cuts off the four cliques containing it. On the other four rows it merges with the empty column, and all eight subsets of the leaves remain distinct. Thus the cut takes $(8,9)$ to $(4,8)$, the pair of the edgeless graph on three vertices. We reverse this step with a prism in @upperpairs.

== A triangle in the given entries <parity-apex>

#lemma(number: "7")[
  Every table $T$ as in @tight-parity contains a triangle of order $m$.
] <apex-parity>

#proof[
 Induct from the empty triangle at zero. By @plane-directions and @fold-halves, after transposition if necessary, some column vanishes on half the rows and all other columns are distinct there. Choose any such column. On its zero half, deleting it preserves all row distinctions. The retained rows have real rank $t<=m-1$ since they vanish at a nonzero column.

 By @remove-edges and @frontstep the sizes $(a/2,b-1)$ lie below $cal(F)_t$ and hence below $cal(F)_(m-1)$, strictly in both counts if $t<m-1$. Doubling the first count and adding one to the second would carry any improvement back to $(a,b)$, contradicting maximality. Thus $t=m-1$ and the smaller pair is maximal.

 Prepend the deleted column and any row with a one there to the triangle supplied by induction. This adds only zeros below the diagonal. Undo a transpose by transposing and reversing both lists.
]

*An integer basis.* Write $R,C$ for the ordered row and column indices of the triangle and $U=T[R,C]$. The selected columns form a real basis for the column space, so their coefficient matrix is determined on these rows alone. With a star denoting all indices,
$ T=T[*,C] B, quad B=U^(-1) T[R,*]. $
Back substitution uses only integer additions and subtractions. Thus the factorization holds over every integral domain. The minor has determinant one, giving the reverse bound on the rank there. This conclusion concerns the binary matrix. For the associated sign matrix all entries coincide in characteristic two.

*Finding the basis.* Look on both sides for a cut as in @apex-parity. Any such cut works, so no graph computation or search over sequences of cuts is needed. In the transposed example choose original column 2 for the first one and original column 4 for the second. Transposing back and reversing both lists gives rows $3,2$ and columns $4,2$ in that order. Column three equals column two minus column four, illustrating the need for signed coefficients with this choice. The option `--basis` of `threshold_table.py` checks both the triangle and the full integer product.

== Recovering all the entries <restore-apex>

#proof(of: [the equality statement of @all-sizes])[
  The smaller table in @apex-parity has exactly half the rows and one fewer column. The construction in @outline therefore joins the two halves to give the sign table $S(H)$ of a threshold graph. Conversely clique and stable set indicators give the claimed matrix by @remove-edges. For reduced sign tables pivot to binary entries as in @signtable and then undo the signs.
]

Lean uses the triangle of @apex-parity and a zero row to apply the configuration form of @thresholdtable.

*Recognizing the graph.* Changing pivots translates the two parity label sets. Indeed the new exponent at $x,y$ after making $x_0,y_0$ positive is $(x+x_0) dot (y+y_0)$. All full rank factorizations over $F$ differ by dual changes of basis. Invertible affine maps preserve the degree dimensions in @tight-parity. For $S(H)$ itself the parity labels are the clique and stable set indicators. A nonclique gives the zero monomial on the row side. So all the cliques are standard by the count, and we recover $H$ up to isomorphism.

*Reconstruction from a matrix.* Adding an isolated vertex to the graph with table $M$ adds its singleton as a clique and doubles the stable sets. The new table is
#eq[$ mat(delim: "(", M, M; +, -), $] <doubling>
where the bottom blocks are constant rows. Adding a universal vertex gives the transposed operation.

The program `threshold_table.py` finds two columns differing up to sign in just one row, transposing when necessary. Such a pair exists by @doubling or its transpose. To see why any choice works, examine $S(H)$. For columns $D,D'$ let $E$ be their symmetric difference. Their product at row $C$ has sign $(-1)^(abs(C inter E))$. The empty row gives a positive sign. If just one sign is negative, the symmetric difference is a singleton and its vertex is isolated, since any incident edge would give another negative sign. If the empty row alone gives a positive sign, all singletons are negative, the difference contains every vertex and there can be no edge. In the latter case all columns up to sign occur, so any row may serve as the isolated vertex.

Delete the exceptional row and keep one column per pair up to sign. This reverses @doubling. Recover the smaller graph recursively and restore the two extensions of each column. The program checks the size pair, both label lists and every entry of the reconstructed table.

= Maximizing the product on the frontier <product-from-pairs>

We prove Theorems @thmA[] and @thmB[] in the sign formulation of @signtable. Choose $r=d+1=s+k$. By @all-shapes the two sizes lie below $cal(F)_(R-1)$ at actual rank $R$, including the single type on each side at rank one. If $R<r$, use @frontstep to reach $cal(F)_d$, strictly increasing both counts. Increasing either size preserves the strict test. Thus a bound on maximal pairs suffices, and equality requires a maximal pair at full rank. By @all-sizes we need only threshold graphs. The size operations in Yi’s argument #cited("Yi")[#link(yi)[§1, (2) and §2 after (3)]] now describe actual graphs, so we can follow the equality table too.

== The induction and its range <range>

Induct first on $d$, then on $k$. The graph without vertices has product one. At $k=0$ a last step $(u,v) mapsto (2u,v+1)$ gives
$ 2u v+2u <= 2d 2^(d-1)+2 dot 2^(d-1)=(d+1)2^d. $
Equality requires all $2^(d-1)$ cliques in the preceding graph, hence the full graph is complete. Equality for the complementary step gives the empty graph. Both attain the bound #cited("ACF")[#link(acf+"#page=7")[Corollary 6]].

At $k>=1$ the test $min(a,b)>L=(s+1)2^(k-1)$ clears level $k-1$, so
#eq[$ (L+1)^2<=min(a,b)^2<=a b<=T=L(2^s+k-1). $] <levelbelow>
Hence $L-k+3<2^s$. The left side increases with $k$ and at $k=s-1$ exceeds or equals $2^s$ since $(s-3)2^(s-2)>=s-4$ for $s>=2$. At $s=1$ even $k=1$ fails. Thus $k<=s-2$. The same test excludes $(s,k)=(8,6)$.

== The last vertex

Complement if needed to write $(a,b)=(2u,v+1)$. Then $u>L/2$, $v>=L$. Apply level $k-1$ in dimension $d-1$ to obtain
$ a b=2u v+2u<=s(H+k-1)2^k+2u. $
The gap to $Q$ allows $u<=s 2^(k-1)$. Equality here requires $(u,v)=(s 2^(k-1),H+k-1)$. By induction this means $s-1$ isolated steps followed by $k-1$ universal steps. The sizes fix the orientation since $H>s$ for $k=1$ and $0<k-1<2^(k-1)$ otherwise. At a possible dimension-four tie the sizes 6 and 12 are excluded by the required 8 and 9.

If $u>s 2^(k-1)$, both counts pass level $k$ in dimension $d-1$. Since $v>=L$,
$ a b<= (s-1)(H+2k)2^k (1+1/L) <= Q. $
The last inequality is equivalent to
$ H >= (s-2)k + frac(s(s-1)k,L-s+1). $
For $k>=2$ the fraction decreases with $k$ since its denominator more than doubles. The right side is at most
$ (s-2)^2+frac(2s(s-1),s+3)<(s-1)^2. $
This suffices from $s=5$ on since $(s-1)^2<=H$, and at $s=4$ the upper bound is $4+24/7<8$.

For $k=1$ the inequality becomes $2^s>=s^2+s-4$, tight only at $s=3,4$. Equality requires $v=L=s+1$. At $s=3$ it would give $u=3$, too small. At $s=4$ it gives $(u,v)=(6,5)$, yielding two isolated steps followed by two universal ones.

In general $s-1$ isolated steps followed by $k$ universal steps give $M(s,k)^top$. A clique chooses at most one initial vertex and any new ones. A stable set is an arbitrary initial subset or one new vertex. Their intersection gives the entries of @signtable, including the alternative $M(3,2)$ at $(4,1)$. Pivoting there proves both directions.

= Which point is the origin? <origin>

Call spanning pairs _linearly equivalent_ under $(A,B) mapsto (T A,T^(-top) B)$ for invertible $T$, allowing exchange of sides. The pairing table determines this class. It detects every linear relation on the first side since the second spans. Matching tables therefore induces an isomorphism on the first side and forces its inverse transpose on the second.

#corollary(number: "8")[
 For $k>=1$ every eligible model gives exactly two linear equivalence classes. There are four at $(s,k)=(4,1)$. At level zero there is just one.
] <classes>

#proof[
  If the origins correspond to row $u$ and column $v$ of a sign table $X$, the uniquely normalized entry in position $(i,j)$ is
 $ X_(i j) X_(i v) X_(u j) X_(u v). $
This product is invariant under row and column sign changes. Permute and sign coordinates so the pivot test reads the first word coordinate and is positive on all isolated units. Use words starting with one. The remaining symmetries take any pivot word to the all-positive word and any pivot unit to the first unit.

#named[Word as origin.][
 In coordinate blocks of lengths $s-1,k$, put
 $ A_0=( {0,1}^(s-1) times {0} ) union { (0,e_j) : 1<=j<=k }, \
 B_0={0,e_1,...,e_(s-1)} times {0,1}^k. $
 This is #cited("KT")[#link(kt+"#page=4")[Example 5]] with the blocks exchanged. Removing both origins gives the rectangular families of Haemers and Peeters #cited("HP")[#link(hp+"#page=3")[§3, p. 5]], whose first block has length $s-1=d-k$ in our notation.
]

#named[Isolated unit as origin.][
 In blocks of lengths $s,k-1$, put
 $ A_1={0} union {((1,epsilon_2,...,epsilon_s),0) : epsilon_i=plus.minus 1} union { (0,e_j) : 1<=j<k }, \
 B_1={ (e_1-alpha e_i)/2 : 1<=i<=s, alpha=plus.minus 1} times {0,1}^(k-1). $
 Each test is oriented positively at the first unit. The binary value on a word is $(1-alpha epsilon_i)/2$. The first block of $B_1$ includes $0,e_1$, and subtracting the two sign choices gives $e_i$ for $i>1$. The last block supplies the remaining units. Both pairs span. At $k=1$ these two choices recover #cited("KT")[#link(kt+"#page=2")[Examples 3 and 4]] up to coordinates.
]

For $k>=1$ and $s>=3$ the isolated pivot gives a test $(e_1,1,...,1)$ that is one against every nonzero point. With a word pivot, each test misses at least one of the first-block unit points. Each first-block point misses a last-block test and each isolated point misses a first-block test. Thus neither side has such a member. This distinction survives transposition. The additional model has different sizes again. At level zero the pivot word and test can always be made standard, giving the bit cube and the origin together with the coordinate units.
]

*The two endpoints at level one.* At equality both origins are forced by the level-one bound. Write $b$ for the smaller size, so $b>=d+2$. Necessarily $d>=3$ by level zero. For $d=3,4$ we have $b<=2d$ from the product alone. For $d>=5$, if $b>2d$, Yi’s level two #cited("Yi")[#link(yi)[Theorem]] falls short of $d(2^d+2)$ by $2^d-6d+8>0$.

Use the smaller side as tests. By the Esmailian–Ghorbani bound proved directly in @explicit the product is at most $b(2^(d-1)+2^(2d-b))$. This is strictly convex on $[d+2,2d]$. It meets the target at $2d$ and falls short at $d+2$ by $(d-6)2^(d-2)+2d$, zero only for $d=3,4$. At either equality endpoint all permitted inputs occur. By the equality case in @explicit we may take $d+1$ sign coordinates and $b-d-1$ extra tests $u+v+w_i$, with $u,v,w_1,...,w_(b-d-1)$ distinct coordinates.

At $b=2d$ negate the column for $v$ and form the pairs $(u,-v)$ and $(u+v+w_i,w_i)$. When $u=-v$ the two entries in each pair agree and the $d$ signs are arbitrary. When $u=v=1$ all pairs read $(1,-1)$. Taking rows up to sign gives $M(d,1)$.

At $b=d+2$ negate the single extra test. Its column and its three inputs run through all six sign words with two plus signs. The other $d-2$ signs are free. This is $M(3,d-2)^top$ up to signs. Indeed, multiply each word column labelled $(1,epsilon_2,epsilon_3)$ in that table by $epsilon_2 epsilon_3$. Across the four word columns each row now reads one of $epsilon_2 epsilon_3,epsilon_3,epsilon_2$. These give the six words up to sign.

#named[When is the bound attained?][
 For $k>=1$ the standard model passes the size tests exactly when $2^s>=(s+1)2^k$. Indeed $H+k>L$ requires $s>=k$ and becomes $2^(s-k)>s+1-k/2^(k-1)$. Since $0<k/2^(k-1)<=1$, integrality gives precisely the claimed test. It forces $s>=3$, so the other size passes too. The exceptional model is tested at $(4,1)$.
]

#note[*Basic matrices and square orders.* A basic zero-one matrix has distinct nonzero rows and distinct nonzero columns. For size $i times j$ and rank $d$, adjoin a zero row and column as in #cited("P")[#link(parnas+"#page=10")[proof of Theorem~2, p.~10]]. At $d=6$, level two gives $360<19^2$ above threshold 12, so $min(i,j)<=17$. At $d=7$, level three gives $760<28^2$ above threshold 24, hence 26. @seven improves 26 to 25. Compare 18 and 29 in #cited("P")[#link(parnas+"#page=3")[Theorem~2]] and #link(parnas+"#page=4")[Table~1].

Haemers and Peeters #cited("HP")[#link(hp+"#page=3")[§3]] attain orders 17, 23 and 55 at ranks six, seven and nine. In their $17 times 19$ example keep 17 columns containing a basis. Every deleted column is a linear combination of these, so rows stay distinct and nonzero. Apply the same argument to @seven’s $25 times 27$ example. Hence $k_max (6)=17$ and $k_max (7)=25$. Yi’s theorem gives the upper bound 17 directly. A second proof of the bound 25 uses the fibre count in his argument (@seven). The general result @all-orders recovers both numbers. The value $k_max (6)=17$ answers the question about square matrices in #cited("Pu")[#link(pu+"#page=22")[§12, problem 2]].]

= Two-level polytopes <polytopes>

Take a full-dimensional two-level polytope in $RR^d$. Let $u$ count its unoriented facet normals up to scaling. Each direction supplies one or two facets. Put $q=2u-f$, the number of directions with only one facet. Choose one affine function for each direction, normalized to take just the values $plus.minus 1$ on vertices. The functions distinguish vertices since their linear parts span by boundedness.

#theorem(number: "C", name: "with a loss estimate")[
 Put $s=d-l$, $H=2^(s-1)$, $B=4s(H+l)2^l$. Assume $0<=l<d$ is integral and either $l=0$ or $min(v,f)>(s+1)2^l$. If there are parallel facets, let $Delta$ be the maximum absolute difference of vertex counts in a parallel pair. Then
 $ (v+Delta)(f+q)<=B. $
 If there is no parallel pair, $v(f+1)<=B$.
]

#proof[
  We refine the facet argument in #cited("KW")[#link(kw+"#page=9")[§4]] and #cited("KT")[#link(kt+"#page=15")[§3.3]]. Suppose first that $F,G$ are parallel facets. Orient their function $t$ to be one on $F$. The vertices partition between $F$ and $G$. Restrict the $u$ functions to the vertices of $F$. The resulting sign matrix has rank $d$ because the facet affinely spans a hyperplane, the linear parts span, and the restriction of $t$ provides a constant. Its rows remain distinct even up to sign, since $t=1$.

Suppose two columns agree up to sign. Orient their functions $alpha,beta$ to agree on $F$. Their difference vanishes on its affine hull, so $alpha-beta=lambda(1-t)$. If $lambda!=0$, the difference is constant and nonzero on $G$. Both functions take sign values there and hence are constant there. As $G$ too spans a facet hyperplane, both linear parts are parallel to its normal. Thus the directions coincide whether or not $lambda=0$. This proves reducedness.

Use the larger facet of a pair realizing $Delta$. The side sizes are $(v+Delta)/2$ and $u=(f+q)/2$. They both pass the threshold at rank $d$ and level $l$ whenever required. The sign result gives the desired estimate after multiplication by four.

With no parallel pair, take all $f$ columns on all vertices and adjoin the constant column one. This table is reduced since the functions are nonconstant and the vertices span affinely. Its rank is $d+1$. The threshold there at level $l$ is $(s+2)2^(l-1)<=(s+1)2^l$. Consequently
 $ v(f+1)<=(s+1)(2H+l)2^l<=B, $
where the last comparison reduces to $2(s-1)H+(3s-1)l>=0$.
]

== Geometry at equality <geometry>

If $v f=B$, all directions are paired and every pair is balanced. The vertex centroid lies on every mid-hyperplane. The polytope is the intersection of these paired slabs, so reflection in the centroid preserves it. After centring, the normalized functions are linear. The vertices of one facet represent all antipodal pairs, since each pair meets it once. Take them with one function per opposite pair of facets. Their table has rank $d$, sizes $v/2,f/2$ and product $B/4$, hence is an equality table at level $l$.

The convex hull of all the signed tests of $M(s,l)$ is
 $ C_s times [-1,1]^l, quad C_s="conv"{plus.minus e_i : 1<=i<=s}, $
the product of a cross-polytope and a cube. The points with both signs give precisely the vertices of its polar, since the supporting inequalities are $sum_i |v_i|<=1$ and $|z_j|<=1$. The uniqueness of spanning factorizations from @origin therefore yields the product and its polar, up to affine equivalence. In dimension five at $l=1$ one must also include $C_3 times [-1,1]^2$ and its polar. Conversely these polytopes are two-level by their sign pairings and attain the bound whenever eligible. #proofend

= Counting directions instead of facets <directions>

What changes if parallel facets count only once? To use the origin choices in @origin return to the parameters of @thmA, $s=d+1-k$, $H=2^(s-1)$, $K=2^k$, $L=(s+1)K/2$, $Q=s K (H+k)$, and assume $d>=1$.

#corollary(number: "9")[
 For a two-level polytope, $min(v,u+1)>L$ implies $v(u+1)<=Q$. For $k>=1$ the equality cases are the eligible rows of the following table, up to affine equivalence. Here $D_j$ denotes the $j$-cube, $D_0$ a point and $Delta_j$ a $j$-simplex. Use also the parameters $(3,2)$ at $(4,1)$, retaining the original threshold.
] <dircount>

#figure(
  tbl(5,
 tcell[Vertex hull], tcell[$v$], tcell[$u$], tcell[$f$], tcell[Extra test],
 [$C_s times D_(k-1)$],[$s K$],[$H+k-1$],[$2(H+k-1)$],[none],
 [$k$ pyramids over $D_(s-1)$],[$H+k$],[$2s-2+k$],[$2s-2+k$],[$k=1$],
 [$Delta_(s-1) times D_k$],[$s K$],[$s+k$],[$s+2k$],[$s=3$],
),
  kind: table,
  caption: [Pyramids are taken successively. The size test leaves only $s>=3$. In dimension four at level one, the vertex and facet counts are $(8,16),(9,7),(12,10)$ and $(12,7)$.],
) <tab-hulls>

#proof[
  Translate a vertex $x$ to the origin. Take the zero functional and one functional per direction, scaled to give zero at $x$ and one on the other level. Pair these with all vertices. This works even if the level at $x$ is not a facet. Both families span, so @thmA applies. At equality the possible vertex hulls are exactly the candidates furnished by @origin.

The set $B_1$ gives a translated and scaled cross-polytope times a cube, and $B_0$ gives a simplex times a cube. Both $A_0$ and $A_1$ give $k$ successive pyramids over a cube. In $A_1$ the cube is in the first-coordinate level one, and zero and the $k-1$ isolated units are the apices. Each pyramid adds one facet and leaves no parallel pair. All lateral facets share the apex and each meets the base. Products add the direction counts. These constructions are two-level since the factors are, and a base facet's two-level functional extends with value zero at a new apex when it is zero on that facet.

In the pyramid row $u+1=s K$ requires $2s-1+k=s 2^k$, exactly $k=1$. In the simplex row $u+1=H+k$ requires $s+1=2^(s-1)$, exactly $s=3$ for $s>=3$. The first row always has the required counts. At level zero the cube works. The other candidate is a simplex, with $u=d+1$ for $d>=2$, so it works only for the triangle. In dimension one both are intervals.
]

#note[
 If $g(x)$ counts facets through $x$, then $g(x)<=u$ and $f<=2u$. Thus $v(g(x)+1)<=Q$ and $v(f+2)<=2Q$ under the same test. Equality in either requires the first row of @tab-hulls, or the cube at level zero. Indeed every vertex of a pyramid or the simplex product misses a facet direction, and these examples have unpaired directions. In the first row every direction is paired and every vertex meets one of its facets.
]


== Strict thresholds <strict>

Whenever the standard equality model is eligible at $k>=1$, the preceding model $M(s+1,k-1)$ has sizes $L$ and $2H+k-1>L$. Its product exceeds $Q$ by
 $ (K/2)(2H-(s-1)k-(s+1))>0, $
since $2H>=(s+1)K$ and $K>=k+1$. Thus either strict test matters in @thmA. The weak minimum test for directions fails too. At $k=1$ the cube has $u+1=L$. For $k>=2$ the product $C_(s+1) times D_(k-2)$ has $v=L$. Both have $g(x)+1=u+1=f/2+1$.

For @thmC put $l=k-1>=1$. Eligibility of its standard example means $2H>=L$ by @origin applied one level lower in rank $d$. The product $C_(s+1) times D_(k-2)$ has $v=L$ and $f=2(2H+k-2)>L$. It exceeds the bound of @thmC by
 $ K (2H-(s-1)k-2)>0, $
since $2H>=L>=(s+1)k$. The polar exchanges $v$ and $f$. Neither threshold in @thmC can be made weak throughout this range. #comparison("ProductStrict", public: true) proves the statements of this section with the exact excess, except the one about the polar, which is in #comparison("ProductPolytopes", public: true).

= Examples and consequences <examples>

At $l=1$ @thmC gives the constant of #cited("KT")[#link(kt+"#page=1")[Theorem~2]] under the stronger test $min(v,f)>2d$. @levelone proves this test automatic at equality for $d>=4$. Lean checks this too.

#figure(
  tbl(4,
 tcell[Dimension], tcell[Level], tcell[Product example], tcell[$(v,f)$],
 [5],[1],[$C_4 times [-1,1]$],[$(16,18)$],
 [5],[1],[$C_3 times [-1,1]^2$],[$(24,12)$],
 [7],[2],[$C_5 times [-1,1]^2$],[$(40,36)$],
 [8],[2],[$C_6 times [-1,1]^2$],[$(48,68)$],
),
  kind: table,
  caption: [Each polar reverses the numbers in the last column. The first two rows give four ordered pairs attaining 288 at the same level. Their common threshold is 10.],
) <tab-products>

== Partitioning the ones <partition>

Let $b_d$ be the largest binary rank at real rank $d$, where binary rank is the minimum number of disjoint all-one rectangles partitioning the ones. Discard zero and duplicate rows and columns. The real rank is unchanged and a partition extends by copying memberships. Partition the basic matrix by its smaller side as in Parnas #cited("P")[#link(parnas+"#page=10")[proof of Corollary~3]]. Thus $b_d<=k_max (d)$ by @all-orders. No matching lower bound on the number of rectangles follows.

*Size bounds and partition bounds.* Pullagurla #cited("Pu")[#link(pu+"#page=14")[Theorem~11]] proves $b_7<=26$ with computer assistance. Either argument in @seven yields $b_7<=25$, as asked in his #link(pu+"#page=22")[§12, problem 3]. At $d=8$, level three of Yi’s theorem gives $1680<41^2$ above threshold 28 after bordering, hence $b_8<=39$. The size rule gives $b_8<=37$. The smaller sides 25 and 37 are attainable. For partitions OpenGoat reports stronger Lean-checked bounds $b_7<=23$ and $b_8<=34$ #cited("OG7")[unconditional bound] #cited("OG8")[first assertion].

*Rank six.* For problem 2 the maximum is twelve, even for Boolean rank, where the rectangles may overlap. Three computations reported in December #cited("OG6") give the partition upper bound. In @twelve we give an independent finite-field calculation. For the lower bound Grande, Padrol and Sanyal #cited("GPS")[preprint, Proposition 3.3, p. 8] proved by a SAT computation that the slack matrix of the hypersimplex $Delta(6,3)$ needs twelve rectangles even for a cover. Pullagurla #cited("Pu")[p. 18] rechecked this example.

Here is a short proof using the charge in #cited("OG6")[mcke0311]. Transpose the slack matrix. Take the twenty triples of a six-element set as rows and the six membership tests and their complements as columns. Comparing triples differing in one element proves independence of the six tests, whose sum is three times the constant column. Thus the rank is six. A rectangle of width $w$ fixes $w$ membership bits, so its maximum height for $w=1,...,6$ is respectively $10,6,3,2,1,1$ by counting completions.

Give each column of a rectangle $floor(18 slash w)$ units. A rectangle of height $h$ pays at least $2h$ per column unless $w=1$ or $2$, when the shortfall is at most three. Two such narrow rectangles already pay at least eighteen. Thus each column, with ten ones to cover, receives at least seventeen units. Eleven rectangles pay at most $198<12 dot 17$, which proves the lower bound even with overlaps.


*Rank seven.* We give the bounds $16<=b_7<=20$. The upper bound in @twenty uses the calculation at rank six and no rank-seven census. The doubled five-cycle of @sixteen has both covering and partition numbers exactly sixteen. The lower bound of sixteen already appears in the question in #cited("OG7C"). The account salvatore-ardisi reports examples in finding `3cd7e1a1d61e`. In finding `d648cbc739f0` mcke0311 reports a full enumeration giving $b_7=16$. Our argument does not use that enumeration.

= All maximal pairs of vertices and facets <upperpairs>

#proof(of: [the first two statements of @thmD])[
 Apply @all-shapes to the two tables in @polytopes, following #cited("KW")[#link(kw+"#page=9")[§4]] and #cited("KT")[#link(kt+"#page=15")[§3.3]]. With parallel facets, use the $u$ directions on the vertices $A$ of the larger facet in any pair. In rank $d$ some $(a,b) in cal(F)_(d-1)$ satisfies
 #eq[$ (v/2,f/2) <= (|A|,u) <= (a,b). $] <parallelcase>
 This includes the single type at $d=1$. Without parallel facets the augmented table has rank $d+1$, so the last step gives
 #eq[$ (v,f+1)<=(2a,b+1) quad "or" quad (v,f+1)<=(a+1,2b). $] <noparallel>
 Both alternatives in @noparallel give $v<=2a$, $f<2b$.

 *Realizing the steps.* Write a centrally symmetric two-level $Q$ as $|lambda_j (x)|<=1$ with one form per facet pair. The prism adds $|t|<=1$, giving counts $(2v,f+2)$. The bipyramid has inequalities $|lambda_j (x)|+|t|<=1$ since its sections at $t$ are $(1-|t|)Q$. Each base facet joined to either apex gives a facet, yielding $(v+2,2f)$. Both remain centrally symmetric and two-level.

 On antipodal pairs the bipyramid adds the point $(0,1)$ to the $(x,0)$ and replaces each test by $lambda_j (x) plus.minus t$, exactly @doubling. The prism uses $(x,plus.minus 1)$ and adds the test $t$, the transposed step. Starting with the segment at $(1,1)$ in half counts realizes every threshold graph table and hence every maximal pair.

 For instance, reverse the cut in @folding by taking a prism over the four-dimensional cross-polytope. The base has eight vertices and sixteen facets, giving half counts $(4,8)$. The prism has sixteen vertices and eighteen facets. On one base we have eight vertices and nine tests, one for each of the eight base directions and one constant height test. This recovers $(8,9)$.
]

#figure(
  tbl(3,
 tcell[Dimension],tcell[Maximal pairs $(v,f)$ with $v>=f$],tcell[Number],
 [1],[$(2,2)$],[1],
 [2],[$(4,4)$],[1],
 [3],[$(8,6)$],[2],
 [4],[$(16,8), quad (12,10)$],[4],
 [5],[$(32,10), quad (24,12), quad (20,14), quad (18,16)$],[8],
 [6],[$(64,12), quad (48,14), quad (40,16), quad (36,18), quad (34,20), quad (28,22), quad (26,24)$],[14],
),
  kind: table,
  caption: [The maximal pairs of numbers of vertices and facets of two-level polytopes. The pairs with $v<f$ are the reversals of those with $v>f$. The last column counts all maximal pairs.],
) <tab-maximal>

For $3<=d<=8$ we compared @thmD with the #link(lists)[published lists] of all two-level polytopes. The maximal pairs agree, and in these lists just one combinatorial type attains each of them. The finite check in @hanner gives uniqueness through dimension 25 and exactly two types at $(36896,36896)$ in dimension 26.

The inequality of @thmC now follows by applying @product-from-pairs at level $l$ to $(a,b)$ and multiplying by four. The direct facet argument in @polytopes also gives the losses in its statement.

== An explicit bound <explicit>

#corollary(number: "10")[
 Let $d>=2$. Every $d$-dimensional two-level polytope with $v$ vertices and $f$ facets satisfies
 $ v<=2^(d-1)+2^(2d-1-ceil(f slash 2)), quad quad f<=2^(d-1)+2^(2d-1-ceil(v slash 2)). $
 For $f=2(d+j)$ with $0<=j<=d-2$ the first bound is $2^(d-1)+2^(d-1-j)$, and it is attained.
] <explicitbound>

#proof[
  By @thmD there is $(a,b) in cal(F)_(d-1)$ with $v<=2a$ and $f<=2b$. Then $b>=ceil(f slash 2)$, and @stepbound gives $v<=2a<=2^(d-1)+2^(2d-1-b)$, which is at most the first bound. The second bound follows in the same way from the pair $(b,a) in cal(F)_(d-1)$. For equality take the threshold graph constructed after @stepbound with $r=d$. The examples in @upperpairs realize twice its two counts.
]

*The bound for sets.* Adjoin both origins if needed, which can only strengthen the size bound for the original pair. Let $(A,B)$ denote the resulting spanning binary pair in $RR^m$, with $a=|A|$, $b=|B|$ and $t=b-m-1$. By @stepbound,
$ a<=2^(m-1)+2^(m-t-1)=2^(m-1)+2^(2m-b). $
For $t>=m>=1$ integrality gives $a<=2^(m-1)$. With @upperpairs this gives both bounds of the corollary.

Read $A$ on a basis from $B$. The remaining $t$ nonzero tests are distinct linear forms on the input bits, each involving at least two bits since a nonzero multiple of a basis test must equal it. For $t>=1$ this is the setting of Esmailian and Ghorbani #cited("EG")[#link(eg+"#page=7")[Theorem~10], #link(eg+"#page=11")[proof of Theorem~11]].

For $m>=3$ and $a,b>=m+2$, deleting the zero row and column gives the biadjacency matrix of a reduced bipartite graph with parts of sizes $a-1,b-1$ and adjacency rank $2m$. Since both parts have more than $m$ vertices, Ghorbani, Mohammadian and Tayfeh-Rezaie #cited("GMT")[#link("https://arxiv.org/pdf/1404.3553v1#page=5")[Theorem~7]] give $a+b-2<=3 dot 2^(m-2)+m$. At $t=1$ this gives the same bound on $a$.

*A direct check of the equality patterns.* Groenland and Johnston #cited("GJ")[preprint, Lemma 10] isolate two star shapes when at least eight coordinates occur and each test needs its own coordinate. Here we can keep redundant tests by adjoining one sign coordinate. We prove the bound for all bit words accepted by these $t>=1$ tests, including its equality cases, without the search in #link(eg+"#page=6")[Lemma~9]. Write the input bits as $(1-z_i) slash 2$ and put $z_0=1$. For a test $f$ with coefficients $c_i$, write $1-2 f$ as
$ (1-sum_i c_i) z_0 + sum_i c_i z_i. $
Allow both signs of $z_0$ by also taking the negatives of whole words. Thus if $p$ is the probability that all forms give signs on uniform sign inputs, $p 2^m$ bit words pass and $a<=p 2^m$. We claim $p<=1/2+2^(-t-1)$, with equality just when, up to sign changes of coordinates and tests, the forms are $u+v+w_i$ for distinct coordinates $u,v,w_1,...,w_t$.

Suppose $p>1/2$. For each $j$, pairing words that differ only in coordinate $j$ gives some pair with both words accepted. Taking differences shows that all coefficients are $0,plus.minus 1$. Their sum in each form is one, so each weight is odd and at least three. No two forms agree up to sign.

*Larger weights.* With at least two free signs the chance that a sum gives a sign is at most $3/4$, and with at least four it is at most $5/8$. Fix all but two or four and add the two largest binomial probabilities. Suppose the largest weight is at least five, attained by $F$. It passes with probability at most $5/8$. A second form $G$ cannot use two or more signs outside $F$, since $(5/8)(3/4)<1/2$. With just one such sign write $G=R+z$. Unless $R=0$ at most one choice of $z$ works, so the chance both pass is at most
$ (5/8+Pr(F " passes and " R=0)) slash 2 <= 1/2. $
Indeed $R$ vanishes with probability at most $3/8$ if it uses at least four signs. With two it vanishes half the time and $F$ still has at least three free signs, giving at most $(1/2)(3/4)=3/8$ for the joint event.

On equal supports write $F=P+Q$, $G=P-Q$, grouping like and unlike coefficients. Both groups are nonempty. For both tests to pass the even group must sum to zero, with probability at most $1/2$. If the support of $G$ is a proper subset, fix its signs first. Again the bound is $(5/8)(3/4)$ or less unless the weights are five and three. In this last case $G$ fails a quarter of the time. Given this failure, $F$ passes with probability $1/4$ if the three coefficients agree up to sign with those of $F$, and $3/4$ otherwise, by the two free signs. Only agreement permits $p>1/2$. For each such $G$ the event that $F$ passes and $G$ fails has probability $1/16$. These losses are disjoint since the five signed terms of a passing $F$ split three against two with a unique unanimous triple. Thus for $t=1,2$ we have $p≤5/8,9/16$ respectively, strictly below the claim. Two losses already exclude $t>=3$.

*Triples.* Each fails when its three signed terms agree, with probability $1/4$. Two failures intersect with probability $1/8$ if their triples share exactly two coordinates and require the same relation there, $1/16$ if they share at most one, and zero otherwise. Thus $p=3/4$ for one triple, and for two it is $1/2$ plus the intersection probability. For $t>=3$ every pair must be of the first kind. Indeed the last kind already excludes half. For the middle kind the two failures cover $7/16$. Given a third failure, each has probability at most $1/2$, and their union at most $3/4$ unless both have probability $1/2$. Even then each uses two coordinates of the third triple. Their outside coordinates must differ since the first pair shares at most one coordinate, so the union has probability $3/4$. Thus at least $7/16+(1/4)(1/4)=1/2$ fail.

By changing signs take the first two triples to be $123,124$ with positive coefficients. A triple missing the common pair must be $134$ or $234$ with signs agreeing up to reversal. All three failures then meet with probability $1/8$, so their union has probability $1/2$. Hence all triples share the pair, with distinct third coordinates. Orient them alike there and change the private signs to obtain $u+v+w_i$. They pass when $u=-v$, and otherwise exactly when every $w_i=-u$, giving equality.

Before changing signs the shared coefficients are both positive with negative private coefficient, or opposite with positive private coefficient, since the coefficients of each triple sum to one. Dropping $z_0$ gives #link(eg+"#page=6")[forms (6)] when it is shared and #link(eg+"#page=5")[forms (4)] otherwise. If it is private, the last column of (4) vanishes. Suppress zero columns on both sides of the comparison.

== The polytopes at equality <hanner>

#proof(of: [the last statement of @thmD])[
 Let $(v/2,f/2) in cal(F)_(d-1)$. The strict improvement in $f$ in @noparallel contradicts @antichain. For every parallel pair @parallelcase must therefore be equality, so every direction is paired and balanced. As in @geometry this gives central symmetry.

 On antipodal pairs the sign table has rank $d$ and maximal sizes. Hence by @restore-apex it is the table of a threshold graph $H$ up to permutations and signs. The construction in @upperpairs gives a sequentially Hanner polytope $P_H$ with this very table. By uniqueness of spanning factorizations the hulls of the points and their negatives agree up to a linear map after centring. Indeed row signs only exchange antipodes, and column signs change only the tests.
]

The polytope $P_H$ is the Hansen polytope of $overline(H)$ #cited("FHSZ")[#link(fhsz+"#page=2")[Lemma~2.4]]. Freij et al. #cited("FHSZ")[#link(fhsz+"#page=3")[Theorem~3.3]] show that the Hansen polytope of a perfect graph is a Hanner polytope if and only if the graph is a threshold graph. For threshold graphs, which are perfect, their proof already realizes the two steps of @upperpairs by taking products with a segment and passing to polars.

*Multiplicity.* The correspondence is bijective. An affine equivalence preserves the centre, so identifies the sign tables on antipodal pairs up to signs and permutations. By @restore-apex this recovers the graph up to isomorphism.

For $m>=2$ a threshold graph has universal or isolated vertices, never both. They are interchangeable, giving a unique predecessor up to isomorphism. Maximality passes to the predecessor since either step preserves strict improvement.

Each step maps $cal(F)_(m-1)$ injectively to an antichain. Hence every pair in both images is maximal. Starting from the one-vertex graph, the first tie occurs exactly at the first overlap, with one graph per last step.

#block(breakable: false)[
*Finite check.* The images are disjoint for $2<=m<=24$ and meet only at $(18448,18448)$ for $m=25$. This Python check examines 21,970 candidates, at most 3,596 per step, with coordinates at most $2^25$. In decreasing lexicographic order a distinct pair survives precisely when its second coordinate exceeds all earlier ones.
```
F, sizes = {(2, 2)}, []
for m in range(2, 26):
    A = {(2*a, b+1) for a, b in F}
    B = {(a+1, 2*b) for a, b in F}
    sizes.append(len(A) + len(B))
    assert A & B == (set() if m < 25 else {(18448, 18448)})
    F, best = set(), 0
    for a, b in sorted(A | B, reverse=True):
        if b > best:
            F.add((a, b))
            best = b
assert (sum(sizes), max(sizes), len(F)) == (21970, 3596, 2025)
```
]

*Why the tie occurs.* We can find all words reaching at least $18448$ in both counts by hand. From $(2,2)$ let the remaining letters in @queries be $r$ copies of $U$ and $s$ of $I$, with $r<=s$ by complementation. At each prefix divide the clique and stable set counts by two to the powers of the numbers of $U$ and $I$ read so far, respectively. Call the results $A,B$, both initially 2. An $I$ after $i$ copies of $U$ adds $2^(-i)$ to $A$, and likewise with the roles reversed. Since $(s+2)2^r>=18448$ and $r+s=24$, we have $r=11$ or $12$.

If $r=12$, start with $I$. Let $i,j$ count the copies of $U$ before the second and third $I$ respectively. Then
$ 4.5<A<=3+2^(-i)+10 dot 2^(-j), quad B<=2+i/2+(j-i)/4+(12-j)/8. $
Thus $i<=2$ and $j<=4-i$, giving $B<=4.25$, impossible.

If $r=11$, let $t,j$ count the copies of $I$ before the first and second $U$. Then
$ 9<A<=2+t+(j-t)/2+(13-j)/4, quad 2.25<B<=2+2^(-t)+10 dot 2^(-j). $
Thus $2t+j>=16$ and $2<=t<=5$. For $t=3,4,5$ substitute $j>=10,8,6$ respectively to contradict the second inequality. Hence $t=2$, and $j=13$ gives at most $18442$ stable sets, leaving $j=12$. If $z$ more copies of $U$ precede the last $I$, then
$ A=9+2^(-2-z), quad B=2.25+(11+z)/8192. $
The two quotas require $z<=5$ and $z>=5$ respectively. This gives $I^2 U I^10 U^6 I U^4$ and its complement, both attaining $(18448,18448)$ exactly. The two polytopes for $(36896,36896)$ in dimension 26 are polar by #cited("FHSZ")[#link(fhsz+"#page=2")[Lemma~2.4]]. Even their vertex degrees distinguish them. Each apex of a bipyramid has edges to all $v-2$ base vertices, since a supporting plane exposing a base vertex can be tilted to include either apex. Each prism vertex has neighbours only in its base and its opposite copy, at most $v/2<v-2$ for $v>4$.

= How large can both counts be? <quotas>

Take a two-level polytope in dimension five with at least 14 facets. By @thmD the largest possible number of vertices is 20. At 15 facets the answer falls to 18. Asking for _exactly_ 15 facets is a different question. We solve the lower-bound problem in any dimension, count the affine classes at the selected pair, and show what happens when both numbers have to be large.

== Optimizing without listing all pairs <queries>

Huang, Linial, Naves, Peled and Sudakov #cited("HLNPS")[#link("https://arxiv.org/pdf/1211.4532v2#page=1")[p.~1]] study a related optimization for cliques and stable sets of specified sizes. Here we count sets of _all_ sizes together. For a graph with $m$ vertices prescribe at least $x$ cliques, with the empty clique included. Maximize the number of stable sets, then the number of cliques. Denote the winning pair, in the order (cliques, stable sets), by $P(m,x)$. It is missing if $x>2^m$. By @graphpairs it suffices to use threshold graphs. A word of length $m$ in the letters $U$ and $I$ acts from left to right on $(1,1)$ by
$ U(a,b)=(2a,b+1), quad I(a,b)=(a+1,2b). $
The first letter gives $(2,2)$ either way. When counting words we fix it once and omit it from the record.

#proposition(number: "11")[
  Given $0<=x<=2^m$, we can find $P(m,x)$, the number of isomorphism classes at this pair and one construction word with $O((m+1)^3)$ operations on integers of $O(m+1)$ bits. For two-level polytopes of dimension $m+1$ with at least $v$ vertices, the analogous answer is $2P(m,ceil(v slash 2))$. The same count gives the number of affine classes at that maximal pair.
] <query-prop>
#proof[
 For $x<=m+1$ take the empty graph, uniquely attaining $2^m$ stable sets. Otherwise $m>=2$ and the candidates are
 $ U(P(m-1,ceil(x/2))), quad I(P(m-1,x-1)). $
 These are the exact quotas before each last step, both of which preserve preference. Take the better available pair and add counts at ties. The unique predecessor in @hanner prevents double counting. By @graphpairs every maximizing graph occurs.

 After $p$ backward steps including $h$ halvings, the requirement lies between $ceil(x/2^h)-(p-h)$ and $ceil(x/2^h)$ since halving with upward rounding cannot enlarge an error. Thus $p,h$ and the difference from the upper endpoint index at most $(m+1)^3$ states. Compute once per state in decreasing $p$, keeping two consecutive layers. A word uses at most $m$ bits, counts and coordinates at most $m+1$.

 By @thmD and the bijection in @hanner the same words count the maximizing polytopes, with $U$ a prism and $I$ a bipyramid. The vertex quota becomes $ceil(v/2)$.
]

A prism also determines its base geometrically. Under an affine equivalence to $R times [-1,1]$ the two bases map to translates covering the vertices. Unless they are the bases there, they are products of parallel facets of $R$ with the interval. Projecting gives two translated facets covering the vertices of $R$, so $R$ is itself a prism over either facet and affinely equivalent to the original base. For centrally symmetric bipyramids take polars at the centres, giving prisms over the polar bases.

Exchanging the two counts gives the answer for a lower bound on facets. At $m=25$, $P(25,18448)=(18448,18448)$ and the count is two. This gives a short way to check the example in dimension 26 of @hanner. The accompanying `frontier.py` also returns a vertex or a facet normal by index. Start at $[-1,1]$. A prism replaces each vertex $x$ by $(x,plus.minus 1)$, and a bipyramid embeds the old vertices at height zero and appends two apices. For the normals, with right hand side 1, exchange the two rules. Thus one coordinate vector takes only $O(m+1)$ steps even when there are exponentially many vertices.

== The size of the smaller count <balance>
Write $M_m=max_G min(c(G),i(G))$ over graphs on $m$ vertices. Here $log$ is natural and $log_2$ is binary. The largest possible $min(v,f)$ in dimension $d=m+1$ is exactly $2M_m$. Indzhev and Kiefer #cited("IndK")[#link(indk+"#page=6")[Theorem~10]] proved
$ 1/2 sqrt((m+1)2^m) <= M_m <= sqrt((m+1)2^m). $

*Two subset constructions.* Their #link(indk+"#page=4")[Lemmas~5–6] and @graphpairs identify the maximal pairs of state counts of forward and backward determinization as exactly $cal(F)_m$. Thus the worst case for the smaller construction is $M_m$. Here the input is an unambiguous finite automaton on $m>=1$ states, with one letter per transition and arbitrary finite alphabet. We count the subsets before minimization.

Indeed, for each word take the set of states reachable from the initial states, and separately the set from which that word can reach a final state. A forward set for one word meets a backward set for another in at most one state, since their concatenation has at most one accepting run. Join states occurring together in a forward set. The forward sets are cliques and the backward sets are stable.

Conversely, in any graph choose a state $o$ as sole initial and final state. Use a separate letter for each clique and each stable set. A clique letter takes $o$ to the members of the clique. A stable set letter takes its members to $o$. There are no other transitions. The one-letter words realize all the required sets, including the empty ones. The empty word gives ${o}$. For nonempty words the last letter forces the forward set to be a clique and the first forces the backward set to be stable. Hence accepting runs agree at every cut. This realizes both counts simultaneously.

#corollary(number: "12")[
  For $m>=1$ the greatest smaller dimension of a basic matrix of real rank $m$, and also the greatest order of a basic square matrix of that rank, are
  $ k_max (m)=M_m-1. $
] <all-orders>
#proof[
  Apply @all-shapes and @graphpairs. Every integer from $m$ to $M_m-1$ is attainable as a square order, since the unit vectors can be retained on each side. Compute $M_m$ by searching for the largest $x$ for which the second coordinate of $P(m,x)$ is at least $x$.
]

#align(center, table(columns: (74pt,)+(31pt,)*12, align: center, inset: (x:2pt),
  [$m$], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11], [12],
  [$k_max (m)$], [1], [2], [4], [7], [11], [17], [25], [37], [55], [79], [127], [164],
))

To check a proposed greatest order $t$ at rank $m$ it suffices to test two adjacent quotas. Let $D(m,a,b)$ mean that $(a,b)$ lies below $cal(F)_m$. Then $D(0,a,b)$ means $a,b<=1$, and for a positive number of steps the last step gives
$ D(m+1,a,b) <=> D(m,ceil(a slash 2),b-1)
  or D(m,a-1,ceil(b slash 2)), $
where subtraction on the two quotas stops at zero. For $t>=m$, check that $D(m,t+1,t+1)$ holds and $D(m,t+2,t+2)$ fails. This is how #comparison("ProductOrders", public: true) verifies the twelve entries above.

Haemers and Peeters #cited("HP")[#link(hp+"#page=1")[p.~3]] denote this maximum by $n(m)$. Their #link(hp+"#page=3")[Theorem~3.1] gives a lower bound $2^((m-3) slash 2) sqrt(m)$ on the square order. For reduced symmetric sign matrices of rank at least three with positive diagonal, Ghorbani #cited("Gho")[#link("https://arxiv.org/pdf/2611.38892v1#page=3")[Theorem~3]] gives the sharp order and classifies equality up to switching. For full matrices $(f(S inter T))_(S,T subset.eq X)$ of real rank $m$, with $X$ finite and $f$ Boolean, Li #cited("LiM")[Theorem~1.1 and Lemma~5.1] gives the maximum number of distinct rows, counting zero if present, as $2^ceil(m/2)+2^floor(m/2)-1$.

@oscillation gives the same normalized limits for $k_max (m)$ as for $M_m$. One might expect the normalization $sqrt(m 2^m)$ to give a limit. The leading term retains a rounding error, visible in @fig-balance.

#theorem(number: "E")[
  For $m>=1$ put
  $ x_m=1/2 (m+log_2 (m slash 2)), quad delta_m=min_(j in ZZ) abs(x_m-j). $
  Then
  $ M_m = (1+O((log m) slash m)) sqrt((m slash 2) 2^m) thin 2^(-delta_m). $
  The lower and upper limits of $M_m slash sqrt(m 2^m)$ are $1/2$ and $1 slash sqrt(2)$. For the largest $min(v,f)$ divided by $sqrt(d 2^d)$ they are $1 slash sqrt(2)$ and $1$.
] <oscillation>

The construction of Haemers and Peeters #cited("HP")[#link(hp+"#page=3")[§3]] already gives the lower estimate with the factor $2^(-delta_m)$. In graph terms, take $q$ isolated vertices and then join each successive vertex to every earlier one. This gives
$ (a_q,b_q)=((q+1)2^(m-q), 2^q+m-q). $
Indzhev and Kiefer #cited("IndK")[#link(indk+"#page=6")[proof of Theorem~10]] use the complementary graph, rounding $1/2(m+log_2((m+1)/2))$ to the nearest integer.

The upper limit already follows from earlier bounds. Clique and stable set indicators span by the singletons. Apply Yi’s theorem #cited("Yi")[#link(yi)[Theorem]] at $k=floor((m-log_2 m)/2)$. The cutoff is at most $(1/4+o(1))sqrt(m 2^m)$, and above it the product is at most $(m/2+O(log m))2^m$. For $m=2 dot 4^j$ take the integer $q=x_m$. Both counts are at least $2^q=sqrt((m/2)2^m)$, giving the matching upper limit. The next lemma recovers the rounding loss $2^(-delta_m)$ in the upper bound.

#let balance-figure = block(width: 100%, height: 126pt, above: 8pt)[
  #let x(t) = 51pt + 169pt * t
  #let y(p) = 101pt - 410pt * (p - .5)
  #let at(x, y, body) = place(top+left, dx: x, dy: y, body)
  #let seg(x1,y1,x2,y2,pen) = at(x1,y1,line(end:(x2 - x1,y2 - y1),stroke:pen))
  #for (p,label) in ((.5,[$1/2$]),(.6,[$0.6$]),(calc.sqrt(.5),[$1 slash sqrt(2)$])) {
    at(0pt,y(p)-5pt,box(width:41pt, align(right,text(9.4pt,fill:aside,label))))
    seg(x(0),y(p),x(2),y(p),.55pt+linecol)
  }
  #for (t,label) in ((0,[$4^j$]),(1,[$2 dot 4^j$]),(2,[$4^(j+1)$])) {
    seg(x(t),y(.5),x(t),y(calc.sqrt(.5)),.55pt+linecol)
    at(x(t)-30pt,108pt,box(width:60pt,align(center,text(9.6pt,label))))
  }
  #for (even,col) in ((true,teal),(false,apricot)) {
    let f(t) = {
      let d = if even { calc.abs(t - 1) } else { calc.min(t,2 - t) }
      calc.pow(2, -.5 - d/2)
    }
    for i in range(80) {
      let t = i/40
      let u = (i+1)/40
      seg(x(t),y(f(t)),x(u),y(f(u)),(paint:col, thickness:1.6pt, cap:"round"))
    }
    let tag = if even { [even $m$] } else { [odd $m$] }
    at(x(2)+6pt,y(f(2))-5pt,text(size:9.7pt,fill:col,sans(tag)))
  }
]
#figure(balance-figure, kind: image, caption: [Leading term of $M_m slash sqrt(m 2^m)$ in @oscillation. The horizontal axis is $m$ on a logarithmic scale for one factor of four. Read the teal curve at even integers and the orange curve at odd ones. The curves interpolate the formula, with no finite-size data.]) <fig-balance>

#lemma(number: "13")[
  For any graph on $m$ vertices with $c(G)i(G)>=m 2^m slash 4$, after possibly exchanging the coordinates there is an integer $m slash 5<=q<=m$ such that
  $ (c(G),i(G)) <= (1+O((log m) slash m))(a_q,b_q) $
  coordinatewise as $m$ tends to infinity. The error bound is uniform in the graph.
] <two-runs>
#proof[
  Pass to a dominating threshold graph by @graphpairs. Among the letters after the first, consider which of $I,U$ first occurs $h=2 floor(log_2 m)$ times. Take $m$ large enough that one does. Exchange coordinates and letters if needed so that it is $I$, and use $I$ also as the first, free letter.

  Let $s$ be the total number of letters $I$, including the first, and let $r=m-s$. Write $a,b$ for the final counts. If $u(i)$ counts the letters $U$ before letter $i$ and $l(i)$ counts the letters $I$ before it, then
  $ A=frac(a,2^r)=1+sum_(i : I) 2^(-u(i)), quad B=frac(b,2^s)=1+sum_(i : U) 2^(-l(i)). $
  Each increment of a count is doubled once for each later letter of the other kind. Let $j<h$ be the number of letters $U$ before the $h$-th occurrence of $I$ after the first letter. Then
  $ A<=h+2+s 2^(-j), quad B<=1+j slash 2 + 4 slash m. $
  Indeed each early $U$ already follows one $I$, and the later ones contribute at most $m 2^(-h)<=4 slash m$ together.

  The product assumption says $A B>=m slash 4$. Too many early $U$ letters would halve the contribution of every later $I$ too often. For $j>=4$ the bounds give $A B<=O(h^2)+(3 slash 16+o(1))m$, since $(1+j slash 2)2^(-j)$ decreases for $j>=1$. Thus $j<=3$ for large $m$. Set $q=s+j$. We get
  $ a<=(s+O(log m))2^(m-q), quad b<=(1+4 slash m)2^q $
  by $1+j slash 2<=2^j$. The product condition now forces $q>=m slash 5$ for large $m$, proving the lemma.
]

#proof(of: [@oscillation])[
  We give the slightly more general calculation for unequal requirements. For $0<alpha<1$ set
  $ R_m (alpha)=max_G min(frac(c(G),2^((1-alpha)m)), frac(i(G),2^(alpha m))). $
  Put $x(t)=t m+1/2 log_2(t m)$ and $D(t)=min_(j in ZZ) abs(x(t)-j)$. Uniformly for $alpha$ in a closed subinterval of $(0,1)$ we have
  $ R_m (alpha) = (1+O((log m) slash m)) max_(t in {alpha,1-alpha}) sqrt(t m) thin 2^(-D(t)). $

  For the lower bound take $q$ nearest to $x(t)$ and use $(a_q,b_q)$, reversing it for $t=1-alpha$. For large $m$, $q+1>=t m$. Thus after scaling, the two counts are at least $sqrt(t m) 2^(x(t)-q)$ and $sqrt(t m) 2^(q-x(t))$ in the corresponding order. In particular choosing $t>=1/2$ gives at least $sqrt(m) slash 2$. The maximizing graph therefore has product at least $m 2^m slash 4$.

  Apply @two-runs to it. The orientation determines $t$. If $q<=x(t)$, use $b_q=2^q (1+O(m 2^(-m slash 5)))$. Otherwise $(q+1)2^(-q)$ decreases and we can bound the first scaled count by substituting $q=ceil(x(t))$ in $a_q$. Here $(q+1) slash (t m)=1+O((log m) slash m)$ after that substitution. In both cases the distance to the chosen integer is at least $D(t)$, giving the upper bound.

  Now $M_m=2^(m slash 2) R_m (1 slash 2)$ and $x(1 slash 2)=x_m$. At $m=2^(2j)$ the distance is $1 slash 2$ for $j>=1$, and at $m=2^(2j+1)$ it is zero. These give both limits. Use @thmD and @graphpairs for the statement on polytopes.
]

== A short list with an exponentially small error <fast-balance>
The two-run construction determines the leading term. To shrink the error exponentially we need to know where the first few universal vertices can occur. This still avoids computing $cal(F)_m$.

#proposition(number: "14")[
  Let $m>=4096$ and $L=floor(m slash 100)$. Take the three integers $s=floor(x_m)-1,floor(x_m),floor(x_m)+1$ and put $r=m-s$. Let $V$ be the largest smaller count among
  $ I^s U^r, quad I^t U I^(s-t) U^(r-1) quad (1<=t<=s), quad I U^2 I^(s-1) U^(r-2). $
  Then $V<=M_m<=(1+m 2^(-L)) V$. Finding $V$ and the run lengths takes $O(log m)$ operations on integers of $O(m)$ bits.
] <short-list>
#proof[
  Choose an optimizing threshold graph with the orientation used in @two-runs. We retain $h,j,s,r,A,B$ from its proof. The nearest integer construction in the proof of @oscillation gives $M_m>=2^(x_m-1 slash 2)$ and $A B>=m slash 4$. Since $a<=(m+1)2^(m-s)$ this implies $s<=m slash 2+log_2(m+1)-1/2 log_2 m+1<=0.51m$.

  We first have $j<=2$. Indeed for $j>=3$,
  $ frac(A B,m)<=frac((h+2)(1+h slash 2 +4 slash m),m) + frac(0.51(2.5+4 slash m),8) < 1/4. $
  The right side is less than $0.243$ at $m=4096$. Between successive powers of two it decreases, and at successive powers the first numerator increases by less than a factor of two. Hence $B<=2+4 slash m$. Together with $A<=1+0.51m$ this gives $x_m-2<s<x_m+1$ by comparing each count to $2^(x_m-1 slash 2)$. In particular $s>=L$ and $L>=h+1$.

  Look through the first $L$ letters of kind $I$, counting the initial one. If three or more $U$ precede the last of these, then $A<=1+L+s slash 8$ and $B<=2+4 slash m$, contrary to $A B>=m slash 4$. If two do, then $A<=1+L+s slash 4$. Unless both immediately follow the first $I$, their contributions to $B$ total at most $1 slash 2+1 slash 4$. Thus $B<=1.75+4 slash m$ and
  $ A B slash m <= (1 slash m +0.01+0.51 slash 4)(1.75+4 slash m)<1 slash 4. $
  This too is impossible.

  Move all letters $U$ after this prefix to the end. The first count cannot decrease. The second loses at most $m 2^(s-L)$, and afterwards is still at least $2^s$. The resulting word is one on the list, proving the estimate.

  In the middle family the counts are $(s+t+2) 2^(r-1)$ and $2^s+2^(s-t)+r-1$. One increases with $t$ and the other decreases. Test the two integers on either side of their crossing by binary search, using an endpoint if there is no crossing. The integer $floor(x_m)$ follows from the bit length of $m$, so the whole procedure uses only integers, and the operation count excludes writing out the full word.
]

= Counting all complete tables <filter>

A maximal _pair of sizes_ rules out any larger pair at the same rank. A _complete table_ admits no further distinct row or column without increasing rank. In sign tables we count types up to sign. Another complete table can have both sizes larger. We now bound the number of complete tables, to control how many ways a low rank can arise in the companion study of corank tails.

#theorem(number: "15")[
  Up to row and column permutations, the number of complete zero-one tables of rank $d>=1$ without repeated rows or columns is at most
  $ 2^(d (d+floor((d slash 2) log_2 d))) (p+1)^p, quad p=binom(d+1,2). $
  The same bound applies to complete reduced sign tables of rank $d+1$, allowing row and column sign changes. In particular both logarithms are $O(d^2 log(2d))$.
] <complete-count>

Fiorini, Macchia and Pashkovich #cited("FMP")[#link(fmp+"#page=7")[Theorem~17] and #link(fmp+"#page=8")[Theorem~18]] use the quadratic lift and already obtain $O(d^2 log(2d))$ for the logarithm when one set of vectors is binary and the other integral. They encode a face of the correlation cone by a sum of at most $p$ matrices $y y^top$, using $n^2-n>=0$ for integer $n$. For arbitrary complete tables their #link(fmp+"#page=9")[Theorem~19] gives $O(d^2 log^3 d)$ by using a short list of lattice generators as new coordinates. We use their list only to test integrality, keeping the quadratic calculation in the original $d$ coordinates.

For comparison, the bipartite graphs used for the lower bound of #cited("FMP")[§3] directly give at least $2^(floor(d^2 slash 4)-O(d log(2d)))$ complete binary tables. Take any graph across a fixed balanced partition and pair stable sets with cliques by intersection size. The singletons on both sides witness rank $d$ and force every possible new row or column to be a set of the same kind. This table has at most $1+d+binom(d,2)$ columns. Choosing and ordering its $d$ singleton columns recovers the labelled graph, since an edge is a pair of such columns with no simultaneous one. This costs $O(d log(2d))$ bits.

#proof[
 Use Pullagurla’s compatibility graph #cited("Pu")[#link(pu+"#page=4")[Theorem~2, pp.~4–5]] including the zero labels. Choose an invertible $d times d$ submatrix $M$. Read row labels $x in X$ on its columns and column labels $y in Y$ on its rows, both as bit vectors. The entry is $x^top M^(-1)y$. By completeness each family consists of all labels giving bits against the other, since adding such a label preserves rank.

 Store the rows of $M$, then append labels from $X$ outside their current integer span until they generate its lattice $Lambda$. Each addition at least halves the index in $ZZ^d$, initially $abs(det M)<=d^(d/2)$ by Hadamard's inequality. Pad to $d+floor((d/2) log_2 d)$ labels with zeros.

 From $y y^top$ for $y in Y$ choose a basis for their span and store only its sum $T$. Each of the $p$ upper triangular entries lies between zero and $p$. For a candidate $x$ set $z^top=x^top M^(-1)$. Then
 $ x in X quad <=> quad x in Lambda quad "and" quad z^top T z=z^top "diag"(T). $
 Indeed lattice membership makes every $z^top y$ integral. Subtracting the two sides sums $(z^top y)^2-z^top y$ over the basis, each nonnegative since $"diag"(y y^top)=y$ and $z^top y$ is integral. Equality means the functional $B arrow.r.bar z^top B z-z^top "diag"(B)$ vanishes on the basis and hence on every $y y^top$. Thus every entry is a bit, and conversely.

 Testing against $X$ recovers $Y$. Counting lists and upper triangles gives the bound. For signs pivot as in @signtable. A same-rank binary extension must vanish on the opposite zero line, so would extend the sign table too. Hence completeness passes to the binary table.
]

*Why test the lattice first?* Here is a false positive if one omits that step. Take a zero row and the four rows of a matrix $M$ with rows $1100,1010,1001,1111$, and extend to all $Y=attach({0,1},t:4)$ in the chosen coordinates. These rows already comprise the complete set. A linear form that is binary on all singleton and doubleton indicators is zero or a coordinate. Taking those ten indicators for $Y_0$ gives $T=3I+J$ with $J$ all ones. For $x=(1,0,0,0)^top$ we get $z=(1,1,1,-1)^top slash 2$. Then $z^top T z=4=z^top "diag"(T)$ even though $z$ takes the value $-1 slash 2$ on the last singleton. Every generator has even weight, so the first test rejects $x$.
#show: appendices
= The smaller dimension at real rank seven <seven>

#proposition[
 Among basic zero-one matrices of real rank at most seven, the largest possible smaller dimension is 25.
] <sharpseven>

If both dimensions were at least 26, adjoining the zero border would put $(27,27)$ below $cal(F)_7$ by @all-shapes and @frontstep, even for smaller rank. By symmetry take the last step to be $(u,v) mapsto (2u,v+1)$. Then $u>=14$ and $v>=26$. Both clear the level-two threshold 12 in dimension six. The product bound of @product-from-pairs gives
$ 364=14 dot 26<=u v<=5 dot 4 dot (16+2)=360, $
a contradiction.

#figure(
  tbl(5,
 tcell[Rank $m$], tcell[Bordered quota $x$], tcell[Lower bounds on $(u,v)$], tcell[Level and threshold], tcell[Contradiction],
 [4],[9],[$(5,8)$],[$1, 4$],[$40>30$],
 [5],[13],[$(7,12)$],[$1, 5$],[$84>72$],
 [6],[19],[$(10,18)$],[$1, 6$],[$180>170$],
 [7],[27],[$(14,26)$],[$2, 12$],[$364>360$],
),
  kind: table,
  numbering: fixed("A.1"),
  caption: [Excluding the first impossible square orders in @balance. Either final step requires $(u,v)>=(ceil(x/2),x-1)$ up to exchange. Apply the indicated level in dimension $m-1$.],
) <tab-widths>

The #lean-proof("SharpBasic")[formal upper bound] uses the closest pair and the second table of @paired.

*Upper bound from Yi’s sections.* Suppose both bordered sizes are at least 27. Level zero excludes ranks below seven. In dimension seven apply Yi’s cut #cited("Yi")[#link(yi)[§2]] to the smaller set. Choose a nonconstant binary affine function minimizing the smaller section size $v$. Call the sections of sizes $u>=v$ the first and second, respectively. Let $c$ count binary affine functions on the first section up to complementation, including the constant class.

In the cases settled by #link(yi)[Yi’s moves after (3)] we again get $364>360$. The last move requires at least $(14,26)$ up to exchange, and preceding moves preserve the bounds. Otherwise the first section has dimension six. The restricted gradients span the dual, so $(u,c)$ is a pair of sizes in that dimension. Of the $c$ classes let $z$ count those extending by either constant on the second section. Yi gives $u>=2v$ and bounds the full number of classes by $c+z$. Since $u+v,c+z>=27$ and $z<=c$, we have $u>=18$, $c>=14$, hence $u c<=360$ by level two.

Project the larger section by the $z$ classes as in #cited("Yi")[#link(yi)[§3, (4) and the fibre count]]. For an image of dimension $p$ and size $m$ we obtain a spanning pair of sizes $(m,z)$ in dimension $p$, with
$ 1<=p<=5, quad z<=2^p, quad v<=2^(6-p), quad u<=m 2^(6-p). $
For $p<=2$ we get $c>=23$, impossible. For $p=3$ we get $u,c>=19$, also impossible. For $p=5$ we have $u>=25$, $c<=14$, hence $m,z>=13$, whereas level two gives $m z<=160$.

This leaves $p=4$. Now $u>=23$, $c<=15$, $z>=12$ and $m>=6$. Level one gives $m z<=72$, forcing $m=6$, $z=12$, $c=15$. The six fibres each hold at most four points and together hold at least 23. Some fibre is full and each has more than two points, so Yi’s count gives $c-z<=6-p=2$, contradicting $c-z=3$.

== Attainment

The transposed model $M(3,3)^top$ has rank six and size $24 times 7$. Apply @doubling twice to get a reduced $26 times 28$ table of rank eight. Each step adds one independent row since only it distinguishes the two copies. Choose a pivot row and column as in @signtable. Making them positive preserves rank eight. Passing to bits subtracts the positive row from every row and rescales, removing exactly one dimension since all the differences vanish in the pivot column. Deleting the zero border then preserves rank seven. The resulting basic $25 times 27$ example of rank seven also appears in the #lean-proof("SharpExamples")[Lean constructions] by pairing subsets. Cross intersections have size at most one, with singletons giving an identity submatrix. #proofend

#let witness() = {
  let minus(y,i) = calc.rem(calc.quo(y,calc.pow(2,i)),2) == 1
  let cells = ()
  for x in range(1,26) {
    for y in range(1,28) {
      let i = calc.quo(x,8)
      let j = calc.quo(y,4)
      let one = if x >= 24 { minus(y,x - 24) }
        else if j >= 4 { minus(x,j - 4) }
        else { i > 0 and minus(j,i - 1) }
      let color = if x >= 24 { apricot } else { deep }
      cells.push(rect(width:5pt, height:5pt, stroke:none, fill: if one { color } else { mild }))
    }
  }
  grid(columns:(5pt,)*27, gutter:.6pt, ..cells)
}
#figure(block(width:100%, above:12pt, below:0pt)[
 #grid(columns:(auto,1fr),gutter:16pt,align:horizon,
  witness(),
  side-caption("A.1")[A basic $25 times 27$ zero-one matrix of real rank seven. Blue and orange cells are ones. Light cells are zeros.

  In the transposed model, order the 24 ordinary rows by coordinate and then by the three signs on the isolated points. Start with all signs positive and vary the first sign fastest. Extend each column in the order $(+,+)$, $(-,+)$, $(+,-)$, $(-,-)$. The first row and column are now positive. Delete them after passing to bits.

  The two orange rows distinguish the four extensions. Their entries alternate in runs of one and two before the first column is removed.])
], kind: image, numbering: fixed("A.1")) <fig-witness>

= The structure of tables with large product <further>

Through the end of @repetitions a reduced table has $a>=b>r=h+1>=6$ and rank $r$, unless indicated otherwise. Set
 $ O=2^(h-1), quad A=3(h+2) 2^(h-2), quad P_t=(2h-t)(O+2^t), quad D_t=max(A,P_t). $
In particular $P_(h-2)=A$.

== Completion by a split graph <splitgraph>

A _split graph_ has a partition into a clique and a stable set. In its table, rows are all stable sets, columns are all cliques and both empty sets are included. An entry is positive for disjoint sets and negative otherwise. A stable set meets a clique in at most one vertex, so the entry is one minus twice the inner product of their incidence vectors. For any graph on $h$ vertices the product of these two counts is at most $(h+1) 2^h$ by #cited("ACF")[#link(acf+"#page=7")[Corollary~6]].

#named[Completion.][
 If $a b>A$, the table embeds, up to sign changes, in the table of a split graph on $h$ vertices. This holds even for rank at most $h+1$. Its clique part has $k$ vertices and its stable part $q-1$, where
 $ q+k=h+1, quad q>=5, quad k>=1, quad 3(q+1) 2^k < 4b <= 4q 2^k. $
 The dimensions determine $q,k$. The assertion concerns the parameters and allows different graph completions.
]

The empty sets and singletons show that every full graph table has rank $h+1$. No type can be added at that rank, by the singleton argument in the proof of #link(<fixed-coordinate>)[the fixed-coordinate bound] and its transpose. For binary pairings, adjoin any missing origins before checking the sizes. If $S$ is the resulting subtable of the graph and $i,j$ are the origin labels, the original sign at $x,y$ is $S_(x y) S_(x j) S_(i y) S_(i j)$, since each row or column sign occurs twice.

*An estimate for the cut.* Write $C=3O slash 2$, so $A=(h+2)C$. Under the rank bound $h+1$, $a b>A$ forces exact rank by level zero. We work throughout with the observed entries.

#named[Common deletion.][
 Let $1<=t<=h-2$. Assume $a b>D_t$. One can delete at most $2^(t-1)$ rows so that all but at most $t-1$ columns have a mate up to sign. Put
 $ v=max(1,floor(h slash 2)-2), quad j=ceil(t slash 2), quad W=2^j (h-j+1). $
 For $t<=v$ we also have $2h-t<b<=W$ and $j 2^t W<=C$. At $t=v$ the cutoff is $D_v=A$.
] <common-deletion>

The proof in @lost uses the product bounds, the few-column bound and the closest-pair projection.

#proof(of: [completion])[
 Put $t=v$, $L=2^(v-1)$. By #link(<common-deletion>)[common deletion] a closest pair as in @lifts loses at most $L$ rows, and $L b<=C$. Hence
 $ a_0 b>(h+1)C, quad a_0 c>(h+1) C/2 $
 since $b<=2c$. The projection has rank $h$ by level zero, and $a_0>b>=c$ since $W^2<=(h+1)C$ by $2^j<=2j L$. If $c>h$, repeat one rank lower. This cannot happen at $h=5$ since level one gives $a_0 c<=72=(h+1)C/2$.

 Stop at $q>=5$ independent column types after $k=h+1-q>=1$ steps. Each loses at most $L$ rows as $v$ is nondecreasing. The $a'$ survivors satisfy
 $ 2^(q-1)b >= a' b >= (a-k L)b > (q+1)C. $
 Each type lifts at most $2^k$ times, giving the claimed interval. These intervals are disjoint since the next lower endpoint is $3q 2^k/2$.

 *Reading the graph.* Orient columns to agree within each restriction type $i$. Complete the surviving row basis with $k$ other rows. Each column in group $i$ has a distinct vector $u$ of signs on these extra rows. Every row now reads $alpha_i+lambda dot u$ with common $lambda$ across groups. Some group, the base, occupies over three quarters of its cube by the lower endpoint. By @cube each row is ordinary ($lambda=0$) or, after orientation, uses one bit $l$. Wherever $u_l$ varies its shift vanishes.

 Make the bits a clique and the nonbase groups a stable set. Join a group to the bits varying there. A column selects its group if nonbase and the varying bits with negative values. An ordinary row oriented positively on the base selects its negative groups. A row using $l$ selects $l$ and its negative groups where $u_l$ is fixed. Thus rows select stable sets, columns cliques, and negative entries are exactly intersections. Reduction gives injectivity as in #comparison("ProductSplit", public: true).
]

#figure(block(width:100%, above:8pt, below:6pt, inset:8pt, fill:rgb("#f6f9fa"))[
 #grid(columns:(auto,1fr), align:horizon, gutter:15pt,
  swatch(5,1,5pt),
  side-caption("B.1")[The star with four leaves gives a concrete example at rank six. There are 16 subsets of leaves and one more stable set, the centre alone. The ten cliques are the empty set, five singletons and four edges.

  Consecutive columns here are cliques differing by the centre. Their only disagreement is the last row. Deleting that row identifies all five pairs at once. The product is $17 dot 10=170$, just above $A=168$.])
], kind: image, numbering: fixed("B.1")) <fig-star>

== How many rows can be lost? <lost>

Require that deleting _any_ fewer than $ell$ rows preserves rank. Alternatively, require only that columns remain distinct up to sign under each such deletion. Rank preservation implies this weaker condition, since a new equality up to sign enlarges the kernel. For symmetric sign matrices with positive diagonal, Ghorbani #cited("Gho")[#link("https://arxiv.org/pdf/2611.38892v1#page=5")[p.~5, before Lemma~4]] studies the minimum deletion that makes two surviving rows agree up to sign. He deletes the same indices on both sides.

#named[Deletion.][
 For either requirement a table exists precisely for $1<=ell<=2^(h-2)$, among positive integers $ell$. Set $t=ceil(log_2 ell)$. The largest product is $D_t$. For $t>=1$ the crossover statement in #comparison("ProductDeletion", public: true) gives $D_t=P_t$ when $h>=2t+6$ and $D_t=A$ otherwise.
]

*A support argument.* Suppose two distinct projected types of @lifts agree off at most $u$ agreement rows after orientation. If $a_1>3u$, one can lower rank while retaining all column distinctions at cost at most
$ (a_1+3u)/2 <=u+a/3. $
Indeed let $w$ be the difference of oriented lifts and $z$ the closest-pair difference. By minimality $w$ is nonzero on at least $a_1-u$ disagreement rows. On each such row it equals $z$ or $-z$. Thus one of $w plus.minus z$ has support at most $u+a_1-(a_1-u)/2<a_1$, still nonzero on the agreement rows. Delete its support and use minimality and $a_1<=a/2$.

#proof(of: [#link(<common-deletion>)[common deletion]])[
 *The width interval.* The identity
 $ P_t-A=(h-2t-6)2^(h-2)+(2h-t)2^t $
 gives $P_t>A$ for $1<=t<v$. At $v$ it gives $P_v<A$, directly for $5<=h<=9$, and thereafter by $2v+4<=h<=2v+5$ and $2h-v<=3v+10<2^(v+2)$ for $v>=3$. The second difference of $P_t$ is $(2h-t-3)2^(t-1)>0$, so $P_t<=A$ from $v$ through $h-2$. This proves the crossover and lets us replace $t$ by $min(t,v)$, which only strengthens the deletion conclusion.

 Now $1<=t<=v$. By the few-column bound after @all-shapes,
 $ a<=O+2^(2h-b). $
 If $h+2<=b<=2h-t$, convexity just proved bounds $a b$ by $max(P_(h-2),P_t)=D_t$. If $b>W$, level $j+1$ of @signtable gives
 $ a b<=2(h-j)(O+(j+1)2^j). $
 For $t=1,2$ this is $P_2<=D_t$, since $P_1-P_2=O-4h+6>0$. For $t>=4$ it is at most $P_t$ by $2j>=t$ and $(j+1)2^j<=2^t$. For $t=3$ we fall short of $P_t$ by $O-8h+24>0$ since $h>=10$. Thus $2h-t<b<=W$.

 To check $j 2^t W<=C$, take $n=h-2-t-j$. For $h>=6$ the range of $t$ gives $j<=n-1$ and $h-j+1<=3n$, so $j(h-j+1)<=3(n-1)n<=3 dot 2^n$. This suffices on cancelling powers of two. At $h=5$ the estimate is $20<=24$.

 *Projection.* For a closest pair the projected rank is $h$, since a larger drop gives $a b<=(h+1)O<A$ by @closest. By @split and @paired,
 $ x a_1<=O, quad x a_0<=p O, quad a_1<=2^(h-p)<=2^y. $
 If $y<t$, deleting the $a_1<=2^y$ disagreements suffices. Otherwise $2c=b+y>2h$ and $a_0>=a/2>h$ since $a^2>A>4h^2$. Level one gives $a_0 c<=(h-1)(O+2)<h O$.

 For $x=1$, @closest gives $a b<=2a_0 c$. Otherwise $a_0>=2a_1$ and necessarily $x>y$. Indeed $(a_0-2a_1)(y-x)>=0$ would give
 $ 2a b<=3a_0 c+6x a_1<3(h+2)O=2A. $

 *Two widths.* For $t<=2$ write $b=2h-d$, $d=0,1$. We show $c=h+z$ with $z>=1$ would imply $a b<=P_2$, already clear for $x=1$. Otherwise $y=2z+d$, $x=h-z-d>y$. The few-column bound at rank $h$ gives
 $ a_0<=O(1+2^(-z))/2. $
 If $z>=2$, then $h>=7$ and $x>b/3$, so
 $ a b<=5b O/8+3O<2(h-1)O. $
 If $z=1$, use $a_1<=2^(2+d)$. Then
 $ a b<=(3O/4+2^(2+d))(2h-d)<=2(h-1)(O+4). $
 The last inequality is $(h-4)O>=16$ for $d=0$ and $(2h-5)O>=32h$ for $d=1$, valid from $h=5$ and $h=6$ respectively since $x>y$. Hence $y<t$ and $2c=b+y<=2h+1$, forcing $c=h$.

 *Descent.* For $t>=3$ we have $h>=2t+4$. We claim $a b<=2a_0 c$. Otherwise $x>y$, $b<3x$ and $a_0 y<b a_1$. Hence
 $ (2h-t)O<a b<2a_0 x+2b a_1<=(2p+6)O, $
 giving $h-p<=j+2$, $a_1<=2^(j+2)$. But $a t<(b+t)a_1$ implies
 $ A t<a b t<W(W+t)2^(j+2)<=3h t O/2, $
 impossible. For the last inequality use $W+t<=2^j h$ and set $n=h-3j-4>=0$. Then $h-j+1=n+2j+5<=3t(n+1)<=3t 2^n$.

 Both terms of $D_t$ exceed twice their counterparts at $h-1,t-2$, since $2(h-1)-(t-2)=2h-t$ while $2^t$ is quartered. Thus $a_0 c$ clears that cutoff. Also $2W^2<=2(h+1)2^j W<A$ by $2^j<=j 2^(t-1)$ and the width estimate, so $a_0>=a/2>W>=c$. Induction on $h$ deletes at most $u=2^(t-3)$ agreement rows leaving at most $t-3$ unpaired projected columns.

 In particular two projected types merge. If $a_1>3u$, the support argument preserves all $b$ column types while lowering rank at cost $d<=u+a/3$. Level zero gives
 $ h O>=(a-d)b>=2a b/3-u b>(h+2)O-u b>h O $
 since $u b<=C/8$. Thus $a_1<=3u$. Delete these disagreements too. Projected mates yield mates for every lift, leaving at most $t-3$ unpaired at total cost $4u=2^(t-1)$.
]

#figure(
  tbl(5,
 tcell[Rank],tcell[No deletions],tcell[Up to 1],tcell[Up to 3],tcell[Up to 7],
 [6],[170],[168],[168],[168],
 [9],[2064],[1950],[1920],[1920],
 [11],[10260],[9766],[9288],[9216],
 [13],[49176],[47150],[45144],[43176],
),
  kind: table,
  numbering: fixed("B.1"),
  caption: [Maximum product by the number of rows one can afford to lose. At rank six the first protection step costs two units of product and buys protection against every deletion of up to seven rows.],
) <tab-loss>

#proof(of: [deletion])[
 *Necessity.* Two columns always agree up to sign off at most $O slash 2$ rows. For $a<=O$ take any two and choose the closer orientation. Otherwise evaluate the rows on a basis of $h+1$ columns, taking both orientations. They occupy more than half the sign cube, so each coordinate direction has an edge with both endpoints present. A column outside the basis is a linear form on this cube. Along each such edge its values are signs, so all nonzero coefficients are signs. There are at least two by reduction. Choose two, $alpha_i,alpha_j$, and fix all other coordinates. Of the two assignments where the signed contributions agree, at most one occurs, since the form changes by four. Thus agreement occupies at most a quarter of the whole cube. Comparing the oriented basis columns $alpha_i x_i$ and $-alpha_j x_j$ gives at most $2^(h+1) slash 8=O slash 2$ projective disagreements. Hence $ell<=O slash 2$ is necessary even for pair separation.

 At $ell=1$ level one of @signtable gives $a b<=P_0$, and $P_0>A$ by substitution. Otherwise $2^(t-1)<ell$, so #link(<common-deletion>)[common deletion] excludes $a b>D_t$ for either requirement, proving the upper bound of #comparison("ProductDeletion", public: true) and #comparison("ProductFurther", public: true).

 *Attainment.* For $0<=u<=h-2$ use coordinates $(x_1,...,x_h,z)$. The first $u$ tests are $x_i$ and each remaining coordinate supplies two tests $x_i plus.minus z$. Take all $O$ ordinary sign words up to sign at $z=0$. At $z=1$ vary the first $u$ signs independently and set all remaining $x_i$ to zero. These $2^u$ exceptional rows are distinct up to sign. On each paired coordinate their two values are opposite while ordinary rows have equal values. The tests span and are projectively distinct. This gives product $P_u$ with the larger side on the rows.

 Deleting fewer than $2^u$ rows leaves over half the ordinary cube, which spans its hyperplane by the subspace bound of @signtable, and at least one exceptional row. Deleting all exceptional rows identifies every pair of tests with the same index. Thus the minimum cost under either criterion is exactly $2^u$. Choosing $u=t$ or $h-2$ attains the larger endpoint. Substituting $t=0,1,2,3$ gives @tab-loss.
]

== The next product and the rows responsible for rank <nextproduct>

#named[Spectrum.][
 The largest product is $P_0=2h(O+1)$. The second distinct product is 168 at rank six, 384 at rank seven and $2h O$ at all higher ranks. Above $D_2$ the possible dimensions are exactly
 $ b in {2h-1,2h}, quad a<=O+2^(2h-b) $
 subject to $a>=b>h+1$ and $a b>D_2$.
]

Above this cutoff there is a unique inclusion-minimal rank-lowering set $E$ of size at most two. Deleting it leaves rank $h$. Write $e=|E|$. If $b=2h$ then $e=1$. For any set $F$ of rows,
 $ |F|< a-e-O/2 quad ==> quad ( "deleting" F "lowers rank" <==> E subset.eq F ). $
#proof(of: [the spectrum and the witness assertion])[
 *Second value.* Level one gives $P_0$, attained at $u=0$ in @lost. At $b=2h$ drop one ordinary row to obtain $2h O$. Greater widths give at most $P_2$ by level two. Smaller ones give at most $max(A,P_1)$ by the few-column bound and convexity from @lost, both endpoints attained. Since $P_2<P_1$, compare these with $2h O$. For $h=5,6$ the winner is $A$. From seven on $2h O>A$ and $2h O-P_1=O-4h+2>0$.

 *Structure.* Above $D_2$, #link(<common-deletion>)[common deletion] at $t=min(2,v)$ and its two-width argument give $b=2h-1$ or $2h$ and $c=h$. Thus all restricted directions form a basis. In @paired we have $p=x$, $w=y=2h-b$. The coordinates are exactly those of the construction at $u=y$ in @lost, allowing subsets of both kinds of rows. In particular the disagreement set $E$ consists of $1<=e<=2^y$ exceptional rows and $a-e<=O$. Orient each column positively on the first exceptional row to get @tab-entries below.

 Conversely any such selection satisfies
 $ a-e-O/2>O/4-2>=2 $
 by $a b>A$ and $b<=2h$. Thus the ordinary words span their hyperplane. They distinguish all $h$ directions, while any exceptional row separates the lifts and restores rank $h+1$. This proves reducedness and gives all dimensions stated by taking $e=2^y$.

 Under the restriction on $F$ more than half the ordinary words survive, still spanning the hyperplane. Rank therefore drops exactly when $F$ contains $E$. This also proves uniqueness in #comparison("ProductSpectrum", public: true). To see sharpness, in the full $u=0$ example delete the $O/2$ ordinary rows with $x_1!=x_2$. Rank drops at the cutoff since $x_1=x_2$ on every survivor.
]

== Entrywise structure and labelled counts <entrywise>

Keep $a b>D_2$ and the dimensions of @nextproduct. Fix $E$ with $1<=e<=2$, using $e=1$ when $b=2h$. Distinct columns occupy distinct slots $(i,sigma)$, where $1<=i<=h$ and $sigma=plus.minus 1$. At most one slot is vacant. Assign distinct projective sign words $v$ of length $h$ to the rows off $E$. Represent each by the word starting with $+1$.

#figure(
  tbl(3,
 tcell[Row], tcell[Both slots at $i$ occupied], tcell[Only one occupied],
 [Ordinary word $v$],[$sigma v_i$],[$sigma v_i$],
 [First row of $E$],[$+1$],[$+1$],
 [Second row of $E$, if present],[$+1$],[$-1$],
),
  kind: table,
  numbering: fixed("B.2"),
  caption: [Any row of $E$ may be designated first. The last column of the table is used only at width $2h-1$. Independent row and column sign changes are allowed afterwards.],
) <tab-entries>

#named[Count.][
 This describes exactly the matrices with minimal witness $E$. Varying $E$ of size $e$, the number on fixed row and column labels is
 $ binom(a,e) (b!)/((b-h)!) 2^(a+h-1) (O)_(a-e), $
 where $(O)_j$ counts injections of $j$ labels into $O$ positions.
]

#proof[
 The description and its converse were proved in @nextproduct. Choose $E$ in $binom(a,e)$ ways and designate its least label first. Record this row in $2^b$ ways, then normalize it to all positive by column signs.

 The $b-h$ pairs and possible singleton are recovered by equality up to sign on the ordinary rows, since these span all $h$ directions. Such partitions of the column labels number
 $ (b!)/(2^(b-h) (b-h)!). $
 In each pair the two columns now agree on $E$ and are opposite elsewhere. Order the parts by least label and read the least column of each. On the ordinary rows this gives an injection into the projective words, with one free sign per row, hence $2^(a-e) (O)_(a-e)$ choices. A second exceptional row has exactly the two orientations in @tab-entries, giving the factor $2^(e-1)$. All choices reconstruct the normalized table, and $E$ itself is recoverable by uniqueness. Multiplying gives the formula.

 This also recovers the multiplicity if we use ordered slots and arbitrary signs. Number the $h$ parts and choose which slot holds the least label in each, including the singleton if present. The first exceptional row fixes all column signs up to a common sign. Then every remaining row sign is determined, on an ordinary row by the first coordinate. Thus every table has $h! 2^(h+1)$ such descriptions with the designated row fixed.
]

#block(breakable: false)[
The labelled count comparison #comparison("ProductCounts", public: true) distinguishes matrices of the same dimensions by the number of rows needed to lower rank. At rank nine and size $129 times 15$ both values occur. The ratio of the count with $e=2$ to that with $e=1$ is
 $ (binom(129,2))/(binom(129,1)) dot (128)_(127)/(128)_(128) =64. $
]

#note[
 *A distinction between two cutoffs.* @splitgraph[] applies above $A$. @nextproduct[] and @entrywise[] require $a b>D_2=max(A,P_2)$. At $h=10$ these numbers are 9216 and 9288. The construction in @lost[] at $u=2$ has product 9288 and needs four exceptional rows deleted to lose rank. It fits the graph description, yet has no witness of size two.
]

== Repetitions and rectangular matrices <repetitions>

Allow repeated and opposite rows and columns in a labelled $m times n$ sign matrix of rank $r$, where $m>=n>=1$. Write $a,b$ for its observed row and column type counts, now in that order. Require $a,b>r$. On the side with more types, deleting any fewer than $ell$ _whole types_ must preserve rank. Test both sides in a tie. The side with more labels need not have more types. A deletion of whole types has the same rank effect in the reduction, since repeating or negating surviving lines preserves rank.

#named[Type weights.][
 For $ell,t$ as in @lost[] the largest weight $a^m b^n$ over reduced tables satisfying these conditions is
 $ W(m,n)=max{(3 dot 2^(h-2))^m (h+2)^n, (O+2^t)^m (2h-t)^n}. $
 Here $m,n$ are exponents. The reduced tables in this optimization need not fit an $m times n$ rectangle.
]

#proof[
 We may assume $a>=b$ since transposition preserves eligibility and putting the larger count on the longer side cannot lower the weight. If $b>=2h-t$, @lost gives $a b<=D_t$. The endpoint realizing $D_t$ has width at most $b$, so it also has at least $a$ rows. Compare weights as $(a b)^n a^(m-n)$.

 For $h+2<=b<=2h-t$ put $u=2h-b$. The few-column bound gives weight at most
 $ (O+2^u)^m (2h-u)^n, quad t<=u<=h-2. $
 Its logarithmic derivative multiplied by $2h-u$ is
 $ m (log 2)(2h-u) 2^u slash (O+2^u)-n. $
 This is increasing since the positive term has logarithmic derivative $(log 2)O slash (O+2^u)-1 slash (2h-u)>=2(log 2) slash 3-1 slash (h+2)>0$. Thus the maximum is at an endpoint. Both endpoint tables in @lost qualify.
]

Set $U=2^(r-1)$. For $n>=U$ all tables fit. Write $N(m,n)$ for the number of labelled matrices with these conditions. The population comparison #comparison("ProductPopulation", public: true) gives
 $ (2^(m+n) W(m,n))/((2U)^(2U)) <= N(m,n) <= (U+1)^2 2^(r U) 2^(m+n) W(m,n). $
Indeed, put a maximizing table in the leading $a times b$ block. The remaining labels can choose signed types independently. Restriction to the fixed labels recovers every choice by reduction. This gives $(2a)^(m-a) (2b)^(n-b)$ matrices, proving the lower bound. Conversely there are at most $(U+1)^2$ type-count pairs, and for each at most $2^(a b)<=2^(r U)$ reduced tables by level zero. Each allows at most $(2a)^m (2b)^n$ assignments. This upper estimate also applies to a subfamily with its own maximum weight.

At a fixed aspect ratio $m:n$, on rectangles of size $j m times j n$ with $j n>=U$, every weight is raised to the $j$th power. By integrality the fraction whose base weight $a^m b^n$ falls short of $W=W(m,n)$ is at most
 $ (U+1)^2 2^(r U) (2U)^(2U) ((W-1)/W)^j. $

#figure(
  tbl(4,
 tcell[Required $ell$], tcell[Typical type counts], tcell[Cost to drop rank], tcell[Exceptional fraction],
 [1],[$17,10$],[1],[$asymp (168/170)^n$],
 [2],[$24,7$],[8],[$asymp (162/168)^n$],
),
  kind: table,
  numbering: fixed("B.3"),
  caption: [Uniformly sampled qualifying rank-six $n times n$ matrices for $n>=32$. Counts can occur in either order. Cost counts whole types on the larger side. The two-sided estimates include failure of either the counts or the cost, with absolute multiplicative constants.],
) <tab-types>

*The two rates in @tab-types.* With $h=5$ the product 170 requires $(17,10)$ up to reversal and costs one row by @nextproduct. The next value 168 occurs at $(24,7)$. With protection against a single deletion, the largest product outside $(24,7)$ is 162. Indeed, for widths 7 through 10 the remaining row counts are at most $23,20,18,16$ respectively by the few-column bound and exclusion of $(17,10)$. Above width 10 use $P_2=160$. The construction at $u=1$ gives $(18,9)$ with cost two.

 Every table of size $(24,7)$ costs eight. This pair is maximal by the few-column bound. Use @all-sizes after pivoting and take the complement to put the stable sets on the rows. Seven cliques on five vertices force just one edge. The rows therefore have endpoint bits in ${00,01,10}$ and three free bits. The column span consists of all affine functions of the bits, by the empty set and singletons. The cost to lower rank is the minimum support of a nonzero such function. Dependence on any free bit gives at least twelve nonzero values. Otherwise each value repeats in blocks of eight, and an endpoint bit realizes eight.

 Thus in each line the best competing product is attained and the winning product forces the stated cost. Applying the two assignment estimates separately to the population and to its exceptions gives both sides of the indicated rates. Protection against one deletion thus changes the typical cost from one to eight. The costs concern observed types. A completion with unused types can give a different cost.

== Near equality at every level <near-products>

For fixed $k$ and large $s$, moving from $M(s,k)$ to $M(s-1,k+1)$ nearly doubles one dimension and halves the other at a vanishing relative cost in product. Keeping the original level cannot give vanishing fractional errors on both sides.

Take a reduced $a times b$ sign table of rank $r=s+k$ for integers $s>=1$, $k>=0$. Put $H_j=2^(j-1)$, $P=(a b)/H_r$. Through @near-iteration assume $min(a,b)>(s+1)2^(k-1)$ if $k>0$. Then $P<=F_r (s)=s(1+k slash H_s)$ by @signtable and $k<=s-2$ for $k>0$ by @range. An embedding is inclusion as a submatrix up to signs, permutations and transposition. For a _split completion_ the target is a full split graph table of rank $r$.

#theorem(number: "F", name: "near equality")[
 Let $s>=34$ or $s=32$, and suppose $P>=(1-epsilon)F_r (s)$ with $0<=epsilon<=1/6$. The table embeds in a split graph table with $q-1$ stable vertices and $n=r-q$ clique vertices, where $q<=s$. Let $t$ count the stable vertices missing at least one neighbour in the clique. Then
 $ s-q+t/2 <= s-P+2^(-s slash 2) <= epsilon s+2^(-s slash 2). $
 Up to deleting a fraction at most $2^(-s slash 2)$ of its rows in this orientation, the given table embeds in $M(q,n)$. The common subtable contains a fraction at least $1-epsilon-2^(-s slash 2)$ of each side of $M(q,n)$. For $s=33$ the table still embeds in such a split graph table with $q<=s$, but the first estimate can fail for every such embedding. So $34$ is the least $s_0$ for which the theorem holds at every $s>=s_0$.
] <near-table>

#block(breakable: false)[
#corollary(number: "F.1", name: "the first obstruction")[
 For $k>=1$ and $s>=32$, every table passing the test that does not embed in $M(s,k)$ satisfies
 $ a b <= (s-1/2) 2^k (H_s+k+1). $
 Equality requires the full split table obtained from the join of $s-1$ stable vertices and a $k$-clique by omitting one edge across the partition. It occurs whenever this graph passes the test, in particular whenever $M(s,k)$ does.
] <near-obstruction>
]

For binary products adjoin the origins and apply these statements to the signs. The formula at the start of @origin recovers the given entries.

== A large family on one side <near-cut>

#named[Concentration.][
 Let $s>=32$ and $P>=(3(s-2))/4$. After transposition if needed, there is a set of rows of rank $w$ containing more than $(5H_w)/8$ types, with
 $ beta=b/2^n>P-0.02, quad n=r-w. $
] <large-family>

We prove this in @near-iteration, where the rank falls while $s$ stays fixed. So through that section allow any rank $r<=2s-2$ with $k=r-s$ possibly negative, and require the size test only for $k>0$. Put $T=(3s)/4-2$. In a table with $P>=T$, a set of rows of rank $w$ is a _large family_ if it contains more than $(5H_w)/8$ types and
$ beta=b/2^n>T-1/4, quad n=r-w. $
*Counting slots.* The few-column bound after @all-shapes allows $q=w$ or $w+1$ column types on the family. Orient each restriction and complete a row basis by $n$ other rows. Columns in group $i$ and row evaluations have the form
$ (e_i,u), quad 1<=i<=q, quad u in {plus.minus 1}^n, quad alpha_i+lambda dot u. $
Here $e_i$ is the restriction in dimension $w$. If $b_i$ of its $2^n$ possible _slots_ $u$ are occupied,
$ P=(a/H_w) beta, quad beta=sum_i b_i/2^n<=q, quad q-beta=sum_i (1-b_i/2^n). $
For $k>0$ the test gives $beta>(s+1)2^(w-s-1)$. Hence $w<=s+1$, even $w<=s$ if $q=w$. Rows with $lambda=0$ are _ordinary_, of rank $w$ since they include the family. Others are _exceptional_.

*One cube calculation.* An affine form giving signs on more than five eighths of a sign cube is a single signed term or a sum of three, the constant counting as a term. Homogenize by a new sign for the constant. Each coordinate has an edge with both endpoints present, so every nonzero coefficient is a sign. Their number $j$ is odd, and the fraction giving signs is $2^(1-j) binom(j,(j-1)/2)$, at most $5/8$ from five on.

 Thus when $q=w+1$ the extra restriction, linear on the $w$ basis restrictions, must use three terms. After orienting and reordering,
 $ e_1+e_2+e_3+e_4=0. $
 The ordinary capacity is $(3H_w)/4$ with this relation, $H_w$ without.

Since $beta>T-1/4>(5(s+2))/8$, some group is over five eighths full. There the constant and the $n$ bits have rank $n+1$ since no proper affine hyperplane contains over half a cube. The few-column bound on the transpose allows at most one further type, hence at most one extra direction $lambda$ up to sign. Such a direction limits _every_ group to three quarters by @cube.

 *Cost of the exceptional rows.* A nonzero $lambda$ allows at most two shifts on a group where $lambda dot u$ is constant, and just one elsewhere. Constancy costs at least half the group. For two of our directions it costs at least three quarters, since their coefficients lie in ${0,plus.minus 1}$ and they are independent. Let $t_1>=t_2$ be the largest numbers of groups on which a direction is constant. Then
 $ t_1/2+t_2/4<=q-beta, quad E<=2^(t_1)+n 2^(t_2)<=2^(2(q-beta))+n 2^((4(q-beta))/3) $
 for the number $E$ of exceptional rows, as there are at most $n+1$ directions. Insert $q-beta<q-T+1/4$ and $n<2s$. If $q=w<=s$ then
 $ E/H_w<2^(w-2T+3/2)+2s dot 2^((w-4T+4)/3)<=2^((11-s)/2)+2s dot 2^(4-(2s)/3)<1/(24s). $
 If $q=w+1<=s+2$ the last two powers, multiplied by $8$ and $2^(5/3)$, are below $1/100$. The ordinary capacity gives $beta>T/0.76$, and the cruder bound $E<=2s dot 2^(2(q-beta))$ gives $E/H_w<2s dot 2^(s+4-(2T)/0.76)<1/(64s)$. All these bounds decrease even after multiplication by $s$, so it is enough to check $s=32$.

 Thus $(beta E)/H_w<=(s+2)/(24s)<0.05$ and $beta>P-0.05$. If moreover $P>=T+1/2$, repeat the first estimate with $q-beta<q-P+0.05$. For $q=w$ it becomes $2^(4.1-s/2)+2s dot 2^(3.1-(2s)/3)<1/(64s)$. So for $P>=(3(s-2))/4$ we have
 $ E<=eta H_w, quad eta=1/(64s), quad beta eta<0.02. $
 So a large family gives #link(<large-family>)[concentration].

 *Two ways to lose a quarter.* For $P>=(3(s-2))/4$ the ordinary words and the slots respectively give
 $ P<0.02+cases(beta & q=w, (3beta)/4 & q=w+1), quad beta<=cases(q & "single bits only", (3q)/4 & "extra direction"). $

 With independent groups and single-bit directions, use @splitgraph with any group above half as base. The full counts are
 $ H_q+sum_l 2^(t_l), quad 2^n (1+sum_i 2^(-d_i)), $
 where $t_l,d_i$ now count missing neighbours across the partition at clique vertex $l$ and stable vertex $i$. Indeed a stable set uses at most one clique vertex and conversely. If $t$ stable vertices miss neighbours, then $P<q-t/2+0.02$ since $E<=eta H_q$.

#proof(of: [@near-table])[
 Since $P>=(5s)/6>(3(s+2))/4+0.02$, #link(<large-family>)[concentration] and the two bounds above exclude both losses. Hence $q=w<=s$ and we have the split representation. Put $e=sum_l 2^(t_l)/H_q$. Then $a<=(1+e)H_q$ and $beta<=q-t/2$, so
 $ P<=beta(1+e)<=q-t/2+beta e. $
 This part of the argument holds for every $s>=32$. The deficit estimate follows from $beta e<=2^(-s slash 2)$, which we now prove for $s!=33$.

 *The size of $e$.* Nothing is needed at $n=0$. Otherwise $n<=s-6$. We have $E<=eta H_q$ by @near-cut. For $k>0$ combine the size test with $a<=(1+eta)H_q$ to get $(s+1)2^(n-s)<1+eta$. For $k=0$ use $n=s-q<=s/6+0.02$. Order the clique vertices so that $t_1>=t_2>=dots.c$. As $1-2^(-d)=sum_(j<=d) 2^(-j)$, a stable vertex pays at least $2^(-j)$ for each missing neighbour $j$. Hence
 $ sum_j 2^(-j)t_j<=sum_i (1-2^(-d_i))<=q-beta<q-(5s)/6+0.02. $
 Put $z_j=t_j+s-q$ and $z=z_1$. As $s-q>=0$ and the weights sum to less than one, $sum_j 2^(-j)z_j<=s/6+0.02$ and $beta<=q-t_1/2<=s-z/2$. The first inequality gives $0<=z<=s/3+0.04$ and, since $z_i>=z_j>=0$ for $i<=j$,
 $ z_j<=m_j=min(z, floor((s/3+0.04-z)/(1-2^(1-j)))) quad (j>=2). $
 As $n<=s-6$, we get $2^s beta e<=G_s (z)$ with
 $ G_s (z)=(2s-z)(2^z+sum_(j=2)^(s-6) 2^(m_j)). $
 It remains to see that $G_s (z)<2^(s slash 2)$ for all integers $0<=z<=s/3$.

 *Finite check.* The proof uses the following integer computation for six values of $s$. Each maximum occurs at $z=floor(s/3)$.
 #align(center, tbl(7,
  [$s$],[32],[34],[35],[36],[37],[39],
  [$max_z G_s (z)$],[56700],[118275],[122543],[247500],[255812],[534560],
  [$floor(2^(s slash 2))$],[65536],[131072],[185363],[262144],[370727],[741455],
 ))
 *All larger $s$.* Replace $(s,z)$ by $(s+6,z+2)$. The quotient defining $m_j$ is unchanged, so each $m_j$ grows by at most two. The six new terms are no larger than the others, and $2s-z$ grows by a factor at most $1+6/s<6/5$. Thus $G$ grows by a factor below $4 dot (31/25) dot (6/5)<8$, while $2^(s slash 2)$ grows by exactly eight. The values $z=0,1$ are clear from $G_s (z)<=4s^2$. The six columns therefore cover $s=32$ and all $s>=34$.

 *The common subtable.* Put $x=a/H_q$ and $y=beta/q$. Then $x<=1+e$, $y<=1$ and $q x y=P>=(1-epsilon)q$. Discard the exceptional rows, at most $e H_q$, and assign distinct slots in each group of $M(q,n)$ even if columns now agree. The fraction discarded is at most $e/x<=2e$. The model fractions retained are at least $(x-e)/(1+e)$, since $n<=e H_q$, and $y>=(1-epsilon)/(1+e)$. Both are at least $1-epsilon-2e$. As $beta>2$ we have $2e<=2^(-s slash 2)$.
]

*The exception at $33$.* Let $s=33$, $k=1$ and take the split graph with one clique vertex, $32$ stable vertices and eleven missing edges. Its table has $a=2^32+2^11$, $b=55$ and rank $34$. The size test asks for more than $34$, and
$ P=55/2 (1+2^(-21))>5/6 dot 33(1+2^(-32)). $
So the hypothesis holds with $epsilon=1/6$. The deficit estimate would require
$ q-t/2>=P-2^(-33 slash 2)>55/2, $
because $55 dot 2^(-22)>2^(-33 slash 2)$. This forces $q>=28$, $t<=2(q-28)$ and $n=34-q<=6$. A split graph with these parameters has at most $33 dot 2^6$ cliques, so our rows would have to index stable sets. There are at most $2^32+2^10$ of those at $q=33$, and at most $2^31+6 dot 2^8$ below. Both numbers are less than $a$, so no embedding satisfies the estimate.

#proof(of: [@near-obstruction])[
 At or above the stated value $P>s-1/2$ excludes both losses in @near-cut. There $P<q-t/2+0.02$ with $q<=s$ forces $q=s$ and $t<=1$. For $t=0$ the split table is $M(s,k)$. For $t=1$ let $z$ be the number of missing neighbours of the one affected vertex. The full dimensions are
 $ H_s+k+z, quad (s-1+2^(-z)) 2^k. $
 For $z>=2$ their product is strictly below the bound since $k<s$ and $H_s/4>2s^2$. At $z=1$ equality requires every row and column. The graph table is complete by @splitgraph, so cannot embed in a strictly larger table of the same rank. The width still exceeds the threshold and the other side has increased by one.
]

*Sharpness.* Removing $t$ edges at one vertex of the $k$-clique gives sizes $H_s+k-1+2^t$ and $(s-t/2)2^k$. For $k=1$ and $t<=s/100$ it costs $t/2$ in normalized product up to an exponentially small error. For fixed $k$ the tables $M(q,r-q)$ with $s-q<=s/200$ cost $s-q$ to the same accuracy. Dropping a small fraction of the ordinary words of $M(s,1)$ and keeping a basis attains the missing fraction of model rows in @near-table to first order.

== Choosing the cheaper of two projections <near-iteration>

#proof(of: [#link(<large-family>)[concentration]])[
 By @near-cut it is enough to find a large family. We lower the rank, find one there and lift it back. Apart from one density bound that holds for every $s$, the numerical comparisons are tightest at $s=32$.

 *Two subsets.* Choose $A$ rows and $B$ columns, of ranks $g$ and $h$ in the whole table, and put $J=g+h-r$. Then
 $ (A B)/H_r<=max(1,J). $
 Indeed the common block has rank $l>=max(1,J)$. Chosen rows agreeing on it up to sign are determined by $g-l$ further columns, so there are at most $2^(g-l)$ of them. The same holds for columns with $2^(h-l)$. By level zero $A B<=l H_l 2^(g+h-2l)=l 2^(J-l)H_r$, and $l 2^(-l)$ does not increase over positive integers.

 *One projection.* Let $P>=T$ and $a,b>=r+3$. Choose two columns closest up to sign. Keep their $a_0$ agreement rows and discard their $a_1$ disagreements. Let $x$ restriction types lift twice and $y$ once, and let $p$ be the rank of the half-sums of the doubles. By @lifts
 $ c=x+y, quad b=2x+y, quad x<=H_p, quad a_1<=H_(r-p). $
 Put $P'=(a_0 c)/H_(r-1)$, $theta=a_1/a$, $tau=y/b$ and $D=P-P'$. By @split
 $ D<=(2x a_1)/H_r=P theta(1-tau)<=1, quad D<=b 2^(-p). $
 Both sizes are at least half the old ones, so the size test passes to level $k-1$. The projected rank is $r-1$. Otherwise $P'<s/2$ by level zero for $k<=1$, and by level $k-1$ at rank $r-2$ with $s-1$ in place of $s$ for $k>=2$, contradicting $P'>=P-1$.

 So the half-differences of the doubles span the line of vectors in the column space vanishing on the agreement rows. The half-sums vanish on the other rows. Hence the $2x$ paired columns have rank $p+1$.

 If $D>0$, then $x>=2$ by @closest and $theta<=1/3$ by @paired. Thus $tau<theta/(1-theta)<=1/2$ and
 $ P tau<P theta(1+tau)<=(1+tau)/(1-tau)<=1+4tau, quad tau<1/(P-4). $

 *Both projections.* Do the same with rows, writing $D_ast,p_ast,tau_ast$. If both losses are positive, apply the bound for two subsets to the paired rows and paired columns. With $J=p+p_ast+2-r$ we get
 $ max(1,J)>=P(1-tau)(1-tau_ast)>P-(2P)/(P-4)>=P-3, $
 since $P>=T>=22$. Hence $J>P-3$ and
 $ D D_ast<=a b 2^(-p-p_ast)=P 2^(1-J)<P 2^(4-P)<=T 2^(4-T). $
 So one of the two projections always loses at most $sqrt(T 2^(4-T))$.

 *Descent.* Start with rank $r$, $s<=r<=2s-2$, and $P>=T+1/2$. Project at each step in the cheaper direction, until the rank is $s-4$ or one size is at most $r+2$. This takes at most $s+2$ steps. The total loss is below $1/2$ since $(s+2)sqrt(T 2^(4-T))<0.32$ at $s=32$ and then decreases. Hence $P>=T$ throughout.

 *The last table has a large family.* Let $a>=b$. If $b<=r+2$, the test gives $r<=s+1$. Take all rows, so that $w=r$, $beta=b>=P$ and $a/H_r>=T/(s+3)>5/8$.

 Otherwise $r=s-4$ and $P>=T>(3(r+1))/4$. By @splitgraph the table lies in a split graph table with $q+n=r$, $n>=1$ and $(3(q+1))/4<beta<=q$. This clears level $n$, so $n<=q-2$ and $T<=q(1+n/H_q)<q+1$. Hence $q>(3s)/4-3$ and $n<s/4-1$. At most $2(q-beta)<(q-3)/2$ stable vertices miss neighbours. So at most $n 2^((q-3)/2)$ rows use a clique vertex, and they contribute at most $q n 2^(-(q+1)/2)<0.08$ to $P$. For the other rows $beta>T-0.08$, and their density exceeds $(T-0.08)/(s-5)>3/4$, so they have rank $q$.

 *Lifting.* Suppose the projection of size $a_0 times c$ and rank $r-1$ has a large family. By @near-cut let $w<=s+1$ be its rank, $q<=s+2$ the number of groups and $u<=H_w/(24s)$ the number of exceptional types. The ordinary side may be the rows or the columns.

 *Ordinary rows.* The family keeps its rank and its types. Each restriction has at most $2^(r-w)$ extensions, so $beta=b/2^(r-w)<=q$. We need only $beta>T-1/4$. In the last two cases a _group_ consists of the original columns that agree up to sign on the ordinary rows. There are at most $q$ of these groups.

 _Case 1, $c=q$._ Here $c/2^(r-1-w)>T-1/4>q/2$ gives $w=r-1$ and $beta=b/2$. If $r>=s+2$, the test gives $beta>s+1$. If $r<=s+1$, the few-column bound reads $P<=(b/2)(1+2^(r-b))$. From $b>=r+3$ it gives $b>=(16T)/9>r+6$, and then $b>=(256T)/129>r+0.48s-5$. Thus $P-beta<=(s+2)2^(5-0.48s)<0.03$.

 _Case 2, $c>q$ and some group has three original columns._ Orient them to agree on the ordinary rows. By minimality their mutual distances sum to at least $3a_1$. They sum to at most $2(u+a_1)$, so $a_1<=2u$. Then $a<=H_w+3u$ and $beta>=P-(3u beta)/H_w>T-0.15$.

 _Case 3, $c>q$ and every group has at most two original columns._ Then $c<=b<=2q$. If $w=r-1$, each group would have just one slot in the projection, so $c<=q$. Hence $w<=r-2$, and $c/2^(r-1-w)>T-1/4>q/2$ gives $w=r-2$ and $c>2T-1/2$. Since $c-q>s/2-7$, at least six groups contain two projected types. Two original columns in such a group agree on the ordinary rows after orientation and have distance at least $a_1$, so they agree on at most $u$ discarded rows. Outside $6u$ discarded rows all six sums vanish. On the ordinary rows these sums are twice six group vectors, of rank at least five. The remaining discarded rows thus have rank at most $r-5=w-3$ and number at most $H_w/8$. Hence
 $ P=(a b)/(4H_w)<=(9/8+7/(24s))(s+2)/2<T, $
 a contradiction.

 *Ordinary columns.* Take all their lifts, of rank at most $W=w+1$ since restriction kills one dimension. At most $2u$ columns are left out. Each of the $q$ groups of agreement rows has at most $L=2^(r-W)$ members. Put $beta=a/L$. Read the ordinary columns in both orientations as words on $w$ independent groups, and vary two coordinates outside the possible relation. By density some square contains three of the words, projectively distinct since other coordinates are fixed. Lift them arbitrarily. On the agreement rows they differ only in two groups. Each row contributes at most two to the sum of the three distances, so $3a_1<=4L+2a_1$ and $beta<=q+4<=s+6$.

 Now pair the words along one of these coordinates. If no pair had more than two lifts in all, there would be at most $H_w$ lifts up to sign, and $P<=(1/2+1/(24s))(s+6)<T$. So some pair has three lifts. On the agreement rows they differ only in one group, whence $3a_1<=2L+2a_1$ and $beta<=q+2$. At $w=s+1$ the test would give $beta>2(s+1)$. Thus $w<=s$ and $beta<=s+3$. The columns left out contribute at most $(u beta)/H_w<0.05$ to $P$. The lifts therefore have density above $(T-0.05)/(s+3)>5/8$, hence rank $W$, and $beta>T-0.05$. They form a large family.
]

*What can occur at three quarters or above?* For $j=3,4$ and $n>=j-1$ define a table $N_j (s,n)$. The columns are
$ (e_i,z), quad 1<=i<=s, quad z in {plus.minus 1}^(n+1), quad
 sum_(a=1)^j z_a=cases(1 & "if" j=3, 0 & "if" j=4). $
The rows read all sign words on the $s$ groups up to sign and the $n+1$ coordinates of $z$. In rank $s+n$ the sizes are $H_s+n+1$ and $(3s 2^n)/4$. Indeed dropping the last of the $j$ constrained bits leaves three quarters of each cube, and the other bits together with the words have full rank.

#named[The sharp obstruction at higher levels.][
 Suppose $s>=32$ and $P>=(3s)/4$, retaining the size test if $k>=1$. Either the table embeds in the full table of a split graph on $r-1$ vertices with at most $s-1$ in its stable part, or it embeds in one of the $N_j (s,k)$ defined above. For $k>=2$ the maximum product among tables that do not embed in any split graph table of rank $r$ is
 $ 3s 2^(k-2) (H_s+k+1) $
 whenever the example passes the test. Only the full tables $N_3 (s,k)$ and, for $k>=3$, $N_4 (s,k)$ attain it. Eligibility of $M(s,k)$ suffices. For $k=0,1$ the sharp bound is @nonsplit, whose example in rank $s+1$ clears the level-one test.
] <higher-split>

#proof[
 Apply #link(<large-family>)[concentration]. Both losses in @near-cut together give $P<(9(s+2))/16+0.02$. With neither, @splitgraph applies directly.

 *A relation.* Here $beta>s-0.03$. Even $q-beta<1.03$, since at $q=s+2$ the size test gives $beta>s+1$. A group fixing a bit costs at least $1/2$, so at least two of the four dependent groups fix none. Their shifts vanish on every exceptional row. Fill both groups.

 *Absorbing the relation.* Put them first and orient the four as $e_1,-e_2,-e_3,e_4$. Both pairs have the same difference $e_1+e_2=-e_3-e_4$. Their midpoints, half this difference and the other directions form a basis. The half-difference gives an extra bit, taking values $plus.minus 1$ on the two pairs and zero elsewhere. Replace each fixed zero by one, subtracting its coefficient from that group's shift. The first merged group is full in all $n+1$ bits. Thus @cube and @splitgraph apply with $q-2<=s$ independent groups.

 *An extra direction.* Here $(3s)/4-0.02<beta<=(3q)/4$ and $q<=s$, forcing $q=s$ and $n=k$. The total shortfall from three quarters is less than $0.02$, so each group is over five eighths full. By @near-cut the extra row uses three signed terms on each. The bit coefficients are common, so either two bits occur with shift $plus.minus 1$ everywhere, or three with zero shift. Orient each group for positive shift when present. Reversing bits if needed and including the extra row as a bit gives $N_3 (q,n)$ or $N_4 (q,n)$ as a completion.

 *Sharpness.* Each example is complete. A new column must read one group up to sign on the full ordinary words by @cube, and every admissible bit choice occurs. The $k+1$ exceptional directions with their unique shifts exhaust the allowance of @near-cut. The last constrained bit uses at least two others. The width clears the test since $(3s)/4>(s+1)/2$, and the other count exceeds the model’s by one.

 Suppose a full $N_j (s,k)$ embeds in the table of a split graph on $r-1$ vertices. Both ranks are $r$, so completeness forces the embedding to use every row and column. Complement if needed to put cliques on the columns. Maximize the stable part size $m-1$ over split partitions. Since $b<=m 2^(r-m)$ the size test gives $m<=s$. If $m<s$, each clique vertex $l$ has a stable neighbour, since otherwise it could join the stable part. Thus $t_l<=m-2$ and the distance up to sign from the empty clique column to the singleton $l$ is $2^(t_l)<H_s/2$. Different groups are separated by at least $H_s/2$ ordinary words. Thus the two columns lie in one group and differ up to sign on at most the $k+1$ exceptional rows. This gives at most $H_m+2s(k+1)<H_s$ rows by the split counts. At $m=s$ the excess $k+1$ above $H_s$ requires just one missing edge, giving width $(s-1/2)2^k$, too large.

 The groups are recoverable by these distances. Orient each for majority agreement. The rows varying within a group are exactly the exceptional ones. They are independent in $N_3$ (the three constrained patterns form the invertible matrix $J-2I$) and dependent in $N_4$ (four rows sum to zero). Transposition cannot identify them. Equal sizes require $2^(k-2)$ to divide $k+1$ since $k<s$, impossible from $k=4$ on, and at $k=3$ the sizes differ directly.
]

== The constant test of a polytope <near-pivot>

Use the $q$ groups of @near-cut, with $r=w+n$. When $w=q-1$ call the four indices in the relation _dependent_. Then $sum_(i=1)^4 alpha_i=0$. Assume first every exceptional row uses a single bit. Its shift vanishes wherever that bit varies and has at most two choices elsewhere. At most $n 2^t$ rows are exceptional, where $t<=2(q-beta)$ counts groups fixing any bit. For a subtable of a split graph take unavailable bits positive. Rank ensures all groups occur and restriction can raise $t$.

Augment the facet table as in @polytopes with the constant test $p=1$, giving sizes $v,u_0+1$ and rank $r=d+1$, where $u_0$ counts directions. Orient vertices positively on $p$, whether they are rows or columns. The rank is now the dimension of the affine functions, one above the dimension of the polytope. If vertices are rows, $p$ occupies one of the $2^n$ slots of its group. If vertices are columns, $p$ is itself an ordinary or exceptional row. By uniqueness of spanning factorizations they realize the polytope in $p=1$ up to affine equivalence.

*Which points occur?* Every point in the slice taking sign values on all tests is a vertex. It satisfies every facet inequality and cannot lie strictly between two points of the polytope since the tests span and are bounded by one in absolute value. A point of the slice annihilating the other tests is a centre since reflection negates their values.

*Which tests count twice?* A test $g$ other than $p$ is _paired_ when both levels are facets. Each level $g=plus.minus p$ needs rank $r-1$, ruling out any further independent equation.

#lemma(number: "F.2", name: "position of the constant")[
 Assume $q>=9$ and single-bit exceptional directions.
 + If vertices are rows and $p$ belongs to group $i$, then the polytope is centrally symmetric, or $i$ is a dependent group with just one column, or at most $(1+t/2)2^n$ tests are paired.
 + If vertices are columns and there is no centre, no ordinary test is paired in the independent case. With the dependence at most two thirds of the possible ordinary words up to sign occur as paired tests.
] <constant-position>

#proof[
 *Vertices on rows.* A singleton independent group gives a centre $alpha=e_i,lambda=0$. Otherwise, apart from the stated exception, some bit $l$ varies in group $i$. The coefficient $lambda_l$ has the same orientation on every vertex using it, fixed by $p$. Thus in any other group where $l$ varies, each test is constant on these vertices. Its other level lies in $lambda_l=0$, precluding a facet since the test, $p$ and $lambda_l$ are independent even with the relation. This leaves at most $2^n$ tests at $i$ and $2^(n-1)$ per group fixing $l$.

 *Vertices on columns.* If $p$ is ordinary, every ordinary test is constant within oriented groups. One level misses at least two of the five or more independent groups, costing two dimensions. This also holds with an extra direction.

 If $p$ uses bit $l$, an ordinary test $g$ is constant on each group fixing $l$. A level missing an independent group or two dependent groups loses at least one dimension since the only possible relation uses all four dependent groups. The level equation $g=plus.minus p$ still costs one dimension since it has a nonzero $l$-coefficient on the space of the remaining groups and bits.

 Thus a single independent group fixing $l$ excludes all ordinary paired tests. If two dependent groups fix it, two of the six balanced assignments agree there before orientation and four disagree. Either way at least a third agree after orientation and are excluded. Otherwise $l$ varies everywhere with at most one dependent exception. The relation forces all shifts of bit $l$ to vanish. Only $p$ uses that bit by reducedness, so its signed coordinate unit is a centre.
]

*Dependent singleton.* Suppose vertices are rows and $p$ alone occupies group one of the four. Then
$ f/(2 dot 2^n)<=q-1-3/2. $
Indeed if group four fixes no bit, no test in group two can be paired. Project its positive level to the four dependent shifts and the $n$ bit coefficients. A facet requires rank $n+2$ there since the kernel has dimension $q-4$. Ordinary vertices give just $(1,1,-1,-1)$ with zero coefficients.

 For an exceptional vertex with coefficient $delta=plus.minus 1$ at bit $l$, let $u,v,w'$ be that bit on $p$, the test and any fixed column of group three. The first two shifts are $1-delta u,1-delta v$ and the fourth zero. Thus the third column reads
 $ -2+delta(u+v+w') in {plus.minus 1}. $
 Thus $delta(u+v+w') in {1,3}$, fixing $delta$ by majority and hence all four shifts. Together with the ordinary vector these give at most $n+1$ vectors, too few.

 Among the other three groups, one fixing a bit contributes at most $1/2$ even with every test paired. One fixing no bit contributes at most $1/2$ unless both others fix a bit, in which case their tests are unpaired and contribute at most $1/4$ each. Thus the three contribute at most $3/2$ in total. Group one contributes nothing.

*One extra direction.* For independent groups with the extra direction of @near-cut, every group occupies at most three quarters of its slots. Suppose vertices are rows and $p$ is in group $i$. A singleton there gives a centre. Otherwise we claim at most half the slots are paired in every other group.

 Consider such a group above half. Each direction varying at $i$ has fixed orientation at $p$ and unique shift here. If two such directions agree on a test, its other level misses both, leaving at most $n-1$ directions. This costs a dimension. The level equation costs another since it relates two independent group coordinates even when all bit coefficients vanish. Disagreement requires the two affine evaluations to sum to zero, a nontrivial equation since the directions differ up to sign. It allows at most half the slots. Two directions suffice whenever two bits vary at $i$, or the only varying bit occurs in the extra direction. Otherwise missing that bit alone costs a dimension, again precluding pairing.

=== The sharp threshold at positive levels <positive-threshold>

Put $W=(v f)/2^(d+1)$. Write $D_j$ for the $j$-cube, with $D_0$ a point, $C_s$ for the $s$-cross-polytope and $Delta_2$ for a triangle. There are two ways to get the first examples without central symmetry. One uses a triangle as a factor. The other uses
$ B_s="conv"{(e_i,1),(e_i,-1),(-e_i,-1):1<=i<=s}. $

#named[Positive levels.][
 Let a two-level $d$-polytope satisfy $min(v,f)>(s+1)2^l$ for an integer $l>=1$ with $s=d-l>=32$. If the polytope lacks central symmetry, then
 $ v f <= 3s 2^(l-1) (2H_s+2l-1). $
 Equality requires $B_s times D_(l-1)$ or, when $l>=2$, $C_s times Delta_2 times D_(l-2)$ up to affine equivalence. Each attains the bound under the size test exactly when the model of @thmC is eligible.

 At or above this product every centrally symmetric example is affinely equivalent to the Hansen polytope of a split graph or has table $N_j (s,l)$ on antipodal pairs, up to signs, permutations and transposition. These exceptions occur for $j=3,4$ with $j<=l+1$. Each gives product $3s 2^l (H_s+l+1)$ in both orientations when eligible.
] <positive-central>

Both noncentral examples come from the suspension construction of Fiorini, Fisikopoulos and Macchia #cited("FFM")[#link(ffm+"#page=3")[p.~287] and #link(ffm+"#page=9")[Proposition~11]]. Take $Q=C_s times D_(l-1)$ and form the convex hull of $Q times {0}$ and $R times {1}$ for a facet $R$ of $Q$. Taking the facet $sum_i x_i=1$ of $C_s$ gives $B_s times D_(l-1)$ after rescaling the height. For $l>=2$ a facet from the cube gives $C_s times Delta_2 times D_(l-2)$. Since $Q$ is sequentially Hanner, Proposition~11 shows that both polytopes are two-level. We count their vertices and facets in @triangle-product.

We prove the bound and the converse with @central-bound in @triangle-product.

#block(breakable: false)[
#corollary(number: "F.3", name: "near equality for polytopes")[
 Let a two-level $d$-polytope pass the test of @thmC with $s=d-l>=32$. Suppose
 $ v f >= 5/6 dot 4s(H_s+l)2^l. $
 Then the polytope is centrally symmetric and affinely equivalent to the Hansen polytope of a split graph. For $s!=33$ the conclusion of @near-table applies to its full table of antipodal pairs with $k=l$ and $P=(v f)/2^(d+1)$. In particular for $l>=1$ the largest possible product outside the equality list is at most
 $ 4(s-1/2)2^l (H_s+l+1), $
 attained just by the graph in @near-obstruction and its polar when eligible.
] <near-poly>
]

#proof[
 At positive levels #link(<positive-central>)[the preceding bound] applies and even its exceptional centrally symmetric products are smaller. At level zero use @central-bound. For $s!=33$ the complete sign table on antipodal pairs now satisfies @near-table. By completeness, embedding in $M(s,l)$ means equality. The proposed bound is above the relative cutoff, so @near-obstruction gives the graph. Transposition gives its polar by #cited("FHSZ")[#link(fhsz+"#page=2")[Lemma~2.4]].
]

== A sharp product threshold for central symmetry <central-threshold>

Here the smaller count is unrestricted.

#theorem(number: "G")[
 For $d>=32$ a two-level $d$-polytope with
 $ v f >= 3(2d-1)2^(d-2) $
 is either affinely equivalent to a triangle times a $(d-2)$-cube, with equality, or is a Hansen polytope of a split graph up to affine equivalence. In the second case its number of nonempty faces is $3^d+16j$ for an integer $j>=0$, with $j=0$ just in the sequentially Hanner case.
] <central-bound>

Thus the displayed number is the exact maximum among two-level polytopes without central symmetry. The face count once we know the graph is due to Freij et al. #cited("FHSZ")[#link(fhsz+"#page=8")[Corollary~4.8]], using their #link(fhsz+"#page=3")[Theorem~3.3 and its proof] for the threshold graphs. The triangle product has only $7 dot 3^(d-2)$ nonempty faces.

For Hansen polytopes of nonempty cographs, Parker #cited("ParkH")[lines 34–49] gives the lower bound $3^d$ with equality exactly for threshold graphs. Grenfell #cited("Gren")[#link("https://hexagonmath.org/pdf/2612.10266v1#page=1")[Theorems~1–2]] proves the bound for Hansen polytopes of arbitrary independence systems. Equality requires the stable sets of a threshold graph. In dimension at least five the smallest positive excess is 16. His classification of that case includes the example in @nonhanner-bound.

*Suspensions in every dimension.* For $d>=2$ take the suspension of Fiorini, Fisikopoulos and Macchia over a nonempty proper face of a sequentially Hanner base with $V$ vertices and $F$ facets. The top lies in a facet and so has at most $V/2$ vertices, by central symmetry and two levels. Every lateral facet meets the base in a facet, and each base facet has just one lateral extension. Indeed, for a base $Q$ and a face $R$ write $Q_y,R_y$ for the faces where $y$ is largest. A nonzero $y$ gives a lateral facet exactly when the directions of $Q_y$ and $R_y$ together span a hyperplane. By induction on the two Hanner steps $Q_y$ is then a facet. For a prism treat the two factors separately. For a bipyramid use the central symmetry of the smaller base and that its facet normals take only two opposite values on its vertices. Thus $v<=(3V)/2$, $f=F+1$, and by #cited("KW")[#link(kw+"#page=2")[Theorem~2]]
$ v f<=3/2 (V F+V)<=3/2 ((d-1)2^d+2^(d-1))=3(2d-1)2^(d-2). $
Equality requires a cube as base by @previous and a facet as the top, giving a triangle times a cube. By #cited("FFM")[#link(ffm+"#page=9")[Proposition~11] and #link(ffm+"#page=10")[Proposition~12]] this covers every two-level polytope without central symmetry that has a cube as a facet.

== The two shapes at level zero <three-cuts>

Put $J_r=(3/4)(r-3/2)$. For the augmented table of rank $r=d+1$ the hypothesis of @central-bound gives $P>=J_r$. The classification by one large family leaves very few slots unaccounted for in the dependent case.

#lemma(number: "G.1")[
 Let $r>=32$, $a>=b$, and $P=(a b)/H_r>=J_r$ for a reduced sign table of rank $r$. In the orientation shown it admits the coordinates of @near-pivot in one of the following forms.
 + The groups are independent, $q+n=r$, $q>=0.68r$, $t<=q/2+2$, and the table embeds in a split graph with $q-1$ stable vertices and $n$ clique vertices.
 + There is one four-term dependence, $q+n=r+1$, and $n=0,1,2$. The numbers of vacant slots $q 2^n-b$ are at most $0,3,2$ respectively.
] <quarter-cut>

#proof[
 Use #link(<large-family>)[concentration] with $s=r$. For independent groups $w=q>=beta>J_r-0.02$. With the dependence $beta>r-1.53$ by @near-cut and $w=q-1$. In both cases $w>=0.70r$. The ordinary rows alone outnumber the at most $q 2^(r-w)$ columns, since $(5H_w)/8>(r+1)2^(0.30r)$. This fixes the orientation.

 For independent groups $beta>(3q)/4$ if $n>=2$, excluding an extra direction by @near-cut. For $n<=1$ only single bits are possible. Thus @splitgraph gives the embedding. Also $t<=2(q-beta)<=q/2+2$ if $n>=1$, and $t=0$ otherwise.

 With the dependence @near-cut gives $beta>r-3/2-0.03$. Thus the slot deficit satisfies
 $ 0<=q 2^n-b=(q-beta)2^n<(5/2-n+0.03)2^n. $
 Hence $n<=2$. At $n=0$ every group occurs and has only one slot. For $n=1,2$ the strict bounds are $3.06$ and $2.12$, giving at most three and two vacancies. In particular at least one group is full.
]

#block(breakable: false)[
#corollary(number: "G.2", name: "sharp split completion")[
 For $r>=32$, among reduced sign tables of rank $r$ that do not embed in a split graph table of the same rank, the maximum product is
 $ (2r-3)(3 dot 2^(r-4)+3). $
 The only extremizer is the table of a star with $r-4$ leaves together with a disjoint edge, up to signs, permutations and transposition. At $P>=J_r$ the tables without a split completion are exactly those obtained from this example by dropping at most three rows indexed by stable sets avoiding the star centre.
] <nonsplit>
]

#proof[
 Two full groups among the four dependent ones suffice to #link(<higher-split>)[absorb the relation]. By @quarter-cut the only remaining case is $n=1$ with three dependent singletons and every other group full. For exceptional rows orient the bit coefficient positively. The shift on a singleton of sign $u$ is zero or $-2u$. If all three signs agree the relation forces zero shifts, so fill all slots. They remain distinct up to sign since the rows span.

 Otherwise arrange singleton signs $-,-,+$ by reversing the bit if needed. The shifts sum to zero, so the possible exceptional rows have their unique positive singleton in each of the three positions. Together with all $3 dot 2^(r-4)$ ordinary words they give precisely the graph in the statement.

 Indeed write $c$ for the centre, $i,j$ for the edge endpoints. On stable sets avoiding $c$, the empty clique and each leaf merge with their extensions by $c$. Reverse the two singleton cliques of $i,j$. Their restrictions now sum to zero with those of the empty clique and the edge. Choosing any leaves and at most one endpoint gives all ordinary words. The centre alone supplies the bit with singleton signs $-,-,+$. The three stable sets containing $c$ exhaust the exceptional rows by distinctness.

 Since $J_r H_r=(2r-3)3 dot 2^(r-4)$, at width $2r-3$ at most three rows are missing. If any exceptional row is missing, the remaining ones (nonempty by rank) agree on a singleton. Use one such row as bit coordinate. Adding the opposite slot there preserves ordinary signs and reverses exceptional ones, giving two full groups among the four.

 The full graph table is complete by @splitgraph. No split graph has its counts, allowing complementation. A connected graph already has at least $2r-2$ cliques by counting up to edges. A disconnected split graph has an isolated vertex and hence an even stable set count.

 Even after deleting three or fewer ordinary rows, each choice on the edge leaves over three quarters of the leaf cube. These rows still span each original affine hull, preserving rank and distinctions. By @cube any new sign column would extend to the full graph table, impossible by completeness. A complete extension could only add rows, necessarily restoring that graph table. Thus no split completion exists.
]

Some lower limit on $r$ is needed here. At $r=11$ two disjoint edges with six isolated vertices give the product $13 dot 576=7488$, above $7353$. In a split graph on ten vertices with $13$ cliques the two edges meet, which leaves $640$ stable sets. By completeness an embedding of a full graph table at equal rank would use every row and column.

== The exceptional polytopes at every level <triangle-product>

#proof(of: [#link(<positive-central>)[the positive-level assertion] and @central-bound])[
 Put $s=d-l$, taking $l=0$ for @central-bound. At or above the respective products
 $ W=(v f)/2^(d+1)>=(3sigma)/4, quad sigma=cases(s-1/2 & l=0, s & l>=1). $

 *With a centre.* The rank-$d$ sign table on antipodal pairs has sizes $v/2,f/2$ and normalized product $W$. It is complete. A new sign point lies in every facet slab with active normals spanning, hence is already a vertex. Use polarity for new tests. Thus @nonsplit at level zero (its bound is strictly smaller), or #link(<higher-split>)[the higher-level bound] otherwise, gives a full split table or one of the full $N_j (s,l)$.

 Split graphs are perfect. In any induced subgraph colour the clique first and give each remaining vertex a missing neighbour's colour, using one new colour if some see the entire clique. Hence by #cited("FHSZ")[#link(fhsz+"#page=2")[Lemma~2.4]] and uniqueness of spanning factorization we get the Hansen polytope. Transposition gives its polar and can be absorbed by complementing the graph.

 For $N_j (s,l)$ cut $C_s times D_(l+1)$ by $sum_(a<=j) z_a=sum_i x_i$ for $j=3$, by $sum_(a<=j) z_a=0$ for $j=4$. No edge crosses strictly since the difference changes by at most two between even integers. Thus the section has exactly the prescribed columns and their negatives as vertices. Each facet meets the plane in its relative interior. On a facet of $C_s$ distribute the required sum equally over the constrained bits. On a cube facet use $x=0$ and distribute the adjustment over the other constrained bits. Thus its tests give exactly the prescribed rows. Polarity realizes the transpose.

 *Without a centre.* The constant test of @near-pivot gives rank $r=d+1$ and
 $ P=v(u_0+1)/2^d>=W, quad W=(v f)/2^(d+1). $
 For $l=0$ we have $P>=J_r$ and apply @quarter-cut. For $l>=1$ apply #link(<large-family>)[concentration] at level $l-1$ with parameter $s+2$. Indeed
 $ min(v,u_0+1)>=min(v,f)/2>(s+1)2^(l-1)>(s+3)2^(l-2), $
 and $P>=(3s)/4$ is exactly the cutoff $(3((s+2)-2))/4$. Thus $q<=s+4$, $E<=eta H_w$ with $eta<=1/(64s)$ and $beta>(3sigma)/4-0.02$. A relation forces $beta>sigma-0.03>(3q)/4$ by @near-cut, excluding an extra direction.

 *Counting paired tests.* Add one facet per paired test to the $u_0$ directions. We show
 $ W<=(5/8+eta)(q+1)<(3sigma)/4 $
 unless $p$ is a dependent singleton column or, in the presence of an extra direction, an exceptional row.

 With vertices on columns, $beta=v/2^n$ and $W=beta f/(2H_w)$. By @constant-position single bits allow no ordinary pairs in the independent case, at most $H_w/2$ out of $(3H_w)/4$ with the relation. Its proof excludes ordinary pairs for ordinary $p$ even with an extra direction. Hence $f/2<=(5H_w)/8+E$ in these cases.

 With vertices on rows, $beta=(u_0+1)/2^n$. Put $L=f/(2 dot 2^n)$, so $W=(v/H_w)L<=(1+eta)L$. Unless $p$ is a dependent singleton, single bits give $2L<=beta+1+t/2<=q+1$ by @constant-position. An extra direction gives $2L<=(3q)/4+1+q/2$ by the pairing bound in @near-pivot. This proves the displayed estimate.

 *Dependent singleton.* Now $sigma-0.03<L<=q-5/2$ by @near-pivot and $v/H_w<=3/4+eta$. For $l>=1$ this requires $q>=s+3$. Since $n=s+l+2-q$, the facet test gives $L>(s+1)2^(q-s-3)$, already too large at $q=s+3$ and doubling at each step. For $l=0$ we get $q>=s+2$, forcing $q=s+2$, $n=0$.

 Put $p$ first. By @near-pivot the vertices are all words with first sign one and first four signs summing to zero. Thus the polytope is a triangle times $D_(d-2)$, two-level with $3 dot 2^(d-2)$ vertices and $2d-1$ facets. Projection onto the triangle rules out a centre.

 *Extra direction with exceptional $p$.* Here the vertices are columns and $l>=1$ by @quarter-cut. Since $v<=(3q 2^n)/4$ and $n=s+l+1-q$, the vertex test gives $q<=s$. As $beta>(3s)/4-0.02$, #link(<higher-split>)[the extra direction argument] gives $q=s$ and a subtable of $N_j (s,l+1)$. A bit outside the relation gives a centre if chosen as $p$, since no other test uses it.

 Thus take $p=z_1$ by permutation. Every column of $N_j$ oriented on $p$ occurs by @near-pivot since it takes signs on all original tests. At $j=4$ exactly one of $z_2,z_3,z_4$ is positive independently of $plus.minus e_i$, giving $C_s times Delta_2 times D_(l-2)$. At $j=3$ write $x$ for the group coordinates and $y=z_2$. Then $z_3=sum_i x_i-1-y$ permits both signs of $y$ at $e_i$ and only $-1$ at $-e_i$, giving $B_s times D_(l-1)$. Indeed $B_s$ is described by
 $ sum_i abs(x_i)<=1, quad -1<=y<=sum_i x_i. $
 Both endpoints are affine over the cross-polytope. They give facets, as do all base inequalities except $-sum_i x_i<=1$, where the endpoints coincide throughout.

 Both slices are two-level with $3s 2^(l+1)/4$ vertices and $2H_s+2l-1$ facets. The three unpaired directions come from the triangle, or from $y,z_3,sum_i x_i$ in the second case. They rule out a centre. The counts give equality and pass the vertex test. The facet count is one below the even count of the standard model, so passes the same even threshold exactly when that model does. The exceptional rows distinguish the examples as in @near-iteration.
]

#corollary(number: "G.3", name: "excluding Hanner polytopes")[
 For $d>=32$ the maximum of $v f$ among two-level polytopes outside the sequentially Hanner class is
 $ (d-3)(2^(d+1)+64). $
 It is unchanged on excluding all Hanner polytopes. Up to affine equivalence and polarity the unique extremizer is the Hansen polytope from a $2$-clique and $d-3$ stable vertices with all cross edges except two disjoint ones. It has $3^d+16$ nonempty faces.
] <nonhanner-bound>

#proof[
 The claimed value is above the threshold of @central-bound. For a polytope reaching it use the complete table on antipodal pairs, of normalized product at least $d-3$. A side of size $d$ would give the cube or cross-polytope by completeness. Otherwise use @quarter-cut. The dependent case would give $P<=(3(d+1))/4+0.02$, too small. With $q-1$ stable vertices and $n=d-q$ clique vertices @near-cut gives
 $ d-3 <= P < q-t/2+0.02. $
 A threshold graph gives a sequentially Hanner polytope by @hanner. Thus two stable vertices must have incomparable neighbourhoods in the clique. Indeed, if all are nested, either some stable vertex is isolated or a member of the smallest neighbourhood is universal, and deletion preserves nesting. Hence $n,t>=2$, forcing $n=t=2$. Incomparability forces exactly two disjoint missing edges. Conversely these four endpoints induce a path on four vertices, so the graph is not threshold. Its counts are $H_(d-2)+4$ and $4(d-3)$, giving the claimed product after doubling both. For the Hanner criterion and face count use #cited("FHSZ")[#link(fhsz+"#page=3")[Theorem~3.3] and #link(fhsz+"#page=10")[Corollary~4.10]], taking their appended threshold graph to be edgeless.
]

= Equality in the level-one stability bound <levelone>

#corollary[
 Let $d>=4$ and let a two-level $d$-polytope be affinely equivalent to neither the cube nor the cross-polytope. Equality in #cited("KT")[#link(kt+"#page=15")[Theorem~2]],
 $ v f=T, quad T=(d-1)(2^(d+1)+8), $
 holds precisely for $C_(d-1) times [-1,1]$ and its polar, with $C_3 times [-1,1]^2$ and its polar also possible in dimension five, up to affine equivalence.
] <stability>

#proof[
 Follow #cited("KT")[#link(kt+"#page=15")[§3.3]]. Without parallel facets @directions gives $v f<v(f+1)<=(d+1)2^d<T$. The number $u$ of directions exceeds $d$, since boundedness with $d$ independent directions gives a cube. On the larger facet of a parallel pair the $u$ tests give a reduced sign table of rank $d$ by @polytopes. If it has $m>d$ vertices, level one gives $T=v f<=4m u<=T$. Hence $v=2m$, $f=2u$ and @thmC applies.

 If both facets are simplices, already excluded by #link(kt+"#page=16")[Case 3] of Kupavskii and Tsarev, then $v=2d$ and $u>=T/(4d)>(7/8)2^(d-1)$ since $(d-8)2^(d-2)+8(d-1)>0$. Write any difference $y-y'$ of distinct vertices of one simplex uniquely as $sum_i c_i x_i$ on the vertices of the other, with $sum_i c_i=0$. On the $2u$ oriented test words $epsilon$ on the latter simplex, $z=sum_i c_i epsilon_i$ lies in ${-2,0,2}$ as a difference of test values.

 Thus $z^3-4z$ vanishes on more than seven eighths of the cube. By the #link(af+"#page=3")[polynomial estimate in @cube] it vanishes everywhere. Comparing triple coefficients leaves at most two nonzero $c_i$, necessarily $1,-1$. Density is strict since $(1,1,-1,-1)$ works on fourteen of sixteen words.

 Fix $y'$. Subtracting any two resulting $x_i-x_j$ again gives such a difference, so the $d-1$ ordered pairs share a first or second index. Indeed once two agree on the first, every other pair must agree there too, and likewise for the second. Thus the simplices agree up to translation, possibly after reflection. Translation gives a prism with only $d+1$ directions. Reflection gives $d$ opposite pairs spanning dimension $d$, hence a cross-polytope. Both are excluded.

 Conversely the listed products have counts $(4(d-1),2^(d-1)+2)$ and $(24,12)$, reversed by polarity. For $d=2,3$ level zero gives the same bound and leaves no additional models.
]

#note[#comparison("ProductLevelOne", public: true) uses a third difference on a full face to force each triple product to vanish and checks the common endpoint.]

= What the choice of origin determines <choice>

== Equality for cliques and stable sets <cliques>

Count all $a$ stable sets and $b$ cliques of a graph on $d$ vertices, including the empty sets. Beyond #cited("ACF")[#link(acf+"#page=7")[Corollary 6]] at level zero, for $1<=k<=d$ and $s=d+1-k$,
 $ min(a,b)>(s+1)2^(k-1) quad ==> quad a b<=s 2^k (2^(s-1)+k). $
The equality graphs are the join of a $k$-clique and an independent set of size $s-1$, and its complement, whenever eligible. At $(s,k)=(4,1)$ also use $(3,2)$ with the original test. Bal, Cutler and Pebody #cited("BCP")[Lemma 11 and Theorem 15] prove level zero by a compression of the graph that lowers neither count.

#proof[
  By @graphpairs the counts lie below a maximal pair, with any strict improvement preserving the test and raising the product. Hence @product-from-pairs gives the bound. At equality the graph itself is threshold by @graphpairs, and the same induction on the last vertex gives exactly the stated joins and complements. Their counts give the converse.
]

The word families in @origin are exactly the stable sets and cliques of the join. The binary table with the empty sets as origins determines the graph. Minimal nonempty supports are singletons on each side, since opposite singletons detect containment. They pair by the identity matrix. The two-element cliques now give the edges, and transposition takes complements. The isolated pivot in @origin has a member meeting every opposite singleton, which would force a complete or empty graph with smaller count $d+1<=(s+1)2^(k-1)$ at $k>=1$.

== Equal dimensions, different rectangle counts <rectangles>

#let pivot-chart(isword) = {
  let cells = ()
  for row in range(9) {
    for x in range(16) {
      let p = if row == 0 { 1 } else { calc.pow(2,calc.rem(row - 1,4)) }
      let bit = calc.rem(calc.quo(x,p),2) == 1
      let val = if row == 0 { not isword or x == 0 } else if row <= 4 { bit } else if isword { bit or x == 0 } else { not bit }
      let chosen = if isword {
        (row == 0 and x == 0) or (0 < row and row <= 4 and x == p)
      } else if row == 0 { false } else if row <= 4 { x == 16 - p } else { x == p - 1 }
      cells.push(rect(width:8pt,height:8pt,stroke:none,fill:if chosen {rgb("#bb4e1b")} else if val {deep} else {mild}))
    }
  }
  grid(columns:(8pt,)*16,gutter:0.9pt,..cells)
}
#figure(
  block(width:100%,above:6pt,below:1pt)[
  #grid(columns:(1fr,1fr),align:center+horizon,row-gutter:4pt,
    tcell[Word pivot · 5 rectangles],tcell[Isolated pivot · 8 rectangles],
    pivot-chart(true),pivot-chart(false))
],
  kind: image,
  numbering: fixed("D.1"),
  caption: [Both basic matrices have size $9 times 16$ and real rank five. Dark and orange cells are ones. No all-one rectangle covers two orange cells. These are classes 148 and 149 of #cited("Pu")[#link(pu+"#page=12")[pp. 9, 12]], with columns indexed by four-bit words. Page 12 gives their properties, and the entries are in the archive of that record.],
) <fig-pivot>

Delete the zero row and column in @origin. Put $m=s-1>=2$ and take $k>=1$. At either pivot the size is $(2^m+k-1) times ((m+1)2^k-1)$ up to transpose. Real rank is $m+k$. For each pivot the least number of all-one rectangles covering the ones equals the least number partitioning them. The values are
 $ m+k quad "for a word", quad 2m+k-1 quad "for an isolated point". $

*Word.* Use one rectangle per coordinate. Cross-intersections have size at most one, so these rectangles partition the ones. The singleton identity forces as many even for a cover.

*Isolated point.* A test on the $2^m$ word rows reads one literal $x_i=b$ or a constant. On the remaining $k-1$ rows its values form an arbitrary suffix. Take one rectangle per literal. Include the constant-one tests in both rectangles for coordinate one. They split the words into two halves. Cover each suffix row separately.

For the lower bound use the isolation argument of #cited("DC")[#link(dc+"#page=3")[pp. 49–50]]. In column $x_i=b$ with zero suffix, select the word equal to $b$ from position $i$ onwards and $1-b$ earlier. Two selected cells for $i<j$ could share a rectangle only if their bits were both equal and opposite. The two choices at the same index are disjoint. Add one cell per suffix row using the constant-zero test with the corresponding unit suffix. No all-one rectangle meets two selected cells. #proofend

In @fig-pivot take $m=4,k=1$. Index the columns by bits $x$ and let $z$ indicate the zero word. The left rows are $z,x_i,x_i+z$. The right rows are $1,x_i,1-x_i$. At $m=4,k=2$ the isolated model instead gives a $17 times 19$ example of cost nine.

#note[#comparison("ProductGraphs", public: true) proves the graph statements in @cliques and the assertions on origins and rectangle counts for both models in @rectangles. #comparison("ProductClasses", public: true) compares the tables in @fig-pivot with the two classes, up to permutations of rows and columns, and proves that the printed properties determine each class.]

== Twelve rectangles at rank six <twelve>

Here is the finite calculation used in @partition. We give the full algorithm and intermediate counts so that the check can be repeated independently. The #release-file("papers/binary-products/enumeration/checks/basic_field.cpp")[C++20 program] also constructs every partition and checks it cell by cell.

*Reduction.* Take a basic matrix of rank six. Replace an entry $x$ by $1-2x$ and add a positive border. The sign table is reduced and has rank seven by subtracting the border row. Assume both sizes are at least fourteen, since otherwise at most twelve original lines on one side suffice. The rank stays seven over $bb(F)_17$. All minors of order eight vanish. Each minor of order seven is $64m$ for an integer $m$ by row subtraction, with $|m|<=7^(7 slash 2) slash 64<15$ by Hadamard’s bound.

Extend to a maximal reduced table $S$ of rank seven over this field. Each side has at most 64 types by restriction to seven independent lines of the opposite side. Transpose to sizes $a>=b$. For every pivot $(p,q)$ partition the negative entries of
$ (S_(i j) S_(p j) S_(i q) S_(p q))_(i,j). $
Signs chosen for the lines cancel. At the original border pivot the partition restricts to the one we need.

*Listing the tables.* Fix seven basis columns. The rows form a spanning subset $X$ of the 64 sign words with last entry positive. For a form $f$ up to sign write $D_f={x:f dot x=plus.minus 1}$ among these words. Maximality gives every column with $D_f supset.eq X$, and $X$ is the intersection of their domains.

+ Try all 6435 weakly increasing tuples in ${0,dots,8}^7$ as absolute coefficients. Exactly 90 domains span and have size at least fourteen. Expanding by signed permutations up to overall sign gives 841899 forms.
+ Start with all 64 words. Recurse on distinct proper intersections $X inter D_f$ still spanning and of size at least fourteen. Intersecting with the columns of any target table preserves its rows throughout, so this reaches it for every basis choice. At each step pass on only forms meeting the current set in at least fourteen words.
+ Visit each row set once up to signed permutations of axes, which preserve the domain family. Represent each word up to sign as before. For a column, sort its distances to all columns in the given list, each distance the smaller of the numbers of agreements and disagreements. This is its _profile_. Sort the seven axes by their profiles among themselves, trying every tie and every choice of row to make positive. Use the least resulting row set in a fixed order as key. Making one row positive fixes all axis signs up to overall sign, so the key identifies the orbit.
+ Of 164781 orbits, 52777 have $a>=b>=14$. Recompute profiles among all $b$ columns. Skip a table if some $f$ has strictly larger profile in lexicographic order than an axis $j$ with $f_j!=0$. Exchanging them gives a basis with larger sorted profile list. Hence a basis maximizing this list survives for every table.

*Partitions.* The remaining 471 tables give 118492 pivots. For each pivot try the following steps until one succeeds.

+ Take the distinct nonempty negative row supports that are not disjoint unions of two nonempty row supports. Every row splits recursively into these generators. For each generator take its product with the rows using it in their chosen splitting. This gives disjoint rectangles. Take the lesser cost over the two orientations. It is at most twelve for 117843 pivots.
+ Try splitting the columns according to whether two chosen rows agree, over all row pairs and in both orientations. Apply the first step separately to each part. For 603 more pivots the two costs sum to at most twelve.
+ For each of the last 46 pivots list all negative rectangles by taking nonempty row sets and nonempty subsets of their common negative columns. Sort by decreasing area. Search disjoint sublists in order, stopping a branch when the next area times the places left among twelve is less than the uncovered count. All 46 searches cover the negative entries.

== Twenty rectangles at rank seven <twenty>

Parnas #cited("P")[#link(parnas+"#page=5")[Theorem~6]] bounds column weights in minimal extremizers. We apply the row deletion argument of her #link(parnas+"#page=19")[proof of Lemma~27] to differences of columns. For comparison, #cited("OG7")[unconditional bound] gives 23.

We show that $b_7<=20$ using the rank-six computation of @twelve. Suppose a basic $n times m$ matrix of real rank seven with $n<=m$ needs at least 21 rectangles. Put $a=n+1$, $b=m+1$. Then $21<=n<=25$ by @sharpseven. The $b$ columns including zero have pairwise Hamming distances at least nine. Otherwise delete the at most eight rows where a pair differs. This kills a nonzero vector of the column space, leaving cost at most twelve at rank six by @twelve and at most eleven at lower ranks by @all-orders. Restore each deleted row separately.

*The two smallest orders.* For $n=21,22$ change bits to signs, subtract the point nearest zero in the columns’ affine hull, and normalize. If the nearest point is $z$, the common length before normalization is $R=sqrt(n-norm(z)^2)$ by orthogonality. The unit Gram matrix $T$ has rank at most seven. For original column weights $w_i$ put $epsilon_i=(-1)^(w_i)$, $h=1-19/n$ and $q=3/5$. At Hamming distance $D$ the Gram entry is $1-2D/R^2<=1-2D/n$. Equal parities force distance at least ten, so off the diagonal
$ (T_(i j)+q)^2 (T_(i j)-h+epsilon_i epsilon_j/n)<=0. $
Sum over all ordered pairs. The parity term has nonnegative sum since the matrix with entries $(T_(i j)+q)^2$ is Gram by tensoring. The cubic and linear terms also have nonnegative sums by tensor powers and $q^2>=2q h$. Since $sum_(i,j) T_(i j)^2>=b^2/7$ by Cauchy–Schwarz on eigenvalues, the diagonal gives
$ b<= ((1+q)^2 (1-h+1/n))/((2q-h)/7-q^2 h). $
The respective bounds $4480/227$ and $2240/99$ are below $n+1$.

*Closest columns.* Now $24<=a<=26$. Adjoin a positive border to the original signs, giving rank eight by @signtable. Use @closest with $s=a_0$ and $d=a_1$. Welch’s bound there gives $(s-d)/a>=sqrt((b-8)/(8(b-1)))>1/4$, so $s>=16$. By @lifts, $c>=b/2>=12$. By @signtable and @all-sizes the restriction to $A_0$ has rank seven and $c<=21$ (the second coordinates of $P(5,16)$ and $P(6,16)$ are 10 and 21). Thus $x=b-c>=3$, and @paired gives $s>=2d$, hence $d<=8$.

The border row lies in $A_1$, since otherwise the original closest columns differ on only $d$ rows. The two actual columns of each double are opposite on $A_0$ and agree on $A_1$ by @lifts. Their half-sum spans the one-dimensional kernel of restriction to $A_0$ in the column space. It has border entry one, so this half-sum is the same for every double. Between two doubles both distances on $A_0$ thus occur as full ordinary distances, so $s>=18$.

Take one restriction per double. Their rank $p$ satisfies $d<=2^(7-p)$ by @lifts, and absolute inner products are at most $s-18$. The table bounds $c$ by @queries, $p$ by $d>=24-s$ and $x$ by Welch’s inequality
$ x (s^2-p(s-18)^2)<=p(s^2-(s-18)^2). $
#align(center, table(columns: 7, align: center,
  [$s$], [18], [19–21], [22], [23], [24], [25],
  [$c$], [20], [18], [15], [14], [14], [14],
  [$p$], [4], [5], [6], [7], [7], [7],
  [$x$], [2], [5], [7], [9], [11], [11],
))
Two entries use parity. At $s=18$ three orthogonal sign vectors would give three odd distances. At $s=25$ orient to even weight. Distances now lie between 10 and 16, so the Gram entries $G_(i j)$ lie between $-7$ and 5 off the diagonal. Summing $(G_(i j)+7)(G_(i j)-5)$ gives
$ (625/7-35)x^2<=640x, $
since $sum G_(i j)>=0$ by the squared norm of the sum and $sum G_(i j)^2>=625 x^2/7$.

As $c+x=b>=max(24,s+1)$ only $s=24$, $a=b=25$, $x=11$ remain. Now $A_1$ is just the border row. Include one single with the eleven representatives. Each distance to a double still occurs with its complement, so the same rank-seven Welch bound allows only eleven vectors.

== A rank-seven example requiring sixteen <sixteen>

Take the five-cycle with vertices modulo five. Index rows by the eleven stable sets $S$ and columns by the eleven cliques $C$, in each case starting with the empty set. Put
$ P_(S C)=1-2 abs(S inter C), quad
  D_((S,e),(C,f))=(1+e f P_(S C))/2 quad (e,f=plus.minus 1). $
The intersection sizes have rank five by the singleton minor and the incidence factorization. Their zero border gives $P$ rank six. Opposite rows of $D$ sum to the constant row and their differences span a six-dimensional space antisymmetric in $f$. Thus $D$ has rank seven.

*Eight tiles.* An all-one rectangle cannot use both signs of a label on either side. It projects to a rank-one sign rectangle of $P$, called a tile here. Every tile lifts in two ways by reversing all signs together. The two lifts partition the ones above it.

After the empty set use the five singletons in order from zero, then the five pairs by midpoint $i$ in the same order, $i plus.minus 1$ for rows and $i plus.minus 2$ for columns. Write subsets as masks, with bit zero for the empty label. The following row and column masks partition $P$ into tiles. One can check in each block that the rows agree up to sign.
$
  (101,91), quad (373,1540), quad (621,416), quad (130,951), \
  (650,1096), quad (520,535), quad (272,507), quad (1024,2047).
$

*Lower bound even with overlaps.* For this bound enlarge every rectangle of a cover to a maximal one. Its projection is maximal since an added line of a tile can be given the required sign. For each nonempty row mask $R$ group the columns by agreement up to sign on $R$. For each class $T$ keep $(R,T)$ if $R$ in turn is a whole class on $T$. This gives precisely the 432 maximal tiles.

Charge each such tile on each incident line. An empty label costs zero. For another row label with midpoint or singleton $i$, translate the opposite mask $T$ by $-i$ on vertices and take the smaller mask under reflection. On a column label use the row mask instead and multiply vertices by two after translation to exchange the two radii. These changes preserve intersections after exchanging the sides when needed.

For the singleton at zero and then the pair centered at zero, sort the distinct resulting masks from incident maximal tiles in increasing order. Here are their respective charges in that order, two digits per charge.

*Singleton.* `0800030803` `0409051106` `0806040405` `1003030505` `0405050507` `0710120404` `0806150008` `0003080304` `0904090511` `0404050510` `0405080303` `0405051004` `0408061500` `0800040908` `0404051004` `1208040407` `0710100404` `09200920`

*Pair.* `0610160514` `1313171914` `1710180812` `0915171822` `2218261119` `0913171914` `2213192327` `1724102015` `2318282232` `0408131413` `1405140817` `2122092209` `1415211423` `2240131416` `2118080913` `1610082124` `1413162219` `2718262619` `2720302332` `2854`

Sum the charges on both sides of each tile. The maximum is 98. On one fixed signed line of $D$ the eleven ones correspond bijectively to the opposite labels. Each incident projected block $T$ of a maximal tile covers its labels in one lift on that signed line. Let $w(T)$ be the charge there. On subsets of the eleven positions compute
$ F(emptyset)=0, quad F(U)=min_(T: max U in T)(w(T)+F(U without T)) quad (U!=emptyset). $
This is the least cost to cover $U$, by choosing a block covering its last position and allowing overlaps. On the full set the costs are $0,20,54$ respectively for the empty label, singletons and pairs on either axis. The twenty signed singletons and twenty signed pairs on the two sides together require $20(20+54)=1480>15 dot 98$. No symmetry of the cover is assumed. See the #release-file("papers/binary-products/enumeration/checks/cycle16.py")[integer check] for both calculations.

= Projection estimates for binary products <closest>

We prove the projection estimates used in @further and in the formal proof of @sharpseven. Starting at @dense we use them in a separate induction proving Theorems @thmA[] and @thmB[]. It shares the numerical last step of @product-from-pairs and needs neither the size rule nor the graph classification. We show directly that at or above the bound the last step is @doubling or its transpose.

In a reduced sign table of rank $r>=2$ orient two distinct column types to minimize the number $a_1$ of disagreements over all pairs and orientations. The agreement and disagreement sets $A_0,A_1$ have sizes $a_0>=a_1>0$. On $A_0$ the rank $t$ is at most $r-1$ since the column difference vanishes there.

#lemma(number: "16")[
 Each column type on $A_0$ has at most two lifts. Let $x$ be the number with two and $y$ the number with one. Write $c=x+y$, so $b=2x+y$, $x>=1$. With $U=2^(r-1)$ we have
 #eq[$ 2x a_1<=U, quad a b=2a_0 c+2x a_1-(a_0-a_1)y. $] <split>
] <lifts>
#proof[
 Lifts oriented to agree on $A_0$ must disagree everywhere on $A_1$ by minimality, allowing at most two. Keeping one per restriction preserves all $a_0$ row types. The $x$ half-sums of pairs give distinct types there and vanish on $A_1$. If their rank is $p$, then $x<=2^(p-1)$ and their common kernel has dimension $r-p$, giving $a_1<=2^(r-p-1)$ by @signtable. Expand for the identity.
]

*One double.* If $x=1$ and $b>r$, then $a b<=2a_0 c$. Take the inner product of a column dependence with a column of largest absolute coefficient. Off-diagonal inner products have magnitude at most $a_0-a_1$ by minimality. Thus $a<=(b-1)(a_0-a_1)$, precisely the required comparison.

The correlation bound also follows from Welch #cited("Welch") as stated by Datta, Howard and Cochran #cited("DHC")[#link("https://arxiv.org/pdf/0909.0206v2#page=2")[§1.1, (1)]]. The largest absolute correlation $rho=(a_0-a_1)/a$ satisfies $rho^(2l)>=(b-N)/(N(b-1))$ for $N=binom(r+l-1,l)$ and integral $l>=1$, by Cauchy–Schwarz on the eigenvalues of the unit Gram matrix raised entrywise to power $l$, of rank at most $N$ by multinomial expansion. At $l=1$ this gives $rho>=1/(b-1)$.

*Level zero.* From product one in rank one, induction gives $2a_0 c<=t 2^t$. Thus @split gives $a b<=r U$, even $a b<=(r/2)U$ if $t<=r-2$. Monotonicity gives the rank-bound version.

Kupavskii and Weltge #cited("KW")[#link(kw+"#page=3")[Claim~2 and (3)]] separate single and double lifts. With $|B_ast|=y$, the loss in @split is exactly that of #cited("KT")[#link(kt+"#page=12")[(12)–(14)]]. A closest pair forces every double to disagree on all discarded rows. Yi #cited("Yi")[#link(yi)[§2, before (3)]] makes the same choice for points and affine functions, as a smallest level set.

== Fibres of the paired columns <paired>

Suppose $t=h=r-1$. The half-differences of paired lifts span the one-dimensional kernel of restriction. They agree up to sign, having magnitude one on $A_1$. Denote a common choice by $z$. Choose $p$ independent half-sums as coordinates $v$, include $z$ and complete the basis with $w=h-p<=y$ singles $u$. Orient rows to get
$ A_0: quad (v,0,u), quad A_1: quad (0,1,u), quad u in {plus.minus 1}^w, $
where $v$ on $A_0$ runs through a set $V$ of projectively distinct sign words. The _fibre_ of $v$ consists of its observed $u$. Put $m=|V|$, $Z=2^w$.

The half-sums on $V$ form the _second table_, reduced of rank $p$ since they depend only on $v$ and include its coordinates. Thus by level zero
$ a_0<=m Z, quad a_1<=Z, quad (2a_0 x)/U<= (m x)/2^(p-1)<=p. $
If $x>=2$, then $a_0>=2a_1$. Two paired restrictions in either orientation admit lifts agreeing on $A_1$, so by minimality both agreements and disagreements on $A_0$ number at least $a_1$.

Kupavskii and Tsarev #cited("KT")[#link(kt+"#page=13")[case 3c, p.~13, around (15)]] project onto the span of the doubles and count $(m+1)2x$. Deleting the common projected point of $A_1$ and merging each pair leaves $m x$, to which @second applies level $k-w$. Yi #cited("Yi")[#link(yi)[§§3–4, (4)–(6)]] also uses this smaller table and the three-quarter threshold on a fibre.

#lemma(number: "17")[
 An affine function on a sign cube taking sign values on more than three quarters of the cube is a constant sign or a signed coordinate.
] <cube>

For subspaces and zero-one vectors this gap is due to Melo and Winter #cited("MW")[Theorem 3.1].
#proof[
 A nonzero multilinear polynomial of degree $j$ is nonzero on at least a fraction $2^(-j)$, the Boolean case of #cited("AF")[#link(af+"#page=3")[Theorem 5, p. 81]]. Fixing all variables outside a top monomial preserves its coefficient, the average of the restricted polynomial times that monomial. Apply this with $j<=2$ to the affine function squared minus one, reduced using $u_i^2=1$. It vanishes identically, so all pair products of coefficients vanish and their squares sum to one.
]

For a _complete_ table every linear form $f$ taking signs on $V$ occurs as a half-sum up to sign, since $f(v) plus.minus z$ are admissible. Each single varies on $A_1$, since a constant $gamma$ there would give a partner by subtracting $2 gamma z$.

#lemma(number: "18")[
 For a complete table with $t=r-1$,
 #eq[$ a_1 < Z ==> a_0 <= 3m Z/4, quad y>w ==> a_0 <= max(3m/4,m-1)Z . $] <fibrebound>
] <fibres>
#proof[
 Unless summation suffices, fix a fibre larger than $3Z/4$. Each single varies on $A_1$ and thus has nonzero linear part in $u$. By @cube on the fibre it is a signed coordinate up to a shift. Orient it positively. Variation on $A_1$ forces its $z$ coefficient to vanish, leaving $u_j+f(v)$. Thus all $Z$ choices on $A_1$ occur by completeness.

 If $y>w$, two singles share a coordinate and agree on $A_1$. They disagree on whole fibres where their shifts differ. A nonzero shift forces $u_j$, costing half the fibre. Minimality requires at least $a_1=Z$ disagreements, hence at least two such fibres and $a_0<=(m-1)Z$.
]

== The gain from the paired columns <dense>

At level zero equality forces full rank. For $r>=2$ it requires $t=r-1$, $2x a_1=U$ and $(a_0-a_1)y=0$ by @split. If $x=1$ then $a_1=U/2$, so $a=U$. Otherwise $a_0>=2a_1$ forces $y=w=0$, hence $a_1=1$ and $b=U$. This recovers the sizes in #cited("KT")[#link(kt+"#page=8")[Theorem~5]]. The other side is a basis on which every type occurs, giving $M(r,0)$ also at rank one.

For positive levels induct on $r$, then on $k$ at fixed $r$. Assume $min(a,b)>L$ and $a b>=Q$. By @range, $s>=k+2$ and $Q>=s U>(r/2)U$. Thus the rank is $r$ by level zero. Adjoin types at that rank until the table is complete, transpose to have $a>=b$ and choose a closest pair. By @closest its restricted rank is $h=r-1$. Put
$ P=(a b)/U>=F=s+k z_0, quad z_0=s/H, quad ell=s 2^(k-1), quad e=(2x a_1)/U=(x/2^(p-1))(a_1/Z). $

In @fig-equality with $r=5$, $U=16$ and $Q=72$, choose two columns reading the same coordinate of $M(4,1)$. For $M(3,2)^top$ use two words differing in one coordinate. Distinct word types disagree on at least four rows and an isolated column disagrees with every other in six.
#figure(
 tbl(8,
 tcell[Table], tcell[$(a,b)$], tcell[$(a_0,a_1)$], tcell[$(x,y)$], tcell[$c$], tcell[$p$], tcell[$m$], tcell[$e$],
 [$M(4,1)$], [$(9,8)$], [$(8,1)$], [$(4,0)$], [4], [4], [8], [$1/2$],
 [$M(3,2)^top$], [$(12,6)$], [$(8,4)$], [$(2,2)$], [4], [2], [2], [1],
),
 kind: table,
 numbering: fixed("E.1"),
 caption: [Closest pairs for the two equality tables in @fig-equality and their contributions $e$.],
) <tab-seven>

If $e>3/4$, both factors exceed three quarters. Read the second table on $p$ independent rows, using both column orientations. By @cube every row is a signed basis row. Thus $m=p$ and completeness supplies every sign word on these rows as a half-sum up to sign. For each $v in V$ choose two words differing just there and lift both with value one on $A_1$. Even at $p=1$ the lifts are distinct up to sign. So every fibre has at least $a_1>3Z/4$ rows. By the proof of @fibres each single is a bit $u_j$ up to sign, since a nonzero shift would cost half a fibre. Hence $y=w$.

== Locating the smaller projected side <locating>

Assume $e<=3/4$. Both $a_0,c$ exceed $L/2$. Level $k-1$ in rank $h$ gives
$ P'=(2a_0 c)/U<=F-z_0, quad D=P-P'>=z_0. $
Thus
#eq[$ U D=2c a_1-y a=2x a_1-(a_0-a_1)y >= 2ell. $] <gainid>
Since $b>L>=r$, @closest forces $x>=2$.

#lemma(number: "19")[
 If $x>=2$, then with $theta=a_1/a$ and $tau=y/b$,
 #eq[$ theta<1/(s+1), quad a_0>ell, quad tau<1/s-2/(2^s+k-1). $] <thetabound>
] <theta>

#proof[
  By @paired we have $theta<=1/3$. From $P'=P(1-theta)(1+tau)$ and $D>=z_0$,
 $ 3/4>=e=P theta(1-tau)>= (theta(F(1-2theta)+z_0))/(1-theta). $
The function on the right has second derivative $2(z_0-F)/(1-theta)^3<0$. At $1/3$ it is $F/6+z_0/2>3/4$. At $1/(s+1)$ it is
 $ ((s-1)/(s+1))(1+k/H)+1/H>3/4 $
by substitution for $s=3,4,5,6$ and the first summand alone from $s=7$. Concavity excludes the interval between the two arguments. This gives the first bound and $a_0>a s/(s+1)>ell$.

Finally $tau<=(theta-z_0/P)/(1-theta)$. Increase $theta$ to $1/(s+1)$ and use $P<=T/U$ from @levelbelow to obtain the third bound.
]

#lemma(number: "20")[
 Under the assumption $e<=3/4$ of this subsection, $x>=2$, $a_0>ell$ and $c=ell$.
] <smaller>

We prove the last assertion in @reconstruct. First we exclude $y>w$.

== A second induction on the paired columns <second>

Suppose $a_1>=2$, hence $w>=1$, and put $zeta=x/2^(p-1)>=e$. If $w=1$, then $a_1=2$ and $y=1$. Indeed $y>=2$ would give by @gainid
$ 6<=2ell<=2b-(a-2)y<=4 $
since $a>=b$. In particular $x=(b-1)/2>ell/2$. For $w>=2$ we have $x=b(1-tau)/2>ell/4$ by @theta. Thus both $x$ and $m>=a_0/Z$ exceed $ell/Z$.

#lemma(number: "21")[
 Put $P_D=2a_0 x/U$. Then
 #eq[$ p>=m zeta>=P_D=P+D-2e/(1-tau)>F+z_0-(2e s)/(s-1)>s-2. $] <rankbound>
 Consequently $w<=k$. Writing $j=k-w$, we have $p=s-1+j$ and
 #eq[$ m zeta<=Q_0=(s-1)(1+2j/H)<=s. $] <secondbound>
] <gain>

#proof[
 The initial inequalities are in @paired. Add @gainid to $a b$ and use $2b a_1/U=2e/(1-tau)$ for the identity. Apply @thetabound and $e<=3/4$ (at $s=3$ use $z_0=3/4$). Thus $p>=s-1$. Apply level $j$ in rank $p$ with threshold $ell/2^w$, using $2(s-1)j<=2(s-1)(s-3)<=H$.
]

If $y>w$, variation of each single on $A_1$ gives $a_1>=2$, so $w>=2$ and $s>=4$. At $s=4$ we have $k=w=2$, $P_D>7/2$ but $Q_0=3$. Otherwise $m>=p>=4$, so @fibrebound gives $P_D<=(m-1)zeta<=Q_0-e$. By @rankbound and $j<=s-4$,
$ 1-((s-1)(s-8))/H <= F+z_0-Q_0 < e (s+1)/(s-1)<=3/4 (s+1)/(s-1). $
This fails directly for $5<=s<=8$. From nine on the left side is at least $15/16$ (check nine and ten, then use monotonicity), the right at most $15/16$.

== Reconstructing the equality table <reconstruct>

In both ranges of $e$ we have $y=w$. Thus all $u$ are free on every fibre and on $A_1$ by completeness. Starting with the second table we have precisely the operations
#eq[$ (m,x) mapsto (m+1,2x) arrow.r.long (2^w (m+1),2x+w)=(a,b). $] <singles>
Indeed the two lifts $f(v) plus.minus z$ give @doubling, and each bit $u_j$ gives its transpose. Each operation preserves reducedness and adds one rank. It respects sign changes and permutations, since a negated column in @doubling simply exchanges its two copies after negation.

Orient the final operation to double the first count. Its input table of size $(u,v)$ has rank $r-1$, so induction supplies both bounds used for the last vertex in @product-from-pairs. That calculation uses only the size move and the bounds at levels $k-1,k$. Thus $a b<=Q$, with no type added in completion. Equality requires
#eq[$ (u,v)=(s 2^(k-1),H+k-1) quad "or" quad (u,v)=(6,5) " at " (s,k)=(4,1). $] <last>
In the first case the input attains level $k-1$, so it is $M(s,k-1)^top$ by induction. The sizes fix the orientation and exclude the earlier tie as in @product-from-pairs. In the second it attains level one in rank four, giving $M(3,1)^top$. Doubling gives $M(s,k)^top$ or $M(3,2)^top$ as required. The converse follows from @signtable.

To finish @smaller, if $w>0$ the final operation doubled the rows. In either output $M(q,n)^top$ we have $q>=3$. Two word columns can differ on one group of $2^n$ rows, while a bit and any other column differ on half the rows. Thus a closest pair removes one group, pairing all word columns. This gives $x=2^(q-2)$, $a_1=2^n$ and $e=1$. Hence $e<=3/4$ forces $w=0$. The final operation then doubled the columns and $a>=b$ excludes the tie $(6,12)$, so $c=b/2=ell$. #proofend

#figure(
  block(width:100%, fill:rgb("#f6f9fa"), inset:9pt)[
  #grid(columns:(1fr,1.2fr,1.5fr),row-gutter:6pt,align:center+horizon,
   tcell[Level 0],tcell[Level 1],tcell[Level 2],
   swatch(6,0,3.4pt),swatch(6,1,3.4pt),swatch(6,2,3.4pt),
   [$32 times 6$],[$33 times 12$],[$34 times 24$])
],
  kind: image,
  numbering: fixed("E.1"),
  caption: [Reversing the projection twice at $s=6$. Each step duplicates each column and adds one orange row. In each block of four at level two, columns 1 and 3 form a pair, as do 2 and 4. Deleting the last row identifies the mates.],
) <fig-reverse>

#figure(
  tbl(4,
 tcell[Starting level], tcell[Use], tcell[New parameters], tcell[Where checked],
 [$(s,k)$],[Prior bound],[$(s+1,k-1)$],[@levelbelow],
 [$(s,k)$],[Projection or last step],[$(s,k-1)$],[@gainid and @last],
 [$(s,k)$],[Last step],[$(s-1,k)$],[@last],
 [$(s,k)$],[Paired table],[$(s-1,k-w)$],[@gain],
),
  kind: table,
  numbering: fixed("E.2"),
  caption: [Each invocation decreases $s+2k$. For the paired table we first bound both sizes and the rank.],
) <tab-calls>

*Tracking equality in Yi’s proof.* We give the extra steps needed to deduce @thmB from the proof of #cited("Yi")[#link(yi)[§§1–4]]. Level zero follows as in @dense. Induct on $d$ at positive levels. Use Yi’s notation, so $a<=b$, $n=d-k$, $N=2^n$, $K=2^(k-1)$ and $T'=(n+1)K$. At equality both origins and all binary affine classes on the smaller set must occur, since adding one would increase the product. As in @seven, let $a=u+v$ with $v$ the size of a smallest section, and let $c$ count classes on the larger section.

In Yi’s (3), let $t=d-1-dim A_0$ for the larger section $A_0$. If $t>0$, then $a<=2u$ and $b<=2^t c$. In that case $t$ moves followed by the opposite move give $(2(u+t),2^t c+1)$, strictly improving both sizes. Thus the larger section has dimension $d-1$. If $z$ classes extend with either constant on the smaller section, $b<=c+z$. For $v=1$, the move $(u+1,2c)$ must be exact, so every class extends with both values on the single point. This is @doubling.

If $z=1$ the opposite move $(2u,c+1)$ must be exact. Thus $u=v$ and every class on the first section extends. By minimality of $v$ every nonconstant test bisects the points, taking value $1/2$ at their centroid. Reflection in the centroid takes the second section into the affine hull of the first and gives bits on all its tests. Any missing reflected point could therefore be added before #link(yi)[the move], exceeding the bound. Negating the second section’s sign rows now gives two copies of the first, distinguished by the cut and constant as in the transpose of @doubling.

Apply the numerical step @last to the predecessor $(u,c)$, exchanging its coordinates for the first move. Induction gives the stated models. Otherwise $v,z>=2$. As in Yi’s §3 write $p,m$ for the dimension and size of the quotient and $s=d-1-p$ for the fibre dimension. Put $w=c-z>=s>=1$. Take $P=a b/2^d=D=(n+1)(1+k/N)$ in Yi’s §4. His (7) becomes
 $ (u-v)w<=2v z-2(n+1)K. $
 Likewise his (9) now gives a weak upper bound on $Delta=m-u/2^s$.

*Case I, $u,c>T'$.* The first three estimates for Yi’s (8) are strict by $z<c<2^n$, $u-v>n 2^(k-1)$ and $u/2>(n+1)2^(k-2)$ respectively. In the fourth, $z=2^p$. Using $u-v>=p v$ and $c-z>=s$ bounds the left side below by $2^d+(p s-2z)v$. At $v=0$ this exceeds $(n-1)k 2^k$ since $2^n>=2n k$. At $v=2^s$ it is $p s 2^s$, strictly increasing for $s>=k$ at fixed $p+s=d-1$. Thus equality requires $s=k$, $p=n-1$, $v=2^k$, $u=(p+1)v$ and $c-z=k$. We also need $b=c+z$, so every class extends. The image is an affine basis. By Yi’s §3 the gradients of the remaining $k$ tests span the dual of the projection kernel, so all $k$-bit words occur on each fibre and on the smaller section. The doubled classes give all sign assignments on these $p+2$ groups up to sign, yielding $M(n+1,k)^top$.

*Case II, $u<=T'$.* For $s>k$ the strict comparison survives since $b>=4(N+k)/3>4N/3$. For $s=k$ and $n=2$ already $u<=3<2v$. Otherwise $w>=b-2z>=2(n+1)(N+k)/(n+3)-N$. Equality requires both $a=(n+3)K$ and $2z=N$. This gives $v=2K$, $u=(n+1)K$ and $z=2^p$, contrary to $u>=n v$ by §3. Thus Yi’s contradiction is still strict.

*Case III, $c<=T'<u$.* Here $b<=2c-w<2T'$, so $a>N+k$ remains strict. Also $u>=2v$ in Yi’s (7) still gives $w<2z$. In IIIa we have $p=n-1$. The argument for $z<2^p$ is strict since $w>N/4+k$. Otherwise $z=N/2$ and
 $ k<w<=(N-n-1)/(n-1), quad b<=N+w<n N/(n-1). $
 Thus the same possibilities $n=4,5$ or $n>=8$ remain. The bound on $Delta$ from (9) is still strict since $x=v/u>0$ gives $(1+x)/(1-x)>1$. Yi’s fibre count again yields $w<=2k$ and $Delta>=1/2$. At $n=4,k=2$ already $c<=10$, $z=8$ contradict $w>2$. At $n=5,k=3$ the bound from (6) is strict since $2n k<N$, and for $n>=8$ Yi’s final square comparison is strict.

In IIIb we have $p>=n$. Since $(u-v)w>0$, Yi’s (7) gives $v z>(n+1)K$. With $ell=k-s$ and $J=2^(ell-1)$ the strict inequality $x<1/((n+1)J)$ excludes $ell>=2$ as before and retains the strict bound on $Delta$ at $ell=1$. If $w=s$, the last comparison with $D$ can tie only for $n-1=N/4$, hence $n=3$. This would need $m+1=2n+2$ and $beta=z/2^p=3/4$, contradicting $m beta<=D_m=n(1+2 ell/N)=15/4$. If $w>s$ then $Delta>=1/2$. In Yi’s (6) the term $(m+1-Delta)w/(2N)$ is strictly below $(2n+2)2(k-1)/(2N)$. Hence Yi’s bound on $P$ is strict whenever $(n+1)k-2<=5N/8$. For $n=3,4,5$ with $k=n-1$ his bound on $Delta$ is below $1/2$. This exhausts the cases.

= Tables with a prescribed triangle <extremal>

Over the reals a triangle gives a cut preserving both graph equalities even away from maximal pairs.

== Pairs of sets with a triangle <triangle>

A _triangle_ of a binary pair $(A,B)$ consists of $x_1,...,x_m in A$ and $y_1,...,y_m in B$ with
#eq[$ ⟨x_i,y_j⟩=0 quad (1<=j<i<=m), quad quad ⟨x_i,y_i⟩=1 quad (1<=i<=m). $] <tri>
Use the two bases to read bits $xi_j (x)=⟨x,y_j⟩$, $eta_i (y)=⟨x_i,y⟩$.

*From a flag.* In a two-level polytope choose nested faces ${w_0}=P_0 subset ... subset P_d=P$ of dimensions $0,...,d$. As each proper face is the intersection of its containing facets, some facet $F_j$ contains $P_(d-j)$ but misses a vertex $w_j$ of $P_(d-j+1)$. For the affine bit $s_F$ vanishing precisely on $F$ among vertices,
#eq[$ s_(F_j) (w_0)=0, quad s_(F_i) (w_j)=0 quad (i<j), quad s_(F_j) (w_j)=1. $] <flag>
Together with one facet missing $w_0$ these choices give the simplicial core of Bohn et al. #cited("BF")[#link(bohn+"#page=4")[p.~194]]. Pivot the augmented table of @upperpairs on $w_0$ and the constant test. The displayed bits give a triangle. For parallel facets take the larger one as $F_1$, pivot the restricted table on $w_0$ and its direction, and omit index one.

== Two orders and one lemma <orders>

Use lexicographic or colexicographic order $prec$ within each degree on $A$ and its reverse on $B$, as in @monomials. Both obey
#eq[$ k<l, quad p>=k, quad q>=l, quad p!=q quad ==> quad (p,q)=(k,l) quad "or" quad {k,l} prec {p,q}. $] <shift>
Indeed neither sorted index decreases and equality of both forces $p=k,q=l$.

#lemma(number: "22")[
 For each order the graphs $G(A)$ and $G(B)$ of a binary pair with a triangle have no common edge. Hence
 $ |A|<=c(G(A)), quad |B|<=i(G(A)). $
] <twoorders>

#proof[
 As in Fiorini, Macchia and Pashkovich #cited("FMP")[#link(fmp+"#page=8")[proof of Theorem~17]] use $⟨x,y⟩^2=⟨x,y⟩$. Put $D=(⟨x_i,y_j⟩)_(i,j)^(-1)$, upper triangular with diagonal one. The pairing is $xi(x)^top D eta(y)$ by evaluation on the bases. Write $X,Y$ for the lists of squarefree quadratic monomials on the two sides in the same order $prec$. Modulo terms affine on at least one side, the square is $2X^top M Y$, where
 $ M_({k,l},{p,q})=D_(k p)D_(l q)+D_(k q)D_(l p) quad (k<l, p<q). $
 By @shift this too is upper triangular with diagonal one.

 At a common pivot take functionals with weights $mu_x,lambda_y$ killing all predecessors on their respective sides and reading one at the pivot. Thus
 #eq[$ 2 mu(X)^top M lambda(Y)=sum_(x in A,y in B) mu_x lambda_y ⟨x,y⟩=0. $] <vanish>
 Yet as in @common-edges the first vector starts and the second ends at the pivot, leaving just the diagonal contribution two. Apply @cliquebound.
]

#proposition(number: "23")[
 For a binary pair in $RR^m$ with a triangle, $(|A|,|B|)$ lies below $cal(F)_m$.
] <trianglebound>
#proof[
 Apply @graphpairs to @twoorders.
]

For an identity triangle this is the clique and stable set representation of Aprile, Cevallos and Faenza #cited("ACF")[#link(acf+"#page=28")[Lemma 37]] used to bound the product.

== Sets that need not have a triangle <notriangle>

At a new origin $p in A$ replace $A$ by $A-p$ and negate precisely the tests $y in B$ with $⟨p,y⟩=1$. This complements their bits and preserves both sizes. Indeed the negated tests now read $-1$ on $p$, the others zero.

#proposition(number: "24")[
 Let both sets of a binary pair span $RR^m$. If $|A|>2^(m-1)$ or $|B|>2^(m-1)$, then $(|A|,|B|)$ lies below $cal(F)_m$.
] <largeside>
#proof[
 Say $|A|>2^(m-1)$. Read $A$ on a basis from $B$. Fix the bits in order, each time keeping a largest class. Density in the current cube face stays above half, so each cut discards at least one point. At the unique surviving point as origin the discarded points, one per cut, give @tri against the basis in cut order. Apply @trianglebound.
]

Thus @stepbound gives the Esmailian–Ghorbani estimate $|A|<=2^(m-1)+2^(2m-|B|)$, immediate when $|A|<=2^(m-1)$. Through $m=4$ the proposition suffices for the unrestricted size bound since $(2^(m-1),2^(m-1))$ lies below $cal(F)_m$. For $m=4,5$ see also the enumerations of Kupavskii and Tsarev and of Pullagurla respectively (@previous).

Groenland and Johnston #cited("GJ")[#link("https://arxiv.org/pdf/1810.02729v1#page=7")[Theorem~9]] determine the possible sizes above half the cube for the _full_ set of bit inputs accepted by a linear map in $m>=6$ variables. At this density their #link("https://arxiv.org/pdf/1810.02729v1#page=8")[Lemma~10] gives two possible star shapes for the supports when $m>=8$, the tests use all variables, each uses at least two and each has a variable of its own. Here we count all distinct tests, including redundant ones.

At density one half take $A={000,110,101,011}$ in $RR^3$, $B$ the origin and coordinate units. Each column pair agrees on two rows in either orientation. No origins give @tri, which needs three agreements including the origin. Completing $A$ to the cube gives a triangle. The initial parity rank loss is one (@remove-edges).

== The first cut <firstcut>

Use lexicographic order on $A$ and put $G=G(A)$. For $m>=1$ let
$ W=ker xi_1, quad A'=A inter W, quad R=A without A', quad B'=B|_W. $
Omitting index one gives a triangle on $(A',B')$ with graph $G'=G(A')$. Lifts of a restriction differ by multiples of $y_1$ determined at $x_1$, so there are at most two, differing by $y_1$. For the doubled restrictions $D$,
#eq[$ |A|=|A'|+|R|, quad |B|=|B'|+|D|. $] <cutsizes>

Put $E="span"(R-R) subset.eq W$. On $E$ retain each of $xi_2,...,xi_m$ independent of its predecessors. Write $N$ for their indices and $overline(N)$ for the others, so $|N|=dim E$.

#lemma(number: "25")[
 (a) $G' subset.eq G-1$ and each $l in N$ is adjacent to 1 in $G$. \
 (b) $|R|<=c(G[N])$. \
 (c) $|D|<=i(G'[overline(N)])$.
] <cut>

#proof[
 (a) Restricting to $A'$ kills $xi_1$, giving the inclusion by @standard (c). The products $xi_1 xi_l$ come first among pairs. In any dependence on predecessors the affine part vanishes on $A'$ spanning $W$, hence is a multiple of $xi_1$. Restricting to $R$ would express $xi_l$ by earlier coordinates and a constant, excluding $l$ from $N$.

 (b) On $R$ all coordinates outside $N$ are affine in earlier ones by definition of $E$. Apply @standard (c,d).

 (c) Each doubled restriction kills $E$ since its lower lift vanishes on $R$. For $j in N$ choose $w in E$ with $xi_j (w)=1$ and all earlier coordinates zero. Thus $w=x_j+sum_(k>j) epsilon_k x_k$ by triangularity. On $D$ this expresses $eta_j$ by predecessors in reverse order. By @standard (c,d) and @twoorders for $(A',B')$ all standard sets on $D$ are stable in $G'$ and avoid $N$.
]

Call the pair _tight_ for this triangle if $|A|=c(G)$ and $|B|=i(G)$.

#lemma(number: "26")[
 For a tight pair and $m>=1$, $N$ is the neighbourhood of 1, $|R|=c(G[N])$, $G'=G-1$ and $(A',B')$ is tight for the remaining triangle.
] <tightcut>
#proof[
 With $N_1$ the neighbourhood of 1, @cut gives
 $ c(G)=|A'|+|R|<=c(G')+c(G[N])<=c(G-1)+c(G[N_1])=c(G). $
 Missing vertices or edges cost cliques, so $G'=G-1$ and $N=N_1$. Now
 $ i(G)=|B'|+|D|<=i(G')+i(G'[overline(N)])=i(G), $
 by @twoorders and @cut again.
]

#lemma(number: "27")[
 For a tight pair, \
 (a) every affine bit on $A$ is a test in $B$ or its complement, \
 (b) every point giving bits on $B$ belongs to $A$.
] <completepair>
#proof[
 Tightness forces complementary graphs by @twoorders. Thus neither graph could gain an edge on adding a point or a test, violating @cliquebound. Complement affine bits if needed to vanish at zero.
]

== Other origins and chains <chains>

Write $hat(B)$ for the tests and their complements on $A$. Changing origin as in @notriangle preserves these functions. A _chain_ consists of strict inclusions of nonempty sets $A=A_0 supset ... supset A_m$ with $A_i$ cut out in $A_(i-1)$ by vanishing of some $phi_i in hat(B)$. Each cut lowers affine dimension, hence $dim A_i=m-i$ and $A_m={p}$ for some $p$. At $p$ as origin the cuts become tests. Taking one discarded point per step gives a triangle. Conversely successive zeros of triangle tests give a chain. On a subset of affine dimension $k$ use $k$ cuts.

For $m>=1$ a pair is _fully tight_ if it has a chain and every triangle at every origin in $A$ gives tightness and a threshold graph.

#lemma(number: "28")[
 (a) For $m>=1$ a pair with a chain and sizes in $cal(F)_m$ is fully tight. \
 (b) For $m>=2$ the cut in @firstcut preserves full tightness.
] <fullytight>
#proof[
 (a) Apply @twoorders, @graphpairs and maximality at the chosen origin.

 (b) The remaining triangle gives a chain. Lift any triangle at $p in A'$ by choosing extensions of its tests at this origin and prepending $x_1-p,y_1$. Apply @tightcut there. The smaller graph is induced, hence threshold.
]

#lemma(number: "29")[
 (a) In either order, if $G(A)$ has $|A|$ cliques, its number $c_k$ of $k$-cliques is $dim cal(P)_k (A)-dim cal(P)_(k-1) (A)$, starting at degree $-1$ with dimension zero. \
 (b) A threshold graph on at least two vertices has either an isolated or a universal vertex, exclusively. The isolated case is equivalent to $sum_k (-1)^k c_k<0$.
] <type>
#proof[
 As in @tight-parity, all cliques are standard, so use @standard (a) and the test at $-1$ for the clique polynomial.
]

Polynomial degrees are invariant under invertible affine changes. Thus a fully tight pair is _isolated_ if one triangle graph has an isolated vertex, equivalently if all do. This includes $m=1$.

== A point outside the hyperplane of the others <apexes>

An _apex_ $rho in A$ has an affine indicator on $A$. Then $A$ spans a pyramid, possibly a segment, with apex $rho$.

#lemma(number: "30")[
 If $m>=1$, $A$ has a chain and $rho$ is an apex, then $A without {rho}$ has affine dimension $m-1$ and a chain of length $m-1$ cut by functions in $hat(B)$.
] <removeapex>
#proof[
 If the chain ends at $rho$, complement the last cut. Its line contains just two points of $A$ since the final bit is injective there. Deleting $rho$ throughout lowers by one each dimension up to its discard, by the affine indicator. At that cut the remaining sets have equal dimension and coincide, since a strict cut lowers dimension. Omit this repetition.
]

#proposition(number: "31")[
 If $(A,B)$ is a fully tight binary pair that is isolated, then $A$ has an apex.
] <apex>
#proof[
 If vertex 1 is isolated in a chain triangle, $|R|=1$ by @tightcut, giving an apex with indicator $xi_1$. Otherwise an isolate survives in $G-1$. By @fullytight and induction on $m$, $A'$ has an apex $rho$ with indicator $h$ of linear part $h_0$.

 If $h_0$ kills $E$, extend $h$ affinely and subtract its constant value on $R$ times $xi_1$. Otherwise every affine bit on $A'$ lifts by @completepair (a), giving
 #eq[$ t,t' in R, quad h_0(t-t')=1 quad ==> quad rho-(t-t') in A' without {rho}. $] <exchange>
 Indeed set $e=t-t'$ and take $phi in hat(B')$. Changing $phi$ to $phi+(epsilon-phi(rho))h$ sets its value at $rho$ to $epsilon=0,1$ and leaves $phi(rho-e)$ unchanged. For either lift the difference across $t,t'$ equals $epsilon-phi(rho-e)$ and lies in ${-1,0,1}$. Thus $phi(rho-e)$ is a bit and @completepair (b) applies.

 A lift of $h$ partitions $R$ into nonempty one and zero sets $R^+,R^-$. Maximize one generic linear functional at $u,v$ on these sets respectively. Then $R^+-v$ and $u-R^-$ meet only at $u-v$, since it maximizes the functional on the first and minimizes it on the second. Counting $rho$ too, @exchange gives
 #eq[$ C=A' inter (rho+E), quad |C|>=|R^+|+|R^-|=|R|. $] <coset>

 *A second triangle.* Start the chain with $A,A',A' without {rho}$ using $xi_1$ and the lift of $h$. Finish by @removeapex. In the resulting threshold graph vertex 2 neighbours 1 since $h_0$ is nonzero on $E$, but is isolated in $G-1$ by @tightcut. Thus every nonneighbour $v!=1$ of 1 is isolated. An edge $v w$ would make the neighbourhoods of $1,w$ incomparable, witnessed by $2,v$. Counting the $q>=1$ isolates and applying @tightcut gives
 #eq[$ |A'|=|R|+q, quad dim E=|N|=m-1-q. $] <counts>
 In $W slash E$ the image of $A'$ spans affinely but @coset leaves at most $q$ points outside $C$. Hence the images form an affine basis with singleton fibres except possibly at $C$. Any other barycentric coordinate pulls back to an apex indicator with linear part killing $E$, the first case.
]

== The sign tables <tables>

#proposition(number: "32")[
 Let $(A,B)$ be a binary pair in $RR^m$ with a chain and sizes in $cal(F)_m$. Then its sign table is that of a threshold graph on $m$ vertices, up to permutations and sign changes of rows and columns.
] <thresholdtable>

#proof[
 Induct from the empty graph at $m=0$. Take the chain endpoint as origin, changing only column signs. For the resulting triangle use colex on $A$ and reverse colex on $B$. By @twoorders, @graphpairs and maximality the graphs are complementary threshold graphs (a missing edge costs at least its own clique). Thus one has an isolate. An isolate on $A$ persists for lex by @type. Otherwise transpose and reverse both triangle lists, carrying reverse colex to lex by index reversal. The frontier is symmetric and transposing back complements the answer.

 By @fullytight and @apex remove an apex $rho$. In affine coordinates on the affine hull of the remaining points with the new chain endpoint of @removeapex as origin, keep the distinct restricted tests oriented to vanish there. Exactly one test in each complementary pair in $hat(B)$ vanishes at the endpoint, giving $|B|$ oriented tests before restriction. Each restricted test has exactly two such lifts in $hat(B)$ since adding or subtracting the apex indicator flips its bit at $rho$ by @completepair. Thus the smaller sizes $(|A|-1,|B| slash 2)$ lie below $cal(F)_(m-1)$ by @chains and @trianglebound and are maximal since @frontstep would lift any improvement. Apply induction. Restoring both lifts gives @doubling, adjoining an isolate. Any column sign change on the base extends to both copies by interchanging them and changing both signs.
]

#verification[
#lean-intro

*Checked in Lean.* The first ten comparisons are about @intro to @examples and @seven.
- #comparison("BinaryProducts", public: true) has @thmA for arbitrary sets of real functions on $d$ coordinates, with the size test also at level zero. It has the sign formulation of @signtable under an upper bound on rank, without a test at level zero. It also proves that $A$ is finite if $B$ spans, and constructs spanning sets of the sizes of $M(s,k)$ for every level.
- #comparison("ProductEquality", public: true) has the equality cases of @thmB for sign matrices and for sets, with the size test also at level zero. The conclusion for sets explicitly requires both origins.
- #comparison("ProductZero", public: true) proves the bound for sign matrices and the equality cases for sign matrices and for sets without a test at level zero. It also proves the converse in @thmB, for every choice of the pivot row and column.
- #comparison("ProductOrigin", public: true) proves the bound for sets without a test at level zero. It has @classes with the forms of the extremal pairs. There are two classes for each eligible model at a positive level and four at $(s,k)=(4,1)$. It also proves when the bound is attained.
- #comparison("ProductPolytopes", public: true) proves @thmC with the loss estimate and the full list at equality, up to affine equivalence. It also proves that the listed polytopes are two-level, their numbers of vertices and facets, and the failure of both weak tests at positive levels whenever the standard example is eligible. It starts from the convex hull of finitely many points that affinely span $RR^d$. Its vertices are the extreme points, and its facets are the nonempty sections by supporting hyperplanes that have affine dimension $d-1$.
- #comparison("ProductFaces", public: true) starts instead with an injective vertex table, marks paired directions and requires the augmented rank and the two face ranks. It derives the losses, balance, antipodal symmetry and the signed model on each extremal facet in dimension at least two.
- #comparison("ProductDirections", public: true) proves @dircount with its equality cases, the numbers in @tab-hulls and the note on the facets through a vertex.
- #comparison("ProductStrict", public: true) proves the statements of @strict, except the one about the polar, which is `strict` in #comparison("ProductPolytopes", public: true).
- #comparison("ProductBasic", public: true) gives the bounds 17 and 26 in @origin. #comparison("ProductBasicSharp", public: true) lowers 26 to 25 and proves attainment at both ranks, and with it @sharpseven.

Nine comparisons cover @splitgraph through @repetitions, @levelone and @choice.
- #comparison("ProductSplit", public: true) proves the completion in @splitgraph for rank at most $h+1$, $h>=5$, $a>=b>h+1$ and $a b>A$, including uniqueness of the width parameters. It also proves completeness for full split graph tables and the pivot assertion for binary pairings.
- #comparison("ProductDeletion", public: true) proves the deletion conclusion of #link(<common-deletion>)[common deletion], feasibility for $ell>=1$ and the maximum for both requirements in @lost when $ell>=2$. #comparison("ProductFurther", public: true) covers every $ell>=1$, the crossover and @tab-loss, and also gives the displayed labelled count of @entrywise.
- #comparison("ProductSpectrum", public: true) proves the two largest products in @nextproduct and, above $D_2$, the dimensions and the deletion criterion. #comparison("ProductCounts", public: true) gives the classification and counts of @entrywise, and #comparison("ProductPopulation", public: true) the weights, population bounds and rates of @repetitions.
- #comparison("ProductGraphs", public: true) has the statements of @cliques and @rectangles about graphs, origins and rectangles. It also proves the level-zero equality cases and the level-one product bound for every graph other than the empty and complete graphs. #comparison("ProductClasses", public: true) is about @fig-pivot.
- #comparison("ProductLevelOne", public: true) proves @stability, and with it the remark on level one in @thmC.

Six comparisons are about @thmD, @maximal and @extremal.
- #comparison("ProductMaximalPairs", public: true) proves the first two statements of @thmD, with two-level polytopes as in `ProductPolytopes`. It also proves that the pairs in @thmD are exactly the maximal ones, the lists in @tab-maximal, and @explicitbound.
- #comparison("ProductExtremalPolytopes", public: true) proves the last statement of @thmD. It also has the statements on prisms and bipyramids in @upperpairs, with their linear forms, and proves that every sequentially Hanner polytope is two-level and that every pair in @thmD belongs to one.
- #comparison("ProductTrianglePairs", public: true) proves @graphpairs, @trianglebound and @largeside. It also has @antichain, @frontstep and the symmetry of $cal(F)_m$, that each element of $cal(F)_m$ is the pair of a threshold graph, the inequality in @explicit for all binary pairs whose sets span $RR^m$, and the bound for $m<=4$ in @notriangle.
- #comparison("ProductStandardSets", public: true) proves @standard and @twoorders.
- #comparison("ProductTightPairs", public: true) proves Lemmas @cut[] to @removeapex[] and @apex. It also has the smaller pair of @firstcut with @cutsizes, and the equivalence of chains and triangles in @chains.
- #comparison("ProductThresholdTable", public: true) proves @thresholdtable.

Four more concern @all-pairs and its consequences.
- #comparison("ProductSizes", public: true) proves the exact size assertion and the simultaneous increase in @all-sizes, the presence of both zero types and equality of the two ranks at a maximal pair, both assertions of @all-shapes and the bound after adding the origins for arbitrary spanning pairs of sets. It also covers rank zero in the binary statement. Its `Tests.lean` checks the example in @remove-edges before adjoining zero types, the opening size thresholds and the smallest ranks.
- #comparison("ProductEnvelope", public: true) proves the few-column bound and its attainment, and the corresponding inequality for spanning pairs of sets.
- #comparison("ProductSizeEquality", public: true) proves @apex-parity, the integer factorization and rank over every integral domain, and the entrywise classification in @all-sizes for binary and sign tables. It also verifies rank, distinctness and binary entries for the incidence matrix of any graph. Its tests include the $9 times 8$ maximal pair at rank four and the failure of the triangle and rank assertions outside maximality.
- #comparison("ProductOrders", public: true) proves the backward test for feasible basic dimensions, @all-orders, attainment at every intervening order, the twelve values in @balance and the size-based bounds on disjoint rectangles in @partition, in particular 25 and 37. Its `triple_example` proves that the $20 times 12$ matrix in @partition has real rank six and needs exactly twelve rectangles both for covering and for partitioning. These checks do not include the two stronger OpenGoat bounds or the rank-six upper bound in @twelve. It permits repetitions and zero lines for the partition bound. An unused rectangle is allowed to be empty.

Six more are about @all-equality, @quotas and @filter.
- #comparison("ProductParityGraphs", public: true) proves the assertions of @tight-parity for all parity labels of a table at a maximal pair. The two graphs are complementary threshold graphs, the standard sets are their cliques, and the isomorphism types do not depend on the labels. It also has @plane-directions and @fold-halves.
- #comparison("ProductReconstruction", public: true) proves that the sign table of a threshold graph determines the graph up to isomorphism. Its first program recovers a graph, labels and signs giving every entry of such a table or of any zero-one table at a maximal pair. On the latter input the second program finds a triangle and the integer coefficients of all columns. Any exceptional row or any valid cut, respectively, works. For $m>0$ each procedure finds one on at least one side.
- #comparison("ProductQuotas", public: true) proves @query-prop, including both multiplicities. For $0<=x<=2^m$ it bounds the number of integer operations and the bit length of the integers. For $x>2^m$ the program reports that there is no graph.
- #comparison("ProductOscillation", public: true) proves @oscillation, for graphs and for polytopes, and @two-runs.
- #comparison("ProductShortList", public: true) proves @short-list for $m>=4096$, including the error, the number of integer operations and the bit length bound for a program returning the value and the run lengths.
- #comparison("ProductComplete", public: true) proves @complete-count for both kinds of tables. It also bounds the total number of complete reduced sign tables over ranks one to $r$, counting each class twice for the two choices of which side to call the rows.

The three comparisons about @quotas share `ProductQuotaProof`. The other three use `ProductParityGraphsProof`, `ProductReconstructionProof` and `ProductCompleteProof`. The earlier comparisons use `BinaryProductProof`. Separate files contain #lean-proof("ClosestPair")[the first cut], #lean-proof("Fibre")[the fibre estimate], #lean-proof("Hierarchy")[the hierarchy], #lean-proof("EqualityExclude")[the non-strict comparisons] and #lean-proof("Classification")[the reconstruction]. The five files with names beginning `Polytope` contain the geometry of @polytopes. Those beginning `LevelOne`, `Origin` and `Direction` belong to the comparisons with these words in their names. Those beginning `More` belong to `ProductZero`, `ProductStrict`, `ProductGraphs` and `ProductFurther`, and those beginning `Front` to the six comparisons about @thmD and to `ProductSizes`, `ProductSizeEquality` and `ProductOrders`. The files `FrontCommon` and `FrontCover` contain the shared-edge estimate and the simultaneous increase. For @nextproduct see `SpectrumRunner.lean`, `SpectrumWitness.lean` and `SpectrumUnique.lean`, for the labels in @entrywise `SpectrumRealize.lean`, and for @repetitions `LongWeight.lean`, `LongCounts.lean` and `SixCounts.lean`. The public repository has only the proof files of the comparisons with a link.

*Proved only on paper.* Theorems @near-table[] and @central-bound[] and the accompanying lemmas and corollaries from @near-products through @nonhanner-bound have no Lean comparison. They use the earlier completion in @splitgraph, and the proof of @near-table uses a finite integer check. The counts for the triangle times a cube already follow from `models` in `ProductDirections`. The sharp threshold and uniqueness in @central-bound are proved here.

The #link(<fixed-coordinate>)[fixed-coordinate bound] and the direct proof joining the halves in @intro have no Lean comparison. There is no separate comparison for completeness of arbitrary graph tables in @splitgraph, the width estimates in #link(<common-deletion>)[common deletion] or the example at the cutoff for $|F|$ in @nextproduct.

No comparison states Lemmas @lifts[] to @gain[] or the displays @levelbelow, @singles and @last. The projection proof uses the same numerical last step as @product-from-pairs. The Lean comparisons give Theorems @thmA[] and @thmB[] by their own projection argument. No comparison states the remarks on particular levels in @signtable, that no pair passes the test at level four in dimension eight and that the bound fails at $k=5/2$ in dimension six and at $k=1/2$ in dimension four.

Every numbered statement of @maximal and @extremal is in a comparison. No comparison states the finite counts through dimension 26 in the note after @thmD and at the end of @hanner, the example in $RR^3$ in @notriangle, or the reports of the dimension-five enumeration in @previous and @notriangle. Of the numbered displays in these two sections the comparisons state only @antichain, @frontstep and @cutsizes. The display @tri is a definition, and the others are steps in the proofs.

For the classification in @all-equality, Lean uses the existence of an isolated vertex under a change of basis. It uses a column argument for the number of common edges. It does not separately compare the intermediate rank in @common-edges or the edge replacement proof. No comparison states the value of $R_m (alpha)$ in the proof of @oscillation, the index of one vertex or facet normal after @query-prop, or the lower bound on the number of complete binary tables after @complete-count.

*Differences.* The size tests are doubled to avoid a negative natural exponent. In `ProductEquality` and `ProductZero` both signs of each row and column are present, and a pair of bijections must preserve every entry. Passing between this formulation and independent changes of orientation is valid since the tables are reduced. The proof of @thmC in Lean takes the normals of the facets as the extreme points of the dual body. At equality it passes to the centre of symmetry, where the vertices and normals form one table with both signs, so it does not choose a facet. `ProductTightPairs` allows any linear coordinates on the hyperplane $W$ of @firstcut. It numbers the vertices of $G$ and those of $G'$ from zero, so the vertex $l$ of $G'$ is the vertex $l+1$ of $G$. The bound for $m<=4$ in @notriangle includes $m=0$, where both sets are ${0}$. The proofs of @maximal and @extremal in Lean work with functions with values zero and one on the points of $A$ in place of the vectors in $B$. For the bound in @thmD the triangle comes from combinations of the functions of the facets with nonnegative coefficients, without a flag of faces. At the end of the proof of @apex one linear map takes the place of the images in $W slash E$. The programs in `ProductReconstruction`, `ProductQuotas` and `ProductShortList` are functions defined in the statement files. The operation bounds use the costs assigned there. For instance, `ProductQuotas` counts a list lookup as one operation. The Python programs below are separate implementations.

*Computed.* The proof of @near-table uses the integer check displayed there at six values of $s$. The program `near_equality.py` repeats it, tests the numerical estimates of @near-cut and @near-iteration through $s=400$ and verifies the exception at $s=33$. Apart from @near-table, and the sentence of @near-poly that applies it, no numbered result of this paper rests on a computation outside Lean. The rank-six upper bound in @partition uses the finite calculation in @twelve. The bound of twenty in @twenty uses this input. The example in @sixteen uses a separate finite check of the printed charges and masks. The #release-file("papers/binary-products/enumeration/arguments/BasicCensus.md")[accompanying notes] give a second census over the reals. The remarks on dimension five in @previous and @notriangle use the list of Pullagurla. The general bound of `ProductSizes` also covers that dimension independently of the list. The finite check printed in @hanner tests when the two last steps first agree. The program `unique_threshold_graphs.py` checks the same conclusion by keeping all construction words at maximal pairs through $m=25$.

The other programs test results proved above, and no proof uses them. `parity_witness.py` and `threshold_table.py` compute the graphs of @all-pairs and @all-equality, `frontier.py` implements @query-prop, @all-orders and @short-list, and `complete_table.py` the encoding in @filter. Three more test @maximal and @extremal on random pairs and small graphs. `compare_polytope_lists.py` finds the maximal pairs of @thmD in the #link(lists)[lists of all two-level polytopes] of dimension three to eight, each with just one polytope. It does not check that the lists are complete. The #release-file("scripts/binary_products/README.md")[README of the programs] has commands, outputs and what no program tests.

#lean-checks(statements: 173, "ProductSizeEquality", "ProductOrders", "ProductSizes", "ProductEnvelope", "BinaryProducts", "ProductEquality", "ProductZero", "ProductOrigin", "ProductPolytopes", "ProductFaces", "ProductDirections", "ProductStrict", "ProductBasic", "ProductBasicSharp", "ProductSplit", "ProductDeletion", "ProductFurther", "ProductSpectrum", "ProductCounts", "ProductPopulation", "ProductGraphs", "ProductClasses", "ProductLevelOne", "ProductMaximalPairs", "ProductExtremalPolytopes", "ProductTrianglePairs", "ProductStandardSets", "ProductTightPairs", "ProductThresholdTable", "ProductParityGraphs", "ProductReconstruction", "ProductQuotas", "ProductOscillation", "ProductShortList", "ProductComplete")
]

#ai-disclosure(
  read: 26, of: 173,
  written: [Theorems @near-table[] and @central-bound[], on tables near equality and on two-level polytopes with a large product, have written proofs only. So have the lemmas and corollaries that accompany them. The proof of @near-table also uses an integer computation outside Lean.],
)

#references()

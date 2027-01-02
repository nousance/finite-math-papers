#import "../../template/article.typ": *
#show: article.with(
  title: "Three terms for the corank of random sign matrices",
  display-title: [Three terms for the corank of#linebreak()random sign matrices],
  short: "Three terms for the corank of random sign matrices",
  category: "Probability and combinatorics",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  series: "Companion to Paper 4",
  version: 1,
  keywords: ("random matrices", "corank", "rank deficiency", "anticoncentration"),
  msc: ("60B20", "15B52", "60C05"),
  abstract: [
    For an $n times n$ matrix of independent fair signs and fixed $k ≥ 2$, the probability of real corank at least $k$ is asymptotic to $(2 slash k!) n^(2k) 2^(-k n)$. We give the full polynomials multiplying the first three exponential terms, with an exponentially smaller error. The same expansion holds for exact corank. After signed copies, the next contributions come from vanishing sums of four or six signed rows and from three equal pair sums, and likewise for columns. Lean proofs accompany the probability statements.
  ],
)

= Introduction <intro>

#opening[
  How can an $n times n$ matrix of independent fair signs lose two dimensions? Two disjoint pairs of equal or opposite rows suffice, as do three rows equal up to sign. Fix the labels and relative signs. Either pattern then has probability $4^(-n)$. The pairs have more placements, but we must count the triples too before we can see a smaller exponential term. We find the first three terms for every fixed corank $k≥2$, counting both rows and columns.
]

Write $S(n,b)$ for the Stirling number of the second kind, counting partitions of $n$ labels into $b$ nonempty blocks. Set $N_j (n)=S(n,n-j)$ for $0 ≤ j ≤ n$ and zero otherwise, so $N_0 (n)=1$. Put $a=2^(-k)$ and $C_s (v)=binom(v,s)$, zero for #box[$v<s$]. Define
$
  F_k (n) &= 2^(k+1) N_k (n), \
  G_k (n) &= 2^(k+3) N_(k-1)(n) C_4 (n-k+1), \
  H_k (n) &= 2^(k+5) N_(k-1)(n) C_6 (n-k+1) \
  &quad + 15 dot 2^(k+4) N_(k-2)(n) C_6 (n-k+2).
$
#theorem(number: "1", main: true)[
  Let $M_n$ have independent entries uniform on $lr({-1,1})$. Set $D_k=lr({rk_bb(R) M_n+k≤n})$. For every fixed integer $k≥2$ there is a constant $C_k^*>0$ such that, for all $n≥0$,
  $
    abs(pr(D_k)- F_k (n) a^n - G_k (n) (frac(3,4)a)^n - H_k (n) (frac(5,8)a)^n)
      ≤ C_k^* (frac(121,200)a)^n .
  $
  This also holds with the event $rk_bb(R) M_n+k=n$, allowing a different constant.
] <main>
The leading polynomial has degree $2k$. Keeping only its highest power of $n$ would hide both smaller exponential terms. At $k=2$ the two probabilities both equal
$
 (24 C_4 + 8 C_3) (1/4)^n + (480 C_6 + 320 C_5) (3/16)^n
 \
 quad + (3584 C_8 + 2688 C_7 + 960 C_6) (5/32)^n + O((29/200)^n),
$
where $C_s=C_s (n)$. In the last polynomial $960 C_6$ counts configurations on six labels with no proportional pair. They arise when three signed pair sums agree. For large $n$ their contribution alone exceeds the error bound. @counting explains why they have the same exponential base as a vanishing sum of six signed rows or columns.

*Fair bits.* For independent fair entries in $lr({0,1})$ over the reals, replace $n$ by $n+1$ on the right. In an $(n+1) times (n+1)$ sign matrix, use the first row and column to make that border all ones by sign changes. Given the original border, the interior signs remain independent and fair. Subtracting the first row from the others leaves a fair bit matrix multiplied by $-2$. The pivot adds one to its rank, preserving corank.

#caveats[The cutoff and constants may depend on $k$. The estimate covers neither growing $k$ nor square corank one.]

Our proof uses the kernel estimate #link(<kernel>)[(K)]. The Lean proof of @main takes a different route, described under Verification.

== Previous work

Jain, Sah and Sawhney #cited("JSS")[Theorem 1.1] proved the exponential rate for fixed corank of Bernoulli matrices. Song and Wang #cited("SW") extend the rate to growing corank in a restricted range. Hunter, Kwan, Sauermann and Sawhney #cited("HKSS") give a uniform exponential bound. Hu, Song and Wu #cited("HSW") treat the leading constant for square corank one. Xie #cited("X")[Theorem 7] (see also the #link("https://github.com/XinyuanXie-hub/BooleanThreshold")[formalization]) estimates dependence of fewer than $n$ sign vectors of length $n$, with an exponentially smaller error after the pair term. Kahn, Komlós and Szemerédi #cited("KKS")[§1.1] already suggest that dependencies of four rows or columns give the next term for square matrices. For at most $n-C$ sign vectors of length $n$ they obtain the four-row correction #cited("KKS")[remark after Corollary 4].

After Conjecture 1.2, #cited("JSS")[#link("https://arxiv.org/pdf/2103.02467v1#page=2")[preprint v1, p. 2]] discuss a stronger prediction. Without a zero atom, a literal reading would require a single block of $k+1$ proportional rows or columns. A union bound gives $O_k (n^(k+1) 2^(-k n))$ for this event. Already the disjoint pairs in @polynomial, with intersections bounded in @square, exceed this order for $k≥2$. Conjecture 1.2 itself concerns the exponential rate and is consistent with @main.

== Outline of the proof

@polynomial explains the leading coefficient. To find the next two, we count spaces of relations. Counting ordered equations would count the same space many times, for instance when two equations say that three pair sums coincide.

@reduction[Sections]–@square[] justify this count up to a prescribed exponential error. We first treat rectangles. On a bounded set of rows, either the full rank loss is already visible or the remaining rows must supply another dependence. We then remove one row to reduce the square case to a rectangle.

The reduction allows small changes in the entry law. In @counting we specialize it to fair signs and enumerate all spaces above $23/40$ of the leading base. This proves @main.

= Why the polynomial matters <polynomial>

At $k=2$, fix four row labels. There are three ways to pair them and four choices of relative signs. On three labels a triple has four choices of signs relative to the first row. Thus the counts are $3 dot 4 binom(n,4)$ and $4 binom(n,3)$. Each pattern costs $4^(-n)$, so even the triple contribution dominates every polynomial times $(3/16)^n$. Columns double the counts. We bound intersections in @square.

#figure([
  #let node(x,y,i) = place(top+left, dx:x, dy:y, circle(radius:8pt,fill:soft,stroke:0.7pt+teal)[#text(size:8pt, fill:ink, sans(str(i)))])
  #let joins(x,y,dx,dy) = place(top+left,dx:x+8pt,dy:y+8pt,line(end:(dx,dy),stroke:1.1pt+teal))
  #let picture(a,b) = block(width:100%,height:67pt,fill:rgb("#f7faf9"),radius:3pt,inset:(x:7pt,y:6pt))[
    #a
    #place(bottom+center,text(size:9pt,fill:aside,sans(b)))
  ]
  #grid(columns:(1fr,1fr,1fr),gutter:7pt,
    picture([
      #joins(24pt,1pt,0pt,22pt)#joins(85pt,1pt,0pt,22pt)
      #node(24pt,1pt,1)#node(24pt,23pt,2)#node(85pt,1pt,3)#node(85pt,23pt,4)
    ],[Two copy pairs]),
    picture([
      #joins(20pt,11pt,35pt,0pt)#joins(55pt,11pt,35pt,0pt)
      #node(20pt,11pt,1)#node(55pt,11pt,2)#node(90pt,11pt,3)
    ],[A copy triple]),
    picture([
      #for x in (14pt,55pt,96pt) { joins(x,1pt,0pt,22pt) }
      #place(top+left,dx:39pt,dy:14pt)[$=$]
      #place(top+left,dx:80pt,dy:14pt)[$=$]
      #node(14pt,1pt,1)#node(14pt,23pt,2)#node(55pt,1pt,3)#node(55pt,23pt,4)
      #node(96pt,1pt,5)#node(96pt,23pt,6)
    ],[Three equal pair sums]),
  )
], caption: [Nodes index rows. Edges in the first two panels impose equality up to sign. In the third, each edge denotes a sum of two signed rows. Its two equations need not force a copy.]) <patterns>

For general $k$, a partition into $n-k$ blocks uses at most $2k$ indices in nonsingleton blocks. Equality requires $k$ disjoint pairs. The unsigned count from these is
$
  frac((2k)!, 2^k k!) binom(n,2k) = frac(n^(2k),2^k k!) + O_k (n^(2k-1)).
$
The other partitions contribute $O_k (n^(2k-1))$, since they use fewer labels in nonsingleton blocks. Multiplying by $2^k$ relative signs and two choices of side, @main gives the same leading term for the tail and the point probability,
$
  pr(D_k) ∼ frac(2,k!) n^(2k) 2^(-k n).
$

#include "terms-reduction.typ"

= Counting the three largest masses <counting>

Apply #link(<reduction-theorem>)[the reduction theorem] with fair signs, $d=k$, $j=0$ and $theta=23/40$. For each listed space $H$ put $V=H^perp$ and $beta=2^k h(H)$. Thus $beta$ is the fraction of free sign inputs that give sign outputs. We count each space with $beta>23/40$ once. It suffices to take $n>k$, since the constants absorb a finite initial range.

== Removing copies

On $V$, group proportional coordinate functions into classes. A successful sign vector rules out zero functions and forces each proportionality factor to be a sign. Keep the least label of each class. A class of size $s$ gives $s-1$ copy equations and $2^(s-1)$ sign choices. Projection to the representatives preserves dimension, and each sign solution lifts uniquely. Hence $beta$ is unchanged.

Of the $k$ independent equations, suppose $r$ remain after deleting the copies. This leaves $b=n-k+r$ representatives. Call the remaining equations on their active coordinates the *core*. By @normalized each pivot output is a signed sum of one, three, five or seven distinct free coordinates. One term would give a copy. Seven terms succeed with probability $35/64<23/40$. Only lengths three and five remain.

On the common support of two forms, the coefficient signs agree up to one overall reversal. Otherwise a two-by-two minor would have absolute value two, contrary to @normalized. We may therefore make both forms positive by sign changes. Equal supports would give copies.

== The two-form check

To test two forms of lengths $u,v$ sharing $h$ variables, condition on the sum $s$ of the shared signs. Write $D_l (s)=2^(-l) binom(l,(l+s)/2)$, with invalid binomials zero. The chance that $l$ further signs complete the sum to a sign is $T_l (s)=D_l (1-s)+D_l (-1-s)$. The two remaining sums are independent, so joint success has probability
$
   sum_(s=-h)^h D_h (s) T_(u-h)(s) T_(v-h)(s).
$
The table leaves impossible overlaps of distinct supports blank.

#align(center)[
  #table(columns: (75pt,59pt,59pt,59pt,59pt,59pt),align:center,
    tcell[Lengths], tcell[$h=0$],tcell[$1$],tcell[$2$],tcell[$3$],tcell[$4$],
    [$3,3$], [$9/16$], [$9/16$], [$5/8$], [], [],
    [$3,5$], [$15/32$], [$15/32$], [$1/2$], [$9/16$], [],
    [$5,5$], [$25/64$], [$25/64$], [$13/32$], [$7/16$], [$1/2$],
  )
]

Only one entry exceeds $23/40$. A five-term form must occur alone. Any two surviving forms are triples sharing two variables, say $x_1+x_2+x_3$ and $x_1+x_2+x_4$ after sign changes.

== The surviving cores

When $x_1≠x_2$, both triples succeed. When $x_1=x_2$, they need $x_3=x_4=-x_1$, contributing $1/8$ to the unconditional probability.

Could a third triple survive? If it omits either common variable, its three inputs remain independent fair signs given $x_1≠x_2$. Its conditional success probability is $3/4$, so joint success is at most $3/8+1/8=1/2$. If it uses both common variables, it prescribes one further independent sign when $x_1=x_2$. This gives at most $1/2+1/16=9/16$. Both bounds fall below the cutoff.

A single form of length three or five gives one signed sum of four or six coordinates equal to zero. The two-triple case says that three signed pair sums are equal. Its two-dimensional space of equations contains no two-coordinate relation. Its coefficient vectors have the form
$
     (u+v,u+v,-u,-u,-v,-v)
$
up to permutation and sign changes. This is the two-parameter pattern noted by Arratia and DeSalvo #cited("AD")[§3].

Let $s$ be the number of active representatives and $U$ the number of distinct signed cores on a fixed labelled $s$-set. The list is now complete.
#align(center)[
  #table(columns:(156pt,43pt,43pt,53pt,64pt), align:(left,center,center,center,center),
    tcell[Core],tcell[$r$],tcell[$s$],tcell[$beta$],tcell[$U$],
    [Copies only], [$0$], [$0$], [$1$], [$1$],
    [One four-term sum], [$1$], [$4$], [$3/4$], [$8$],
    [One six-term sum], [$1$], [$6$], [$5/8$], [$32$],
    [Three equal pair sums], [$2$], [$6$], [$5/8$], [$480$],
  )
]
For a single sum there are $2^(s-1)$ orientations up to global reversal. In the pair-sum case the directions of the columns of an equation matrix recover the three pairs. With the pairs ordered, the directions are $e_1,e_2,-e_1-e_2$. An invertible change of basis preserving the three lines must be scalar. Thus only global reversal is redundant. There are $15 dot 2^5=480$ choices. The fair one-column mass of the equalities is $(1/2)^3+2(1/4)^3=5/32$, giving $beta=5/8$.

== Proof of Theorem 1

Choose the side, the partition into copy classes, the relative signs, the active representatives and the signed core. Each table row thus gives the following count of spaces over both sides,
$
   2 S(n,b) 2^(k-r) binom(b,s) U, quad b=n-k+r.
$
The space and side recover all these choices. Multiplying each count by $(a beta)^n$ and collecting equal bases gives the three terms of @main. The last two rows have the same base, with the three-pair pattern contributing $480$ per six-set on each side. The error has base at most $(23/40)a$, strictly below $(121/200)a$ and, for $k=2$, below $29/200$. Enlarge the constants for finitely many small dimensions. #h(1fr)$square$

#verification[
#lean-intro

*Checked in Lean.*
- #comparison("Expansion") has seven statements: @main for the tail and for exact corank, the form at $k=2$ for both with the error base $29/200$, the leading term of both as in @polynomial, and the three terms for the tail of fair bits.
- #comparison("ExpansionTermsBits") has five. They transfer the tail, the exact corank and the form at $k=2$ to fair bits by the exact border identity.
- #comparison("ExpansionTermsReduction") has fourteen: the reduction theorem in the form given here, also uniformly in the law, and Lemmas 1–5.
- #comparison("ExpansionReduceSteps") has eighteen: the displayed costs before @kernels, the rule for adaptive choices and each step of @rectangular.
- #comparison("ExpansionReduceSquare") has fifteen: each step of @square, and the reduction theorem derived from these steps, Lemmas 1–5 and #link(<kernel>)[(K)].
- #comparison("ExpansionTermsCounts") has ten on @counting: the two tables, their completeness, the number of spaces in each row, and the sum over both sides, which is exactly the three terms of @main.
- #comparison("ExpansionInput") has one, the estimate #link(<kernel>)[(K)]. It explicitly specifies each entry weight and the fresh-row atom at any real center. The retained block has between $N-J$ and $N$ rows for arbitrary fixed $J$. An incompressible vector is a Euclidean unit vector farther than $nu$ from every vector supported on at most $alpha N$ coordinates. The theorem assumes $N delta^2≤T$. Its specialization at zero bias and zero density suffices for @main.
- #comparison("ExpansionGeometry") has four. The affine version of @normalized states that if $A x+t$ is a sign vector for more than half of the input cube, then $A$ is totally unimodular and every row uses at most seven inputs. The comparison also treats the normalized homogeneous equations and gives a counterexample at exactly half of the cube. It contains no claim about the asymptotic error.

The separate supplement sharpens the remainder analysis and proves an optimality result for sampling on a union of witnesses. The finite probability calculation for that result, #comparison("ExpansionSampling"), is independent of @main and is not counted below.

*Proved only on paper.* No numbered result. The comparison with the prediction of #cited("JSS") in the introduction rests on a union bound that has no Lean statement for signs. For fair bits #comparison("LawPairs") of Paper 2 states the corresponding fact.

*Differences.* The argument above uses the kernel estimate #link(<kernel>)[(K)] and a finite localization argument. The Lean proof of @main uses an earlier decomposition into copies and small signed relations, with separate estimates for the remaining configurations. It obtains a strict rate below $(121/200)2^(-k)$ for the tail error and absorbs the finite initial interval. To transfer to the point probability it uses the next tail at any strictly larger base than $2^(-k-1)$. A dedicated proof at corank two gives $29/200$ for that case.

The statements of @main count all Boolean $n times n$ arrays, interpreting true and false as real signs, and divide by $2^(n^2)$. They use the additive predicate $rk M+k≤n$, which remains correct when $n<k$. For exact corank they use equality. The coefficients use Mathlib’s ordinary Stirling numbers. The solution identifies the count with the formal copy labels via
  $
    N_(d+1)(n+1) = N_(d+1)(n)+(n-d)N_d (n)
  $
  for $0≤d≤n$, with the usual zero boundary and $N_0 (n)=1$. The first term makes the last label a singleton. In the second term the last label joins one of the $n-d$ existing blocks.

Lean has two proofs of the reduction theorem, one from separate estimates for each shape and one that follows @rectangular and @square step by step. It proves @scalar by characteristic functions, not by the argument given here.

*Computed.* No proof rests on a computation outside Lean.

#lean-checks(statements: 74, "Expansion", "ExpansionTermsBits", "ExpansionTermsReduction", "ExpansionReduceSteps", "ExpansionReduceSquare", "ExpansionTermsCounts", "ExpansionInput", "ExpansionGeometry")
]

#ai-disclosure()

#references()

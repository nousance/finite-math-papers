#import "../../template/article.typ": *
#import "terms-figure.typ": chart
#let expBase = math.op("base")
#let named(name, body) = block(above: .95em, below: .9em, breakable: true)[
  #text(weight: "bold", fill: teal, name)#h(.3em)#body
]
#show: article.with(
  title: "A finite expansion for rank deficiency with rare zeros and biased signs",
  display-title: [A finite expansion for rank deficiency#linebreak()with rare zeros and biased signs],
  short: "Finite expansions for rank deficiency",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  series: "Supplement to Paper 4",
  version: 1,
  keywords: ("random matrices", "corank", "rank deficiency", "anticoncentration"),
  msc: ("60B20", "15B52", "60C05"),
  abstract: [
    For fixed rank deficiency, we count the relation spaces above half the leading exponential base. In a square matrix of fair signs, five bases exceed this cutoff at corank two. The last two are $9/64$ and $35/256$. The remainder is eventually positive and has base $1/8$. Rare zeros and a small sign bias change the weights of the same spaces. We find the limiting shares of the leading configurations when both effects matter and give an optimal conditional sampling rule.
  ],
)

= Introduction <intro>

#opening[
  Which relations explain a loss of rank in a sign matrix with rare zeros? In a fair square matrix, two disjoint pairs of equal or opposite rows can cause a loss of two dimensions. Three rows equal up to sign can do it too. The pairs use more labels, so there are more places to put them. Zeros can reverse that advantage. We count the spaces of relations above half the leading exponential base and show how to reweight them when the entry law changes.
]

Let $m=n-j$, with $j≥0$ fixed. Let $M$ be an $m times n$ real matrix with independent entries distributed as
$
  pr(X=0)=rho_n, quad pr(X=±1)=(1-rho_n)(1/2±delta_n).
$
Assume $rho_n→0$ and $sup_n n delta_n^2<infinity$. A $d$-plane $H subset.eq bb(R)^m$ specifies $d$ independent row relations. A *left witness* occurs when every column lies in $H^perp$. For a square we also count right witnesses by transposition. Write $h(H)$ and $h_n (H)$ for the probability of $H^perp$ under fair signs and the actual column law, respectively. Set $a_d=2^(-d)$, $beta_H=2^d h(H)$ and $b_d=a_d/2$.

#theorem(number: "A", main: true)[
  Fix $d≥1$ if $j≥1$, and $d≥2$ if $j=0$. Let $c=1$ for a proper rectangle and $c=2$ for a square. For both real rank at most $m-d$ and real rank exactly $m-d$, the probability is
  $
     c sum_(H : beta_H>1/2) h_n (H)^n + R_n,
     quad limsup_(n→infinity) abs(R_n)^(1/n) ≤ b_d .
  $
  Take each distinct relation space once. Up to relabelling the list is finite. Each space has at most $2d+6$ active coordinates, a sharp bound for sufficiently large $m$.
] <full>
For the probability estimate take $theta=1/2$ in #link(<reduction-theorem>)[the reduction theorem], proved in @reduction[Sections]–@square[]. @counts gives the support bound and evaluates the sum for fair signs. @positive determines the sign and exponential base of the remainder. For its leading coefficient at fair signs see Paper 4 #cited("RG")[Theorem 1] at corank two and the Lean proofs for all cases (see @maximal).

#caveats[We fix the deficiency $d$ and dimension difference $j$. We give no explicit size from which the listed systems dominate.]

#note[*Status.* @full to @maximal, @oriented and @reduction-theorem are proved in Lean. The Lean proof of the expansion uses other estimates in place of @scalar to @prescribed. Lean proves these lemmas too, and a second Lean proof of the reduction theorem uses them and follows @rectangular and @square step by step.]

== Previous work

For Bernoulli entries, #cited("JSS")[Theorem 1.1] and #cited("SW") give exponential rates and #cited("HKSS") give a bound for all coranks. The first-order singularity results in #cited("HSW") and the rectangular dependence result in #cited("X")[Theorem 7] (see also the #link("https://github.com/XinyuanXie-hub/BooleanThreshold")[formalization]) concern one relation. A four-row correction appears in #cited("KKS"). The problem here is to count entire spaces of relations, with several successive exponential scales. @established compares the list with known cube-section sizes.

== Outline of the proof

@scales[Sections]–@causes[] count the spaces, starting with corank two. @window[Sections]–@conditional[] compute their weights and conditional shares when zeros and bias compete. The proof of @positive in @sign compares missed matrices with overlaps. That comparison gives the optimal sampling rule in @sampling. In @support we count the largest supports at the cutoff.

The probability estimates underlying these arguments come last. @reduction[Sections]–@square[] prove the reduction used here and in the companion on three terms. They also bound omissions and overlaps separately, which we need for conditioning.

= Five scales at corank two <scales>

For a square matrix of fair signs at $d=2$, write $C_s=binom(n,s)$. Multiply each coefficient below by $p^n$ and add. By @full this gives both the tail and the exact probability up to a remainder of base at most $1/8$.
#align(center)[
  #table(columns:(70pt,181pt,127pt),align:(center,left,left),
    tcell[Base $p$],tcell[Coefficient on both sides],tcell[Active class sizes],
    [$1/4$],[$24C_4+8C_3$],[$(2,2)$ or $(1,1,1)$],
    [$3/16$],[$480C_6+320C_5$],[$(2,4)$ or $(1,1,3)$],
    [$5/32$],[$3584C_8+2688C_7+960C_6$],[$(2,6),(1,1,5),(2,2,2)$],
    [$9/64$],[$4480C_8+8960C_7$],[$(4,4)$ or $(1,3,3)$],
    [$35/256$],[$23040C_10+18432C_9$],[$(2,8)$ or $(1,1,7)$],
  )
]

To check the table directly, write two independent equations on the active set in normalized pivot form. Up to sign, their columns are $(1,0),(0,1),(1,1)$ or $(1,-1)$ by @normalized. The two diagonals cannot occur together, since their determinant has absolute value two. Thus the active labels split into two or three *directions* of parallel equation columns. Later we group labels by a different rule, according to which coordinate functions agree up to sign.

With two directions the two signed sums vanish separately. With three, choose signs so the three sums agree. Write $D_s (u)=2^(-s) binom(s,(s+u)/2)$, with invalid binomials zero. The two masses are $D_i (0)D_j (0)$ and $sum_u D_i (u)D_j (u)D_l (u)$ for class sizes $i,j$ and $i,j,l$ respectively. Evaluate these for positive sizes totalling at most 16, the initial bound from @normalized. The program `count_spaces.py` checks all possibilities (see Verification).

On $s$ given labels count partitions of the indicated sizes. For two directions we may reverse each independently, leaving $2^(s-2)$ orientations. With three, any linear change fixing the three individual lines is scalar, so only simultaneous reversal is redundant. This leaves $2^(s-1)$ orientations. For instance $(4,4)$ gives $35$ partitions, $64$ orientations and two choices of side, hence $4480$.

#note[*Why two more scales appear.* The error base $29/200=0.145$ in the companion on three terms exceeds both $9/64=0.140625$ and $35/256=0.13671875$. To resolve them we need the smaller error in @full. Counting relation spaces alone gives only a lower bound up to overlap errors.]

= Which spaces enter the sum? <spaces>

To count in arbitrary defect, start with the fair sign vectors in $V=H^perp$, of dimension $k=m-d$. Call a coordinate *active* if it occurs with nonzero coefficient in some equation defining $V$.

== Established intersection sizes <established>

For $k>0$ and $beta_H>1/2$, choose a successful sign vector and flip coordinates to put the all-ones vector in $V$. The map $x↦(bold(1)+x)/2$ identifies the sign and binary sections of $V$. Complementation pairs binary vectors with opposite last bits. The vectors ending in zero form the binary section of
$
   W=lr({y in bb(R)^(m-1) : (y,0) in V}), quad dim W=k-1.
$
Conversely, any such $W$ lifts by adjoining the all-ones vector to $W times lr({0})$. Thus the sign-section sizes are twice the corresponding binary-section sizes in one dimension less, with the normalized fractions unchanged.

Melo and Winter #cited("MW") studied these intersections. Groenland and Johnston #cited("GJ")[Theorems 1 and 9] determine the possible large sizes and their ambient dimension restrictions. Their #cited("GJ")[Lemma 10] treats large supports with a shared center. We need more than the sizes. For each size we count the signed spaces on labelled coordinates and assign them their actual product probabilities.

== Quotient by signed copies

Group proportional coordinate functions on $V$. A successful sign vector makes each function nonzero and forces the proportionality constants to be signs. Keep the least index in each class. If the remaining defect is $r$, then $K=m-d+r$ representatives remain and $d-r$ copies were deleted. Projection preserves the dimension $k$ and each projected sign solution lifts uniquely, so $beta_H$ is unchanged. Drop representatives absent from the remaining equations. Call the resulting system the *core*.

For any choice of pivots, write the equations as $y=A x$. Success on more than half the free sign cube forces $[I ∣ -A]$ to be totally unimodular by @normalized. Each pivot is a signed sum of one, three, five or seven free coordinates. One term would be a copy. The two-by-two minors force any two pivot rows to agree up to an overall sign on their common support. Equal supports would give proportional outputs.

To reconstruct the space, we must remember where the copies attach. In two four-term equations meeting at one coordinate, copying the common coordinate and copying a leaf give distinct spaces even up to signed permutations.

= Classification of the cores <cores>

A *circuit* here is a sum equal to zero with all nonzero coefficients of absolute value one. For each core the table gives its defect $r$, active size $s$, success fraction $beta$ and number $U$ of distinct signed cores on $s$ specified labels. For equal pair sums use $l≥3$.
#align(center)[
  #table(columns:(190pt,40pt,48pt,80pt,106pt),align:(left,center,center,center,center),
    tcell[Core],tcell[$r$],tcell[$s$],tcell[$beta$],tcell[$U$],
    [Empty],[$0$],[$0$],[$1$],[$1$],
    [One circuit], [$1$], [$4,6,8$], [$2^(1-s) binom(s,s/2)$],[$2^(s-1)$],
    [Two disjoint 4-circuits],[$2$],[$8$],[$9/16$],[$35 dot 2^6$],
    [Two 4-circuits meeting at one index],[$2$],[$7$],[$9/16$],[$70 dot 2^6$],
    [Equal signed sums on $l$ pairs],[$l-1$],[$2l$],[$1/2+2^(-l)$],[$frac((2l)!, 2^l l!) 2^(2l-1)$],
  )
]

== Why the list is complete

Consider two forms of lengths $u,v$ sharing $h$ inputs. The sign agreement on the overlap lets us make both forms positive by sign changes. Condition on the sum $z$ of the shared inputs. The remaining inputs are independent, so the joint success fraction is
$
  sum_(z=-h)^h D_h (z) T_(u-h)(z) T_(v-h)(z),
  quad T_i (z)=D_i (1-z)+D_i (-1-z).
$
The table includes every possible overlap of *distinct* supports.
#align(center)[
  #set text(size:10pt)
  #table(columns:(56pt,46pt,46pt,46pt,46pt,46pt,46pt,46pt), align:center,
    tcell[$u,v$],tcell[$h=0$],tcell[$1$],tcell[$2$],tcell[$3$],tcell[$4$],tcell[$5$],tcell[$6$],
    [$3,3$],[$9/16$],[$9/16$],[$5/8$],[],[],[],[],
    [$3,5$],[$15/32$],[$15/32$],[$1/2$],[$9/16$],[],[],[],
    [$3,7$],[$105/256$],[$105/256$],[$55/128$],[$15/32$],[],[],[],
    [$5,5$],[$25/64$],[$25/64$],[$13/32$],[$7/16$],[$1/2$],[],[],
    [$5,7$],[$175/512$],[$175/512$],[$45/128$],[$95/256$],[$13/32$],[$15/32$],[],
    [$7,7$],[$1225/4096$],[$1225/4096$],[$625/2048$],[$325/1024$],[$173/512$],[$95/256$],[$55/128$],
  )
]

A seven-term form occurs alone. A five-term form can coexist only with triples contained in its support. Make the five-term form positive, then flip outputs to make each contained triple positive. Of the 20 successful strings for the five-term form, each triple fails on two, where its signs coincide and the other two signs are opposite. Each successful string has a unique majority triple, so two distinct triples would leave at most 16 of the 32 strings.

With exactly one triple, write $y=x_1+x_2+x_3$ and $z=y+x_4+x_5$. We recognize two four-circuits meeting at $y$.

== Triples and equal pair sums

It remains to classify systems of triples. Suppose two share two variables. Normalize them to $x_1+x_2+x_3$ and $x_1+x_2+x_4$. When $x_1≠x_2$ both succeed. A third triple missing either common variable still sees three independent signs and succeeds with probability $3/4$. When $x_1=x_2$ the first two together contribute unconditional probability $1/8$. Such a third triple would therefore leave at most $1/2$ total success. Every triple must use $x_1,x_2$.

The common coefficients agree after orienting the outputs, and all other free variables in these forms are distinct. Write $y_i-x_(i+2)=x_1+x_2$ after sign changes. This is equality of $l=r+1$ signed pair sums. The normalized success fraction is $1/2+2^(-l)$, since either the first pair cancels or each of the $l-1$ additional free signs is prescribed.

Otherwise every two triples meet in at most one variable. Their failure events have joint probability $1/16$, by conditioning on the shared sign if present. For three triples, the probability that at least one fails is at least $3/4-3/16>1/2$. This leaves one four-circuit or the two four-circuit types in the table.

== Counting distinct systems

A single circuit admits $2^(s-1)$ orientations up to reversal. Two four-circuits meeting in at most one index are the only four-coordinate lines in their span, since a combination using both has support at least six. Each has eight orientations. If disjoint, they give $binom(8,4)/2=35$ partitions. Otherwise choose the shared label and split the other six into triples, giving $7 binom(6,3)/2=70$.

For $l$ pairs, the parallel classes of equation columns recover the matching. After ordering the classes, their directions may be chosen as $e_1,...,e_(l-1),-bold(1)$. A basis change fixing all those lines is scalar. Hence there are $(2l)!/(2^l l!)$ pairings and $2^(2l-1)$ orientations each. The three-pair case appears in the two-parameter pattern of Arratia and DeSalvo #cited("AD")[§3]. The systems in the table have no proportional coordinates. For equal pair sums a nonzero relation uses at least two entire pairs.

#theorem(number: "B")[
  For a table row with $r≤d$, $s≤K=m-d+r$, the one-side count is
  $
    S(m,K) 2^(d-r) binom(K,s) U .
  $
  Here $S(m,K)$ is an ordinary Stirling number of the second kind. In the fair case multiply by $c (2^(-d) beta)^n$ and add over the table to obtain @full’s main sum.
] <counts>

#proof[
  Partition the labels into $K$ classes. Choose relative signs for the $d-r$ omitted members, then choose $s$ representatives for the signed core. These choices are recoverable because the core identifies no two representatives. Each extra copy activates at most two coordinates, so the total support has size at most $s+2(d-r)≤2d+6$. An eight-circuit with $d-1$ disjoint pairs attains the bound for $m≥2d+6$.
]

= Two different causes at the same scale <causes>

The fair coefficient combines all cores of the same mass. A six-circuit and three equal pair sums give $beta=5/8$. From defect three on, both types of two four-circuits and four equal pair sums give $beta=9/16$.

For $d=3$ and any sufficiently large $m$, write $C_s=binom(m,s)$. Before doubling for the square, their combined coefficient is
$
   264320 C_8 + 483840 C_9 + 201600 C_10 .
$
On eight labels, circuits sharing one index give $2 binom(8,2) dot 4480=250880$ spaces after choosing a copy pair and its sign. Four equal pair sums add $105$ matchings with $128$ orientations each, or $13440$ spaces. Disjoint circuits need at least nine labels with the copy.

#note[*Interpretation.* Under perturbation the weight can even depend on where a copy goes. For two four-circuits meeting in one index there are two choices up to symmetry, the common index or one of six equivalent leaves.]

== Sharpness of the cutoff

For $0<lambda<1$, the equation $y=lambda x_1+(1-lambda)x_2$ holds on the sign cube exactly when $x_1=x_2=y$, giving fair mass $1/4$. Varying $lambda$ gives a continuum of planes accepting the same signs. Adding $d-1$ disjoint signed pairs gives mass $b_d$. Including equality would destroy finiteness, though one could group the boundary events differently.

== Checks on small labelled sets

The checks compare the signed core counts with a direct scan in coordinate order. At defect two they also compare counts by pivot choices, parallel classes and reduced row echelon forms. The last method finds 31,488 signed spaces across eleven support and mass combinations. These checks are independent of the analytic reduction.

= The joint window <window>

With natural logarithms, let $n rho_n-log n→y$ and $n delta_n^2→t$ for $y in bb(R)$ and $0≤t<infinity$. Put $q=e^(-y)$. The cost of avoiding zeros will cancel the growth in placements. Bias distinguishes orientations.

For a listed space $H$ on $s$ active coordinates sum $product_i pr(X=z_i)$ over $z in lr({-1,0,1})^s ∩ H^perp$ to get its actual mass. In a class $C$, $z_i=sigma_i z_C$ with $sigma_i=1$ at the least label. Each zero class weighs $rho_n^(abs(C))$. Count all assignments compatible with the core.

#lemma(name: "one oriented space", number: "C1")[
  Fix a listed space $H$ on its $s$ active coordinates. For independent fair signs $epsilon_i$ on that support define
  $
    c_H=2 bb(E) [(sum_(i=1)^s epsilon_i)^2-s ∣ epsilon in H^perp].
  $
  Then
  $
    n^s (frac(h_n (H),h(H)))^n → q^s e^(c_H t).
  $
] <oriented>

#proof[
  A successful assignment cannot have just one zero among the active coordinates. By @normalized an equation using that coordinate has nonzero coefficients of absolute value one. Its length is even since it admits a sign solution. One zero would leave an odd sum of signs. Thus assignments with zeros contribute only $O_s (rho_n^2)$. At the cutoff itself this argument fails. The equation $y=(x_1+x_2)/2$ allows $x_1=-x_2$ with only $y$ zero.

On the zero-free support expand $product_i (1+2delta_n epsilon_i)$. Odd terms cancel by simultaneous reversal, and the quadratic coefficient is $4 sum_(i<j) epsilon_i epsilon_j = 2((sum_i epsilon_i)^2-s)$. Consequently
$
 h_n (H)=(1-rho_n)^s h(H)[1+c_H delta_n^2+O_s (delta_n^4)]+O_s (rho_n^2).
$
The claim follows by taking logarithms, since $n rho_n^2→0$, $n delta_n^4→0$ and $n(1-rho_n)^n→q$.
]

== One formula for every retained base

For fixed defect, let $cal(L)_(s,p)$ contain the listed spaces of fair mass $p$ on $lr({1,...,s})$ using every label. Write $A_n (p)$ for their contribution to @full over all support sizes and placements, including $c$. Each space on $s$ labels has $binom(m,s) ∼ n^s/s!$ placements. This cancels the factor $n^(-s)$ from @oriented, giving
$
  frac(pr(rk M+d≤m) - sum_(p'>p) A_n (p'), p^n)
  → c sum_s frac(q^s,s!) sum_(H in cal(L)_(s,p)) e^(c_H t).
$
This holds for each retained mass $p$ and also for exact rank. To reveal the scale $p^n$, subtract the actual sums at larger masses. The error in their leading equivalents can exceed the entire term at $p$.

= Signed copy profiles <profiles>

At the top mass $p=2^(-d)$ only copies remain. Normalize the first sign of a size-$s$ block to be positive and let $i$ count its positive signs. The contribution to $c_H$ in @oriented is $2((2i-s)^2-s)$. These coefficients add across blocks because the representative signs are independent and centered. Summing the resulting weights over orientations gives
$
 B_s (t) = sum_(i=1)^s binom(s-1,i-1) exp(2((2i-s)^2-s)t).
$
Let $a_s$ count nonsingleton blocks of size $s$. Their total defect is $sum_(s≥2)(s-1)a_s=d$ and they use $v=sum_(s≥2)s a_s$ labels. On a fixed set of $v$ labels there are $v! slash product_s ((s!)^(a_s) a_s !)$ unsigned partitions of that shape. Multiplying by the block weights in the preceding limit gives the next formula.

#theorem(number: "C")[
  For a fixed rectangular gap $j$, write $Z_d (q,t)$ for the limit of the scaled probability below. The same limit holds at exact deficiency.
  $
     2^(d n) pr(rk M+d≤m)
     → c sum_(sum(s-1)a_s=d) q^v product_(s≥2) frac(B_s (t)^(a_s),(s!)^(a_s) a_s !) .
  $
  For square matrices of defect two this gives
  $
     Z_2 (q,t)= q^4 cosh^2 (4t) + frac(q^3,3)(e^(12t)+3e^(-4t)).
  $
] <copies>
At $d=2$ the first term counts disjoint pairs and the second a triple. At $t=0$ their sum is $q^4+4q^3/3$. Both mechanisms have positive limiting shares at every finite $y,t$.

== A second scale with the larger term removed

In the square case $d=2$, subtract $F_n=A_n (1/4)$ to isolate the mass $3/16$. A copy pair and a four-circuit either are disjoint or share one label. In the latter case use the least label of the pair in the circuit to count each space once. The next limit is
$
 frac(pr(rk M+2≤n)-F_n,(3/16)^n)
   → &frac(q^6,24)(e^(4t)+e^(-4t))(e^(-8t)+4+3e^(8t/3)) \
     &+ frac(q^5,6)(3e^(-8t)+6e^(-8t/3)+3e^(8t/3)+4e^(8t)).
$
For a specified disjoint support the pair coefficients are $±4$ and the circuit coefficients are $-8,0,8/3$ with multiplicities $1,4,3$. For a specified attached pair the sixteen orientations give coefficients $-8,-8/3,8/3,8$ with multiplicities $3,6,3,4$. These follow by substituting the successful sign strings in @oriented. Including placement and the side gives the factors $2 binom(6,2)/6!$ and $2 binom(5,2)/5!$, respectively.

= Conditional geometry <conditional>

We now interpret the two weights in @copies as conditional probabilities after dividing by their sum. Given square corank at least two in the joint window, the limiting chance of three rows or columns equal up to sign is
$
   frac(q_c (t),q+q_c (t)), quad
   q_c (t)=frac(e^(12t)+3e^(-4t),3 cosh^2 (4t)).
$
The complementary limit is the chance of two disjoint pairs on one side. The conditional probability that both events occur tends to zero. The limits also hold at exact corank two.

#figure(chart(), caption: [Conditional probability of a signed triple at corank two. Each curve fixes $q=e^(-y)$, where $y$ is the limiting value of $n rho_n-log n$. The values are evaluations of the limit formula.]) <shares>

At zero bias there is a tie for $q=4/3$. For positive $t$ the triple share increases at fixed $q$. Indeed with $u=e^(8t)$ we have $q_c=4 sqrt(u)(u^2+3)/(3(u+1)^2)$. The derivative with respect to $u$ has the sign of $(u-1)(u^2+6u-3)$, positive for $u>1$. Thus the region where a triple is more probable grows as the signs become biased.

== Why these are conditional probabilities

To justify dividing the weights, we need separate bounds on missing every witness and counting more than one. Let $D$ be the tail event in @full, $N$ the number of listed witnesses on the counted sides and $P$ the product law. The exclusion and overlap estimates of @rectangular and @square give
$
  bb(E) abs(1_D-N)
  = P(D,N=0)+bb(E) (N-1)_+ ,
  quad expBase(bb(E) abs(1_D-N)) ≤ b_d .
$
Every witness implies $D$, and the excess count is at most the number of intersecting pairs. This controls both errors even if they cancel in $P(D)-bb(E)N$. A prescribed copy pattern gives the lower bound and @full the upper bound for $P(D)^(1/n)→a_d$. Hence the conditional probability of zero or multiple witnesses has upper base $1/2$. The nonleading spaces also have exponentially small conditional weight. Dividing the leading first moments by their sum proves the claimed shares.

= The sign of the remainder <sign>

The finite sum in @full counts some matrices more than once and misses others altogether. We show that the missed probability eventually exceeds the overcount by a factor tending to infinity, even at exact deficiency. The sum therefore underestimates the probability. This also determines the optimal sampling error in @sampling.

Let $F$ be either the tail $D$ or exact deficiency, and let $D^+$ be the next tail. Keep $P,N$ from @conditional, so $bb(E)N$ is the full sum. Write $U=lr({N≥1})$ and $B=P(F ∩ U^c)$ for the union and the missed probability. To control both overcounting and higher deficiencies put
$
    Z=P(D^+) + bb(E) binom(N,2), quad b=b_d=2^(-d-1).
$
Since every witness implies $D$,
$
  B - (P(F)-bb(E) N) = P(U ∩ F^c) + bb(E) (N-1)_+ ≤ Z.
$
The reduction bounds the bases of both $Z$ and $B$ by $b$. To compare them we must also track the number of active labels and the effect of zeros.

#theorem(number: "D")[
  Under the hypotheses of @full, $Z=o(B)$ and $B^(1/n)→b$. In particular
  $
       R_n=P(F)-bb(E)N ∼ P(F ∩ U^c), quad R_n^(1/n)→b.
  $
  These conclusions hold for the tail and exact probabilities separately.
] <positive>

== An upper bound on overlaps

#emph[Proof.]#h(.3em)Put $lambda=n rho_n$. For a fixed system on $s$ active coordinates of fair mass $b$, let $b_i$ be its success probability with coordinate $i$ zero and the others fair signs. The quantity $g=sum_i b_i/b$ measures how much mass returns through patterns with one zero. The system’s actual one-column mass $h_n$ satisfies
$
    log(h_n slash b)=-(s-g)rho_n+O(rho_n^2+delta_n^2).
$
Indeed, separate patterns with zero, one and at least two zeros. Simultaneous reversal cancels the term linear in $delta_n$ for each zero set. Signed copies have $g=0$.

There are constants $C>0$ and $0<b'<b$ such that
$
   Z ≤ C b^n exp(C(1+n rho_n^2)) sum_(s=d+2)^(2d+2) n^s exp(-s lambda) + O((b')^n).
$
To see which terms can reach base $b$, first apply @full at $d+1$. Only signed copies reach it. For overlaps on one side, the span of two distinct witnesses has dimension at least $d+1$. By the pivot bound and the core table, mass $b$ again requires a copy system of defect $d+1$. Its active set is the union of the two supports, with boundedly many possible witness pairs on each fixed set. The support size $s$ equals $d+1$ plus the number of nonsingleton blocks. This gives precisely the displayed range.

Bounded support and finitely many types give a strict gap for every other same-side intersection. Opposite sides occur only for squares, where $a_d^2<b$. Use $n delta_n^2=O(1)$ and absorb polynomial factors at smaller bases by taking $b'$ closer to $b$.

== Two witnesses on the boundary

For a lower bound on $B$ we use left spaces of fair mass exactly $b$, just outside the list. The first has many placements. The second benefits more when one zero is allowed.

#named("I. Five coordinates with one doubled coefficient.")[
  Impose $x_1+x_2+x_3+x_4+2x_5=0$ and $d-1$ disjoint equality pairs elsewhere. Here $s=2d+3$. The first equation accepts eight of 32 sign strings. Only $x_5$ can be a single zero, when six of the 16 remaining strings succeed. Thus $g=(6/16)/(1/4)=3/2$.
] <five>
Its sign solutions span dimension $s-d$. With $x_5=-1$, the four choices of the first four entries form the columns of $J_4-2I_4$, where $J_4$ is all ones. Its eigenvalues are $2,-2,-2,-2$. Each extra pair adds an independent direction, obtained by reversing its common sign.

#named("II. An average and repeated coordinates.")[
  Impose $y=(x_1+x_2)/2$ with $d-1$ additional coordinates equal to $x_1$. Here $s=d+2$. The only sign solutions are the two constant strings. A single zero requires $y=0$ and $x_1=-x_2$, with the copies unchanged. Thus $g=2$.
] <average>
The all-ones vector and $(1,-1,0,1,...,1)$ in the order $x_1,x_2,y,$ copies span dimension two. We use #link(<average>)[II] only when $lambda≥log n$.

== Why these witnesses force missed matrices

Fix one placement on $s$ rows and condition on every column satisfying its equations. The columns on those rows remain independent. In #link(<five>)[I] each prescribed spanning sign pattern has conditional probability bounded away from zero. In #link(<average>)[II] the first spanning vector does too, and the second has probability at least a constant times $rho_n$. Since we use #link(<average>)[II] only for $n rho_n≥log n$, all required patterns occur with probability $1-o(1)$ in either case.

The selected rows now form a head of rank $s-d$. Choose that many independent head rows. By @prescribed, adjoining the $m-s$ untouched rows gives rank exactly $m-d$ with conditional probability $1-o(1)$. The left kernel is then precisely the omitted space.

For a square we must exclude listed right witnesses too. Each would have to hold on every untouched row. Given just the head, this has probability at most $p_n^(d(n-s))$, where $p_n$ is the largest entry atom. Even a polynomial union tends to zero.

At exact rank the left kernel determines its active set. Thus taking one placement per $s$-set gives disjoint contributions, with uniform estimates by exchangeability. For either choice in its range,
$
   B ≥ (1-o(1)) binom(m,s) h_n^n
     ≥ c_0 b^n n^s exp(-(s-g)lambda-C(1+n rho_n^2))
$
for a constant $c_0>0$, increasing $C$ as needed.

== Comparing the two bounds

When $lambda≤log n$, the largest summand in the estimate of $Z$ uses the most labels. The sum is at most $(d+1)(n e^(-lambda))^(2d+2)$. Divide the lower bound for $B$ from #link(<five>)[I] by this upper bound on the main term of $Z$. The ratio is at least a positive constant times
$
     n exp(lambda/2-O(1+n rho_n^2)).
$
This diverges since $n rho_n^2≤(log n)^2/n$. When $lambda≥log n$, the fewest labels give the largest summand. Now the sum is at most $(d+1)(n e^(-lambda))^(d+2)$. Using #link(<average>)[II] gives a ratio at least a positive constant times
$
     exp(2lambda-O(1+n rho_n^2)),
$
which diverges because $n rho_n^2=lambda rho_n=o(lambda)$. In both cases the lower bound for $B$ has $n$th root tending to $b$. This absorbs $(b')^n$, even for sequences switching between the regimes. The upper bound on the base of $B$ now proves @positive. #h(1fr)$square$


#note[*Consequence for the five scales.* With fair signs and square corank two, the remainder divided by $(1/8)^n$ grows at least polynomially. @maximal identifies the precise leading contribution of matrices whose full kernel lies at the cutoff. Other matrices can also contribute.]

== Why two examples are useful

For small $n rho_n$, construction #link(<five>)[I] gains one label over the largest copy system in the overlap bound, giving more placements. Above $log n$ fewer labels help. In #link(<average>)[II], a zero at the average allows the other signs to disagree. Those extra patterns restore the missing dimension in the conditional span.

= An optimal conditional sampling rule <sampling>

Choosing one witness first favors matrices satisfying several. Is the resulting error larger than the probability missed by the list? The sign of the remainder decides.

Weighting conditional laws on a union by event probabilities is classical #cited("OMC")[§2, including its account of Karp and Luby]. Adler, Blanchet and Liu #cited("ABL")[Corollary 5.2] give a total variation limit for high excursions. Our rank event may extend beyond the union. We find the optimal error there and its rate.

Take *any nonempty sublist* $L$, including the side of each witness. Let $N_L$ count satisfied witnesses in $L$ and $U_L=lr({N_L≥1})$. Choose a witness from $L$ with probability proportional to $h_n (H)^n$. Then draw from the product law conditioned on it. The resulting law $Q_L$ can give weight to larger deficiencies even for an exact target.

#theorem(number: "E")[
  For all sufficiently large $n$, simultaneously for all such $L$,
  $
   d_"TV" (P(· ∣ F),Q_L)
   = P(U_L^c ∣ F)
   = min_(Q: Q(U_L)=1) d_"TV" (P(· ∣ F),Q).
  $
  For fixed $1/2≤theta<1$, let $L$ retain precisely the witnesses with $beta>theta$. Put
  $
    gamma = max(lr({1/2}) union lr({beta ≤ theta : beta " occurs in the table at " r≤d})).
  $
  Then $P(F ∩ U_L^c)^(1/n)→a_d gamma$ and the $n$th root of the minimum distance tends to $gamma$.
] <optimal>

#proof[
  Every law supported on $U_L$ misses its complement. The density of $Q_L$ relative to $P$ is $N_L slash bb(E) N_L$. Eventually $0<bb(E)N_L≤bb(E)N<P(F)$ by positivity of both sign atoms and @positive. Thus the mixture density dominates $1_F slash P(F)$ throughout $U_L$, proving equality.

For a threshold list, $P(F ∩ U_L^c)$ differs from $P(F)-bb(E)N_L=R_n+bb(E)(N-N_L)$ by at most $Z=o(B)$. If any types are omitted, their expected count has root limit $a_d gamma$. Finitely many types with polynomially many placements give the upper bound. For the lower bound add disjoint copies to a maximizing core up to defect $d$. With no omissions use @positive alone.

Finally $P(F)^(1/n)→a_d$ by @full. A prescribed block of $d+1$ equal rows has this root limit and the next tail has smaller base. Divide by $P(F)$ to obtain the rate.
]

#note[*Examples.* The full list gives root limit $1/2$, the three-term list gives $9/16$ for $d≥2$, and signed copies alone give $3/4$. At small sizes equality of the distances can fail. For three fair sign rows of length four, dependence forces a signed pair since a plane contains at most four sign vectors. A signed triple satisfies three witnesses. The union equals the tail but the mixture has distance $7/88$ from its conditional law.]

The exact-arithmetic sampler realizes this mixture at corank two for rational weights. In the example, witness masses sum to $3/8$, exceeding the union probability $11/32$.

= How many coordinates can occur at equality? <support>

At half the leading mass, infinitely many planes can have the same support. How large can it be? For fair signs we bound its size and count the planes attaining the bound.

#theorem(number: "F")[
  A $d$-plane of relations with $beta=1/2$ has at most $S=5$ active coordinates if $d=1$, and $S=2d+4$ if $d≥2$. Both bounds are sharp. Let $p=max(d-2,0)$. On $S$ specified labels there are precisely $2S!/(3p!)$ such full-support planes.
] <maximal>
For fair signs, let $E$ denote rank exactly $m-d$ with a full relation space of normalized mass $1/2$ on at least one counted side. Then
$
  P(E) ∼ P(E ∩ U^c) ∼ frac(2c,3p!) n^S b_d^n,
  quad liminf_(n→infinity) frac(R_n,n^S b_d^n) ≥ frac(2c,3p!).
$
The lower bound holds for either target. Our argument counts just the indicated matrices. The Lean proof also shows that all other missed matrices contribute a smaller order, so $R_n$ is asymptotic to the same expression. Zeros or a sign bias can change the constant by altering the one-column masses.

== When one subsystem already uses half the cube

#emph[Proof.]#h(.3em)Write $V=H^perp$ with $dim V=k=m-d$. It contains $2^(k-1)$ signs. If these do not span $V$, their span has dimension exactly $k-1$ by the pivot bound. The span has maximal sign mass for its dimension, so its relations form a copy system of defect $d+1$ by @counts. Its active set contains the active set of $H$ and has size at most $2d+2$.

Otherwise write $V$ as a graph on $k$ free coordinates. The successful free signs span $bb(R)^k$. Suppose $r$ pivot forms on $u$ free inputs already accept exactly half the cube. Since the whole system accepts the same fraction, every further form must succeed on all these inputs for arbitrary values of the other signs. If it uses a new variable, flipping that sign forces its coefficient to be $±1$ and the remaining linear form to vanish on every successful input. By spanning, the remaining form is zero. Thus
$
    s ≤ d+u+(d-r)
$
for the active size $s$. Equality requires a distinct new copy pair for every further pivot.

== Unequal magnitudes

Suppose a normalized equation has two different nonzero coefficient magnitudes, counting its pivot. Fix the other signs. The four weighted sums on that pair are distinct, so at most one succeeds. This gives probability at most $1/4$ on all its coordinates, or $1/2$ on the free inputs. The whole system attains $1/2$, so this equation does too.

If it has $t$ nonzero terms, every sum on the other $t-2$ signs must therefore lie in a fixed four-element set. Flipping one sign at a time in the increasing direction gives at least $t-1$ sums. Hence $t≤5$ and $s≤2d+3$.

At $t=5$ the three remaining magnitudes must coincide. Otherwise two distinct magnitudes give four sums, and their two distinct translates by the last sign have a union of size at least five. Calling the common magnitude $w$ and the original pair $a>a'>0$, we obtain $a+a'=3w$ and $a-a'=w$. Thus the line has magnitudes $(2,1,1,1,1)$ up to scaling. This is the $21111$ pattern of Arratia and DeSalvo #cited("AD")[§3] used in construction #link(<five>)[I]. There are $5 dot 2^4=80$ orientations and placements on a fixed five-set.

== The extremal plane in eight coordinates

If no normalization has unequal magnitudes, all are ternary. The complementary-minor proof in @normalized gives total unimodularity. The odd-length test still limits each row to seven inputs, since length nine succeeds strictly less than half the time. Set aside copies and outputs repeated up to sign when testing the fraction. They each use at most one new free coordinate.

Read the pair table in @cores with equality now allowed. A seven-term form must occur alone and succeeds more than half the time. With a five-term form, just two pairs attain half, two five-term forms sharing four inputs or a triple and a five-term form sharing two. Each uses six free inputs, giving $s≤2d+4$. Otherwise every triple is contained in the five-set. At least two forms are then necessary and $s≤2d+3$.

For triples alone, two distinct forms exceed half. Three with all overlaps at most one fall below half by the failure estimate in @cores. If two triples share two variables and every form uses both, the fraction exceeds half. A third missing either variable brings the fraction down to at most half.

The three must therefore attain half and use at most seven free variables. Seven would make the third triple disjoint from the first two, giving $(5/8)(3/4)=15/32$. Thus $s≤2d+3$. In particular no equal-magnitude equation attains half for $d=1$.

For $d≥2$, reaching $2d+4$ labels therefore requires one of the two pairs attaining half and $p=d-2$ disjoint copy pairs. In both presentations the equation columns form three parallel classes of sizes $(2,2,4)$. The signed sums on these classes agree. One presentation is
$
   y=x_1+x_2+x_3, quad z=x_1+x_2+x_4+x_5+x_6 .
$
The successful sign patterns span dimension six. Taking each class sum zero spans $1+1+3$ dimensions, and a choice with common sum two adds the sixth. For the class of size four, sign strings of sum zero span the sum-zero hyperplane since their differences include all $2(e_i-e_j)$.

The classes are intrinsic. Only simultaneous reversal is redundant, giving $8!/(2!2!4!2!) dot 2^7=26880$ signed planes. This component has no relation on two coordinates. Hence the extra copy pairs are recovered uniquely. For $d≥2$ the count on $S$ labels is $binom(S,8)26880 (2p)!/p! =2 S!/(3p!)$. The final expression gives $80$ for $d=1$, as required by the separate line count.

== From extremal spaces to probabilities

A fixed maximal placement on the left has probability $b_d^n$. Conditional on it, all required spanning sign patterns appear on the active set with probability tending to one. Independent copy flips supply the extra directions. As in @positive, @prescribed now gives exact rank $m-d$ with conditional probability tending to one. The estimate is uniform by finiteness of the types and exchangeability. At exact rank the left kernel is unique, so the contributions add.

For a smaller support, a plane realized as the full left kernel is determined by the sign patterns that occur on that support. Their span must be the full allowed space there, since otherwise an extra equation would hold. Thus only boundedly many kernels per support can occur, contributing $O_d (n^(S-1)b_d^n)$ in total. This avoids a union bound over uncountably many planes.

In a square, transpose for the right side. Intersections of two opposite boundary witnesses cost at most $b_d^(2n-O_d (1))$ by testing only the two exterior strips. A boundary witness paired with an opposite listed witness costs at most a constant times $(b_d a_d)^n$. The polynomial number of choices preserves the strict exponential savings. There is no listed witness on the same side as a full boundary kernel at exact rank. Consequently
$
  P(E) ∼ P(E ∩ U^c) ∼ c binom(m,S) frac(2 S!,3p!) b_d^n .
$
As $m=n-j$ for fixed $j$, this gives the claimed coefficient. @positive and $P(F ∩ U^c)≥P(E ∩ U^c)$ give the lower bound on the signed remainder. #h(1fr)$square$

#note[*Corank two.* The matrices whose full left or right kernel has mass $1/8$ contribute $(4/3+o(1))n^8 (1/8)^n$ to the remainder in @scales. This proves a lower bound. Paper 4 #cited("RG")[Theorem 1] shows it gives the full leading term, and the Lean proof gives the corresponding asymptotic for all $d$ and $j$.]

#include "terms-reduction.typ"

#verification[
#lean-intro

*Checked in Lean.* Eight comparisons state the results of this supplement. None of them assumes a cited theorem.
- #comparison("ExpansionSuppSampling") has nine statements: the probability part of @full, the reduction theorem, @positive, @optimal, and for fair signs the display after @maximal.
- #comparison("ExpansionSuppCores") has eleven: @counts, the table of cores and its completeness, the coefficients at $d=2$ and $d=3$, and the support bound and the finiteness in @full.
- #comparison("ExpansionSuppCopies") has seven: @oriented, the formula for every retained base, @copies, the second scale $3 slash 16$, and the estimate for zero or multiple witnesses.
- #comparison("ExpansionSuppSupport") has four: @maximal and the extremal planes in eight coordinates.
- #comparison("ExpansionSuppSpaces") has fourteen: the correspondence with binary sections in @spaces, the table of pairs of forms in @cores, and the family of planes exactly at the cutoff in @causes.
- #comparison("ExpansionSuppShares") has eight: the growth of the triple share with $t$ in @conditional, and the three-by-four example in @sampling.
- #comparison("ExpansionSuppBounds") has fourteen: the steps in the proof of @positive, with the bounds for $Z$ and $B$ and both boundary witnesses. The constants are uniform in the entry law.
- #comparison("ExpansionSampling") has three on the finite probability calculation behind @optimal: the error of the witness sum, the density of the mixture and its optimality on the union. The last assumes that the witness masses add up to at most the probability of the target.

*The reduction theorem and its proof.* The companion on three terms also prints the text of @reduction[Sections]–@square[]. It reports the comparisons for them, which are not counted below.
- #comparison("ExpansionTermsReduction") states the reduction theorem, also uniformly in the entry law, the pivot bound, and @normalized to @prescribed.
- #comparison("ExpansionReduceSteps") states the steps up to the residual bound for rectangles: the displayed costs before @kernels, the rule for adaptive choices, and in @rectangular the left normal, the heads of low and high rank, and the frames near to and far from a bounded head.
- #comparison("ExpansionReduceSquare") states the steps for squares: in @square the case of a relation on few rows, the case without one, and the count of the union with its overlaps. It then derives the reduction theorem from all these steps, the five lemmas and #link(<kernel>)[(K)].
- #comparison("ExpansionInput") states #link(<kernel>)[(K)] as #mono("kernel_atoms"). #comparison("ExpansionGeometry") has the unimodularity and support statements in @normalized.

The companion note to Papers 1–4 reports #comparison("ExpansionCrossover"), which has the limiting shares in @conditional.

*Proved only on paper.* No numbered result. Several arguments inside proofs have no statement of their own: the one after the table of pairs in @cores, the bounds for single sign patterns in the proof of @positive, and steps in the proofs of Lemma C1 and Theorem F. The results that they lead to are in Lean.

*Differences.* In Lean, “exponential base at most $b$” is written as $abs(R_n)^(1 slash n)≤b+epsilon$ for each $epsilon>0$ and all large $n$. The entry law satisfies its bounds for every $n$. The Lean says more than the paper in two places. It gives exact bases for zero or multiple witnesses, and the asymptotics of $R_n$ for fair signs. It proves the reduction theorem in two ways, from separate estimates for each shape and by following the text. It proves @scalar by characteristic functions, not by the argument given here.

*Computed.* No proof rests on a computation outside Lean. Independent finite checks in exact arithmetic test the counts. They recover the 80 five-label lines from primitive normals to spans of sign patterns. A separate scan of ternary reduced row echelon forms gives the 26,880 eight-label planes, all with class sizes $(2,2,4)$. These two are in `boundary.py`. The table in @scales is checked by `count_spaces.py`. In @causes the 31,488 spaces come from `planes.py`, and the comparison with a scan in coordinate order from `crosscheck.py`. The four programs are in `archive/2026-12-20/finite-expansion/checks` and the sampler of @sampling is `corank_two.py` in the folder `sampling` beside it.

#lean-checks(statements: 70, "ExpansionSuppSampling", "ExpansionSuppCores", "ExpansionSuppCopies", "ExpansionSuppSupport", "ExpansionSuppSpaces", "ExpansionSuppShares", "ExpansionSuppBounds", "ExpansionSampling")
]

#ai-disclosure()

#references()

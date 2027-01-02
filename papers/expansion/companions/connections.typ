#import "../../template/article.typ": *
#show: article.with(
  title: "Which relations explain a rank deficiency?",
  short: "Which relations explain a rank deficiency?",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  series: "Companion to Papers 1–4",
  version: 1,
  keywords: ("random matrices", "corank", "rank deficiency", "anticoncentration"),
  msc: ("60B20", "15B52", "60C05"),
  abstract: [
    We ask which row or column relations are likely once we know the rank of a random matrix. For independent fair signs and fixed deficiency, the leading possibilities are nearly uniform. We identify them with signed partitions and use a comparison with lazy walks to distinguish disjoint pairs. Rare zeros can give a triple more weight than two pairs. For small rank we count matrices exactly, including the first cases with no signed partition on either side.
  ],
)

#let S = math.op("S")
#let blue = rgb("#35598a")
#let amber = rgb("#a3491b")

= Introduction <intro>

#opening[
  Suppose a random square sign matrix has lost two dimensions. Are we more likely to find two disjoint pairs of equal or opposite rows, or three rows equal up to sign? We count the same patterns on columns. With fair signs each specified pattern has the same probability, so the more numerous pairs dominate for large matrices. Zeros can reverse the answer. If entries are zero with probability $(log n)/n$ and otherwise fair signs, a triple has limiting share $4/7$ (@zeros). Logarithms are natural.
]

Let $M$ have $m$ rows and $n$ columns, $m≤n$, and set $D=m-rk M$ over the reals. Fix #box[$1≤k<m$]. We condition on either $E=lr({D=k})$ or $E=lr({D≥k})$. Put $c=2$ for a square and $c=1$ otherwise. Write $S(m,d)$ for the number of partitions of $m$ labels into $d$ nonempty blocks.

#proposition(number: "1", main: true)[
  There is a $0<gamma_k<2^(-k)$ such that, for independent equiprobable entries from the indicated set, uniformly in $k<m≤n$ as $n→infinity$,
  $
    pr_(lr({-1,1})) (E) &= c 2^k S(m,m-k) 2^(-k n) + O_k (gamma_k^n), \
    pr_(lr({0,1})) (E) &= c S(m+1,m+1-k) 2^(-k n) + O_k (gamma_k^n).
  $
  The bit estimate holds also for $m=k$. A fixed short side is allowed.
] <leading>

#proof[
Apply the rectangular expansion #cited("RR")[Theorem 2] at rank $m-k$ and cutoff $theta=2^(-k)$. For deficits $a=k$ and $b=k+n-m$ its condition $2^(1-a-b)≤theta$ is strict except when $m=n$ and $k=1$. Only that case needs the strict square singularity gap of Paper 4 #cited("RG").

The expansion keeps column spaces of codimension at least $k$ with fair mass at least $2^(-k)$. Projection onto independent coordinates bounds the mass at codimension $d$ by $2^(-d)$. Hence every survivor has codimension $k$ and maximal mass. Each has weight one since no survivor strictly contains another. The transposed list contributes only for $b=k$, and both next-tail lists are empty. @support[Section] gives the count on one side.

For bits, make the first row and column of an $(m+1) times (n+1)$ fair sign matrix all ones by sign changes. Given the original border, the interior signs remain independent and fair. Subtract the first row from the others. The remaining block is $-2$ times a fair bit matrix. The pivot adds one to its rank, preserving deficiency. The extra column contributes $2^(-k)$, canceling the $2^k$ relative sign choices.
]

At $k=1$, Xie #cited("X")[Theorem 7] gives the sign formula for $m<n$, and Hu, Song and Wu #cited("HSW")[Corollary 1.2] give the leading term for both laws on squares.

#caveats[@leading fixes $k$ before choosing the error base and the common threshold in $n$. Paper 1 #cited("RB")[§12, The copy law at small deficiency] gives the same exponential saving for fair signs through $k≤c n$ with an absolute $c>0$.]

== Relation to Papers 1–4

Paper 1 #cited("RB")[Theorem 1.1 and Corollary 10.1] gives the exponential rate. At fixed $k$, @leading recovers the full coefficient, including lower powers of $m$.

Paper 2 #cited("RF")[§§21–22] treats variable weights, including both fair laws. Here @zeros evaluates the competing contributions along a sequence of changing laws.

The equality criterion in Paper 3 #cited("RS")[§7] singles out the matchings. The remaining signed partitions supply the first correction in @matching.

Paper 4 #cited("RG")[§19] and its rectangular addendum #cited("RR")[Theorems 1–2] supply the probability estimates for @leading. The finite counts in @condition are independent of both.

== Outline

#grid(columns:(1fr,1fr),gutter:15pt,
  [*The count.* @support[Section] identifies the signed partitions and tests them with lazy walks. @condition[Section] controls overlaps and counts small ranks exactly.],
  [*The distribution.* @matching[Section] finds the chance of seeing no matching. @zeros[Section] shows when a triple overtakes two pairs.],
)

= The equality cases count the largest supports <support>

To finish the proof of @leading, consider a codimension-$k$ subspace $V$ of $bb(R)^m$ containing $2^(m-k)$ sign vectors. Project injectively onto $m-k$ coordinates. The accepted signs fill the smaller cube, so each remaining coordinate is a linear form $L$ taking values $±1$ everywhere on that cube.

Average $L^2$ times the product of two distinct coordinates over the cube. The average vanishes since $L^2=1$, yet expansion gives twice the product of their coefficients. At most one coefficient is nonzero. Thus $L$ copies a free coordinate up to sign.

Group labels whose coordinates on $V$ agree up to sign. In each of the $m-k$ blocks keep the least label as representative. The remaining $k$ labels each need one relative sign, giving
$
  A_k (m)=2^k S(m,m-k)
$
distinct labelled spaces. Conversely each such signed partition defines a space spanned by its accepted signs, so it belongs to the list in @intro.

== From the sign cube to a lazy walk

To distinguish the spaces of equal fair mass, test them with another law. A lazy step takes values $1,-1,0$ with probabilities $p,p,1-2p$. Let $L_p (V)$ be the probability that a vector of independent steps lies in $V$, and put $alpha=(1-2p)^2+2p^2$. A label $i$ is active if $e_i$ lies outside $V$.

#proposition(number: "2")[
  For $0<p≤1/32$ we have $L_p (V)≥alpha^k$. Equality holds exactly when $V$ uses $2k$ active labels, equivalently when its nonsingleton blocks are $k$ disjoint pairs. At $p=0$ every such maximal sign section gives equality.
] <equality>

#proof[
Compare each copy with its block representative. The resulting $k$ equations give a rational matrix of rank $k$ whose kernel has fair mass $2^(-k)$. Paper 3 #cited("RS") gives the lower bound. Equality for positive $p$ requires $k$ independent signed pairs of nonzero columns and zeros elsewhere. The nonzero columns are precisely the active labels.

A block of size $s≥2$ uses $s$ labels and contributes $s-1$ equations. As $s≤2(s-1)$, equality in the total support bound forces every such block to have size two. Conversely those pairs give independent equations and lazy mass $alpha^k$.
]

== A test on real matrices

For a real matrix $A$ of rank $k$, the zero-target comparison of Paper 3 bounds the lazy mass of $ker A$ below by $(2 alpha)^k$ times its fair mass. In the positive-$p$ range, equality requires both maximal fair mass and exactly $2k$ nonzero columns.

Indeed, express the columns in a basis of their rational span. This preserves both zero events. The rational matrix has rank $d≥k$, so its comparison uses the factor $(2 alpha)^d$. Since $2 alpha>1$ and the lazy mass is positive, equality at exponent $k$ forces $d=k$. The rational equality theorem gives pairs and hence maximal fair mass. Conversely apply @equality to $ker A$.

#note[*A strict example.* Both a triple and two disjoint pairs have fair mass $1/4$. The excess of the triple’s lazy mass over the paired value is
  $ (1-2p)^3+2p^3-alpha^2 = 2p(1-2p)(1-3p)^2. $
The random matrix in @intro through @matching still has fair entries. The parameter $p$ tests the space.]

= Conditioning on the observed rank <condition>

Return to independent fair signs. A *row witness* is a space of allowed columns from @support. It occurs if it contains every column of the matrix. On a square also count column witnesses, defined by transposition. Keep the two sides distinct. The resulting list $cal(A)$ has $c A_k (m)$ members.

#proposition(number: "3")[
  There is a $0<r_k<1$ such that for every selection $cal(B) subset.eq cal(A)$,
  $
    pr("a member of " cal(B) " occurs" ∣ E) =
       frac(abs(cal(B)),abs(cal(A))) + O_k (r_k^n).
  $
  The same estimate holds for the event that $D=k$, exactly one member of $cal(A)$ occurs, and it lies in $cal(B)$. For fixed $k$ the constants work simultaneously for every selection, both rank events and all $k<m≤n$.
] <selection>

#proof[
Each witness has probability $2^(-k n)$. The question is how often counting witnesses counts a matrix more than once. Let $N$ count all occurring witnesses and $N_(cal(B))$ those in the selection $cal(B)$. First bound
$
  Delta=bb(E)N-pr(D=k,N≥1)≥0.
$
Two kinds of excess contribute to $Delta$. First, $pr(D>k)$ has base strictly below $2^(-k)$ by @leading at $k+1$ (and is zero if $m=k+1$). Multiplication by $abs(cal(A))=O_k (n^(2k))$ preserves the saving after a small increase in the error base. This covers every count at deeper deficiencies.

Second, when $D=k$, any occurring space equals the column span on its side by equality of dimensions. Only opposite sides of a square can count the same matrix twice. Fix one system on each side and leave $k$ dependent rows unexposed. On the other $n-k$ rows the column system costs $2^(-k(n-k))$. Given those rows, the row system prescribes all $k n$ remaining signs. Summing over polynomially many choices still gives $Delta=O_k (eta_k^n)$ with $eta_k<2^(-k)$.

Let $J_(cal(B))$ mean that $D=k$ and the unique witness in the full list belongs to $cal(B)$. Pointwise,
$
  0≤N_(cal(B))-bb(1)_(J_(cal(B))) ≤ 2(N-bb(1)_(lr({D=k,N≥1}))).
$
For $N≥2$ use $N≤2(N-1)$. The other cases are immediate. Both joint probabilities in @selection lie between $pr(J_(cal(B)))$ and $bb(E)N_(cal(B))$. Divide by $pr(E)$ using @leading and $abs(cal(A))≥1$. The error is uniform because we never sum over selections.
]

== A small matrix with substantial overlap

Of the $65 thin 536$ fair $4 times 4$ sign arrays, $6 thin 400$ have $D≥2$. Each of these has a witness on both sides. Counting occurrences over both sides gives $8 thin 192$ triples and $6 thin 144$ matchings. At this size those totals substantially overcount the matrices.

#note[*The full list.* Taking $cal(B)=cal(A)$ shows that with conditional probability $1-O_k (r_k^n)$ the deficiency is exactly $k$ and exactly one leading space occurs. This is a statement about large $n$, with no numerical threshold asserted.]

== An exact finite law after conditioning on uniqueness <finite-unique>

Conditioning on uniqueness removes the overlap exactly. Fix $d=m-k>0$ and $k≥1$. Let $Q(d,n)$ count full-rank $d times n$ sign matrices and put $U(d)=Q(d,d)$. Write $A=A_k (m)$ and $b=c-1$, so $b$ is one on a square and zero otherwise. Select $f$ row witnesses and $g$ column witnesses, with $g=0$ on a proper rectangle.

#proposition(number: "3a")[
  Among arrays of exact rank $d$, the number having at least one selected witness is
  $
    (f+g) Q(d,n) - f g U(d).
  $
  The number having a unique witness on the full list, with that witness selected, is
  $
    (f+g) (Q(d,n) - b A U(d)).
  $
  Given exact rank and a unique witness, the chance of a selected witness is therefore exactly $(f+g)/(c A)$ whenever $m<n$ or $d≥3$. These are precisely the cases in which this conditioning is possible.
] <unique>

#proof[
A row witness leaves $d$ representative rows free. Deleting the copies and their negatives preserves rank and all relations among columns, so each witness has $Q(d,n)$ realizations. On a square a column witness has the same count.

Prescribing both sides leaves a full-rank $d times d$ matrix. Its entries determine the array and every full-rank choice works. At rank $d$ at most one witness occurs per side, so inclusion–exclusion gives the first formula. For the second exclude all $A$ opposite witnesses from each selected one.

On a proper rectangle, independent representative rows exist because the sign cube spans. On a square take a row witness, transposing if necessary. It is unique exactly when the representative matrix has more than $d$ column types up to sign. For $d=1,2$ there are only $2^(d-1)=d$ possible types. For $d≥3$ start with $d$ independent sign columns and add a new type. This works since $2^(d-1)>d$ and $n≥d+1$. Fill the remaining positions arbitrarily.
]

#figure(kind: table, caption: [*Finite counts.* “One side” counts both choices of the unique side. The three rightmost columns partition the exact-rank event. For $5 times 5$ the conditional chance of uniqueness is $4/9$. Given uniqueness, each of the $200$ possible witnesses has probability $1/200$.])[
  #set text(size: 10.4pt)
  #table(columns:(52pt,96pt,87pt,87pt,87pt),align:(center,right,right,right,right),
    tcell[Size], tcell[Exact $D=2$], tcell[One side], tcell[Both sides], tcell[Neither],
    [$4 times 4$], [6,272], [0], [6,272], [0],
    [$5 times 5$], [3,456,000], [1,536,000], [1,920,000], [0],
    [$6 times 6$], [6,471,168,000], [4,025,548,800], [1,505,587,200], [940,032,000],
  )
] <counts>

#let sliver(x,c) = if x > 0 {box(width: x * 303pt, height:9pt, fill:c)}
#let band(x,y,z) = {
  let t=x+y+z
  sliver(x/t,teal)
  sliver(y/t,blue)
  sliver(z/t,amber)
}
#figure(kind: image, supplement: [Figure], caption: [*Condition on exact deficiency two.* The same counts viewed as proportions. At size six, arrays with no witness appear alongside the one-sided and two-sided cases.])[
  #set par(justify:false,leading:.35em)
  #set text(size:9.4pt)
  #v(4pt)
  #grid(columns:(40pt,303pt,57pt),align:(right,left,left),column-gutter:8pt,row-gutter:5pt,
    [],[#text(weight:"bold",fill:teal)[One side] #h(7pt) #text(weight:"bold",fill:blue)[Both sides] #h(7pt) #text(weight:"bold",fill:amber)[Neither]], [Unique],
    [$4 times 4$],[#band(0,6272,0)],[$0$],
    [$5 times 5$],[#band(1536000,1920000,0)],[$4 slash 9$],
    [$6 times 6$],[#band(4025548800,1505587200,940032000)],[$13104 slash 21065$],
  )
] <shares>

== A rank threshold at the other end of the range <low>

Now hold the rank fixed and let the deficiency grow. We change the counting convention for @lowrank and @types. Include both sides on *every* rectangle, with deficiencies $m-d$ and $n-d$, possibly zero. @matching[Section] returns to the leading list of @intro.

#proposition(number: "3b")[
  For $1≤d≤3$ and $d≤m≤n$, let $R=2^(m-d) S(m,d)$ and $C=2^(n-d) S(n,d)$. The number of real-rank-$d$ sign arrays of shape $m times n$ equals
  $
    R Q(d,n) + C Q(d,m) - R C U(d).
  $
  Rank four already permits an array with neither kind of witness.
] <lowrank>

#proof[
Rank $d$ requires at least $d$ row types up to sign. Exactly $d$ types give a row witness. With more, the row span contains at least $2(d+1)$ sign vectors. For $d≤3$ this reaches or exceeds the projection bound $2^d$, so whenever this case occurs the row span is a maximal sign section. That gives a column witness. These two events cover all rank-$d$ arrays, and counting their union as in @unique gives the formula.

For rank four take
$
  mat(1,1,1,-1,-1;1,-1,-1,1,1;-1,1,-1,1,-1;-1,-1,1,-1,1;1,1,1,1,1).
$
The first four rows sum to zero. Rows $1,2,3,5$ on columns $1,2,3,4$ give a minor of determinant $8$. The five rows are pairwise distinct up to sign, and so are the five columns.
]

== Computing the full-row counts

Write $N_s (m,n)$ for the count in @lowrank at rank $s$. Then for $1≤d≤4$ and $n≥d$,
$ Q(d,n) = 2^(d n) - sum_(s=1)^(d-1) N_s (d,n). $
Every nonempty sign matrix has positive rank. Starting with $Q(1,n)=2^n$, the subtraction computes each full-row count from the smaller ranks in @lowrank. In particular $U(1),…,U(4)$ are $2,8,192,22272$.

== Why the square count changes at size six

At exact deficiency two the ranks in @counts are two, three and four. Rank two forces a witness on both sides, while rank three forces at least one. At rank four both sides can fail. Repeating a row and a column of the example above gives a $6 times 6$ array of rank four with five types on each side.

#note[*Existing square counts.* Removing a normalized border lowers rank $d$ to $d-1$. The square cases at ranks three and four have binary counterparts in #link("https://oeis.org/A401073")[OEIS A401073] and #link("https://oeis.org/A401074")[OEIS A401074]. Firdous Ahmad Mala contributed both entries with their formulas on 14 October 2026. Jianing Song added an expanded form of the second the next day. Živković #cited("Ziv")[Theorem 8] had proved the first formula. The second is stated without proof as a sum of five products. After restoring the border it agrees with @types at $m=n$. Evaluating the two factors of each product at $m-1$ and $n-1$ gives agreement for all $m,n≥4$. #link("https://oeis.org/A064231")[OEIS A064231] lists small square sign counts by rank.

We give the rectangular statement and a proof counting labelled explanations and overlaps. These finite arguments use no asymptotic estimate. One step, excluding six types on both sides of a reduced rank-four matrix, also follows from Parnas and Shraibman #cited("PSh")[Lemma 17]. They exclude a $5 times 5$ zero-one matrix of real rank three with distinct nonzero rows and distinct nonzero columns.]

== Exactly what is missing at rank four <four>

Rows have the same type if they agree up to sign, and likewise for columns. Call a matrix reduced if all row types and all column types are distinct. Let $H_d (a,b)$ count reduced labelled $a times b$ sign matrices of rank $d$. To restore copies write $W_a (t) = 2^(t-a) S(t,a)$ for $t≥a$, and zero otherwise.

#proposition(number: "3c")[
  For every $d≥1$ the number with rank $d$ and exactly $a,b$ types on the two sides is
  $ W_a (m) W_b (n) H_d (a,b). $
  For $m,n≥4$, the total at rank four is the expression from @lowrank evaluated at $d=4$, plus the correction
  $
    921600 (W_5 (m) W_5 (n) + 2 W_5 (m) W_6 (n) + 2 W_6 (m) W_5 (n)).
  $
] <types>

#proof[
Order the classes on each side by their least labels. Keep the least label in each class and record the sign of every deleted copy. This preserves rank and all type distinctions on the opposite side. The reduced matrix and the two signed partitions recover the array, proving the first formula. Summing over $a,b$ gives the total.

The arrays missed at rank four have $a,b≥5$. Keep four basis rows of a reduced array. Its $b$ column types remain distinct since every other row is a linear combination of these four. Both orientations together occupy more than half the four-cube.

Each additional row gives a linear form taking signs on these inputs. For each coordinate some two accepted inputs differ only there. Subtract their outputs. Every coefficient must be $0$ or $±1$. The support is odd and a single term would copy a basis row. Thus each new row is a signed sum of three inputs.

One triple fails on four of the sixteen points, leaving six column types. Up to global sign, its two failed points form an edge along the unused bit. Representatives at distance one determine this bit and the relative signs of the other three, hence the row type. Distinct additional rows therefore exclude distinct edges. Together two such edges cover at least three projective points, leaving at most five column types. Transposition also gives $a≤6$. The only possible shapes are
$
   (a,b)=(5,5), quad (5,6), quad (6,5).
$
With five rows there is one signed four-term equation. Choose the omitted row and the signs up to reversal in $5 dot 8=40$ ways. For each equation choose $b$ distinct types from six in order, with arbitrary orientations. They span the hyperplane since dimension three allows at most four sign types. A repeated row would give a second equation. Thus $H_4 (5,b)=40 dot 2^b (6)_b$, where $(6)_b$ is a falling factorial. This gives $921600$ at $b=5$ and $1843200$ at $b=6$. Transpose for the third count.~
]

== Why the product of the type counts matters

For fixed $a≥1$, the fraction of maps from $t$ labels to $a$ blocks missing any block is at most $a(1-1/a)^t$. Counting surjections therefore gives $W_a (t)∼ (2a)^t slash (2^a a!)$ as $t→infinity$. On squares, the count for fixed $a,b$ with $H_d (a,b)>0$ has exponential base $4 a b$. On rectangles the factor $(2a)^m (2b)^n$ can give the two orientations very different weights.

#note[*A check on the table.* Since $W_5 (6)=30$ and $W_6 (6)=1$, the correction at $6 times 6$ is $921600(900+60+60)=940 thin 032 thin 000$. For the related product question see #cited("KT")[#link("https://arxiv.org/pdf/2404.17933v1#page=3")[preprint v1, Conjecture 1]]. No proposed general product inequality is used here.]

= The chance of missing a matching <matching>

Return to fixed deficiency $k$ and the list of @condition. Write $(m)_s=m(m-1)⋯(m-s+1)$, zero for $s>m$. To count matchings on one side, order $2k$ distinct labels and pair consecutive labels. Forget the order of the pairs and the order within each pair. The $2^k$ relative sign choices cancel the second division, giving $B_k (m)=(m)_(2k) slash k!$.

#corollary(number: "4")[
  Let $H$ mean that no counted side has $k$ disjoint pairs of equal or opposite rows or columns. Then
  $
    pr(H ∣ E)=1-frac((m)_(2k),k! 2^k S(m,m-k)) + O_k (r_k^n).
  $
  Uniformly for $n≥m$, as $m→infinity$,
  $ m pr(H ∣ E) → frac(2k(k-1),3). $
] <missing>

#proof[
In @selection take all witnesses attaining equality in @equality, exactly the matchings. The side factor $c$ cancels. To find the first correction for $k≥2$, consider the largest possible support of a nonmatching witness. A support of size $2k-1$ requires one triple and $k-2$ pairs, with signed count
$
   4 binom(m,3) frac((m-3)_(2k-4),(k-2)!) =
   frac(2(m)_(2k-1),3(k-2)!).
$
Every other nonmatching shape uses at most $2k-2$ labels. There are boundedly many shapes and orientations at fixed $k$, hence $O_k (m^(2k-2))$ further terms. Divide by $A_k (m)∼m^(2k) slash k!$. For $k=1$ all spaces are matching spaces.
]

== Deficiency two

One side has $4 binom(m,3)$ signed triples and $12 binom(m,4)$ signed matchings. The exact fraction of triples on the list is $4/(3m-5)$. The conditional probability of missing a matching differs from this fraction by $O(r_2^n)$.

#let bar(m, a, b) = {
  let f = a / (a+b)
  let band(c,w) = box(width:w*180pt, height:8pt, fill:c)
  ([$#m$], [#a], [#b], [#band(amber,f)#band(blue,1-f)], [$#a slash #(a+b)$])
}
#figure(kind: table, caption: [*Counts per side.* The bars show the fractions of labelled spaces. They are exact for the list, even at small sizes where the probabilities can differ substantially.])[
  #set text(size: 10.4pt)
  #table(columns:(31pt,55pt,72pt,195pt,68pt),align:(center,right,right,left,right),
    tcell[$m$], tcell[Triples], tcell[Matchings], tcell[#text(fill:amber)[Triple]  /  #text(fill:blue)[matching]], tcell[Triple share],
    ..bar(3,4,0), ..bar(4,16,12), ..bar(5,40,60), ..bar(10,480,2520), ..bar(20,4560,58140),
  )
] <sides>

== What the first correction counts

For $k≥2$, the triple and $k-2$ pairs contribute a positive count as soon as $m≥2k-1$. The coefficient of $m^(2k-1)$ in $A_k (m)$ also contains a negative contribution from expanding the falling factorial in $B_k (m)$. Counting by support first separates these two contributions.

== The events proposed for fair bits <proposed>

In the paragraph after Conjecture 1.2, Jain, Sah and Sawhney #cited("JSS")[#link("https://arxiv.org/pdf/2103.02467v1#page=2")[preprint v1, p. 2]] propose a single block as a cause of corank $k$. For some $0≤t≤k$ there are $t$ zero rows and $k-t+1$ further equal rows, or the same holds for columns. For fair bits and $k≥2$, Paper 2 #cited("RF")[Proposition 13.1] bounds their share by $O_k (n^(1-k))$. With @leading we can compute the leading constant.

#proposition(number: "4a")[
  Let $B_k$ be the union of these events for an $n times n$ matrix of independent fair bits, with $k≥2$ fixed, and put
  $ H_k (n)=binom(n,k)+binom(n,k+1)(2^(k+1)-k-2). $
  Then $pr(B_k)∼2H_k (n)2^(-k n)$ as $n→infinity$, and
  $ frac(pr(B_k),pr(D≥k)) ∼ frac(H_k (n),S(n+1,n+1-k)) ∼ frac(2^k (2^(k+1)-k-2),k+1) n^(1-k). $
  At $k=2$ the share is asymptotic to $16/(3n)$.
] <single-block>

#proof[
For the rows, choose either $k$ zero rows, or $k+1$ rows with a designated block of at least two equal rows and all others zero. This gives $H_k (n)$ patterns. Each requires every column to belong to a codimension-$k$ subspace over $bb(F)_2$. Distinct patterns give distinct subspaces. Hence one pattern has probability $2^(-k n)$ and two row patterns together have probability at most $2^(-(k+1)n)$.

A row pattern and a column pattern leave $(n-k)^2$ free bits and thus have joint probability $2^(-2k n+k^2)$. With only $O_k (n^(2k+2))$ pairs, these overlaps give an exponentially smaller error. This proves the first formula.

Divide by the square bit estimate in @leading, with main term $2S(n+1,n+1-k)2^(-k n)$. Counting $k$ disjoint pairs gives $S(n+1,n+1-k)∼n^(2k) slash (2^k k!)$, yielding the second formula. At $k=2$ we have $S(n+1,n-1)-H_2 (n)=3binom(n,4)$ exactly.
]

= When a triple competes with two pairs <zeros>

For a square at deficiency two, allow zeros and a bias in the signs. Let the entries be i.i.d. with masses $rho$, $a=(1-rho)(1/2+delta)$ and $b=(1-rho)(1/2-delta)$ at $0,+1,-1$ respectively. Write
$
  u_+ &= rho^2+a^2+b^2, &quad u_- &= rho^2+2a b, \
  v_0 &= rho^3+a^3+b^3, &quad v_1 &= rho^3+a b(a+b).
$
The pair masses $u_+,u_-$ correspond to equality and opposition. A signed triple consists of three distinct rows or columns agreeing up to sign. Its four orientations have mass $v_0$ for equal signs and $v_1$ for each of the three mixed choices. Summing over supports and sides gives
$
  P_n &= 6 binom(n,4)(u_+^n+u_-^n)^2, \
  T_n &= 2 binom(n,3)(v_0^n+3v_1^n).
$

#proposition(number: "5")[
  Fix $L≥0$. For some $epsilon_L>0$, uniformly for $0≤rho≤epsilon_L$ and $n delta^2≤L$ as $n→infinity$,
  $ pr(E)=P_n+T_n+O(gamma^n), quad 0<gamma<1/4. $
  Intersecting $E$ with the matching event gives $P_n+O(gamma^n)$. Intersecting it with the triple event gives $T_n+O(gamma^n)$. Their intersection costs $O(gamma^n)$.
] <window>

#proof[
Apply the rectangular expansion as in @intro at cutoff $1/4$. It retains the fair maximizers with their actual masses. At deficiency three both lists are empty, since every eligible codimension gives fair mass at most $1/8$. Thus $pr(D>2)$ has base strictly below $1/4$, uniformly in the stated window.

As in @condition, distinct witnesses on the same side force $D>2$. For witnesses on opposite sides, leave two dependent rows unexposed. Each of the other $n-2$ rows must pass two column tests. Then all $2n$ entries of the remaining rows are prescribed. This costs at most $u^(4n-4)$ where $u=max(rho,a,b)$. For small enough $epsilon_L$ and large $n$ we have $u≤3/5$ and $(3/5)^4<1/4$. Polynomially many choices preserve a strict saving. Apply the estimate to each selection and their union. Inclusion–exclusion gives the overlap bound.

To see when the two mechanisms compete, let $n rho-log n→y$, $n delta^2→t$ and $q=exp(-y)$. For the four masses $w=u_+,u_-,v_0,v_1$ in order, take $s=2,2,3,3$ and $lambda=4,-4,12,-4$. Then
$
  2^(s-1) w = 2^(s-1) rho^s + (1-rho)^s (1+lambda delta^2).
$
Since $n rho^2→0$, taking logarithms gives $n^s (2^(s-1) w)^n→q^s exp(lambda t)$. Consequently
$
  4^n P_n → q^4 cosh^2 (4t), quad
  4^n T_n → q^3/3 (exp(12t)+3exp(-4t)).
$
Both limits are positive. Divide the triple limit by their sum to get the conditional triple share
$
  frac(q_c (t),q+q_c (t)), quad q_c (t)=frac(exp(12t)+3exp(-4t),3cosh^2 (4t)).
$
The matching share tends to its complement.
]

#note[*At the center.* For $y=t=0$ a triple has limiting share $4/7$ and two pairs $3/7$. At $t=0$ they tie when $q=4/3$. This is the leading transition in the supplement to Paper 4 #cited("RE")[Theorem C]. The fixed-law multiplicity theorem in Paper 2 #cited("RF") gives no uniform error along this changing law.

At small sizes both shares can be much lower. In a simulation with $n=10$, $delta=0$ and $rho=(log n)/n$, 6512 of 224 million matrices had corank at least two. Of these, 3% had a signed triple and 13% two disjoint pairs.]

#verification[
#let num(target) = ref(target, supplement: none)
#let group(topic,number,sec,description) = (comparison("Expansion"+topic), [#number], [#sec], [#description])

#lean-intro

*Checked in Lean.* Thirteen comparisons state the results of this note. The table gives the number of statements in each and the sections they belong to.

#align(center)[
  #set text(size: 10pt)
  #set par(justify:false, leading:.49em)
  #table(columns:(145pt,42pt,41pt,1fr),align:(left,center,center,left),
    tcell[Comparison], tcell[Count], tcell[§], tcell[What it proves],
    ..group("Fixed",3,[#num(<intro>)],[Border and both coefficients]),
    ..group("Equality",8,[#num(<support>), #num(<matching>)],[Active labels and counts]),
    ..group("Conditioning",6,[#num(<condition>), #num(<matching>)],[Selections and matching errors]),
    ..group("Fibers",9,[#num(<condition>)],[Exact laws and low ranks]),
    ..group("RankFour",7,[#num(<condition>)],[Compression and the first exceptions]),
    ..group("Crossover",5,[#num(<zeros>)],[Joint events and limiting shares]),
    ..group("LinkSupport",6,[#num(<support>)],[Supports, partitions and the strict example]),
    ..group("LinkRank",11,[#num(<condition>)],[Tables, examples and full-row counts]),
    ..group("LinkMatching",7,[#num(<matching>)],[Counts of shapes and the second coefficient]),
    ..group("SingleBlock",6,[#num(<proposed>)],[@single-block and the exact difference at $k=2$]),
    ..group("LinkZeros",7,[#num(<zeros>)],[Finite sums, errors and the opening shares]),
    ..group("LinkSteps",20,[#num(<intro>), #num(<condition>), #num(<zeros>)],[Steps in the proofs of @leading, @selection and @window, and the count of surjections]),
    ..group("LinkSquares",7,[#num(<condition>)],[The square counts and the formulas of OEIS A401073 and A401074]),
  )
]

*Proved only on paper.* No numbered result. The bound $O_k (n^(1-k))$ quoted in @proposed is in #comparison("LawPairs") of Paper 2. The remarks on Papers 1–4 and the remark on the closest-pair proposal in @condition have no Lean statement.

*Differences.* #comparison("ExpansionFixed") counts all Boolean $m times n$ arrays, read as signs or as bits, and divides by $2^(m n)$. It has one error base and one threshold in $n$ for both laws, both events and all shapes. In #comparison("ExpansionLinkZeros") one error base serves all bounds of @window.

*Computed.* No proof rests on a computation outside Lean. That the products of OEIS A401074 agree with @types at unequal sizes was checked by exact symbolic computation, with `rank_four_counts.py` in `code/scripts`. The simulation in the last note of @zeros was made with `shares.cpp` in `archive/2026-12-23/coverage-round`.

#lean-checks(statements: 102, "ExpansionFixed", "ExpansionEquality", "ExpansionConditioning", "ExpansionFibers", "ExpansionRankFour", "ExpansionCrossover", "ExpansionLinkSupport", "ExpansionLinkRank", "ExpansionLinkMatching", "ExpansionLinkZeros", "ExpansionLinkSteps", "ExpansionLinkSquares", "ExpansionSingleBlock")
]

#ai-disclosure()

#references()

#import "../../template/article.typ": *
#show: article.with(
  title: "A uniform rank expansion for rectangular sign matrices",
  display-title: [A uniform rank expansion for#linebreak()rectangular sign matrices],
  short: "A uniform expansion for rectangles",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  series: "Addendum to Paper 4",
  version: 1,
  keywords: ("random matrices", "corank", "rank deficiency", "anticoncentration"),
  msc: ("60B20", "15B52", "60C05"),
  abstract: [
    For a fixed exponential cutoff, one finite list of patterns gives rank probabilities uniformly over the permitted dimensions and target ranks. We determine when row patterns alone suffice. Testing a single long row relation bounds the error from above, and repeated columns attain its exponential rate. For the two-sided formula, a deterministic choice of a spanning square replaces induction on the two deficiencies.
  ],
)

// Displays with fixed numbers, because other papers cite them.
#let eq-as(number, body) = math.equation(block: true, numbering: (..) => "(" + number + ")", body)
// A proof that runs over several subsections: proof-of opens it, proof-end closes it.
#let proof-of(target) = [#emph[Proof of #target.]#h(.3em)]
#let proof-end = [#h(1fr)#sym.wj#box[$square$]]

= Introduction <intro>

#opening[
  When do row relations alone explain why a random matrix has low rank? For any fixed accuracy the answer depends on the number of columns beyond the target rank. Take a fair sign matrix with $n-2$ rows and $n$ columns at target rank $n-4$. The row formula works at any exponential cutoff above $1/16$. At $1/16$ it misses a contribution from repeated columns. Counting both sides lets us go further. The same finite list of patterns works as the dimensions and target rank vary.
]

Let $M$ have $m$ rows, $n$ columns and independent entries with common law
$
  pr(X=0)=rho, quad pr(X=±1)=(1-rho)(1/2±delta).
$
All ranks are real. For $0≤t<min(m,n)$ put $P=pr(rk M≤t)$ and $p=pr(rk M=t)$. The excess dimensions are $a=m-t$ and $b=n-t$. Write $N=max(m,n)$. The upper exponential base of $f_n$ is $limsup_(n→infinity) abs(f_n)^(1/n)$.

Fix $theta>0$. The sums $R_k=Z_theta (m,k,n)$ and $C_k=Z_theta (n,k,m)$ count row and column patterns with overlap corrections defined in @templates. They include terms of fair mass exactly $theta$.

#theorem(number: "1", name: "rows", main: true)[
  For each $T≥0$ there are $0<gamma<theta$, $epsilon>0$ and $n_0$ such that for every $n≥n_0$, every $m,t$ with $2^(-b)<theta$, and every law with $0≤rho≤epsilon$ and $n delta^2≤T$,
  $
    abs(P-R_a) ≤ gamma^n, quad abs(p-(R_a-R_(a+1))) ≤ gamma^n.
  $
  No growth condition on $t$, $a$ or $b$ is imposed. For fixed $a,b$ the strict inequality on $theta$ is necessary for this formula, by @boundary.
] <rows>

#theorem(number: "2", name: "both orientations")[
  For each $T≥0$ there are $0<gamma<theta$, $epsilon>0$ and $N_0$ such that for $N≥N_0$, $B=2^(1-a-b)≤theta$, $0≤rho≤epsilon$ and $N delta^2≤T$,
  $
    abs(P-(R_a+C_b)) &≤ gamma^N, \
    abs(p-(R_a+C_b-R_(a+1)-C_(b+1))) &≤ gamma^N.
  $
  The case $B<theta$ and @rows use the long-relation estimate #cited("RG")[(10.1)] of Paper 4. Only equality in @both uses its strict square gap.
] <both>

For $theta=1/8$ the rows suffice when $b≥4$. Counting both sides works for $a+b≥5$ without the square gap. The gap adds the three cases $a+b=4$.

#caveats[
  We fix $theta$ and the bias budget $T$ first. The same $gamma$, $epsilon$, $n_0$ and $N_0$ then work across dimensions and entry laws. We give no explicit values for them.
]

== Relation to Paper 4
We use the local counts and long-relation estimates of Paper 4 #cited("RG")[Theorems 2–3, Lemmas 5–9 and §§10–12] and the fixed-defect analysis of its supplement #cited("RE")[Theorem A and the rectangular exclusion argument]. @independent explains when we also need the strict square gap.

== Previous work
For fair signs, $a=1$ and $3 slash 8<theta≤1 slash 2$, only equal or opposite row pairs enter $R_1$. Their expected number is $m(m-1)2^(-n)$. At $theta=1 slash 2$ Xie #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2")[Theorem 7]] proves the estimate for $P$ when $m<n$, with error $O(2^(-n) exp(-c n))$ for some $c>0$. For smaller $theta$ in this range @rows keeps the same leading term and gives an error base strictly below $theta$.

For $m≤n-C$, with $C$ constant, Kahn, Komlós and Szemerédi #cited("KKS")[Corollary 4 and the remark after it] give the next term for $a=1$ and fair signs, $8 binom(m,4)(3 slash 8)^n$ up to a factor $1+o(1)$. Paper 4 #cited("RG")[Theorem 2] gives the two orientations at fixed deficits and cutoff $B$. Here the constants are uniform over all shapes for each fixed cutoff.

== Outline
@templates defines $R_a$ and $C_b$ and proves @local for rank losses visible on few labels. @relation tests one long relation on omitted columns. Adding rows gives uniformity and proves @rows in @uniformity. Repeating columns proves sharpness (@boundary) in @missing. A spanning square gives @both in @square. @concrete works through $m=n-2$.

= What the finite sum counts <templates>

A row relation is a constraint on every column. Write $V subset.eq bb(R)^l$ for the space of allowed columns, so $V^perp$ is the space of row relations. Use the grid $D=lr({-1,0,1})$, or $D=lr({-1,1})$ when $rho=0$, keeping it fixed in each formula. Call $V$ closed if $V="span"(V inter D^l)$. Write $h(V)$ for its probability under independent fair signs and $u(V)$ for its probability under the actual product law.

For $k≥1$ let $cal(L)(l,k)$ contain the closed spaces of codimension at least $k$ with $h(V)≥theta$. To correct for overlaps, subtract the weights already assigned to larger spaces. Starting with the largest, put
$
 w_k (V) = 1 - sum_(U in cal(L)(l,k), V subset.neq U) w_k (U),
 quad Z_theta (l,k,f)=sum_(V in cal(L)(l,k)) w_k (V) u(V)^f .
$
All lists and weights use the same cutoff. In the point formula, moving from $R_a$ to $R_(a+1)$ raises only the *minimum* codimension. Both dimensions and the law stay fixed, and the same rule applies to columns.

== A finite set of templates

A label $i$ is active if $e_i in.not V$. Codimension $d$ means $d$ pivot coordinates, so $h(V)≤2^(-d)$. This bounds $d$ on every list. Choose $H≥1$ with $2^(-H)≤theta$. The support argument of Paper 4 #cited("RG")[§12] bounds the number of active labels by
$
  d ell_(H+1-d), quad ell_j=max lr({s≥1:2^(-s) binom(s,floor(s/2))≥2^(-j)}).
$
To see this, fix one reduced equation on $s$ signs. Flip signs to make all its coefficients positive. The solutions form an antichain, so counting maximal chains bounds its mass by $2^(-s) binom(s,floor(s/2))$. Each other equation has its own pivot absent from the chosen equation. Given the free signs, those $d-1$ pivots cost at most $2^(-(d-1))$. Thus $s≤ell_(H+1-d)$. Take the union of all $d$ supports.

Hence a support cap $S$ depends only on $theta$. On at most $S$ labels the grid has only finitely many spans. Adding free coordinates leaves the weight unchanged, since superspaces cannot activate these coordinates. Thus
$
  Z_theta (l,k,f)=sum_(s=0)^S binom(l,s)
  sum_(V in cal(L)(s,k), "all labels active") w_k (V) u(V)^f .
$
Read each support in increasing order. Distinct labelled spaces stay distinct in the inner sum, so no symmetry factor is needed.

== The local part of the probability

Call a rank loss of $k$ *local* if some set of at most $k s$ full rows has rank at most its size minus $k$. Denote this event by $L_k (s)$. For fixed $k$ and $s≥S$ we claim, uniformly over $m≤n+k$,
#eq-as("2.1", $
  pr(rk M+k≤m, L_k (s)) = Z_theta (m,k,n) + O(c^n), quad 0<c<theta.
$) <local>
Here and below a strict bound allows a sufficiently small fixed zero window and $n delta^2≤T$.

#proof[
Say that a space occurs if it contains all observed columns. An occurring listed space forces the required defect on its active rows. Conversely, given $L_k (s)$, span the observed columns on the selected rows, allow arbitrary values on all other labels and take the span of the accepted grid points. This closed space still occurs, has codimension at least $k$ and uses at most $k s$ labels.

If the resulting space misses the cutoff, the sample lies in a bounded-support event of fair mass below $theta$. Otherwise the occurring list is nonempty. If every two members contain a common occurring listed subspace, finiteness gives a least member. The weight recursion at that member makes the sum of all occurring weights one.

If some pair fails this test, the span of the grid points in its intersection occurs but has fair mass below $theta$. It uses at most $2s$ labels. Indeed, varying a free coordinate in an accepted grid point keeps that coordinate free in the span. An empty occurring list contributes zero.

There are finitely many such spans on at most $max(k s,2s)$ labels. Their actual masses vary continuously in $rho,delta$ and equal their fair masses at $(0,0)$. Those below the cutoff have a common upper bound $r<theta$ for small $rho$ and large $n$. Each event costs at most $r^n$. Since $m≤n+k$, the placement count and total absolute weight grow at most polynomially in $n+k$, even for bounded $m$. This proves @local.
]

= One relation and the omitted columns <relation>

Outside the local event, it suffices to find one long row relation. Let $E_s (t)$ mean that rank is at most $t$ and some left relation has more than $s$ nonzero coefficients. Shorter relations may coexist. If rank is at most $t$ and $L_a (s)$ fails, then $E_s (t)$ holds. Otherwise $a$ independent short relations would certify $L_a (s)$ on their combined support of at most $a s$ rows.

First fix positive $a,b$ and take $m=t+a$, $n=t+b$. On the rank event we can choose $t$ spanning columns by padding a basis. For each candidate set expose just its $(t+a) times t$ block $W$. A long left relation on the full matrix holds on $W$. If the chosen columns span, *every* left relation on $W$ extends to the omitted columns.

== Choosing the test before seeing its outcomes

Fix $0<xi<1$. By Paper 4 #cited("RG")[§10, (10.1)] at zero target we may choose $s$ before choosing $beta$. Outside an exceptional event of upper base at most $xi$, every left relation $v$ on $W$ with more than $s$ nonzero coefficients satisfies
$
  pr(⟨v,Y⟩=0)≤beta^t, quad 1/2<beta<1,
$
for an independent column $Y$. The density window and dimension threshold may depend on $beta$. This estimate allows more rows than columns. Its proof uses projected small-atom bounds and localization with arbitrary centers. See @independent for uniformity in the law.

When possible, select one such relation from $W$ alone. Retain the necessary orthogonality tests on the omitted columns and drop the spanning condition. The columns being tested are independent of $W$ and of each other. If $e_t$ is the exceptional probability for a fixed block, summing over choices gives
#eq-as("3.1", $
  pr(E_s (t)) ≤ binom(t+b,b) (e_t + beta^(t b)).
$) <omitted>
Conditioning on spanning would couple the omitted columns to the test and invalidate this product bound.

= Uniformity in width and defect <uniformity>

#proof-of[@rows] Let $h$ be the least positive integer with $2^(-h)<theta$. Thus @rows requires $b≥h$. We first prove the bound on long relations at $b=h$, then reduce all larger $b$ to this case.

For each fixed $1≤a≤h$, use @omitted with $xi≤2^(-h)$ and $beta^h<theta$. Increasing the base slightly absorbs both the polynomial and the fixed shift from $t$ to $n=t+h$. For large $n$ this gives a bound $c^n$ with $0<c<theta$.

== Add rows while keeping all columns

For arbitrary $n≥t+h$, append $n-h-t$ independent rows of the same law to the original $t+a$ rows. We now have $n-h+a$ rows. On $E_s (t)$ every completion has rank at most
$
  t+(n-h-t)=n-h.
$
Extending the long relation by zeros shows that $E_s (t)$ on the original array forces $E_s (n-h)$ on the enlarged one. Its probability is bounded by the fixed-offset estimate just proved. Both the number of columns and the law stayed the same.

For $theta=1/8$ we have $h=4$. At target rank 38, pad a matrix of 40 rows and 100 columns with 58 rows to reach target 96. The example illustrates the event inclusion without claiming that the exponential estimate is effective at this size.

#align(center)[
  #show table: block.with(breakable: false)
  #table(columns: (92pt, 84pt, 84pt, 75pt, 75pt), align: (left,center,center,center,center),
    tcell[Array], tcell[Size], tcell[Rank cap], tcell[Row defect], tcell[Col. defect],
    [Original], [$40 times 100$], [$38$], [$2$], [$62$],
    [Padded], [$98 times 100$], [$96$], [$2$], [$4$],
  )
]

Increase $s$ if needed for @local. This only shrinks $E_s (t)$. The local estimate and the long-relation bound now give the tail formula for $1≤a≤h$. For uniformity take the largest of the finitely many rates and dimension thresholds, and the smallest positive density window. The rate stays below $theta$.

== Large defects and point probabilities

For $a≥h$ the row list is empty since its spaces would have fair mass at most $2^(-h)<theta$. Restrict to the first $t+h$ rows. Rank at most $t$ on the full matrix implies the same on these rows, and our tail bound at $a=h$ already applies with an empty list.

To get exact rank for $t≥1$, subtract the tail at $t-1$. Both deficiencies increase by one and the same cutoff works. At $t=0$ the subtracted probability is zero and the second list is empty since its codimension would exceed $m$. A slightly larger base still below $theta$ absorbs both errors. #proof-end

#note[*Consequence for the original rectangle.* Under the supplement’s hypotheses fix $d,j$ and put $m=n-j$, $t=m-d$, so $b=d+j$. For $j≥2$ the row list can include the cutoff $2^(-(d+1))$ with a strictly smaller error. For $j=1$, @boundary shows why this fails. Even with varying defects, any fixed positive cutoff eventually works if $n-t$ tends to infinity. We make no claim for varying cutoffs.]

= What the rows miss <missing>

To see why the strict cutoff matters, fix $a,b≥1$ and write $m=t+a$, $n=t+b$, $q=2^(-b)$. Take $rho_n→0$ with $n delta_n^2$ bounded. Keep the actual law in all sums. The signed errors are
$
  X_n=P-R_a, quad Y_n=p-(R_a-R_(a+1)).
$

#theorem(number: "3", name: "sharp row boundary")[
  For every fixed $0<theta≤q$, both errors are eventually positive and
  $
    lim_(t→infinity) X_n^(1/n)=lim_(t→infinity) Y_n^(1/n)=q.
  $
  There is a $0<tau<1$ such that $abs(X_n-Y_n)≤tau^n X_n$ eventually. If $theta≤q/2$, then eventually $0<Y_n<X_n$ and
  $
    lim_(t→infinity) (1-Y_n/X_n)^(1/n)=1/2.
  $
] <boundary>

#proof[
Apply @local at the chosen cutoff. For sufficiently large fixed $s$,
$
 X_n = pr(rk M≤t, L_a (s)^c) + O(c^n), quad c<q.
$
By @omitted the event has upper base at most $q$. Choose $xi<q$ and keep $s$ fixed while decreasing $beta$ to $1/2$. Since $rho_n→0$, the law eventually lies in each required positive window.

For a matching lower bound, draw the first $t$ columns independently and require the first to have no zeros. This costs $(1-rho_n)^m=exp(-o(n))$. Discard samples already satisfying $L_a (s)$ on these columns. Their unconditional probability is exponentially small. Indeed the grid spans on at most $a s$ rows have polynomially many placements, and each proper span determines one pivot at cost at most $1/2+o(1)$ per column.

Require the last $b$ columns to be copies of the first. Given any eligible retained block this has probability at least
$
  ((1-rho_n)(1/2-abs(delta_n)))^(b m).
$
Its $n$th root tends to $q$. Copying columns preserves every restricted row rank, so $L_a (s)$ still fails. The full rank is at most $t$, all we need for this lower bound even with biased signs.

To pass to exact rank, observe that $X_n-Y_n$ is the next tail error. The new column scale is $q/2$, so at cutoff $q$ the error has base strictly below $q$ by @rows. Lowering the cutoff to $theta$ adds only finitely many types before placement, all with fair mass in $[theta,q)$. Existing weights stay fixed since every superspace has at least the mass of the space it contains.

Thus eventually $abs(X_n-Y_n)≤r^n$ for some $r<q$. Divide by a lower bound on $X_n$ with base strictly between $r$ and $q$.

Finally, for $theta≤q/2$, apply the tail conclusion again at $(t-1,a+1,b+1)$. The same $n$ occurs. The positive difference $X_n-Y_n$ has root limit $q/2$, giving the last assertion by division.
]

= Choosing a square before estimating probabilities <square>

#proof-of[@both] Fix $a,b$ and $s≥2$. Suppose rank is at most $t$ and neither rows nor columns have a local witness of the full required defect. We will find a singular square of order $t+1$ with only long relations. The selected rows and columns will each span their respective spaces in the original matrix.

== A deterministic deletion

Whenever a short row relation exists, delete a row with nonzero coefficient in it. This preserves the row span. For $a=1$ a short relation was already excluded. Otherwise the remaining rows have no local witness for $a-1$. Indeed, restoring the short support to such a witness would use at most $(a-1)s+s=a s$ rows and add one independent relation, since the deleted coefficient is nonzero.

Repeat until no short relation remains. At least $t+1$ rows remain. Choose $t+1$ spanning rows among them, padding a basis if necessary. Every subset still has no short relation. Repeat on the transpose of the *original* array. Both choices are deterministic, and each family spans before we intersect them.

The common square $A$ of order $l=t+1$ is singular. Any relation on its rows holds across the full horizontal strip because the selected columns span. Likewise any relation on its columns holds down the full vertical strip. Thus every nonzero relation in $A$ is long. In particular $A$ has no zero rows or columns and no equal or opposite pair on either side.

== Two strips of fresh entries

At each fixed position apply #cited("RG")[(10.1)] to $A$ and its transpose. Bound both exceptions unconditionally. Choose a left and a right relation using only $A$. Test the first on the $b-1$ remaining columns and the second on the $a-1$ remaining rows. Given $A$, these disjoint strips are independent. Drop all other restrictions, including those on the corner.

Write $r=a+b-2$. If $e_l$ bounds either exception and $u_l$ bounds the probability of the retained square event, the resulting upper bound is
$
  binom(m,l) binom(n,l) (2e_l+u_l beta^(l r)).
$
An empty strip contributes one. At fixed offsets summing over positions costs a polynomial and requires no independence of the choice of square.

For $B<theta$ take $1/2<beta<1$ with $beta^(r+1)<theta$. The square has a long left relation. Apply @omitted at $(1,1)$ with intermediate base below $beta$ to get $u_l≤beta^l$ eventually.

At $B=theta$ the absence of equal or opposite pairs lets us use Paper 4 #cited("RG")[Lemma 7]. It gives $u_l≤lambda^l$ with $lambda<1/2$. Choose $beta$ with $lambda beta^r<theta$. In both cases take the exceptional base below $theta$ and $s$ large enough for all estimates.

== Combining the orientations

Apply @local on both sides at the same cutoff. The column estimate uses $m$ trials. Since $m-n$ is fixed, a slightly larger base below $theta$ absorbs this shift. For the overlap fix bounded row and column sets $I,J$ with prescribed grid spans. Test only
$
  I times J^c, quad I^c times J .
$
The disjoint strips prescribe at least $a$ pivots per column and $b$ per row respectively. For largest entry mass $p_*$ this costs at most
$
  p_*^(a(n-abs(J))+b(m-abs(I))).
$
For small enough $rho$ and bounded $N delta^2$ we have $p_*≤1/2+o(1)$ uniformly. Polynomially many choices preserve upper base $2^(-a-b)=B/2$.

This proves the tail formula at fixed offsets. The next tail has parameters $t-1,a+1,b+1$ and its joint cutoff is $B/4$. The same $theta$ gives a strict error there. Subtraction gives the point formula.

== Passing to all shapes

Transpose so $n=N$. For $2^(-b)<theta$ both column lists vanish and @rows applies. Otherwise $a≤b$ and $2^(-b)≥theta$ leave finitely many pairs. For each, $t=N-b$ tends to infinity. Take the largest rates and dimension thresholds and the smallest positive law window. #proof-end

= Reading the boundary in a concrete rectangle <concrete>

For $m=n-2$ at deficiency two, $t=n-4$, $a=2$, $b=4$. The table uses fair signs. Under perturbation the cutoffs stay fixed and the sums use actual masses.

#align(center)[
  #set text(size: 10.4pt)
  #table(columns: (102pt, 85pt, 231pt), align: (left, center, left),
    tcell[Result], tcell[Cutoff], tcell[Interpretation],
    [Supplement #cited("RE")[Theorem A]], [$>1/8$], [Terms above this boundary. The remainder has upper base at most $1/8$.],
    [@rows], [$theta>1/16$], [Permits $theta=1/8$ with a strict saving. The list includes equality.],
    [@boundary], [$theta=1/16$], [Even including the row terms at $1/16$ leaves positive errors of root limit $1/16$.],
    [@both], [$theta≥1/32$], [The column terms enter at $1/16$. The strict square gap is used at $1/32$.],
  )
]

At $theta=1/16$, @both identifies the missing contribution. Both signed row errors $X_n,Y_n$ equal $C_4$ up to a strictly smaller base since $C_5=0$. Every space in $C_4$ has codimension four and weight one. Equality in the pivot bound forces signed copies (Paper 4 #cited("RG")[§12]). Partition the $n$ columns into $n-4$ nonempty classes in $S(n,n-4)$ ways, where $S$ is a Stirling number of the second kind. Four relative signs remain free. Thus for fair signs $C_4=16 S(n,n-4) (1/16)^(n-2)$.

= What is independent of the arithmetic estimate <independent>

@rows, @boundary and the strict range $B<theta$ of @both use the projected small-atom and localization arguments of Paper 4 #cited("RG")[§§7–8 and (10.1)]. None needs the largest Smith invariant estimate or the strict square singularity bound.

*Lower cutoffs with a further input.* With Paper 4 #cited("RG")[Corollary 16] the formulas and uniformity of @both extend to $theta>B/2$. Transpose so $n=N$. When $2^(-b)<theta$ use @rows. Otherwise only finitely many pairs $a≤b$ remain. For each pair, fix the grid and one of the two errors. If no uniform window and rate worked, we could choose increasing $N_j$, laws with $rho≤1/j$ and $N_j delta^2≤T$, and absolute errors exceeding $(theta(1-1/j))^(N_j)$ for $j≥2$. Fill all other sizes with fair signs. This sequence contradicts the strict saving of Corollary 16. Take common constants over the finite choices.

For fixed offsets, dropping the empty column list from @both also gives @rows. Testing a single long relation gives a shorter proof and allows both dimensions to vary. For a fixed non-dyadic $theta$ equality $theta=B$ cannot occur. For $theta=2^(-h)$ with $h≥1$ we use the strict square input only on the line $a+b=h+1$.

Transpose if necessary so $m≤n$. At fixed $a=k$ and $theta=2^(-k)$, only square $k=1$ needs equality in @both. See #cited("RW")[§§1–4] for the fair-sign and fair-bit formulas, the conditional distribution and its link to lazy walks.

== Uniformity of the two inputs

The Lean estimate #mono("Prescribed.uniform_atoms") fixes $s$ before $beta$. To obtain the same quantifiers from #cited("RG")[(10.1)], choose an exceptional base $xi'<xi$ in its proof at a fixed bias budget. For fixed $beta$ and offsets, failure of a uniform window at $xi$ would give bad laws with $rho≤1/j$ at increasing sizes. Use those laws at those sizes and fair signs elsewhere. This sequence contradicts the bound at $xi'$.

Likewise, if #cited("RG")[Lemma 7] gave no fixed window and rate below $1/2$, take failures at $1/2-1/j$ with $rho≤1/j$ to contradict its strict bound. A fixed shift in dimension requires at most a doubling of the bias budget eventually.

#verification[
#lean-intro The statements use allowed column spaces $V$ as in @templates. The variables $m,n,t$ denote the actual dimensions and target rank.

*Checked in Lean.* All three theorems have a statement. The six comparisons are these.

#align(center)[
  #set text(size: 10.4pt)
  #table(columns: (142pt, 314pt), align: (left, left),
    tcell[Comparison], tcell[Statements],
    [#comparison("ExpansionOneSided")], [Theorems #ref(<rows>, supplement: none) and #ref(<boundary>, supplement: none), the exact relative rate at $theta≤q/2$, and the finite placement formula.],
    [#comparison("ExpansionInterior")], [@both for $B<theta$ with the same constants across both orientations.],
    [#comparison("ExpansionAllShapes")], [@both including $B=theta$, using the verified square gap.],
    [#comparison("ExpansionRectLocal")], [The support cap in @templates, the estimates @local and @omitted, and the deterministic deletion in @square.],
    [#comparison("ExpansionRectExample")], [The four lines of the example in @concrete and the formula for $C_4$.],
    [#comparison("ExpansionRectSteps")], [Steps in the proofs: the padding of rows with its example, large defects, the two strips of fresh entries, and the bounds that combine the orientations.],
  )
]

*Proved only on paper.* No numbered theorem or display. The last sentence of @rows, that the strict inequality on $theta$ is necessary, follows from @boundary and has no statement of its own. The same holds for the consequence for the original rectangle in @uniformity and for the remarks in @independent. The rates for $u_l$ in @square and the bound on $p_*$ are only steps inside the Lean proofs.

*Differences.* A Boolean flag stands for the grid. It selects the ternary grid when true and requires zero probability of the letter zero when false. #comparison("ExpansionRectLocal") states the estimate (10.1) of Paper 4 for zero target and the atom at zero, as it is used in @relation.

*Computed.* Separate finite tests on small arrays check the row formulas and the choice of the square in exact arithmetic. They also illustrate why the sign in @boundary is only eventual. The programs are in `archive/2026-12-20/rectangles/checks`. No proof depends on them.

#lean-checks(statements: 36, "ExpansionOneSided", "ExpansionInterior", "ExpansionAllShapes", "ExpansionRectLocal", "ExpansionRectExample", "ExpansionRectSteps")
]

#ai-disclosure()

#references()

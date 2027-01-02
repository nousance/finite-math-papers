#import "expansion-common.typ": *

= Four terms on the square <four-orders>

A *prescription* $F$ specifies $j$ distinct rows or $j$ distinct columns, with signs up to simultaneous reversal. For a signed row sum to vanish, every column must pass the corresponding scalar test. Transpose for column sums. Let $p_n (F)$ be the probability of passing one test under the actual entry law of @expansion. Write $D_j$ for the event that some such sum vanishes, allowing both sides, and put
$
    cal(E)_k=union.big_(i=1)^k D_(2i), quad
    A_(j,n)=sum_(F " on " j " labels") p_n (F)^n .
$
Thus $cal(E)_0$ is empty. All limits and bounds for the varying law concern each fixed sequence satisfying @expansion. For fair signs and even $j$, each $j$-set has $2^(j-1)$ orientations per side and test mass $mu_j$, so $A_(j,n)=2^j C_j mu_j^n$.

#theorem(number: "15", name: "four terms")[
  Let $M$ be an $n times n$ matrix of the law of @expansion. For $E$ either singularity or exact corank one and $0≤k≤4$, write
  $
     pr(E, cal(E)_k^c)=sum_(i=k+1)^4 A_(2i,n)+R_(E,k,n).
  $
  All ten remainders are eventually positive and any two have ratio $1+O(1/n)$. Moreover,
  $
     lim_(n→infinity) R_(E,k,n)^(1/n)
     = lim_(n→infinity) pr(M " singular", cal(E)_4^c)^(1/n)=1/4 .
  $
  For fair signs put $e=1$ for singularity and $e=0$ for exact corank one. Write $Q_n^*=pr(M " singular with every cofactor nonzero")$ and let $S_n$ be the sum of the eleven terms of base below $1/4$ in @term-sizes. Then
  $
    R_(E,k,n) &= 4^(-n) (160 C_5 + L_(e,k)) + S_n + Q_n^* + O(n^7 (3/16)^n), \
    L_(e,k) &= cases(
      24(e-4) C_4+8(e-3) C_3-8 C_2^2 & quad k=0,
      -48 C_4 & quad k=1,
      0 & quad 2≤k≤4 ,
    )
  $
  and $Q_n^*=O_epsilon (n^(5/2+epsilon)4^(-n))$ for every fixed $epsilon>0$. Hence $R_(E,k,n)=(4/3+O(1/n))n^5 4^(-n)$.
] <four-result>

#figure(
  kind: table,
  caption: [Every term of base above $3/16$ in the singularity probability of a fair sign matrix, apart from $Q_n^*$. The type lists the magnitudes in the relation, with multiplicities as exponents. The row at $1/4$ includes $L_(1,0)$.],
  {
    set text(size: 9.6pt)
    let row(type, base, term, ..sizes) = (type, base, term, ..sizes.pos())
    table(
      columns: (62pt, 62pt, 86pt, 44pt, 46pt, 50pt, 56pt),
      inset: (x: 4pt, y: 2.6pt),
      align: (left, center, left, right, right, right, right),
      table.header(
        table.cell(rowspan: 2, tcell[Type]), table.cell(rowspan: 2, tcell[Base]), table.cell(rowspan: 2, tcell[Polynomial]),
        table.cell(colspan: 4, align: center, tcell[Decimal logarithm of the term at $n$]),
        tcell[$20$], tcell[$100$], tcell[$1000$], tcell[$10000$],
      ),
      ..row($1^2$, $1 slash 2$, $4 C_2$, $-3.14$, $-25.81$, $-294.73$, $-3002.00$),
      ..row($1^4$, $3 slash 8$, $16 C_4$, $-3.63$, $-34.80$, $-414.15$, $-4243.86$),
      ..row($1^6$, $5 slash 16$, $64 C_6$, $-3.71$, $-39.63$, $-488.21$, $-5028.55$),
      ..row($1^8$, $35 slash 128$, $256 C_8$, $-3.75$, $-42.64$, $-541.35$, $-5601.62$),
      ..row($2 1^4$, $1 slash 4$, $160 C_5+L_(1,0)$, $-5.78$, $-50.14$, $-586.94$, $-6000.48$),
      ..row($1^10$, $63 slash 256$, $1024 C_10$, $-3.90$, $-44.64$, $-582.47$, $-6052.55$),
      ..row($2 1^6$, $15 slash 64$, $896 C_7$, $-4.76$, $-49.85$, $-609.85$, $-6273.64$),
      ..row($1^12$, $231 slash 1024$, $4096 C_12$, $-4.22$, $-46.04$, $-615.78$, $-6423.95$),
      ..row($2^2 1^4$, $7 slash 32$, $960 C_6$, $-5.63$, $-53.95$, $-641.93$, $-6576.40$),
      ..row($2 1^8$, $7 slash 32$, $4608 C_9$, $-4.31$, $-50.06$, $-634.96$, $-6566.42$),
      ..row($1^14$, $429 slash 2048$, $16384 C_14$, $-4.77$, $-47.03$, $-643.64$, $-6739.46$),
      ..row($2 1^10$, $105 slash 512$, $22528 C_11$, $-4.18$, $-50.30$, $-658.35$, $-6840.06$),
      ..row($2^2 1^6$, $13 slash 64$, $7168 C_8$, $-4.89$, $-54.10$, $-669.00$, $-6891.12$),
      ..row($1^16$, $6435 slash 32768$, $65536 C_16$, $-5.64$, $-47.74$, $-667.46$, $-7013.52$),
      ..row($2 1^12$, $99 slash 512$, $106496 C_13$, $-4.36$, $-50.48$, $-679.44$, $-7089.12$),
      ..row($2^2 1^8$, $49 slash 256$, $46080 C_10$, $-4.43$, $-53.90$, $-689.96$, $-7142.34$),
    )
  },
) <term-sizes>

*Which terms matter at a given size?* The term with ten labels exceeds $(4/3)n^5 4^(-n)$ exactly for $14≤n≤1849$, by a factor above $2.7 dot 10^5$ at $n=100$. Nine other terms of $S_n$ do so on shorter ranges within $13≤n≤259$ and $2^2 1^4$ never does. For the term with ten labels the comparison also holds for the probability itself, for $25≤n≤1849$.

#statement("At a given size", number: none)[
  For fair signs and every $25≤n≤1849$,
  $
    pr(M " singular", cal(E)_4^c) > frac(4,3) n^5 4^(-n) .
  $
  For $40≤n≤1849$ this probability is at least $(1-2 dot 10^(-7)) 1024 C_10 (63/256)^n$.
] <finite-sizes>

#proof[
  Let $N_j$ count the vanishing signed sums of $j$ rows or $j$ columns, up to reversal. Off $cal(E)_4$ we have $bold(1)_(N_10≥1)≥N_10-binom(N_10,2)$, and on $cal(E)_4$ some $N_(2i)$ with $i≤4$ is at least one. Hence
  $
    pr(M " singular", cal(E)_4^c) ≥ bb(E) N_10 - bb(E) binom(N_10,2) - sum_(i=1)^4 bb(E) N_10 N_(2i).
  $
  Two sums on one side have a joint probability $h^n$ with $h$ determined by the size of the overlap and the number of agreeing signs there. For $10$ rows and $j$ columns the strips outside the corner cost $mu_10^(n-j) mu_j^(n-10)$, and the corner at most $min(mu_10^j,mu_j^10)$. The right side is thus bounded below by an explicit rational number, evaluated exactly for each $n$ (see #verification-link).
]

The table is not a numerical approximation at small sizes. At $n=24$ its rows sum to $1.04 dot 10^(-4)$, about a third of the frequency of singular matrices in the sample of #verification-link. The rest is in $Q_n^*$, the relations of mass at most $3/16$ and the overlaps of the listed ones, and the constant in the error is not explicit.

== What is left at one quarter? <quarter>

The event defining $Q_n^*$ implies exact corank one. We first separate it, using no estimate of its probability. Starting in @two-inputs we prove $expBase(Q^*)≤1/4$. For fair signs @fair-quarter uses @polynomial-atom from #cited("HSW")[Lemma 5.3] to sharpen this to $Q_n^*=O_epsilon (n^(5/2+epsilon)4^(-n))$. Apart from this bound and the resulting limit $4/3$, nothing in @four-result uses that lemma. Every difference of two remainders cancels $Q_n^*$ and $S_n$.

*Why this one event remains.* A singular square has a zero cofactor exactly when some row or column deletion leaves rank at most $n-2$. Indeed if all such deletions preserve rank $n-1$, deleting a row preserves the entire row span, even after restriction to any $n-1$ columns. Conversely a deletion of lower rank immediately gives a zero cofactor.

After any fixed row deletion apply @local at deficits $(1,2)$. By the proof of @deeper-list its error there has upper base at most $1/8$. Outside this error, rank at most $n-2$ gives a bounded row relation or two independent column relations on a bounded set. A nonzero combination of the latter also kills the deleted row. Transpose for a column deletion and sum over positions. Conversely a bounded relation forces a zero cofactor for large $n$, by deleting a label outside its support. Thus, up to an error of upper base at most $1/8$, the event contributing to $Q_n^*$ is all that remains outside the bounded relations.

*One side.* We count also for the varying law. Apply the incidence argument of @probabilities to ternary-closed spaces at cutoff $1/4$. Increase the support bound to contain the whole list. Unlisted bounded relations and failures of incidence cost $O(theta^n)$ by finiteness, increasing $theta<1/4$ as needed.

By the pivot bound the only planes are signed copy systems $W$ of shapes $(3)$ and $(2,2)$. The strict lines, of mass above $1/4$, are exactly the four families. Indeed $mu_10<1/4$, and fixing all signs off two unequal magnitudes allows at most one of their four distinct sums. Here is the line classification at equality, the $d=1$ case of @half and @extra.

At equality two magnitudes must differ, and every assignment off that unequal pair must work. Flipping the remaining signs one at a time in increasing order of the sum gives at most four values, hence at most five active labels.

+ With five labels the three remaining magnitudes coincide, since two different ones already give four sums. Their common value $w$ forces sum $3w$ and difference $w$ on the pair. This gives the family $cal(U)$ of type $21111$ in #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=14")[Proposition 5]]. Its successful signs span the hyperplane by varying the exceptional unit sign.
+ With four labels the two remaining magnitudes must be unequal since zero is unavailable. Their four sums recover the same magnitudes as on the first pair. Signs therefore force two signed copies. Ternary closure requires a success beyond these copies, so the two magnitudes must be in ratio $2$ by the possible nonzero pair sums $±1,±2$. This gives $2211$.
+ With three labels the largest magnitude is the sum of the others. The signs force a triple, so a further ternary success must have one zero, forcing the other magnitudes equal. This gives $211$.

With positive coefficients, $(1,0,-1,-1)$ for $2211$ and $(0,1,-1)$ for $211$ supply the extra word. Together with the copy space it spans the hyperplane. Each such line belongs to a unique $W$, and we write $cal(N)(W)$ for these lines as in @extra.

*Weights after exclusions.* Find the greatest occurring space on the full list as in @probabilities. Then retain every line except the prescriptions excluded by $cal(E)_k$. Each retained line has weight one. At $W$ the desired total weight is $e$ for $k=0$ and zero otherwise, since $W$ forces a pair. For exact corank one this uses @expansion at $(2,2)$. Up to an error of base strictly below $1/4$ the corank-two tail is the union of the copy systems on both sides.

A triple contains three strict lines, its three pairs. Two disjoint pairs contain four, the pairs themselves and two signed sums combining them. Write $r(W)$ for the corresponding count. Subtracting the retained strict lines from the desired weight gives
$
 t_(e,k)(W)=cases(
     e-r(W) & quad k=0,
     -2 & quad k=1 " and shape " (2,2),
     0 & quad "otherwise".
 )
$
Each line of $cal(N)(W)$ must also be subtracted at $W$, giving the difference of powers below.

*Both sides.* By the disjoint strips of @probabilities, only a row pair meeting a column pair can contribute across sides at this precision. Write $J_n$ for the sum of their joint probabilities over all signed choices. A further distinct pair on either side gives a strict gap by two pivots there, or forces zero words. For $k≥1$ even a retained line meeting an excluded pair on the other side costs upper base at most $3/16$. Altogether,
$
 R_(E,k,n) &= Q_n^* + 2 sum_(H in cal(U)) h_n (H)^n - bold(1)_(k=0) J_n \
   &quad + 2 sum_W (t_(e,k)(W) h_n (W)^n
     + sum_(H in cal(N)(W)) (h_n (H)^n-h_n (W)^n)) \
   &quad + O(theta^n).
$
For fair signs the differences vanish. On each side there are $80 C_5$ lines of type $21111$, $4 C_3$ triples and $12 C_4$ systems of two pairs. Each of the $(2 C_2)^2$ opposite pairs leaves $(n-1)^2$ independent signs, since its two copy rules agree at the common corner. Hence $J_n=8 C_2^2 4^(-n)$, giving $160 C_5+L_(e,k)$.

*Between $3/16$ and $1/4$ for fair signs.* Now use closure on signs and list all lines of mass above $3/16$. A plane other than a copy system has a normalized equation on at least three labels, hence mass at most $mu_3/2=3/16$. This bounds the joint mass of any two listed lines outside a common $W$. No line of mass below $1/4$ lies in a $W$, by monotonicity. Thus each added line has weight one for every $k$ and the other weights do not change. Spaces of dimension three have mass at most $1/8$. Opposite sides cost at most $1/2 dot 3/8$ in upper base except for two pairs.

It remains to classify the added lines. Take positive coprime magnitudes.

+ If all magnitudes agree, their number is even and the mass is $mu_(2j)$. It exceeds $3/16$ exactly for $2j≤16$.
+ Suppose $p>q>r$ occur. The signed sums $±p±q±r$ are distinct except that two of them vanish if $p=q+r$. Hence the mass is at most $(1+P)/8$, where $P$ is the probability that the signed sum of the other labels vanishes. With no other label only two copies succeed and the line is not closed. Otherwise $P≤1/2$, with equality only for two equal magnitudes. The mass is at most $3/16$, attained at most on five labels.
+ Suppose just $p>q$ occur, on $u$ and $v$ labels, and put $s=u+v$. Fix one label of each kind. The sum of the others must take one of four values. Its successful words form four antichains, so the mass is at most $2^(-s)$ times the sum of the four largest $binom(s-2,i)$. This is below $3/16$ for $s≥14$. On a success the signs sum to $q i$ over the first block and to $-p i$ over the second, for some integer $i$. Closure requires a success with $i≠0$, hence $q≤u$ and $p≤v$. Among the finitely many remaining cases, checking masses and that the successes span the hyperplane leaves the lines $2^u 1^v$ of @term-sizes above $3/16$ and only $2^3 1^4$ at $3/16$. For example $211$ has just two opposite successes and is not closed on signs.

On each side a type $p^u q^v$ gives $2^(s-1) binom(s,u) C_s$ lines, whence the polynomials in the table. Arratia and DeSalvo #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=16")[Table 1]] list the same types above $3/16$ in rows 1–16 of a table they conjecture to be complete down to $38/256$.

For the error it suffices to count the omitted spaces of mass exactly $3/16$, since on bounded support the smaller masses have a strict gap. Where such a space occurs, any further listed space not contained in it lowers the mass strictly, so up to a smaller base the miscount there is bounded. The lines use at most seven labels. By the table in @sixth the planes are those of shapes $(2,4)$ and $(1,1,3)$, on at most six. Across sides a pair meets a line of mass $3/8$, on six labels in all. For exact corank one, @local at deficits $(2,2)$ leaves only the systems $W$ and these planes. Altogether the error is $O(n^7 (3/16)^n)$.

*Smaller bases.* For fair signs the same reduction applies down to any fixed $T>1/8$. On each side take the list and weights $w_1$ of @finite-sum with cutoff $T$ in place of $B$. Up to miscounts, the weights of the occurring spaces on a side add up to the indicator that some listed relation occurs there. Miscounts and unlisted bounded relations have a strict gap below $T$ by finiteness. Multiplying the two weighted counts gives the overlap of the sides. Thus for some $theta<T$ the difference $pr(M " singular")-Q_n^*$ equals
$
  2 sum_H w_1 (H) h(H)^n - sum_(H,K) w_1 (H) w_1 (K) pr(H " and " K " occur") + O(theta^n),
$
with $H$ on rows and $K$ on columns. The two strips outside the common corner are independent, so each joint probability is $c(H,K) (h(H)h(K))^n$ for a rational $c(H,K)$. In particular the signed sums of $2j$ labels contribute $4^j C_(2j) mu_(2j)^n$ for all $2j≤40$, since $mu_40>1/8$.

For the union of the eight events of #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=5")[preprint v2, Theorem 1]] the count at base $1/4$ applies with $e=1,k=0$ and without $Q_n^*$. Their last three templates have masses $63 slash 256$, $15 slash 64$ and $231 slash 1024$, all below $1 slash 4$ #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=16")[Table 1, rows 6–8], #link("https://arxiv.org/pdf/1105.2834v2#page=17")[Lemma 1]]. Thus we get
$
    160 C_5 -8 C_2^2 -72 C_4 -16 C_3
$
in place of $Q_5 (n)$ in preprint v2, a difference of $-40 C_4+4 C_3$. For $D_2$ there are $4 C_3$ triples per side as in #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=20")[Proposition 7, pp. 20–21]]. Each carries three pair lines, giving a correction of $-16 C_3$ in all. This adds $4 C_3$ to the coefficient in #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=23")[Lemma 2]], using $C_2^2-C_2=6(C_4+C_3)$. Each of the $24 C_4$ systems of disjoint pairs carries two four-term lines, subtracting $24 C_4$ from the coefficient for $D_4$ in the same lemma. These systems also give $24 C_4$ for $D_2 inter D_4$ in place of $8 C_4$ in #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=25")[Lemma 3, (19)]]. Subtracting this intersection accounts for the remaining $-16 C_4$.

*Positivity for the varying law.* Let $V_n$ be twice the sum of $h_n (H)^n$ over the lines of types $21111$, $2211$ and $211$ on one side. We claim that
$
 R_(E,k,n)=Q_n^* + (1+O(1/n)) V_n .
$
Each copy system contains only boundedly many listed lines. It suffices to bound the two sums of copy probabilities by $O(V_n slash n)$. Indeed $J_n$ is at most a constant times the sum for shape $(2,2)$. Keeping the strips outside the common corner gives $(p_sigma p_tau)^(n-2)$ for two relative signs $sigma,tau$. Disjoint pairs on one side give $(p_sigma p_tau)^n$, with comparable placement counts and $p_±→1/2$.

Put $lambda=n rho_n$. For the triple, the disjoint pairs, $21111$ and $211$, respectively,
$
 h_n (H)^n=4^(-n)exp(-u lambda+O(1+rho_n lambda)), quad
 u=3,4,7/2,1 .
$
Indeed simultaneous reversal removes the linear bias term, so the bias costs $O(n delta_n^2)=O(1)$ in the exponent. A single zero is impossible on copies. On the last two lines only the doubled coefficient can vanish alone, with conditional fair success $6/16$ and $1/2$ respectively, restoring $3/2$ and $2$ units in the exponent as in @windows.

Compare the disjoint pairs with $21111$. They use one fewer label and have larger $u$, so their total is $O(V_n slash n)$. For triples and $lambda≤log n$ comparison with $21111$ gives ratio $O(n^(-2) exp(lambda/2))$. For $lambda≥log n$ compare with $211$ instead, obtaining $O(exp(-(2-o(1))lambda))$. This proves the claim since $V_n$ has base $1/4$ and the error $O(theta^n)$ is exponentially smaller.

As $Q_n^*≥0$, the claim proves positivity and the ratio bound. The remaining estimate $expBase(Q^*)≤1/4$ therefore suffices for the varying-law assertions of @four-result.

#corollary(number: "16", name: "lower cutoffs")[
  For any fixed $T>2^(-a-b)$ both probability formulas of @expansion hold with error $O(theta^n)$ for some $0<theta<T$, using $T$ in place of $B$ throughout the lists and their weights. For a listed space of dimension $d$, we have $2^(-d)≥T$ and at most $d max lr({l≥1:mu_l≥2^(d-1)T})$ active coordinates.
] <deeper-list>

#proof[
  In the unbordered argument of @two-sides, choose $zeta<2^(-a-b)$ in @long-relations and take the resulting support bound $s$ at least eight. In the absence of both bounded witnesses, the deterministic argument in @bounded-set gives a spanning square without short relations on either side. The estimate in @two-inputs gives upper base at most $1/4$ for it. The $a+b-2$ independent strip tests cost at most $beta^t$ each off the two exceptions. Letting $beta$ decrease to $1/2$ gives upper base at most
  $
    max(zeta, (1/4)2^(-(a+b-2)))=2^(-a-b).
  $

  In @probabilities the new list requires $2^(-d)≥T$ at dimension $d$ and $mu_l≥2^(d-1)T$ for each normalized equation of length $l$. These conditions bound the support. Thus failures of the incidence count and unlisted bounded witnesses again have a strict gap by finiteness. Opposite sides cost at most $2^(-a-b)$ in upper base, which explains the strict restriction on $T$. Repeat at the two larger deficits with the same $T$ to subtract the next tail.
]

== Deleting two columns <two-inputs>

Take $0<zeta<1/4$ and fix $s≥8$ as in @long-relations, before choosing $1/2<beta<1$. Write $F_s$ for singularity with no nonzero relation on either side supported on at most $s$ labels. We show
$
   expBase(pr(F_s))≤1/4.
$
Apply @long-relations to the full square in both orientations. Off an exception of upper base at most $zeta$, *every* nonzero normal on $F_s$ has largest atom $cal(A)≤beta^n$. At rank at most $n-2$ retain $n-2$ spanning columns. For fixed positions take any nonzero left normal of this block. If the columns span, the normal has the stated bound. Keep only such choices and drop spanning before testing the two omitted columns. Their cost is at most $beta^(2n)$, giving upper base at most $1/4$ after summation and passage to the limit.

At rank $m=n-1$ take primitive integer normals, left $x$ and right $z$. By transposition count just $norm(x)_2≤norm(z)_2$. Delete columns $j,k$ with $z_k≠0$, leaving a block $B$ of full column rank since even deleting $k$ alone leaves no column relation. Its integer left normals form a lattice in a plane. We will count the possible $x$ in a disk in this plane *before* testing either column.

For the radius we also use the rectangle $A$ obtained from $M$ by deleting only row $i$ with $x_i≠0$. It has $m$ independent rows and the same right kernel. On the event defining $Q_n^*$ both normals have full support, so any $i$ works. Here is the estimate for a random $A$ of the original law on full row rank, with $z$ its primitive right normal. We prove it in @mod-zeros.

#lemma(number: "17")[
  For any $epsilon,delta>0$, outside an event of upper base at most $1/2$, if $A$ has full row rank then for each positive integer $q≤m^(m/2)$ all but $delta n$ indices $j$ satisfy
  $
     z_j≠0, quad gcd(z_j,q)≤exp(epsilon m).
  $
  For fair signs on full row rank with $z$ of full support the exceptional upper base is at most $3/8$.
] <small-gcd>

*One row.* Fix $i$ before exposure. On full row rank $A$ determines the line through $z$. For any event $E$ on such blocks,
$
  pr(A in E, cal(A)(z)≤beta^n, M_i z=0) ≤ beta^n pr(A in E)
$
by independence of the missing row $M_i$. On $F_s$ outside the exception of @long-relations, every deletion with $x_i≠0$ passes the atom test. Thus if $E$ has upper base $b$, summing over $i$ and letting $beta$ decrease to $1/2$ gives upper base at most $max(zeta,b/2)$ including the exception. For $Q_n^*$ both normals have full support, so any fixed $i$ works and we may take $zeta$ arbitrarily small.

*Counting directions.* Let $A_B$ be the least area spanned by two independent vectors of $cal(L)=ker B^top inter bb(Z)^n$. For the general lattice formula see #cited("ZC")[Theorems 2.4 and 2.7]. Here it suffices to pair with one column. Project $M^j$ orthogonally onto $ker B^top$. The projection is perpendicular to $x$ and has length $p_(j k)=dist(M^j,"span"(B))>0$.

Choose $y in cal(L)$ with $a=y^top M^j$ least positive. Such a value exists since $cal(L)$ spans the plane. The pairing with $M^j$ on $cal(L)$ has image $a bb(Z)$ and kernel $bb(Z)x$ by primitivity of $x$. Thus $x,y$ form a lattice basis. The height of $y$ above the line through $x$ is $a/p_(j k)$. Every independent pair spans an integer multiple of the basis area, so $A_B=norm(x)_2 a/p_(j k)$.

Pairing $M z=0$ with $y$ gives $z_j a+z_k y^top M^k=0$, hence $abs(z_k)≤a gcd(z_j,z_k)$. Thus in either orientation
$
  frac(norm(x)_2^2,A_B)
     =frac(p_(j k) norm(x)_2,a)
     ≤ frac(norm(x)_2,norm(z)_2) p_(j k) gcd(z_j,z_k) frac(norm(z)_2,abs(z_k)).
$
A bound $W(B)$ on the right puts $x$ in a disk of squared radius $A_B W(B)$ with $O(1+W(B))$ primitive candidates. Indeed two nonparallel vectors there at angle $theta$ span area between $A_B$ and $A_B W(B) abs(sin theta)$. Thus their directions modulo $pi$ are separated by at least $1/W(B)$ and each line gives at most two primitive vectors.

*Two columns.* Now fix $j,k$ and expose only $B$. Discard rank failure. The block determines the lattice, its area and, for any prescribed function $W(B)≥0$, the disk. Retain a line only if its primitive generator $y$ lies in the disk and has $cal(A)(y)≤p$. This last test uses the one-column law alone. The omitted columns are independent given $B$, so both lie in $y^perp$ with probability at most $p^2$. For any event $U$ on $B$, the joint probability of $U$ and two such hits for some retained line is at most
$
   C p^2 bb(E)[1_U (1+W(B))].
$
The completed square may dictate which pair works. The bound for each fixed pair uses the original product law, with no conditioning on that choice or on the row test.

*The varying law.* Take $x$ shorter and $k$ maximizing $abs(z_k)$. The signed maximal minors of $A$ form a nonzero integer multiple of $z$, so Hadamard gives $q=abs(z_k)≤m^(m/2)$. Off the exception of @small-gcd take any $j≠k$ it supplies with $delta=1/2$. Since $p_(j k)≤sqrt(n)$ and $norm(z)_2≤sqrt(n) abs(z_k)$, take $W(B)=n exp(epsilon m)$ and $p=beta^n$. Summing over positions and including the one-row estimate for exceptional rectangles gives upper base at most $max(zeta,beta/2,exp(epsilon) beta^2)$. Let $epsilon$ decrease to zero and $beta$ to $1/2$.

This proves the displayed estimate given @small-gcd. It covers $Q_n^*$ for large $n$ because both normals then have support $n$. It also gives @square-gap directly. Any remaining pair-free singular case has a relation of bounded support at least three and costs upper base at most $3/8$ by the antichain argument of @exclusion. The proof of @long-relations uses @prescribed and @one-vector, and @small-gcd requires no square gap. Thus the uses of @local and @expansion in @quarter can start from this estimate independently of @exponent.#qed

= Zeros of modular relations <mod-zeros>

For @small-gcd we count zeros of a right relation at many primes. In @fair-quarter we need a primitive right relation after deleting *two* columns. In @divisor-mean we allow different laws in different columns.

Here $m$ denotes the number of rows, so $m=n$ for $B$. Let $A$ have $m$ rows and $N in lr({m-2,m,m+1})$ columns, independent entries and identically distributed rows. Each column uses either the original law or a law on $0,±2$ with probability $p_0$ at zero and the rest split evenly. Here $p_0$ can vary by column in a fixed compact subinterval of $(0,1)$. Every letter satisfies
$
  abs(bb(E) exp(2 pi i t X))≤exp(-a dist(2t,bb(Z))^2)
$
for a common $a>0$, by using the pair $±1$ or the pair $0,2$ in the squared modulus. Write $P_q (w)$ here for the probability that a fresh row kills $w$ modulo $q$.

== A version of the triangular count

Fix an arbitrarily large $R>0$. For sufficiently large fixed $L$ and some $0<b_0<1$, the following hold simultaneously for all large $m$ outside an event of probability at most $exp(-R m)$.

+ For $q≤exp(b_0 m)$, every primitive right relation with more than $L$ nonzero coordinates modulo each divisor $d≥8$ of $q$ has $P_q (w)≤64/q$.
+ On a rationally independent subset of $s≥m/2$ columns, every full-support modular relation over any prime $p>2$ has atom at most $max(64/p,exp(-b_0 m))$.

On a subset of columns the test uses only those coordinates. We adapt the triangular construction of @modular and the spanning argument of #cited("RS2")[§7]. In the first assertion the order may now have repeated prime factors. In the second we will have to find the prime from the matrix.

*The representation.* Put $G=exp(10R+100)$. In the auxiliary comparison of @modular we claim $L_q (w)≥2G P$ when $P=P_q (w)>64/q$ under either support condition. In @aux-atom use $a$ in place of $1/2$. Choose the squared-radius cutoff $R_0$ with $exp(a R_0/2)>8G$, then an integer $k$ with $floor(k/3)>16G$, then the auxiliary parameter $0<lambda<1/2$ in place of $beta$ with
$
   2 pi^2 lambda≤a/2, quad 2 pi^2 lambda k^2 R_0≤log 2 .
$
Write $Q=q/gcd(2,q)$ as there. If the terms outside the ball supply at least $P/2$, the auxiliary probability is at least $exp(a R_0/2)P/4$, allowing for even orders. Otherwise the ball has size greater than $P Q/2>16$. With $L>2 pi^2 k^2 R_0$ the subgroup argument of @modular gives growth by at least $floor(k/3)$ on taking the $k$-fold sum. Indeed any subgroup containing the ball would have order above sixteen, so support only at divisors $d≥8$ suffices. The product of auxiliary Fourier factors is at least $1/2$ there. Thus $L_q (w)≥floor(k/3)P/8$ in this case, as required.

At a dyadic level $u≤P≤2u$, the triangular representation $w=Z g$ modulo $q$ therefore succeeds with probability at least $(G u)^(N-r)$ for a fixed violating vector, with $g$ its $r$ free entries. Use $s$ in place of $N$ for the second assertion. The final auxiliary atom is at least $1/q$ in the first assertion and at least $2G exp(-b_0 m)$ in the second. Each free index lowers this atom by a factor below $1-lambda/4$ at its step. Decreasing $b_0$ gives $r≤m/20$ in both cases. In the first assertion restrict to violations at a smallest divisor $q$ retaining failure. Fix the level and free set. As in @modular, the conditional lower bound for one witness applies to the existence of a represented witness. For the upper bound fix $Z$.

*Moderate orders.* Write $q=q' p$ with $p$ prime. The support assumption survives reduction. Thus $u≤P≤P_(q')(w)≤64/q'$. Fix $q$, and write $C=Z^top A^top$. If $g_*$ is the true vector of free entries, then $g_*^top C=0$ modulo $q$. Take a union over fixed sets of $j≤r$ columns spanning $C$ modulo $p$.

For each of the $(q')^r$ possible reductions of $g_*$ modulo $q'$ with reduced atom at most $64/q'$, test the chosen positions. Using only those columns choose any lift $g$ killing them modulo $q$ with atom at most $2u$, if one exists. Write $g-g_*=q' h$ modulo $q$. Then $h$ kills the chosen columns modulo $p$ and hence all columns by spanning. Thus $g$ kills the remaining columns modulo $q$ even if $p∣q'$. Drop the spanning condition before testing those independent columns. The cost summed over reductions is at most
$
 (q')^r (64/q')^j (2u)^(m-j) =64^j (2q'u)^(r-j)(2u)^(m-r)≤128^r (2u)^(m-r).
$
Divide by $(G u)^(N-r)$. Since $1/u≤q$ and $G u≤1$, the change from $m$ to $N$ in the denominator costs at most $q$. Together with orders and levels this costs at most $exp((2b_0+o(1))m)$. There are at most $2^(N+m)$ choices of free and spanning sets. The factor $(2/G)^(m-r)$ absorbs these costs and $128^r$ with room for the required rate.

*An unknown prime.* For the second assertion fix the support and $s$ rows giving a nonsingular square. Apply the same representation on this square at levels meeting $P>exp(-b_0 m)$. The compressed matrix has rational rank $r$. As in @modular choose $r$ columns whose nonzero determinant has minimum valuation at the offending prime $p$. The determinant is divisible by $p$ and its log absolute value is $O(m^2)$ by the triangular entry bound. Fix the positions before exposure. For each prime on this polynomial list choose any eligible annihilator of the minor. By the minimum valuation argument it kills every other column modulo $p$. Dropping the valuation requirement leaves $s-r$ independent tests of cost at most $2u$ each. Dividing by the representation probability gives $(2/G)^(s-r)$, where $s-r≥0.45m$. This absorbs the polynomial factors and at most $2^(4m+2)$ choices of support, rows, free set and minor, proving both assertions.

== Simultaneous zero counts

Following #cited("RS2")[§6], we count zeros across many primes. Work on matrices with no rational dependence on at most $L$ columns, bounding failures together with this condition. For $p>D>(2sqrt(L))^L$ every nonzero right relation modulo $p$ then has support greater than $L$ by Hadamard's inequality on a nonzero minor. Thus for any $1<Q≤exp(b_0 m)$ with all prime factors above $D$, including repeated factors, every primitive right relation has the required support at all nontrivial divisors.

Decreasing $b_0$ and increasing $D$ as needed, we may impose
$
     sum_i dist(2w_i/Q,bb(Z))^2 ≥ tau m
$
on all these relations for some $tau>0$ with $a tau>2b_0$. Indeed at most $e^m (1+sqrt(pi tau) Q)^N$ candidates fail by the Gaussian count of @characters. Doubling permutes the residues. Keep only candidates with $P_Q (w)≤64/Q$ and test the independent rows. Summed over orders the cost is at most
$
    exp((2b_0+o(1))m) (64e(1/D+sqrt(pi tau)))^m .
$
Choose $tau$ small, then $D$ large and $b_0$ small. The total exception can still be taken at most $exp(-R m)$ by starting with a larger $R$.

For each nonzero frequency $h$ divide $h w,Q$ by $gcd(h,Q)$. This gives a primitive relation at a nontrivial divisor, so impose the distance bound at every such frequency before testing. By Fourier inversion each candidate meeting these restrictions costs at most
$
     Q^(-m)(1+Q exp(-a tau m))^m=(1+o(1))Q^(-m)
$
under the unconditional row law. For squarefree $Q$, choosing a nonzero right relation $w_p$ at each $p∣Q$ specifies just one such primitive relation by the Chinese remainder theorem. Let $s_p$ count zeros of $w_p$. Give the family weight $exp(F sum_p s_p)$ for fixed $F>0$. Summing even over all possible vectors gives at most
$
  (1+o(1)) Q^(-m) product_(p∣Q) (p-1+exp(F))^N
   ≤ (1+o(1)) Q^(N-m) exp(N exp(F) sum_(p∣Q) 1/p).
$
Consequently for every $eta>0$ there is $c_eta>0$ such that except with probability $exp(-R m)$, whenever $sum_(p∣Q)1/p≤c_eta$ we have $sum_(p∣Q) s_p≤eta m$ simultaneously for all these choices. Indeed Markov gives a factor $exp(-F eta m)$. Choose $F eta>2 b_0+R+2$ and then $c_eta$ small, allowing for $exp(2 b_0 m)$ from the orders and surplus coordinate. The earlier $b_0,D,L$ can be fixed before $eta$.

== Proof of the gcd estimate

#proof(of: [@small-gcd])[
  Return to the original rectangle with $N=m+1$ and take $R>2$ above. We can assume $0<delta≤1/2$. Choose $0<lambda<epsilon delta/2$, then a fixed $K>1$ with $K lambda>20$. For $p≤sqrt(m)$ take the first power $h_p$ of $p$ at least $m^K$. Call a coordinate a zero at an order if the order divides that coordinate of $z$.

  *Small primes.* Exclude relations on at most $L$ columns modulo any odd prime $p≤sqrt(m)$ and primitive ones modulo eight. There are polynomially many, and a coordinate of order above two costs at most the largest letter mass per row. This gives exceptional upper base at most $1/2$.

  For fair signs with $z$ of full support the base is at most $3/8$. At odd primes a relation on one or two coordinates is impossible or forces two sign columns to agree up to sign, contradicting the full support of the unique kernel line. Modulo eight a primitive relation has an even number of odd coefficients. Two would force the same agreement modulo four since each even coefficient contributes a constant there. In either case take three nonzero coefficients at odd primes or three odd ones modulo eight. The first two signs give four values with at most one equality, since their doubled coefficients have order above two. The last sign requires one of two distinct target values, allowing at most three hits out of eight.

  The support condition in the triangular count now holds for $z$ modulo $h_p$, by reduction to $p$ or eight. As $h_p≤m^(K+1/2)$ the first triangular bound applies. For $l=ceil(lambda m slash log m)$, count vectors with $l$ prescribed zeros and atom at most $64/h_p$. Testing independent rows, the probability of at least $l$ zeros for some such order apart from the exceptions is at most
  $
     sum_(p≤sqrt(m)) binom(N,l) h_p^(N-l) (64/h_p)^m .
  $
  Its logarithm divided by $m$ is at most $log 64-K lambda+o(1)$ since $log binom(N,l)=o(m)$. For later use, given $u>0$ and fixed $D$, take instead fixed powers $h_p≥8$ so large that $128 h_p^(-u)<3/8$ for $p≤D$. With $l=ceil(u n)$ and $binom(N,l)≤2^N$ the same count gives fewer than $u n$ zeros per power off the same exceptional bases.

  *Intermediate primes.* Exclude rational column relations of support at most $L$ at upper base at most $1/2$, by the finite-support argument. These are impossible on full rank with $z$ of full support. For $sqrt(m)<p≤m^K$ consider the primes with at least $l=ceil(lambda m slash log m)$ zeros. Their zero sets together have size at most $delta m/2$ except on an exponentially smaller event. Indeed if their total count exceeded $delta m/2$, at most $1+delta m/(2l)$ of them would suffice to exceed it. Their product has logarithm $O((log m)^2)$ and the sum of reciprocals is $o(1)$. Apply the simultaneous count with $eta=delta/2$.

  *Large primes.* For each $p>m^K$ there are fewer than $l$ *nonzero* coordinates divisible by $p$, outside another negligible exception. Otherwise the support modulo $p$ is a proper subset of the rational support, hence rationally independent since the right kernel has dimension one. Take a minimally dependent subset modulo $p$ of size $s≤N-l$. Choose $s$ rows giving a nonsingular rational minor and rank $s-1$ modulo $p$, by extending $s-1$ independent rows. Fix the row and column positions before exposing this minor. Its nonzero determinant supplies a polynomial list of primes. At each one giving rank $s-1$ and a full-support line we can test just that line on the unseen rows.

  For $s≥m/2$ retain only lines satisfying the second triangular bound. Each remaining row then costs at most $64m^(-K)$. For $s<m/2$ the atom is at most $1/p+C/sqrt(s)$. Indeed apply Fourier inversion and Hölder with exponent $s$, permuting residues by the doubled nonzero coefficients. Each factor has $s$th moment bounded by the Gaussian sum
  $
    p^(-1)sum_(j=0)^(p-1) exp(-a s dist(j/p,bb(Z))^2)≤1/p+C/sqrt(s) .
  $ We have $s>L$ by the minor bound. With $L$ sufficiently large and $K lambda>20$ the $4^(m+1)$ choices are absorbed in both cases, since at least $l-1$ rows remain in the first case and $m/2$ in the second. We may enlarge $L$ throughout.

  *Averaging.* Remove the rational zeros, fewer than $l$ by the test at two, and the intermediate exceptional union of size at most $delta m/2$. On the remaining set $I$ let $N_(p,a)$ count the $j$ with $p^a∣z_j$, for $a≥1$. We have $N_(p,a)<l$ except possibly for $p≤sqrt(m)$ and $p^a<h_p$. Thus simultaneously for every $q$ in the lemma,
  $
    sum_(j in I) log gcd(z_j,q)
       &= sum_(p^a∣q) N_(p,a) log p \
       &≤ n sum_(p≤sqrt(m)) log h_p + l log q
       ≤ (lambda/2+o(1)) m^2 .
  $
  Indeed $h_p≤m^(K+1/2)$ and $log q≤m log(m)/2$. Since $lambda<epsilon delta/2$, fewer than $delta m/4$ remaining logarithms can exceed $epsilon m$. With $l=o(m)$ this proves the claim.
]

= Three coefficients at one quarter for fair signs <fair-quarter>

Write $cal(Q)$ for singularity with every cofactor nonzero, of probability $Q_n^*$. Return to $m=n-1$ and fix $i=1$ in the row test of @two-inputs. We first take $norm(x)_2≤norm(z)_2$ by transposition to exclude compressible normals. We then keep the ratio of the norms so we can choose the side according to the number of extra sign vectors. A common divisor of $z_j,z_k$ gives a primitive right relation on $B$ itself.

== Keeping both normals incompressible

Apply @one-vector to both sides of the full square after normalizing the vectors, with $c=3/4$ and $0<zeta<3/16$. Use the same $zeta$ in @long-relations. On $cal(Q)$ the right normal of $A$ has full support. For fair signs we can therefore use the $3/8$ bound of @small-gcd. The row test reduces this exceptional upper base to at most $3/16$.

For each necessary event of @one-vector on at most $H$ rows or columns, repeat the varying-law disk bound with $p=beta^n$. Retain on $B$ the following event $U$ of upper base at most $3/4$.

+ For rows project the event to the retained entries. Only two signs per row are missing, so the probability grows by at most $4^H$.
+ For an event on columns $J$, delete two columns outside $J$ and keep the event itself. Choose $k$ maximizing $abs(z_k)$ outside $J$, then $j$ from @small-gcd outside $J$. We still have $frac(norm(z)_2,abs(z_k))=O_H (n)$. Indeed the columns in $J$ are independent. Solve $M z=0$ for $z_J$ on a nonsingular minor there. Its inverse is bounded in terms of $H$ and each remaining sum is at most $n abs(z_k)$ in magnitude.

In both cases $W(B)=n^(O(1))exp(epsilon m)$ suffices. The two-column estimate gives upper base at most $(3/4)exp(epsilon) beta^2<1/4$ for sufficiently small slacks, including the polynomial union over sets and positions.

== A disk determined by the retained columns

Fix $R>2$ and the corresponding $D,b_0$ in @mod-zeros. We may suppose $z$ has at least $alpha n$ coordinates $k$ with $abs(z_k)≥nu norm(z)_2/sqrt(n)$ by incompressibility. For each such $k$ use @small-gcd with $q=abs(z_k)$, $epsilon=b_0/2$ and $delta=1/8$. Also discard $j$ with $h_p∣z_j$ for any $p≤D$, using the fixed powers from @mod-zeros with $u=1/(8D)$. The row test in @two-inputs absorbs both exceptions. For the remaining $j$, put $g=gcd(z_j,z_k)$ and $C=product_(p≤D) h_p$. The part $d$ of $g$ on primes above $D$ satisfies
$
  g≤C d, quad d≤exp(b_0 n).
$
If $d>1$, deleting entries $j,k$ from $z$ gives a primitive right relation on $B$ modulo $d$, since both removed entries vanish modulo $d$.

Let $E_d$ require full column rank of $B$, a primitive right relation modulo $d$ and no exception to the distance bound in @mod-zeros. For $1<d≤exp(b_0 n)$ on these primes we have
$
  pr(E_d) ≤ (1+o(1)) frac(d^(n-2) d^(-n),phi(d)).
$
Indeed there are at most $d^(n-2)$ coefficient vectors. Keep only those satisfying the distance bound at every nonzero frequency. Each costs at most $(1+o(1))d^(-n)$ on the independent rows. Each primitive witness gives $phi(d)$ distinct unit multiples, with $phi$ Euler's totient. Let $G(B)$ be the maximum of one and the orders $d$ counted by $E_d$. Discard the exceptional blocks at cost at most $exp(-R n)$ for fixed positions. Rank failure is impossible on the event defining $Q_n^*$. Consequently
$
  bb(E) G^(4/3) ≤ 1 + O(1) sum_(d≥2) frac(1,d^(2/3) phi(d)) = O(1),
$
since $phi(d)^2≥d/2$ by the prime product formula and $(p-1)^2≥p$ for odd primes.

For each such $k$ discard also the $t=floor((n-1)/2)$ largest distances $p_(j k)$ among *all* $j≠k$, breaking ties by label. The two arithmetic exclusions together cost at most $n/4$ choices of $j$ per $k$. This leaves at least #box[$n-1-t-n/4≥(n-1)/8$] choices for large $n$, hence at least $(alpha/8)n(n-1)$ ordered pairs. For $l$ in the column set $I$ of $B$ put
$
  d_l=dist(M^l, "span" lr({M^i : i in I without lr({l})})).
$
Let $T(B)$ be the $t$th largest $d_l$, or zero on rank failure. For a surviving pair all $t$ discarded labels $l$ lie in $I$ and satisfy $d_l≥p_(l k)≥p_(j k)$, since adjoining column $j$ can only decrease the distance. Thus $p_(j k)≤T(B)$.

For fixed $j,k$ and each $l in I$ expose the other $n-3$ columns of $B$. Dependence forces $T=0$. Otherwise let $P$ project orthogonally onto the three-dimensional complement. Before imposing full rank the fresh sign column $X=M^l$ gives
$
  bb(E) d_l^4=bb(E)(X^top P X)^2
     =("tr" P)^2+2 sum_(a≠b) P_(a b)^2 ≤9+2 "tr"(P^2)=15.
$
Since $t T^4≤sum_(l in I) d_l^4$ on full rank, $bb(E) T^4≤15(n-2)/t≤30$.

Put $W(B)=(C slash nu) sqrt(n) T(B) G(B)$. Hölder gives $bb(E) W(B)=O(sqrt(n))$. In either orientation the area identity in @two-inputs gives, on each surviving pair,
$
    frac(norm(x)_2^2,A_B) ≤ frac(norm(x)_2,norm(z)_2) W(B).
$
Let $E$ collect the exceptional squares in both orientations. These include the compressible cases on $cal(Q)$, the arithmetic exceptions charged by the row test and failures of the distance bounds for any pair, the last costing at most $2 n (n-1) exp(-R n)$. Thus $pr(E)$ has upper base strictly below $1/4$.

*Two fresh tests.* Count sign vectors up to negation as *sign directions*. Let $u(y)$ be the number of sign directions in $y^perp$ minus $n-1$. On $cal(Q)$ every $n-1$ columns are independent, so $x^perp$ contains $n$ observed directions and $u(x)$ is one plus the number of additional ones. Use $u(z)$ on the row side and write $u_*$ for the value on a shorter primitive normal, taking the smaller value in a tie.

On $cal(Q)$ the sorted magnitudes of $x$ form a *novel partition* of length $n$ in the sense of Arratia and DeSalvo #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=10")[Theorem 3]]. Indeed $x$ is primitive and the observed columns span $x^perp$. In #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=26")[proof of Proposition 10]] they count distinct column directions after fixing the relation. Xie’s weight #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=9")[(25)]] equals $2^(n-1)/u(x)$ when nonzero.

Given $n-1$ linearly independent columns, a completion to $cal(Q)$ requires an extra direction in their span. If $u(x)≤U$ there are at most $U$ choices of mass $2^(1-n)$ each. Thus #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=3")[Theorem 3 and Remark 4]] and transposition give $pr(cal(Q), u_*≤U)=O_A (U n^(-A) 2^(-n))$ for every fixed $A>0$. We use two fresh columns to reach base $1/4$.

#block(breakable: false)[
#statement("Two hyperplanes", number: none)[
  Uniformly for $U,V≥1$ we have
  $
    4^n pr(cal(Q), u_*≤U) & = O(sqrt(n) U^2), \
    4^n pr(cal(Q), u_*≤U, u(x)u(z)≤V)
       & = O(U^2 + sqrt(n) V log(2U)).
  $
  The first event contributes $o(n^2 dot 4^(-n))$ if $U=o(n^(3/4))$, the second if $U=o(n)$ and $V=o(n^(3/2) slash log n)$. Neither bound uses #cited("HSW").
] <extra-directions>
]

#proof[
  Fix $H≥1$, $r>0$ and one orientation. Let $cal(D)$ be the part of $cal(Q) without E$ with $u(x)≤H$ and $norm(x)_2≤r norm(z)_2$.

  For fixed $j≠k$ expose only $B$. On full column rank form the disk of squared radius $A_B r W(B)$ and keep primitive vectors $y$ with $1≤u(y)≤H$, up to sign. The lattice, $G(B)$ and $T(B)$ use only $B$, and $u(y)$ uses only the line. Let $F_(j k)$ require full column rank of $B$ and both omitted columns in some retained $y^perp$, outside $"span"(B)$ and distinct up to sign.

  Each retained $y^perp$ contains at most $h=2(H+1)$ sign vectors outside $"span"(B)$ after removing the $n-2$ known directions. Given $B$, the cost per line is at most $h(h-2)4^(-n)$ since the second column must avoid both signs of the first. The expected line count is $O(1+r sqrt(n))$ by @two-inputs. Thus $pr(F_(j k))=O((1+r sqrt(n))H^2 dot 4^(-n))$ under the original law.

  On each completed square in $cal(D)$, every surviving pair gives $F_(j k)$ with $y=x$ by the area bound and linear independence of every $n-1$ columns. Taking expectations of the resulting pointwise count gives
  $
    frac(alpha,8) n(n-1) pr(cal(D)) ≤ sum_(j≠k) pr(F_(j k)).
  $
  Thus $pr(cal(D))=O((1+r sqrt(n))H^2 dot 4^(-n))$ even though survival depends on the whole square.

  For the first bound take $r=1$, $H=U$ and sum over both orientations. For the second orient to minimize $norm(x)_2 u(x)$. Comparison with the shorter normal gives $u(x)≤u_*$, and
  $
     frac(norm(x)_2,norm(z)_2) ≤ frac(u(z),u(x)) ≤ frac(V,u(x)^2).
  $
  On $H/2<u(x)≤H$ take $r=4 V/H^2$. Sum over powers of two from one through the first at least $U$ and over both orientations. The $H^2$ terms sum to $O(U^2)$ and the other terms cost $O(sqrt(n) V)$ per level. In both bounds add $pr(E)$ just once.
]

Apply @polynomial-atom from #cited("HSW")[Lemma 5.3] to the full square and its transpose. Outside the compressible cases and a base-zero exception each hyperplane contains at most $L(n+1)^(1+epsilon/2)$ sign vectors. The first bound above gives $Q_n^*=O_epsilon (n^(5/2+epsilon) 4^(-n))$, completing @four-result. Expanding $160 C_5+L_(e,k)$ gives the coefficients $4/3$, $c_4$ and $c_3$ of $n^5$, $n^4$ and $n^3$ in $4^n (R_(E,k,n)-S_n)$, where $(c_4,c_3)$ is $(e-58/3,(212-14e)/3)$ for $k=0$, $(-46/3,176/3)$ for $k=1$ and $(-40/3,140/3)$ for $k≥2$. For the limit $4/3$ alone any fixed exponent $D<9/4$ in @polynomial-atom would do.#qed

*Dependences among the extra directions.* A large set of sign directions can contribute at the unresolved order only under a further restriction. A circuit is a minimally dependent set of directions.

#statement("Independence", number: none)[
  Put $N=n-1+u(x)$, the number of sign directions in $x^perp$. There are absolute constants $K,c>0$ such that, outside an event of upper base strictly below $1/4$, on $cal(Q)$ every circuit of $s<n$ such directions, with $b$ members absent from the columns, satisfies
  $
     n-s ≤ K (N/n)^(2b/s), quad
     b > frac(c n, 1+log(N/n)).
  $
  For $N≤5n/4$ there is no such circuit. The same holds on the row side with its own $N$.
] <sign-circuits>

These bounds do not use #cited("HSW"). Since $b≤s$, $N=O(n)$ forces $n-s=O(1)$ and a positive fraction of the circuit must be absent. With @polynomial-atom we can take $N≤n^(1+eta)$ for any fixed $eta>0$ apart from the earlier errors. Thus for every fixed $delta,C>0$ we get $n-s<n^delta$ and more than $C n slash log n$ absent members by choosing $eta$ small enough.

#proof[
  Work on the column side. Count unordered sets of $n$ distinct sign directions throughout, each representing $2^n n!$ equally likely arrays. Given a circuit of size $s<n$, extend it to $n$ directions spanning $x^perp$ by adding observed columns. The number of exchanges equals the number of circuit members missing from the original set. The new matrix has a unique right relation up to scale, supported on the circuit.

  For some fixed $s_0$, such matrices with $s_0<s<n$ have upper base at most $1/8$. Delete a column outside the relation. The remaining $n times (n-1)$ block has rank $n-2$ and no bounded witness at deficits $(2,1)$ for the support bound in the proof of @deeper-list. Indeed two bounded row relations give a bounded combination killing also the omitted column, impossible since $x$ has full support. Take $s_0$ at least the column support bound. The square and strips there give $1/8$ after a polynomial union over deletions.

  The new matrix determines $x^perp$, hence also $N$. For $N≤5n/4$ the inverse count is at most
  $
     binom(floor(5n/4),n) ≤ ((5/4)^(5/4) 4^(1/4))^n < 2^n
  $
  by the binomial theorem. For at most $k$ exchanges there are at most $sum_(j=0)^k binom(n,j) binom(N-n,j)$ preimages. Put $L=1+log(N/n)≥1$. If $k≤c n/L$, each summand for $j>0$ has logarithm at most
  $
    j log(e^2 n N/j^2) ≤ (c n/L)(1+L+2 log(L/c)) ≤ c n(4+2 log(1/c)).
  $
  Choose $c$ small enough that the last bound is below $n log 2$ by a fixed factor. Both inverse counts thus preserve a strict saving below $1/4$.

  *Bounded circuits.* If $s≤s_0$, extend $s-1$ circuit members to a basis by adding a set $J$ of $n-s$ observed directions. Expand the $s$ observed directions outside $J$ in this basis. Each member of $J$ occurs in some expansion since its coefficient in the original column relation is nonzero. Adjoin a direction using at least $(n-s)/s$ members of $J$. The new relation thus has support above $s_0$ for large $n$. If it omits any label we have the preceding $1/8$ bound.

  Otherwise the new square belongs to $cal(Q)$. Its $s-1$ circuit members have a linear combination with all coefficients nonzero giving a sign vector. This necessary event on boundedly many columns has upper base at most $3/4$. Indeed some $s-1$ rows give an invertible minor. For fixed positions expose only this minor, which determines the coefficients for each choice of target signs. Since $s≥3$, two nonzero coefficients give at least three distinct sums among four possibilities on each fresh row, of which at most two distinct sums can work. Sum over positions. The disk argument for bounded column events at the start of @fair-quarter therefore gives a strict saving below $1/4$. Only boundedly many exchanges were used. Their inverse count costs arbitrarily little in upper base since on the original square @long-relations gives $2N≤(2 beta)^n$ off an error of arbitrarily small base for each $beta>1/2$.

  *A rectangular estimate.* To bound $d=n-s$ we need a saving that grows with $d$. For $n/2<s<n$ we claim that $s$ specified columns of a random square form a circuit with probability at most
  $
     (C/sqrt(d))^s
  $
  for an absolute $C$. We use the triangular construction of @modular at successively smaller scales on the coordinates left free.

  Let $Y$ consist of the $s$ columns. For a set of nonzero vectors lying in a fixed $r$-plane in $bb(R)^s$, each with one-row zero mass at most $w$, the probability that $ker Y$ meets the set is at most
  $
     binom(n,r-1) w^(n-r+1)
  $
  by #cited("KKS")[Lemma 2] in the rectangular form of #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=8")[Lemma 5]]. Indeed on a hit some $r-1$ rows span all row restrictions to the plane, padding if necessary. For fixed positions choose any vector in the set killed by those rows if possible. Spanning forces every remaining row to kill it. Drop spanning before testing them.

  *Gain at one scale.* A circuit has an integer relation $v$ of full support with one-row zero mass $P>0$. For $1≤k≤sqrt(s)/10$ use the auxiliary law of @modular with $beta=1/(16 pi^2 k^2)$. Its zero mass $L_k$ over the integers satisfies $L_k≥c_0 k P$ for an absolute $c_0>0$.

  Indeed take an odd prime $q$ larger than $2/P$ and $2 sum_i abs(v_i)$. Neither zero mass changes on reduction. Write $S(h)=sum_i dist(h v_i/q,bb(Z))^2$ and $B_t=lr({h:S(h)≤t})$. By @aux-atom and the auxiliary Fourier bound there,
  $
    q P ≤ sum_h exp(-S(h)/2), quad
    q L_k ≥ sum_h exp(-S(h)/(8 k^2)) ≥ exp(-1/8) abs(B_(k^2)).
  $
  The ball $B_(k^2)$ is proper since the mean of $S$ is at least $s/(2 pi^2)$ by the sine estimate of @modular. For $0<t≤k^2$ put $j=floor(k/sqrt(t))$. Then $j B_t subset.eq B_(k^2)$. Unless $B_t=lr({0})$, it generates the prime group, so the symmetric sumset argument of @modular gives $abs(j B_t)≥floor(j/3) abs(B_t)$. As $max(1,floor(j/3))≥j/5$ and $0 in B_t$, we have
  $
     abs(B_t) ≤ 1 + 10 (sqrt(t)/k) abs(B_(k^2)).
  $
  Integrate against $exp(-t/2) dif t/2$ up to $k^2$, including the endpoint mass $exp(-k^2/2)$ at $k^2$. This bounds the part of the first sum with $S≤k^2$ by $1+O(q L_k/k)$. For $S>k^2$ the sum is at most $exp(-k^2/4) q L_k$. Since $q P>2$, this proves the gain.

  *Reusing the free coordinates.* Start with all coordinates. Take $k=2^J$ and use scales $k_a=k/2^a$ for $0≤a≤J$. At each scale run the free-index rule of @modular on the remaining coordinates in their original order, keeping only its free indices for the next step. Restricting the auxiliary sum to a subset can only increase its zero mass by nonnegativity of the Fourier factors. Thus every removed entry can be represented from earlier entries at that scale with probability at least $c_0 k_a P/2$. The number left after step $a$ is at most
  $
      4 dot 16 pi^2 k_a^2 log(1/(c_0 k_a P)) = O(k_a^2 log(1/P)),
  $
  since $P≤1/2$.

  Independently for each coordinate guess its removal step, assigning probability $2^(-a-1)$ to step $a$ and the remaining $2^(-J-1)$ to staying free through the end. For each removal draw independent auxiliary coefficients on earlier indices present at the start of that step. Solving in the original coordinate order gives a matrix $Z$ independent of $Y$, with identity rows at the final free coordinates.

  Given $Y$ with a circuit at level $u≤P<2u$, let $r$ be its true final free count and $H$ the sum of the counts left after each step. The first coordinate stays free, so $1≤r=O(log(1/u))$ by the last scale and $H=O(k^2 log(1/u))$ by geometric summation. Each survival costs a factor two in guessing and at most another two in the representation bound. Thus the chance of guessing correctly and representing the relation in the image of $Z$ is at least
  $
    2^(-s-2H) (c_0 k u/2)^(s-r).
  $

  For fixed $Z$ of rank $r$ the row bound with $w=2u$ applies in its image. Dividing by the representation probability bounds the cost of a level and free count by
  $
     exp(O(n)) k^(-s) u^(d+1-A k^2)
  $
  for an absolute $A$, since $k^r≤exp(O(log(k) log(1/u)))$. Choose the largest dyadic $k≤lambda sqrt(d)$ with $lambda≤1/10$ and $A lambda^2≤1$. Bounded $d$ can be covered trivially. As $P≥2^(-s)$, summing over dyadic levels and $r$ proves the rectangular estimate.

  *Returning to the original columns.* For each $s,b$ the inverse count is at most $exp(O(n))(N/n)^b$, since $binom(N-n,b)≤(e n/b)^b (N/n)^b$ and $(n/b)^b≤exp(n)$. Count only failures of $d≤K(N/n)^(2b/s)$, so this is at most $exp(O(n))(d/K)^(s/2)$. For $s>n/2$ the rectangular estimate gives $exp(O(n)) K^(-s/2)$ including the choices of positions, enough for large $K$.

  For $s_0<s≤n/2$ use the row bound directly with $r=s$ and $w=mu_s=O(1/sqrt(s))$ by the antichain bound. Including the same inverse count costs at most
  $
     exp(O(n)) K^(-s/2) s^(-(n-2s)/2),
  $
  since $(n/s)^s≤exp(O(n))$. For $s≥n/4$ take $K$ sufficiently large, and for smaller $s$ take $s_0$ sufficiently large. This gives a strict saving below $1/4$ throughout, also after transposition.
]

= The average divisor count <divisor-mean>

There is also a way to test one row and one column. It requires a moment estimate on an $m times m$ square $U$ of the law of @expansion.

#lemma(number: "18")[
  Write $d(h)$ for the number of positive divisors of $abs(h)$ when $h≠0$ and set $d(0)=0$. For some fixed $r>1$, $bb(E) d(det U)^r=exp(o(m))$. In particular the same estimate holds for the mean.
] <few-divisors>

We estimate divisibility at a single squarefree modulus using a replacement law constructed in @new-words. The deterministic count of #cited("RS2")[Lemma 3.1] covers single large primes and a restricted range of orders of size at most $exp(0.62m)$. In @few-divisors we need every divisor up to the Hadamard bound, but only on average.

Hadamard allows as many as $(1/2+o(1))m$ prime factors of size at least $r_m=m/sqrt(log m)$, counting multiplicity. This suggests a possible loss $exp((B_0+o(1))m)$ in the number of divisors, where $B_0=(log 2)/2$. Many distinct such factors would, however, give a squarefree divisor of a prescribed size. We will bound the probability of each such divisor and sum over the choices.

Take $B_1$ slightly above $B_0$ with $B_1<log 2$ as justified in @new-words. Fix $0<b<B_1$ and $K>1$. We need a uniform estimate at a prescribed squarefree modulus $q$ on primes in $[r_m,m^K]$, where
$
    exp(b m)≤q≤m^K exp(b m).
$
For a left test $v$ modulo $q$ write $P(v)$ for the probability it kills one original column.

#lemma(number: "19")[
  Uniformly over these moduli, $pr(q∣det U)≤exp((-b+o(1))m)$.
] <smooth-test>

#proof(of: [@few-divisors given @smooth-test])[
  Choose $r>1$, $b<B_1$ and $0<sigma<1$ with $r B_0<b(1-sigma)$. Fix a large $K>1$. Off zero, Hadamard gives $log abs(det U)≤m log(m)/2$. Primes below $sqrt(m)$ cost $o(m)$ in $log d$ even allowing $O(m log m)$ for each multiplicity. Above $sqrt(m)$ the multiplicities sum to at most $m$, so any $j=o(m)$ such primes cost at most $j log(1+m/j)=o(m)$ by concavity. In particular primes below $r_m$ cost $o(m)$ altogether.

  Multiply the distinct prime factors in $[r_m,m^K]$ in increasing order until the product reaches $exp(b m)$ or the list ends. This selects $O(m slash log m)$ primes since each is at least $r_m$. Their full multiplicities cost $o(m)$ by concavity. If the threshold is missed, the remaining primes exceed $m^K$ and cost at most $B_0 m/K$, counting $log 2$ per factor with multiplicity.

  Otherwise fix the last selected prime $P=m^u$. All remaining primes exceed $P$, so there are at most $m/(2u)$ with multiplicity. Thus $log d≤B_0 m/u+o(m)$. Put $s=1-(1-sigma)/u$, so $0<s<1$ eventually since $u≥1-o(1)$. Weight each possible selected product $q$ by $(m^K exp(b m)/q)^s≥1$. Extending the sum to all squarefree products of primes up to $P$ bounds the count by
  $
    (m^K exp(b m))^s product_(p≤P)(1+p^(-s))≤exp((s b+o(1))m).
  $
  Indeed $sum_(j≤P) j^(-s)≤1+P^(1-s)/(1-s)=O_(K,sigma)(m^(1-sigma))$ uniformly. Each selection requires $q∣det U$, so by @smooth-test the contribution for this $P$ is at most
  $
     exp((r B_0/u+s b-b+o(1))m)=exp(((r B_0-b(1-sigma))/u+o(1))m).
  $
  Since $u≤K$, the rate stays strictly negative after summing over at most $m^K$ choices of $P$. The missed threshold gives upper rate $r B_0/K$. Let $K$ tend to infinity with $r,b,sigma$ fixed. For the reverse bound use nonsingularity with probability tending to one by @primes.
]

== Replacing columns at a fixed modulus

For @smooth-test we adapt the comparison in #cited("RS2")[§4]. There one counts marked orders on full-row-rank rectangles. Here we fix $q$ and count squares with a primitive left relation modulo $q$. A replacement should make this relation more likely to survive, while giving little probability to any particular word. This allows us to exclude short column relations throughout the comparison. We need no rational rank restriction on the mixed squares and can let the witnessing relation change after each step.

A new word law on $lr({0,±2})^m$ is *allowed* if it is dominated pointwise by a fixed constant times a mixture of the product column laws in @mod-zeros. We will use a fixed finite list of such laws, each permitted to depend on $m$.

#lemma(number: "20")[
  Fix $0<b'<b$. For some fixed $d>0$ and finite list as above, the following holds for all large $m$. Let $v$ be primitive with support greater than $m/2$ modulo every prime dividing $q$. If $P(v)=exp(-alpha m)$ with $0≤alpha≤b'$, some allowed new column $Y'$ from the list satisfies
  $
       pr(v Y'=0 " modulo " q) ≥ exp(B_1-alpha) P(v),
       quad max_y pr(Y'=y)≤exp(-(alpha+d)m).
  $
] <boost>

#emph[Proof of @smooth-test given @boost.] Since $q$ is squarefree, $q∣det U$ precisely when a primitive left relation exists, by working separately at each prime and combining nonzero relations by the Chinese remainder theorem. Call such a relation a witness.

*Initial exclusions.* In the original square, left relations on at most $m/2$ indices at any prime dividing $q$ have upper base at most $1/2$. Indeed exclude rational relations of bounded support at that cost. By the minor bound a minimal modular relation then has larger support $s$. Fix the prime, the support and #box[$s-1$] positions of restricted columns forming a basis modulo that prime. They determine the coefficient line. As in @mod-zeros and #cited("RS2")[Lemma 5.1], test all other columns at cost at most $1/p+C/sqrt(s)$ each. Increasing the bounded support cutoff makes the test cost negligible even after $4^m$ choices of positions and the polynomial list of primes. Thus the support condition of @boost is available initially.

*Removing an original column.* Fix $0<b'<b$ and a list from @boost. A mixed square has independent original or new columns. Letters within a new column may be dependent. Require no rational relation on at most $L$ columns, calling such relations short. For any fixed $xi>0$, with $L$ sufficiently large, the following holds outside an event of probability at most $exp(-2m)$. If there is no short relation and $q$ divides the determinant, then all but $xi m$ columns are removable, meaning that each lies in the span of the others modulo $q$.

Indeed if the constant for domination by product mixtures is $C≥1$ across the list, the entire square costs a factor at most $C^m$ in this comparison. Condition only on the mixture parameters and apply @mod-zeros with $R>2+log C$. At each prime dividing $q$ choose a nonzero right relation. Group the primes as in #cited("RS2")[§6.4], starting a new group whenever the product reaches $exp(b_0 m/2)$. The individual primes are at most $m^K$, so each group has product at most $exp(b_0 m)$ and at most a fixed number $J$ of groups are needed. Also
$
  sum_(p∣q)1/p ≤ frac(log q,r_m log r_m)=o(1) .
$
The simultaneous count with $eta=xi/J$ bounds the union of zero positions by $xi m$. At every other position solve for the column at each prime and combine by the Chinese remainder theorem. Integrate the exceptional probability over the mixture parameters and apply domination to obtain the claim.

Whenever at least $delta m$ original columns remain with $0<xi<delta$, the probability of a witness with $P(v)≤u$ and no short relation is at most
$
    m u + exp(-2m).
$
On this event outside the exception at least one original column is removable. Sum over its index. From the other columns alone choose any primitive left annihilator $v$ of them with $P(v)≤u$ when available. Removability forces the missing column to pass this test, which alone costs at most $u$ by independence. This also settles $P(v)≤exp(-b' m)$ at the start.

*Comparing two successive squares.* Split the rest into $O(m+1)$ levels $u≤P(v)≤exp(t)u$ for small fixed $t>0$ with $u=exp(-alpha m)$, $0≤alpha≤b'$. Fix a level and one new law. Call a witness eligible if it belongs to this level and
$
  pr(v Y'=0 " modulo " q)≥exp(B_1-alpha)u,
  quad max_y pr(Y'=y)≤u exp(-d m/2).
$
Each initial witness on this level qualifies for some law by @boost, since $-m^(-1)log P(v)≤alpha$ and $P(v) exp(-d m)≤u exp(t-d m)$. We need the support hypothesis only for this initial choice.

Let $T_j$ be the probability that a square with $j$ new columns has an eligible witness and no short rational column relation. For $j<j_*=floor((1-delta)m)$ choose an original column uniformly and draw an independent replacement. For each fixed index the two squares qualify with marginal probabilities $T_j,T_(j+1)$ by column symmetry. Bound the probability that both qualify and the old column was removable, as in #cited("RS2")[Proposition 4.3].

+ Given a qualifying old square outside the exception, the choice is removable with probability at least $1-xi/delta$. Test one eligible witness on the replacement. A new short relation would put this word in a span of fewer than $L$ unchanged columns. Projection onto independent coordinates gives at most $3^L$ possible words per span. The total probability of creating such a relation is at most $m^(O(L)) 3^L u exp(-d m/2)=o(u)$.
+ Given only the index and the new square, select any eligible witness if one exists. It kills all unchanged columns, hence also the old column if removable. Under this conditioning the old column still has its original law, so the cost is at most $exp(t)u$ even if the witness has changed.

Comparing the two bounds gives
$
  (1-xi/delta)(exp(B_1-alpha)-o(1))u(T_j-exp(-2m))
          ≤ exp(t)u T_(j+1).
$
Choose $delta,t>0$ small enough that $(1-delta)(B_1-2t)>b$ and $B_1-b'-2t>0$, then $xi/delta$ small enough that eventually
$
   T_j≤exp(-(B_1-alpha-2t)) T_(j+1)+exp(-2m).
$
At the end at least $delta m$ original columns remain. Thus $T_(j_*)≤m exp(t)u+exp(-2m)$ by the one-column bound. Since $B_1-alpha-2t≥B_1-b'-2t>0$, iteration gives
$
  T_0 ≤ m exp(t-alpha m-j_* (B_1-alpha-2t)) + O(exp(-2m)).
$
The decay rate is at least $(1-delta)(B_1-2t)+delta alpha>b$ uniformly. The discarded short relations in the initial square have upper base at most $1/2<exp(-b)$. Sum over levels and laws, include the bound for small atoms, then let $b'$ increase to $b$. This proves @smooth-test.#qed

= Choosing the new columns <new-words>

We prove @boost. We increase the gain $exp(0.293-alpha)$ of #cited("RS2")[Lemma 4.2] to $exp(B_1-alpha)$. For large sine sums we need word probabilities decaying faster than $exp(-B_0 m)$. Pairing alone reaches the boundary. On six labels we can change the probabilities of selecting sets of fixed sizes while keeping the transform nonnegative. For small sums we adapt the conditioned differences of #cited("RS2")[§5.3], measuring the size of a frequency by the negative logarithm of their unconditioned transform.

Use Fourier inversion modulo $q$. For each frequency $h$ put
$
   t_j=frac(2 pi h v_j,q), quad r_j=sin^2 t_j,
   quad S(h)=sum_j r_j, quad
   U(h)=product_j abs(bb(E) exp(i t_j X)).
$
For the original letter $X$ the squared modulus at $t_j$ is at most $1-lambda_m r_j$ with $lambda_m=(1-rho_n)^2(1-4delta_n^2)→1$ by @modular. Thus $q P(v)≤sum_h U(h)$. All the new transforms are nonnegative, so in each case we can retain just the frequencies giving the gain.

== Large sine sums

Fix $a_0>0$ small. We construct two allowed laws with largest atom $≤exp(-(B_0+c)m)$ for some $c>0$. For each $h$ with $S(h)>a_0 m$ one transform at $h$ or $4h$ will be at least $exp(c m) U(h)$. If these frequencies supply at least $0.005 q P(v)$, one law gains on at least half that contribution since $q$ is odd and multiplication by four permutes frequencies. We can take $B_1<B_0+c$.

Write $x_i=1-2r_i$. If $sum_i x_i^2≤0.01m$, take independent letters, zero with probability $2/3$ and otherwise fair $±2$. At $4h$ the transform is at least $exp(-log(3) S(4h))$ by concavity of the logarithm, and $S(4h)≤4 sum_i x_i^2$. Meanwhile $U(h)≤exp(-lambda_m S(h)/2)$ and $S(h)≥0.45m$.

*Six labels.* Otherwise partition uniformly into blocks of six, setting any leftover entries to zero. Work independently within blocks. A law with support size generating polynomial $f(s)$ chooses a uniform set given its size, with independent fair $±2$ there. Its transform is the symmetric multilinear polynomial in the $x_i$ whose diagonal is $f(x)$, by averaging the product over the set.

Put $a=lambda_m/2$. The baseline polynomial $f_0=(1-a+a s)^3$ pairs the six labels uniformly and independently activates one uniform label in each pair with probability $a$. The pair transform satisfies
$
  1-a(r_i+r_j) ≥ exp((r_i-r_j)^2/16) sqrt((1-lambda_m r_i)(1-lambda_m r_j)).
$
The left side is the arithmetic mean of the two factors under the radical, at most one. Its square exceeds their product by $lambda_m^2(r_i-r_j)^2/4$. Use $1-u≤exp(-u)$ and $lambda_m^2≥1/2$ eventually.

The largest baseline atom tends to $1/8=exp(-6 B_0)$. To cross this threshold consider
$
  f_1(s)=((1+s)/2)^3+frac(3s^2-4s^3+s^6,64).
$
The coefficients are nonnegative and sum to one. Its transform is nonnegative too. By multilinearity it suffices to check the corners. At zero through six negative inputs the perturbation *before* division by 64 has values
$
     0, 0, 8/5, -8/5, 0, 0, 8 .
$
Indeed substitute for $s^l$ the mean product of $l$ distinct inputs. At three negatives the baseline with $a=1/2$ gives $1/20$ by pairing opposite signs.

On the diagonal the numerator is $s^2(1-s)^2(s^2+2s+3)$. Hence on the compact set $-1≤s≤1-2a_0$, $abs(s)≥0.05$, there is a strict gain over the limiting baseline. Mix a sufficiently small fixed proportion of $((2+s)/3)^6$ into $f_1$, giving $f_2$. The gain persists. The largest atom is now strictly below $1/8$, since the independent law has maximum $(2/3)^6$ and $f_1$ gives mass $1/8$ to zero and less to each other word. By continuity for some fixed $d,eta>0$ the transform of $f_2$ is at least $1+d$ times the baseline whenever all six inputs lie within $eta$ of one point of this compact set, for large $m$.

Use $f=(1-t) f_0+t f_2$ with small fixed $t>0$. Its largest atom stays strictly below $1/8$. Write $x$ for the mean of all $x_i$.

+ If their variance is below $sigma<0.005$, then $abs(x)≥0.05$ and $x≤1-2a_0$. All but $sigma m/eta^2$ blocks gain a factor $1+t d$ over baseline. The others retain at least $1-t$. The log gain per label has lower bound $(1/6-sigma/eta^2) log(1+t d)+(sigma/eta^2) log(1-t)+o(1)$. Choose $sigma$ so the main term has positive derivative at $t=0$, then take $t>0$ small.
+ At variance at least $sigma$ retain just the baseline part on each block. For a uniform pair $bb(E)(r_i-r_j)^2≥sigma/2$. Jensen and the pair inequality give gain over $U(h)$ at least $((1-t) exp(3sigma/32))^floor(m/6)$. Take $t$ small enough.

*Product domination.* The random partition makes the support uniform given its size. Write $p=frac(f'(1),6)$. For sufficiently small $t$,
$
    f(s)≤(1-p+p s)^6 quad (s≥0).
$
Indeed the difference is divisible by $(s-1)^2$. At $t=0$, $a=1/2$ the quotient is $(A^2+A B+B^2)/16$ with $A=((3+s)/4)^2$, $B=(1+s)/2$. All five coefficients are positive, so remain positive. Outside $1/2≤s≤2$ this gives a uniform strict ratio, including at infinity.

For $l=floor(m/6)$ blocks compare $f(s)^l$ with $(1-p'+p' s)^m$ where $p'=6l p/m$, by the arithmetic mean bound including any leftovers. To compare masses at $j$, tilt both laws by $s^("size")$ so the tilted binomial has mean $j$, taking limits at the endpoints. Its mass there is at least a constant times $m^(-1/2)$ by Stirling. For $1/2≤s≤2$ the tilted block sum has maximum mass $O(m^(-1/2))$, since the tilted probabilities of size zero and size one stay bounded below. Indeed the characteristic function of the sum at angle $v$ is bounded in modulus by $exp(-c' l sin^2(v/2))$ for some $c'>0$. Integrate over $[-pi,pi]$. Elsewhere the exponential saving in generating functions suffices. Undoing the tilt proves constant domination.

== Frequencies with small sine sum

In the remaining case $sum_(S(h)≤a_0 m) U(h)≥0.995 q P(v)$. Take independent words $T,T'$ of independent bits of mean $0<p≤1/8$ and consider $2(T-T')$. Its transform is $exp(-J(h))$ with
$
 A=4p(1-p), quad J(h)=-sum_j log(1-A r_j),
 quad z=frac(2A,0.99)<1 .
$
Since $A≤7/16$, the bounds $x≤-log(1-x)≤x/(1-x)$ give $A S≤J≤S$. Moreover $-log(1-x)/x$ increases on $(0,1)$, so $-log(1-lambda_m r_j)≥-(0.99/A)log(1-A r_j)$ eventually. Thus $U≤exp(-J/z)$. Put
$
 M(s)=sum_(J(h)≤a_0 m) exp(-s J(h)), quad
 M(1/z)≥0.995 q P(v)≥0.995 exp((b-b')m).
$

*Doubling.* We use the growth argument of #cited("RS2")[Lemma 5.2] directly at this transform. The sets $B_y=lr({h:J(h)≤y})$ satisfy $B_(y/4)+B_(y/4) subset.eq B_y$. Indeed for two angles $t,w$ put $x=sin^2 t$, $y'=sin^2 w$, $u=(x+y')/2$. Since $1-2u=cos(t+w)cos(t-w)$,
$
  1-A sin^2(t+w) ≥ 1-4A u(1-u) ≥ (1-A u)^4
     ≥ (1-A x)^2(1-A y')^2 .
$
The middle bound follows by expansion since $6A≤4$. Taking negative logarithms and summing gives the inclusion.

For $a_0<A/4$ the ball $B_(a_0 m)$ contains no coset of a nontrivial subgroup. On a translate of a subgroup of prime order $p'$ each coordinate nonzero modulo $p'$ contributes $1/2$ to the average of $S$ by orthogonality, since $p'$ is odd. More than half the coordinates contribute by hypothesis.

For nonempty finite sets $H,K$ in an abelian group, $abs(H+K)≥abs(H)+abs(K)-1$ when the sum contains no such coset. Induct on $abs(K)$, starting at one. Some translate $x+K$ meets $H$ without lying in it. Otherwise every difference of $K$ preserves $H$, forcing a coset. Replace the sets by $H union (x+K), K inter (H-x)$. Their sizes have the same sum, the second decreases and the sumset only shrinks.

Thus $abs(B_y)≥2 abs(B_(y/4))-1$ up to $y=a_0 m$. Integrating at $min(y,a_0 m)$ against $exp(-y) dif y$ for $y≥0$ gives
$
  M(1) ≥ 2 M(4)-1-2 exp(-3a_0 m/4) M(1).
$
The last term bounds the contribution to $2M(4)$ from $J>a_0 m/4$. Since $M(1)≥M(1/z)$ grows exponentially, $M(4)≤(1/2+o(1))M(1)$. For $z≥1/4$ log convexity interpolates between $1$ and $4$ at $1/z$. For $z<1/4$ use monotonicity. Hence
$
   M(1) ≥ (1-o(1)) G(z) M(1/z), quad
   G(z)=2^(min(1,(1/z-1)/3)).
$

*Choice of bias.* For every $0≤alpha≤B_0$ we can arrange
$
     H(p)>alpha, quad alpha+log G(z)>B_0+0.01,
$
where $H$ is binary entropy. Take $p=alpha/3$ for $alpha>0$ and any sufficiently small positive $p$ for $alpha=0$. Concavity gives $H(p)≥8p H(1/8)>3p$. For $z≥1/4$ use $1/(p(1-p))≥1/p+1$ and the arithmetic mean bound to obtain
$
 alpha+log G(z)
   ≥ 2 sqrt(0.99 log(2)/8)+(0.99/24-1/3)log 2 > B_0+0.01 .
$
Here $0.69<log 2<0.70$ and $log(8/7)>2/15$ suffice, by the series for $log((1+x)/(1-x))$ at $1/3$ and $1/15$. For $z<1/4$ the factor two suffices. Compactness gives a finite list with uniform strict margins. By continuity the two inequalities still hold with $B_0$ replaced throughout by $B_1$ sufficiently close to $B_0$, using the same list.

*Conditioning.* Condition each word separately to have its number of ones within $omega m$ of $p m$. This preserves nonnegativity of the transform since it remains a squared modulus. The law is dominated up to a constant by the unconditioned product law. By fixing the second word, the largest atom is at most
$
  exp((-H(p)+omega log((1-p)/p)+o(1))m).
$
Choose $omega>0$ small enough for the desired margin on the whole list. By Hoeffding the transform changes by at most $8exp(-2 omega^2 m)$. Choose $a_0$ smaller than $2 omega^2$ and every $A/4$ on the list. Then the change is negligible relative to $exp(-J)$ on $B_(a_0 m)$. The congruence probability is at least $(1-o(1)) M(1)/q$, giving the claimed gain since $0.995 exp(0.01)>1$.

With this $a_0$ the large-sum construction gives $c>0$. Decrease $B_1-B_0$ below $c$ if needed. Take $d>0$ smaller than both $B_0+c-B_1$ and the remaining entropy margin after conditioning. This proves @boost.#qed

== Transferring a saving from a square minor

Here is a further consequence of @few-divisors. Fix $delta>0$ and return to $m=n-1$ and the primitive normals $x,z$ of @two-inputs. Delete a row $i$ maximizing $abs(x_i)$ outside a prescribed bounded set $I$, leaving $A$. Write $U$ for the square obtained on deleting column $j$ of $A$. On the event defining $Q_n^*$ suppose at least $delta n$ such squares satisfy prescribed events $F$ of upper base $rho<1$, uniformly in positions. For fair signs this case has upper base strictly below $1/4$.

Put $q=abs(x_i)$ and $v=(x_k)_(k≠i)$. Then $v A=0$ modulo $q$ and $v$ is primitive modulo $q$. The adjugate identity gives #box[$q∣det U$]. Every such determinant is a nonzero cofactor up to sign, so Hadamard gives #box[$1≤q≤abs(det U)≤m^(m/2)$]. For fair signs see also the stronger divisibility in #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=9")[Lemma 7]].

Off an exception of upper base $zeta<1/4$ in @long-relations for the full square, every atom of $x$ against a fresh column costs at most $beta^n$. Thus every residue of $v Y$ modulo $q$ on a fresh column of length $m$ has probability at most
$
   D_n^* = 3 dot 3^abs(I) (2m+1) beta^n .
$
Indeed fix letter $i$ to a sign of probability at least $1/3$ to bound real atoms. Each residue has at most $2m+1$ real lifts per pattern on $I$, since $abs(v_k)≤q$ elsewhere. This excludes $q=1$ eventually.

Off the exception in @small-gcd take a $j$ giving $F$ and $g=gcd(z_j,q)≤exp(xi m)$, for any small fixed $xi>0$, using $delta/2$ there. For fixed positions expose $U$ only and discard singular $U$. For each positive divisor $q$ of $abs(det U)$ choose *any* primitive witness $v$ killing $U$ modulo $q$ with this atom bound, if available. At the true order every choice works since $z_j A^j in U bb(Z)^m$, forcing $g v A^j=0$ modulo $q$. Thus at most $g$ residues are possible. Dropping all other conditions on the column and summing over $g$, this necessary event on $A$ has probability at most
$
    D_n^* sum_(1≤g≤exp(xi m)) g dot bb(E)[1_F d(det U)].
$
By Hölder and @few-divisors the expectation has upper base at most $rho^(1-1/r)$. The row test in @two-inputs for the fixed deletion $i$, including exceptional rectangles, now gives upper base at most
$
   max(zeta,(3/8) beta, exp(2xi) beta^2 rho^(1-1/r)).
$
Polynomial unions cost nothing in upper base. Take $xi$ small and $beta$ sufficiently close to $1/2$. For the varying law take $I$ empty, $F$ certain and $rho=1$. Using $1/2$ in place of $3/8$ recovers the upper base $1/4$ by taking limits.

== Common divisors on pairs

For fair signs the transfer gives a pointwise counterpart to the moment bound of @fair-quarter. For every $delta>0$ there is a constant $C$ such that fewer than $delta n^2$ ordered pairs have $gcd(z_j,z_k)>C$, up to an error of upper base strictly below $1/4$ on the event defining $Q_n^*$. Take $I$ empty and $i$ as above. In estimates on $A$ fix the label $i$ in advance. Write $s_p$ for the number of zeros of $z$ modulo $p$.

*Primes through $m^(3/2)$.* For fixed $D$ and $u>0$, take $C=product_(p≤D) h_p$ with the fixed powers in @mod-zeros. At most $D u^2 n^2$ pairs share such a power off the row-test error.

For $D<p≤m^(3/2)$ mark primes with
$
       s_p>n p^(-3/4)+n^(1/8).
$
Unmarked primes account for at most $O(n^2/sqrt(D)+n^(7/4))$ pairs by summing squares. For every small fixed $a>0$ we have $sum s_p≤a n$ over the marked primes if $D$ is sufficiently large. Otherwise a subset of at most $1+a n^(7/8)$ marked primes suffices to exceed $a n$. Its product $Q$ is $exp(o(n))$.

Indeed, in the simultaneous count of @mod-zeros, after the spread restriction and the row tests, summing over coefficient vectors at these primes costs at most $(1+o(1))Q$ times the probability for independent $"Binomial"(n,1/p)$ zero counts. This follows by counting even all residues, before any exponential weighting. At a marked value $s$ the binomial mass is at most $(e p^(-1/4))^s$. Choose $F$ with $F a>log 2$. Take $D$ large enough that weighting marked values by $exp(F s)$ gives sum at most $sum_(s≥1) (exp(F+1)D^(-1/4))^s≤1$ per prime. Markov costs $exp(-F a n)$, enough even after summing over the subexponential list of products. The spread exception can have arbitrarily small base since $A$ has no short rational relation.

*Larger primes.* Delete column $j$ as well. Whenever $p∣z_j$, the other coordinates of $z$ give a nonzero right relation on $U$ modulo $p$. In particular $p∣det U$. We claim that, outside an event on nonsingular $U$ of upper base strictly below one, the union of zero sets for any choice of one such relation per prime $p>m^(3/2)$ has size at most $a n$.

For $p>exp(b_0 m/2)$ every such relation has at most a fixed number of zeros off this exception. Repeat the large-prime step of @small-gcd on $U$. All subsets are rationally independent. If there are $l$ zeros there are at least $l$ remaining rows. For $s≥m/2$ each now costs at most $64 exp(-b_0 m/2)$, absorbing $4^m$ choices for a sufficiently large fixed $l$. Smaller supports are handled there as before. Hadamard allows only $O(log m)$ such primes.

Group the remaining primes dividing $det U$ into at most $1+(log m)/b_0$ products $Q≤exp(b_0 m)$, starting a new group when the product reaches $exp(b_0 m/2)$. We bound the sum of zero counts in each group by $c m/(log m)$ with $c=a b_0/4$, enough for the claim. In the simultaneous count on $U$ weight each zero by $m^(1/4)$ and divide by $p-1$ at each prime for scalar copies. All copies give the same zeros and satisfy the same restrictions on frequency combinations. The bound per product before applying Markov is at most
$
   (1+o(1)) exp(m^(5/4) sum_(p∣Q) 1/p) product_(p∣Q) 1/(p-1).
$
Here the exponential is $exp(o(m))$ since there are $O(m/(log m))$ primes above $m^(3/2)$ in a product. The products of reciprocals sum to $exp(o(m))$ by bounding each by $2^(O(m/(log m)))/Q$. Markov supplies $exp(-c m/4)$, proving the claim.

By the transfer above, at most $a n$ indices $j$ can give exceptional $U$ outside an error of base below $1/4$. For every other $j$ at most $a n$ indices $k$ share a large prime with $z_j$. The total exceptional pair fraction is at most $D u^2+O(D^(-1/2))+a^2+2a+o(1)$. Choose $a$ small, then $F,D$ large, then $u$ small and the powers large.#qed

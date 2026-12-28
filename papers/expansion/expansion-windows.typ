#import "expansion-common.typ": *
#import "expansion-figure.typ": windows-figure

= Three changes as zeros become less rare <windows>

Under the hypotheses of @half, which terms in @correction dominate $R_n$? Without zeros, the largest support gives the most placements. A smaller support can overtake it if many assignments with one zero satisfy the equations.

Take a listed space $H$ of fair mass $b_d$ and active size $s$. Write $b_i$ for the acceptance probability when active entry $i$ is forced to zero and the others are independent fair signs. Define the gain $g$ and the scale variables by
$
 g=sum_i b_i/b_d, quad lambda=n rho_n, quad xi=n delta_n^2,
 quad x=n exp(-lambda).
$
Here $i$ runs over active labels and $d$ in the denominator is the deficit. For independent fair signs $Y$ on the support put
$
  sigma(H)=4 sum_(i<j) bb(E) [Y_i Y_j | Y in H^perp].
$
This quantity depends on the orientation. Expanding the product over active coordinates gives
$
 n log(frac(h_n (H),b_d))
  &= -(s-g)lambda+sigma(H) xi \
  &quad + O(n rho_n^2+n rho_n delta_n^2+n delta_n^4).
$
The all-sign words lose $s lambda$ to first order. Words with one zero restore $g lambda$. Reversing every sign cancels odd powers of the bias, and the quadratic coefficient for the all-sign words is the conditional correlation sum above. For fixed $d$ there are finitely many types of bounded support up to placement, so the error is uniformly $o(1)$ when $lambda=O(log n)$.

== How much can one zero help?

*Copies and cores.* Copies have $g=0$. Among the six cores and their lifts the only positive gain is $g=3/2$ for $21111$ with no copy attached to the doubled coefficient. Only the label carrying that coefficient can vanish, giving six of sixteen assignments against fair mass $1/4$. Duplicating other labels preserves the ratio. For the larger four-cube systems each of the four columns of the complete parity class is a unit-coefficient position in a $21111$ circuit. It cannot be the only zero. Any additional column is forced to a sign by one of the other intact five-column circuits. For the last two cores every active position occurs in an even length equation with unit magnitudes. A single zero there is impossible.

*Extra directions.* For $H in cal(N)(W)$ take its primitive nonbinary direction from @extra. There is a difference of one and a difference of two among entries within blocks. A ternary realization off the constant space must therefore use multiplier $±1$. Let $t'$ be the number of varying blocks. In a word with just one zero each constant block is a free sign. All varying blocks except the one with the zero take both endpoints $-1,1$. Within the exceptional block there are two possibilities.

+ The width is two. There must be exactly one middle label, where the zero occurs. The other labels use both endpoints.
+ The width is one. One side consists of the single zero label. There are two possible choices for it only in a block of size two. There must be a different varying block of width two.

For any admissible zero label the signs on all $t'$ varying blocks are determined up to simultaneous reversal. If there are $q$ active blocks the number of accepted words with that zero is $2^(q-t'+1)$, against $2^q$ accepted fair words. The sample space with one forced zero is half as large. Thus $b_i/b_d=2^(2-t')$.

Thus $g≤2$. In the width-two case we attain two only if the middle-label block alone varies. In the width-one case we need exactly two varying blocks, a pair of width one and another block split into its two endpoints. All other nonbinary directions have $g≤1$.

== The leading families

Retain these families on $m$ labels with all signed placements.
#align(center)[
 #set text(size: 10.2pt)
 #table(columns: (32pt,214pt,103pt,36pt), align: (center,left,center,center),
  tcell[Set], tcell[Configuration], tcell[Active size], tcell[$g$],
  [$cal(L)$],[Equal sums on $(2,2,4)$ and $d-2$ disjoint signed pairs, for $d≥2$],[$2d+4$],[0],
  [$cal(U)$],[$21111$ and $d-1$ disjoint signed pairs],[$2d+3$],[$3/2$],
  [$cal(V)$],[The two cases of maximal $g$ in $cal(N)(W)$ for all $W$],[$d+2$ through $2d+2$],[2],
 )
]
#theorem(number: "14")[
  Put $T_n=c sum_(H in cal(L) union cal(U) union cal(V)) h_n (H)^n$. For either rank probability,
  $
      R_n/T_n = 1+ O(n^(-1/3)).
  $
  For $d=1$ the error is $O(n^(-1))$. The exponent $1/3$ for this choice of $T_n$ is attained already at $d=2$. The estimates allow the whole range $rho_n→0$ with bounded $n delta_n^2$.
] <leading-families>

#proof[
*When $lambda≤log n$,* we have $x≥1$. There are order $n^s$ placements of a signed type of size $s$. Its contribution in absolute value is therefore $O(b_d^n x^s exp(g lambda))$, with a matching lower bound up to a constant for a positive family of that type. The shift to $m=n-1$ trials on the opposite side at gap one costs a bounded factor.

Consider any discarded term in @correction, including the subtractions. At $s≤2d+2$ it has $g≤3/2$. Compare it separately with $cal(U)$ and with the largest support in $cal(V)$. That support is attained by $d+1$ disjoint copy pairs, with the direction varying on two pairs. The ratio to $T_n$ is
$
  O(min(1/x, exp(-lambda/2)))=O(n^(-1/3)).
$
At $s=2d+3$ any omission has $g=0$ and requires $d≥2$. Comparing with $cal(L)$ and $cal(U)$ gives $O(min(1/x,exp(-3lambda/2)))=O(n^(-3/5))$. No larger support is omitted. When $d=1$, the two shapes $(3)$ and $(2,2)$ have only maximal-$g$ nonbinary directions. All omissions have $g=0$, so comparison with $cal(U)$ gives $O(1/n)$.

*When $lambda≥log n$,* use the smallest support in $cal(V)$. This is a single block of size $d+2$ with a middle label and two nonempty sides. All discarded types have $s≥d+2$ by the pivot and spanning conditions. The log advantage over a discarded type is at least
$
   (s-d-2)(lambda-log n)+(2-g)lambda-O(1+n rho_n^2).
$
Here $n rho_n^2=o(lambda)$. Since $2-g≥1/2$, the advantage is at least $lambda/3-O(1)$ eventually, and at least $lambda-O(1)$ for $d=1$. Since $T_n≥b_d^n exp(-o(n))$, the strict exponential error is negligible. The rates hold even for oscillating sequences.

*Sharpness.* Take $d=2$, $delta_n=0$ and $lambda=(2/3)log n$. On six labels there are $binom(6,2) dot 2 dot 4 dot 16=1920$ signed lifts attaching one copy to a unit position of $21111$. These have $g=3/2$. Their contribution divided by $c b_d^n$ is asymptotic to $(8/3)n^3$. All other discarded terms are smaller in order. The seven-label systems of $cal(U)$ contribute $(2/3+o(1)) n^(10/3)$ in the same units, and the six-label members of $cal(V)$ contribute $(2+o(1))n^(10/3)$ by the count below. Thus $R_n/T_n-1∼n^(-1/3)$.
]

== The transition polynomial

For $delta_n=0$ and $lambda=O(log n)$ the three families $cal(L),cal(U),cal(V)$ give the three terms in
#eqn("18.1")[$
 frac(R_n,c b_d^n)
  ∼ L_d x^(2d+4) + frac(2 x^(2d+3) exp(3lambda/2),3(d-1)!)
       + exp(2lambda) P_d (x),
$] <transition>
where $L_1=0$ and $L_d=2/(3(d-2)!)$ for $d≥2$. The first two constants follow by placing the cores in @half and the remaining signed pairs on disjoint labels. For $cal(V)$ use
$
 P_d (x)=[z^(d+1)] frac(x(1+x),2) (exp(2z x)-1)^2
     exp(lr((exp(2z x)-1-2z x)/(2z))).
$
The coefficient of $x^s$ counts members of $cal(V)$ with active set exactly a given $s$-set, divided by $s!$. To see this, mark copy defect by $z$. An ordinary active block of size $l≥2$ has $2^(l-1)$ orientations, giving weight
$
   F_l=2^(l-1) x^l z^(l-1)/l!.
$
A set of unmarked blocks gives $exp(sum_(l≥2) F_l)$ by the multinomial theorem. A distinguished block with one middle label has $l(2^(l-2)-1)$ possible directions, choosing the middle and an unordered nontrivial split of the rest. The other possibility distinguishes a pair and a second block of size $l≥2$. Fixing the order on the pair to remove simultaneous reversal leaves $2^l-2$ oriented splits on the second block. The total marked factor is
$
  sum_(l≥3) F_l l(2^(l-2)-1)+ F_2 sum_(l≥2) F_l (2^l-2)
      =frac(x(1+x),2)(exp(2z x)-1)^2.
$
In particular $P_1 (x)=2x^3+2x^4$ and $P_2 (x)=4x^4+6x^5+2x^6$. The highest coefficient is $2/(d-1)!$ and the lowest is $2^(d+1)(2^d-1)/(d+1)!$ at degree $d+2$. Every intermediate degree occurs by allowing additional ordinary blocks.

*Computing the polynomial without enumerating the types.* Let $T(r,k,j)$ count partitions of $r$ labels into $k$ unordered blocks of size at least two and $j$ named nonempty blocks. Start at $T(0,0,0)=1$, taking impossible counts as zero. The last label joins an existing block, completes an ordinary pair or occupies a named singleton. Thus
$
  T(r,k,j) &= (k+j) T(r-1,k,j)+(r-1)T(r-2,k-1,j) \
            &quad + j T(r-1,k,j-1).
$
Substitute $u=2z x$ in the formula for $P_d$ and expand the final exponential. The identity
$
 r! [u^r](exp(u)-1)^2 (exp(u)-1-u)^k/k! = T(r,k,2)
$
follows by assigning labels to blocks. The factor $u^(-k)$ from the denominator selects $r=d+1+k$. This yields
$
 P_d (x)=2^d x^(d+2)(1+x) sum_(k=0)^(d-1)
     frac(T(d+1+k,k,2), (d+1+k)!) x^k.
$
Only $r≤2d$, $k<d$ and $j≤2$ are needed. The recurrence takes $O(d^2)$ arithmetic operations and two previous rows. For instance $P_3 (x)=(14/3)x^5+10x^6+(19/3)x^7+x^8$.

For bounded $xi$ and $lambda=O(log n)$, the bias multiplies the weight of each signed type by $exp(sigma(H) xi)$ up to relative error $o(1)$. Average this factor over the orientations *after* exponentiation. For instance on a copy block of size $l$ this average equals
$
   2^(-l) sum_(i=0)^l binom(l,i) exp(2xi ((l-2i)^2-l)).
$
In $cal(V)$ the allowed signs are exactly those of $W$, so these factors multiply over blocks. They remain bounded above and away from zero. Beyond the logarithmic window use the actual powers in @leading-families.

== Locations and widths

For $d≥2$ and $x≥1$, the ratios of the $cal(L)$ term to $cal(U)$ and of $cal(U)$ to $cal(V)$ in @transition are of orders $x exp(-3lambda/2)$ and $x exp(-lambda/2)$ respectively. Within $cal(V)$ all powers are comparable for $x$ bounded above and away from zero. Coefficients determine the precise crossings, at $x=2/3$ and $x=3$ for adjacent powers of $P_2$. Thus the three changes occur in bounded windows about
$
  lambda=frac(2,5)log n, quad frac(2,3)log n, quad log n.
$
For $d=1$ the first change is absent. A bounded $xi$ can shift each comparison by a bounded amount. If $xi$ oscillates, the bias factors need not converge.

For unbiased signs the three limiting profiles follow directly from @transition. Write $Q_n=R_n/(c b_d^n)$, $U_d=2/(3(d-1)!)$ and $V_d=2/(d-1)!$. Let $y$ be any fixed real number. For either rank event, the limits as $lambda-alpha log n→y$ are
$
 alpha=2/5 quad & frac(Q_n,n^((6d+12)/5))
   → L_d exp(-(2d+4)y)+U_d exp(-(2d+3/2)y), \
 alpha=2/3 quad & frac(Q_n,n^((2d+6)/3))
   → U_d exp(-(2d+3/2)y)+V_d exp(-2d y), \
 alpha=1 quad & frac(Q_n,n^2) → exp(2y) P_d (exp(-y)).
$
For $d≥2$ the first window balances $cal(L)$ and $cal(U)$. The second balances $cal(U)$ and the largest support in $cal(V)$. In the last, all degrees of $P_d$ contribute. At defect two this last limit is $4 exp(-2y)+6 exp(-3y)+2 exp(-4y)$. At $y=0$ the three contributions are $4,6,2$. Keeping only the smallest and largest supports would miss exactly half the limiting value. These shares refer to the remainder after subtraction of the strict terms.

== Bias in the three profiles

The same limits hold when $xi→z$ after modifying the coefficients. For each family $cal(F)$ and active size $s$ use
$
  A_(cal(F),s) (z) = frac(1,s!) sum_H exp(sigma(H) z),
$
summing all members of that family with active set exactly the given $s$ labels, including orientations. Replace $L_d,U_d,V_d$ by the values for $(cal(L),2d+4)$, $(cal(U),2d+3)$ and $(cal(V),2d+2)$ respectively. In $P_d$ replace the coefficient of $x^s$ by $A_(cal(V),s) (z)$. An empty family contributes zero. Indeed, $binom(m,s)∼n^s/s!$, and a fixed signed term divided by $b_d^n$ has equivalent $exp((g-s)lambda+sigma(H)z)$ by the opening expansion. This also gives the last profile with any fixed weight on each support size by summing the corresponding limits within $cal(V)$.

More precisely, assume only bounded $xi$ and $lambda=O(log n)$. Each of the first two consecutive families, when present, is comparable to its successor exactly when $lambda-alpha log n$ stays bounded, with $alpha=2/5,2/3$ respectively. The earlier family dominates by a diverging factor precisely when this offset tends to $-infinity$, and the later one precisely when it tends to $+infinity$. The same three equivalences at $alpha=1$ hold for any two distinct degrees of the last family, larger degree first. An unbounded oscillating offset need satisfy none of the three conditions. For $x≥1$ these statements follow by the two ratios above, since the largest degree controls $P_d (x)$ up to constant factors. For $x≤1$ the ratio of $cal(U)$ to $cal(V)$ is at most a constant times $x^(d+1) exp(-lambda/2)$. The degree comparisons follow by division.

In @windows-figure the six- and four-label descriptions name the parent copy system $W$. In each case a direction of gain two extends $W^perp$ by one dimension, as in @extra.

#windows-figure <windows-figure>

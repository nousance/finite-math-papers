# Rank seven has a majority boundary from side 163

Select a uniform $m\times(m+g)$ sign matrix with integers $m\ge8$, $g\ge0$.
Condition on real rank seven and on both projective type counts being
strictly greater than seven. Row types identify negatives, and likewise
for columns. Write $\pi(m,g)$ for the conditional probability that the
smaller type count is **eight**. This event concerns counts of types and
allows every eligible shape.

The results below use the [ordered rank-six binary table](../checks/next_coefficients.txt)
of [Next.md](Next.md). They are exact consequences of that finite input
and the cited real-field theorem. The [integer checker](../checks/transition7.py)
also verifies all 490 cells by summing the 3,111 entries of the
[capacity refinement](../checks/next_joint.txt). Both tables come from the
same enumeration. This check does not independently repeat the orbit
enumeration. Lean proves the thresholds with the rank-six table as a
hypothesis. The Verification section of the
[counting paper](../../companions/counts.pdf) gives the exact statements.

## The boundary in either direction

Put
$$
 d=\log(16/11),\qquad \alpha=\frac{\log(33/32)}d,\qquad
 \beta=\frac{\log 5}d,\qquad x_m=\alpha m-\beta .
$$

**Theorem.** There are no ties at one half. One has $\pi(m,g)>1/2$
exactly for $g\ge g_m$. For every $m\ge163$,
$$
                         g_m=\lfloor x_m\rfloor+1.
$$
The same formula works from 89 through 161. The remaining values are
as follows, with inclusive endpoints.

| $m$ | $g_m$ | $m$ | $g_m$ |
| --- | ---: | --- | ---: |
| 8–10 | 0 | 28–35 | 3 |
| 11 | 3 | 36–72 | 2 |
| 12 | 4 | 73–87 | 3 |
| 13–21 | 5 | 88 | 4 |
| 22–27 | 4 | 162 | 9 |

Exactly 60 shorter sides differ from $\max(0,\lfloor x_m\rfloor+1)$.
They are $11$–$64$, $73$–$76$, $88$, and $162$. At 162 the formula
predicts ten but the full count needs only nine. In fact
$$
          0.500246877745\le\pi(162,9)<0.500246877746 .
$$
Thus 163 is the earliest permanent start. For $m\ge163$ the threshold
increments are zero or one. For every integer $k\ge1$ we have
$|g_{m+k}-g_m-\alpha k|<1$ by subtracting two floors. Their limiting frequency of ones
is irrational, as a rational $\alpha$ would give a relation between powers
of $33/32$ and $16/11$, impossible at the prime 3.

**Fixed gap.** The full list of shorter sides giving a majority is
particularly short in this direction.

| Gap $g$ | All $m$ with $\pi(m,g)>1/2$ |
| --- | --- |
| 0 or 1 | 8–10 |
| 2 | 8–10 and 36–72 |
| 3 | 8–11 and 28–87 |
| 4 | 8–12 and 22–101 |
| $g\ge5$ | $8\le m\le\lfloor(g+\beta)/\alpha\rfloor+\mathbf{1}_{g=9}$ |

Indeed $g>x_m$ is equivalent to $m<(g+\beta)/\alpha$, and the right
endpoint cannot be integral by the prime 11. The finite check below
handles $m\le162$ and $g\le10$ directly. For larger gaps every such
short side qualifies, while for $m\ge163$ the rounded rule applies and
the threshold is at least ten.

## What changes from rank six

The [rank-six law](Rounding.md) has a second square majority.
At rank seven the square probability still has a second peak. It
decreases strictly from 8 through 18, increases strictly from 18
through 52, and decreases strictly thereafter. The peak is too low,
$$
           0.428170617658\le\pi(52,0)<0.428170617659 .
$$
A second majority interval survives precisely at the three positive
gaps 2, 3, and 4.

For each fixed $m\ge12$ the probability itself increases strictly with
every new column. For $m=8$ it is identically one. For $m=9,10,11$
it increases strictly except for four strict decreases, at starting
pairs $(m,g)=(9,0),(9,1),(10,0),(11,0)$. These statements compare
conditional populations. They do not require a coupling by appending
columns.

There is a second difference. At rank six the last exception at side
393 needs **one more** column than its leading terms predict. At rank
seven the exception at 162 needs **one fewer**. A contribution from
the outside population at the same exponential base as the leading
inside term explains this direction. The proof below determines its
sign and bounds its effect.

## Reduction and finite certificates

Let $S$ denote the Stirling numbers of the second kind and $C_6(i,j)$
the ordered table. For $a,b\ge8$ use the weights
$$
      2903040\, C_6(a-1,b-1) S(m,a) S(m+g,b).
$$
Sum over $\min(a,b)=8$ to get $U$, and over $\min(a,b)>8$ to get $V$.
Then $\pi=U/(U+V)$. Indeed the first-row and first-column sign
normalization reduces rank by one and sends projective types to equality
classes including the distinguished zero block. The common factor
$2^{2m+g-1}$ in [the exact count](../README.md) cancels.
There are 375 eligible ordered cells, and the positive cell $a=b=8$
ensures $U>0$ at every size in question.

Inclusion-exclusion on each partition gives
$U=\sum u_{p,j}p^m j^g$ and $V=\sum v_{p,j}p^m j^g$. For each cell
and $1\le i\le a$, $1\le j\le b$, add
$$
 \frac{2903040\,C_6(a-1,b-1)}{a!\,b!}
       (-1)^{a+b-i-j}\binom ai\binom bj
$$
to the appropriate coefficient at $(p,j)=(ij,j)$. The scale clears both
denominators. The expansions have 400 and 738 nonzero integer coefficients,
respectively. Their difference has 770 of absolute sum
20,077,790,945,710,112. All terms with $p>374$ are in the following table.

| Population | $p$ | $j$ | Coefficient at each $j$ |
| --- | ---: | --- | ---: |
| $U$ | 384 | 48, 8 | 315 |
| $V$ | 396 | 33, 12 | 63 |
| $V$ | 384 | 32, 12 | $-63$ |

In particular a leading coefficient of an unrestricted binary square
sequence would not suffice here. The cell $(12,32)$ contributes $2016$
at $(384,32)$ in $V$, but $(12,33)$ contributes $-33\cdot63$, leaving
$-63$. The adjacent $(8,47)$ and $(8,48)$ terms at $(376,47)$ cancel
exactly.

### Probability increments

For a one-column increase take the sign of
$$
              U(m,g+1)V(m,g)-U(m,g)V(m,g+1).
$$
Its coefficients at $(pq,jk)$ receive $(j-k)u_{p,j}v_{q,k}$.
After combining there are 47,029 nonzero entries. At gap zero group by
the shorter-side base. The leading coefficient 436,590 at base 152,064
dominates the total absolute negative contribution at $m=60$ and hence
for all larger $m$. For positive gaps the following three groups give
simultaneous bounds.

| Gap bases $jk$ | Largest $pq$ | Largest $jk$ | Coefficient at this corner |
| --- | ---: | ---: | ---: |
| 1–1584 | 152064 | 1584 | 297675 |
| 1585–1632 | 143616 | 1632 | 1666980 |
| 1633–1920 | 138240 | 1920 | 3175200 |

For each group the positive corner exceeds the combined absolute
negative contribution at $(m,g)=(60,1)$. Each negative contribution
divided by the corner has nonincreasing absolute value in both exponents.
For each $9\le m<60$ group by gap base. The term at 1920 dominates the
negative contributions at gap seven. Direct comparison at gaps zero
through six gives precisely the four decreases.

For square increments, combine terms of $U,V$ by $p$ to give $u_p,v_p$.
At base $pq$ accumulate $(p-q)u_pv_q$. The leading coefficient
$-952560$ at 152,064 dominates all positive terms in magnitude at
$m=55$ and thus thereafter. The signs for $8\le m<55$ give the two
turns at 18 and 52.

### Short sides

For $8\le m\le162$, $0\le g\le10$ the checker recomputes both counts
directly by $S(n+1,i)=i S(n,i)+S(n,i-1)$. It compares each with the
power sum, tests strict sign and checks both tables of thresholds.
These finite cases contain all four probability decreases. At gap ten
the probability already exceeds a half throughout this range, so the
positive increments cover all larger gaps.

## A signed correction at the boundary

Take $m\ge162$ and either $g=\lfloor x_m\rfloor$ or
$g=\lfloor x_m\rfloor+1$. Write
$$
 P=315\cdot384^m48^g,\qquad Q=63\cdot396^m33^g,\qquad
 T=63\cdot384^m32^g .
$$
Then $P/Q=5(32/33)^m(16/11)^g=e^{d(g-x_m)}$. This ratio cannot be one
because its denominator retains the prime 11. In particular
$11/16<P/Q<16/11$. Exact integer comparison gives $9<x_{162}<10$.
The bounds $0.082<\alpha<1/12$ and $4<\beta<5$, verified below, and
monotonicity of $x_m$ imply $9\le g<m/12$.

Let $U',V'$ contain only terms with $p\le374$. The integer coefficients
give
$$
                 |U'|<T/1000,\qquad |U'|+|V'|<T/4 .
$$
For each coefficient $z$ divide its absolute contribution by $T$.
When $j\le32$ bound this by
$(|z|/63)(p/384)^{156}(j/32)^9$. Otherwise the test
$p^{12}j<384^{12}\cdot32$ holds for every remaining base. Replace $g$
by $m/12$ and then decrease $m$ to 156. The same expression with power
13 in place of 9 is an upper bound. Summing these positive rationals
proves both comparisons.

The leading terms give
$$
 U=P+5T(1/4)^g+U',\qquad
 V=Q+Q(4/11)^g-T(1+(3/8)^g)+V'.
$$
Also $Q(4/11)^g/T\le(80/11)(6/11)^9<1/24$. Thus
$$
       \boxed{\quad \tfrac{2}{3} T < U-V-(P-Q)<\tfrac{4}{3} T .\quad}
$$
For the lower bound use $1-1/24-1/4>2/3$. For the upper bound use
$1+(3/8)^9+5(1/4)^9+1/4<4/3$. The upper adjacent gap always has a
positive margin. At $(162,9)$ direct integer comparison gives
$0<Q-P<2T/3$, proving that the correction reverses the leading decision.

It also follows that $\pi>P/(P+Q)$ at both adjacent gaps when $m\ge162$.
Indeed $|U-P|<T/500$, $V-Q<-17T/24$, and the sign of the difference
is the sign of $(U-P)Q-(V-Q)P$. More precisely, as $m$ grows and
$g=x_m+O(1)$,
$$
 \pi(m,g)-\frac{P}{P+Q}
   \sim \frac{1}{5}(2/3)^g\left(\frac{P}{P+Q}\right)^2 .
$$
The same finite base inequalities give $U',V'=o(T)$ along any such
sequence. Also $P/Q$ remains bounded above and away from zero, so
$U=P+o(T)$, $V=Q-T+o(T)$ and $T/P=(2/3)^g/5$. Substitution gives the
equivalent.

## Separation for every later lower gap

It remains to show $Q-P>3T$ for $m\ge163$ at $g=\lfloor x_m\rfloor$.
This more than offsets the correction. Put
$$
 \Lambda=Q/P-1=(1/5)(33/32)^m(11/16)^g-1>0,\qquad
 \frac{Q-P}{T}=5(3/2)^g\Lambda .
$$

**From 163 through 1599.** Here $9\le g\le133$. For each such integer
$g$ take the smallest integer $m\ge163$ satisfying
$33^{m+g}>5\cdot32^m48^g$. In every case the checker verifies
$$
               33^{m+g}>32^m(5\cdot48^g+3\cdot32^g).
$$
This is exactly $Q-P>3T$. It persists for all larger $m$ at that gap
by the factor $33/32$.

**From 1600 through $10^{20}$.** We have $g>m/13$ and $g\ge125$
from the bounds on $\alpha,\beta$. For distance to the nearest integer
write $\|\cdot\|$. The certificate
$$
 w=560469449745968458334,\qquad
 \|w\alpha\|<5\cdot10^{-22},\qquad \|w\beta\|>0.36
$$
gives $w\|x_m\|\ge\|w\beta\|-m\|w\alpha\|>0.31$. Thus
$x_m-g\ge\|x_m\|>5\cdot10^{-22}$. Since $d>1/3$,
$\Lambda=e^{d(x_m-g)}-1>d(x_m-g)$, and
$5(3/2)^{125}(5\cdot10^{-22})/3>3$.

All logarithm tests here use rational intervals. For $\log(a/b)$ with
$a>b>0$, sum $2z^{2i+1}/(2i+1)$ for $0\le i<200$ at $z=(a-b)/(a+b)$.
The remaining sum lies between zero and $2z^{401}/(401(1-z^2))$.

**From $10^{20}$ on.** Apply the real-field form of Matveev's bound in
[Bugeaud, Mignotte and Siksek, Theorem 9.4, p. 989](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21).
The three nonzero rationals in $\Lambda$ are positive and the field
degree is one. The exponents are $1,m,g$ with maximum $m$. The logarithmic
heights are $\log5,\log33,\log16$, bounded by $2,4,3$, respectively.
These bounds cover the absolute logarithms and the required $0.16$ floor.
The product minus one is nonzero. Therefore
$$
 \log\Lambda>
 -1.4\cdot30^6\cdot3^{4.5}\cdot24(1+\log m)
 >-4\cdot10^{12}(1+\log m)>-m/80.
$$
The checker squares the constant for the middle comparison. For the
last, $20\log10<47$ and $80\cdot4\cdot10^{12}\cdot48<10^{20}$,
and $m/(1+\log m)$ increases on this range. Since $g>m/13$ and
$\log(3/2)>1/3$, the ratio $(Q-P)/T$ exceeds
$5e^{m/39-m/80}>3$.

This proves strict negativity of the lower margin for every $m\ge163$.
Strict positive increments in the gap give all other decisions.

## Reproduction

Run from the enumeration directory with an ordinary Python 3.10+ interpreter.

```sh
python3 -IBS -Werror checks/transition7.py
```

No floating-point operations or external packages are needed. The script
checks the input structure, the power expansions, the finite comparisons,
the bounds for each unbounded range and the rational constants of the
logarithm argument. It also verifies both sides of the predicted crossings
by direct Stirling recurrence at $m=163,235,393,394,1599,1600,2026,4000$.
These spot checks are independent of the power-sum argument. The
mathematical implications of the bounds are proved above.

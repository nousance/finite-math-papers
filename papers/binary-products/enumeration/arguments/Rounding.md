# An exact boundary for a rank-six majority

This uses [the exact count](../README.md) of sign matrices by their numbers of types. The input is the [table](../inputs/upstream/coefficients.txt) of ordered, basic zero-one matrices. All ranks are real.

On uniform sign matrices of size $m\times(m+g)$, $m\ge7$, $g\ge0$, condition on rank six with more than six row types and more than six column types. Types identify negatives. Let $J$ mean that the smaller type count is seven. Set
$$
 d=\log(24/17),\qquad \alpha=\frac{\log(85/84)}d,
 \qquad \beta=\frac{\log(10/3)}d,\qquad x_m=\alpha m-\beta.
$$

**Theorem.** There are no ties at one half. The conditional probability of $J$ exceeds one half exactly when $g\ge g_m$. For **every** $m\ge394$,
$$
                   g_m = \lfloor x_m\rfloor+1 .
$$
For $7\le m\le393$ take $\max(0,\lfloor x_m\rfloor+1)$ except at the following 134 shorter sides. All intervals are inclusive.

| $m$ | $g_m$ | $m$ | $g_m$ | $m$ | $g_m$ |
| --- | ---: | --- | ---: | --- | ---: |
| 11 | 3 | 53–61 | 1 | 242–247 | 6 |
| 12–14 | 4 | 94–101 | 1 | 274–276 | 7 |
| 15–21 | 5 | 111–130 | 2 | 304–305 | 8 |
| 22–30 | 4 | 142–160 | 3 | 334 | 9 |
| 31–40 | 3 | 176–189 | 4 | 393 | 11 |
| 41–52 | 2 | 210–218 | 5 | | |

In particular 394 is the earliest permanent start. At 393 the two leading terms predict gap ten and the full count requires eleven.

## The finite margin

Write $C(i,j)$ for the table at binary real rank five, $S$ for Stirling numbers of the second kind. Normalizing the first row and column and partitioning labels gives $2^{2m+g-1}C(a-1,b-1)S(m,a)S(m+g,b)$ matrices with $a,b$ types. Set $\epsilon_{ab}=1$ if $\min(a,b)=7$ and $-1$ if $\min(a,b)>7$. Multiply the excess count of $J$ over its complement by $23040/2^{2m+g-1}$. Inclusion and exclusion gives
$$
 D(m,g)=23040\sum_{a,b\ge7}\epsilon_{ab} C(a-1,b-1)S(m,a)S(m+g,b)
       =\sum_{p,j} c_{p,j}\,p^m j^g .
$$
For $1\le i\le a$, $1\le j\le b$, set $p=ij$ and add
$23040\epsilon_{ab} C(a-1,b-1)(-1)^{a+b-i-j}\binom ai\binom bj/(a!b!)$
to $c_{p,j}$. The 296 nonzero coefficients are integers. Their absolute values sum to 192,385,041,100 and $j\le24$. The only terms with $p>162$ are
$$
 20\cdot168^m(24^g+7^g)-6\cdot170^m(17^g+10^g).
$$

The ratio $D(m,g)/17^g$ increases strictly for integer $g\ge1$, as [rounding.py](../checks/rounding.py) checks. To verify this, multiply $c_{p,j}$ by $j-17$. The term $(168,24)$ with new coefficient 140 dominates the absolute negative terms combined at $(m,g)=(32,1)$. Every negative term has $p\le168$ and $j\le24$. For $7\le m<32$ group by $j$ and check dominance at 24 from gap four, then check the three earlier differences. On squares the leading term $-12\cdot170^m$ dominates all positive terms combined from $m=102$. Check smaller squares directly.

For $7\le m<4000$ the standalone check verifies $D(m,g_m)>0$ and, whenever $g_m>0$, both $D(m,g_m-1)<0$ and $D(m,0)<0$. When $g_m=0$ it checks positivity at zero and one. This proves the result in this range.

## The two leading terms decide every later boundary

Let $m\ge4000$ and consider just the two integers $g=\lfloor x_m\rfloor,\lfloor x_m\rfloor+1$. We have $m/32<g<m$ since $.034<\alpha<.035$ and $3<\beta<4$. Write
$$
 P=20\cdot168^m24^g,\qquad Q=6\cdot170^m17^g,\qquad
 \Lambda=P/Q-1=e^{d(g-x_m)}-1 .
$$
The ratio $P/Q=(10/3)(84/85)^m(24/17)^g$ cannot be one since its denominator retains the factor 17. Also $P/Q\le24/17<2$. Thus
$$
 \left|\frac{D(m,g)}Q-\Lambda\right|
 \le 3(10/17)^g+2\cdot10^{10}(27/28)^m. \tag{1}
$$
Indeed the transposed leaders contribute at most $2(7/24)^g+(10/17)^g$ after division by $Q$. Bound every remaining term by its absolute coefficient times $P(162/168)^m/20$ before division.

For $4000\le m\le10^{20}$ let $\|x\|$ denote distance to the nearest integer. The single integer
$$
 w=9124123008845976162137
$$
satisfies $\|w\alpha\|<2\cdot10^{-22}$ and $\|w\beta\|>0.29$. Therefore
$$
 w\|x_m\|\ \ge\ \|w x_m\|\ \ge\ \|w\beta\|-m\|w\alpha\|>0.27.
$$
In particular $|g-x_m|>10^{-23}$. Since $d>1/3$ and $e^{-d}=17/24$, the mean value theorem gives $|\Lambda|>10^{-24}$. The right side of (1) is below $10^{-25}$, using $g\ge125$. For a rational check of the logarithms put $u=(a-b)/(a+b)$ and sum the first 125 terms $2u^{2i+1}/(2i+1)$ for $\log(a/b)$ with $a>b>0$. The omitted tail is at most $2u^{251}/(251(1-u^2))$.

For $m\ge10^{20}$ use [Matveev's real-field bound](https://doi.org/10.1070/IM2000v064n06ABEH000314) in the form of [Bugeaud, Mignotte and Siksek, Theorem 9.4, p. 989](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21). Take the three positive rationals $10/3,84/85,24/17$ in degree one, with height bounds $3,5,4$, respectively. Their exponents $1,m,g$ have maximum $m$. This gives
$$
 \log|\Lambda|>-1.4\cdot30^6\cdot3^{4.5}\cdot60(1+\log m)
 >-10^{13}(1+\log m)>-m/128 .
$$
The last comparison follows at $10^{20}$ and $m/(1+\log m)$ increases. Since $\log(17/10)>1/2$ and $\log(28/27)>1/28$, the right side of (1) is at most $3e^{-m/64}+2\cdot10^{10}e^{-m/28}<e^{-m/128}$. This completes the strict sign comparison at both adjacent gaps. The positive-gap test and negative square margin give the assertion for every gap.

## A further consequence

Starting at any $m\ge394$, the boundary has increments $g_{m+1}-g_m$ equal to zero or one. The number of increments equal to one in any run of $t$ steps differs from $\alpha t$ by less than one, by subtracting two floors. In particular the frequencies converge to $\alpha$. This sequence is not eventually periodic. Indeed $\alpha$ is irrational by comparing the factors of five in $85/84$ and $24/17$, whereas an eventually periodic sequence has rational frequency.

## Probability increments

Write $U$ and $V$ for the positive contributions of the two populations in
$D=U-V$, including the common factor $23040$ after division by the border
multiplicity. Put $\pi=U/(U+V)$.

For every $m\ge13$, $\pi(m,g)$ is **strictly increasing** for all integer
$g\ge0$. For $m=7$ it is identically one. For $8\le m\le12$ it also
strictly increases except for the following seven strict decreases,
indexed by the starting gap.

| Short side | Gaps $g$ with $\pi(m,g+1)<\pi(m,g)$ |
| --- | --- |
| 8, 9 | 0, 1 |
| 10, 11, 12 | 0 |

To prove this, expand
$$
  W(m,g)=U(m,g+1)V(m,g)-U(m,g)V(m,g+1).
$$
Its sign is that of the probability increment. A term $(p,j,c)$ of $U$ and
$(q,k,b)$ of $V$ contribute $(j-k)cb$ at base $(pq,jk)$. Combining equal
bases gives 10,132 nonzero terms $w_{P,J}P^mJ^g$.

For $m\ge58$ and $g=0$, group by $P$. The coefficient 960 at the largest
base 28,560 dominates all negative coefficients in absolute contribution
already at $m=58$. For $g\ge1$ the following three groups suffice.

| Gap bases $J$ | Largest $P$ | Largest $J$ | Coefficient at this corner |
| --- | ---: | ---: | ---: |
| 1–408 | 28560 | 408 | 840 |
| 409–432 | 27216 | 432 | 3600 |
| 433–480 | 26880 | 480 | 4800 |

In each group the corner exceeds the sum of absolute negative contributions
at $(58,1)$. Every negative summand divided by its corner has nonincreasing
absolute value in both exponents. Thus all three groups stay strictly
positive. For each $8\le m<58$ group by $J$. The term at $J=480$ dominates
all negative contributions at gap six. Check gaps zero through five
directly. These are finite integer comparisons in `jumps` of
[boundary.py](../checks/boundary.py).

## Uniform probability approximation

There is also a short estimate valid at **every** gap for $m\ge394$.
Use $P,Q,d,x_m$ as above and put
$$
  U_0=P(1+(7/24)^g),\quad V_0=Q(1+(10/17)^g),\quad
  y=\frac{U_0}{U_0+V_0},\quad \epsilon=(27/28)^m.
$$
Then
$$
 |\pi-y|<4\epsilon,\qquad
 \left|\pi-\frac{1}{1+e^{-d(g-x_m)}}\right|
 <4\epsilon+\frac{10}{3}(84/85)^m(240/289)^g .
$$

For each cell $(a,b)$ let $c_{ab}=23040 C_5(a-1,b-1)/(a!b!)$. Its exact
term is $c_{ab}(ab)^m b^g$ times the product of the two probabilities of
hitting every label in $m$ and $m+g$ independent uniform draws on the
respective types.
A union bound on missing labels loses at most $31(23/24)^m$ of $U_0$
and $27(16/17)^m$ of $V_0$. These fractions are at most $3\epsilon$ and
$\epsilon$, respectively, by checking $m=394$ and comparing bases.
Every other cell has $ab\le162$ and $b\le24$. On those other cells the sum
$$
 \sum \frac{c_{ab}}{20}\left(\frac{ab}{162}\right)^{394}
$$
is less than 5 in $U$ and less than $7/2$ in $V$. The check
`uniform_approximation` verifies both rational inequalities. Bounding
both occupancy probabilities by one, the contribution of any other
cell divided by $\epsilon P$ is at most
$(c_{ab}/20)(ab/162)^m(b/24)^g$, nonincreasing in both exponents. Hence
$$
 -3\epsilon U_0\le U-U_0\le5\epsilon P,\qquad
 -\epsilon V_0\le V-V_0\le\tfrac{7}{2}\epsilon P.
$$
Write $\pi-y=((1-y)(U-U_0)-y(V-V_0))/(U+V)$ and use
$U+V\ge(1-3\epsilon)(U_0+V_0)$. The positive and negative errors are
bounded by $\epsilon/(1-3\epsilon)$ times $6y(1-y)$ and
$3y(1-y)+(7/2)y^2$, respectively. Both give the stated $4\epsilon$.
Finally $0\le P/(P+Q)-y\le(P/Q)(10/17)^g$, proving the second estimate.

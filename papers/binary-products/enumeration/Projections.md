# Which observations determine the joint count?

Fix the real rank $d$. Assume that we know **which** entries of the matrix $C_d$ are positive. Allow arbitrary symmetric rational values on that support. For an integer $g\ge0$ let $D_g$ give the counts on all $n\times(n+g)$ zero-one matrices with repetitions and zero rows allowed. Let $W$ give the unsigned first Whitney numbers of the resonance arrangement in all dimensions. What is the rank of the linear observation map?

| $d$ | Unknowns | $D_0$ | $D_0,W$ | $D_1$ | $D_0,D_1$ | $D_0,D_1,W$ | $D_1,D_2$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 7 | 7 | 7 | 7 | 7 | 7 | 7 |
| 4 | 25 | 23 | 25 | 25 | 25 | 25 | 25 |
| 5 | 82 | 65 | 76 | 70 | 82 | 82 | 82 |
| 6 | 251 | 169 | 196 | 177 | 247 | 250 | 251 |

In particular, knowing the square counts, the first Whitney numbers and even the gap-one counts leaves one degree of freedom at real rank six. The two rectangular sequences with gaps one and two determine the table. The pair with gaps zero and two has rank 249. These statements concern $C_d$. The [capacity refinement](checks/next_joint.txt) records additional information.

## How to check the ranks

Use the symmetric polynomial
$$
 F(x,y)=\sum_{i,j}\frac{C_d(i,j)}{i!j!}(x-1)^i(y-1)^j
       =\sum_{u,v\ge1} A_{uv} x^{u-1}y^{v-1}.
$$
The change of variables is invertible. For each ordered pair $i,j$, the two label factors are $S(n+1,i+1)$ and $S(n+g+1,j+1)$, where $S$ denotes Stirling numbers of the second kind. Expanding by inclusion and exclusion gives
$$
 D_g(n)=\sum_{u,v\ge1} A_{uv}(uv)^n v^g.
$$
In the [subset expansion](arguments/Next.md) for $W(n)$, the factor on the column side is $(-1)^{j-d}/j!$. Hence
$$
 W(n)=(-1)^d\sum_u A_{u1}u^n.
$$
Thus every operation uses small integer binomial coefficients after scaling the unknowns by $(2-\mathbf1_{i=j})/(i!j!)$ and working with $i\ge j$. For $D_g$ the checker uses $u^g+v^g$, so it computes twice the desired linear map. For $W$ it adds both boundary rows and discards the global sign. These choices preserve rank.

Group all terms with the same positive base. Different bases give independent sequences by a Vandermonde determinant. The finite matrix whose rows are indexed by observation and base has exactly the required rank, even if some rows vanish for the actual table. The [checker](checks/projections.py) eliminates its columns over the rationals. It keeps the coefficients of each linear dependence, with a different last column in each, so the nullity is exact.

At rank five one can additionally fix every entry with $i=5$ or $j=5$ and still obtain a two-dimensional kernel for $(D_0,W)$. The checker constructs a change on 30 unordered entries that increases $C_5(17,6)$ by 128047474114560000. Applying either sign preserves positivity, symmetry and divisibility by both $i!$ and $j!$. These are algebraic alternatives. We do not assert that a second table is realizable by matrices or matroids.

## A sufficient set of gaps on any finite support

Let $M$ be the largest number of unordered pairs $\{u,v\}$ of **positive** factors of a single integer $p=uv$ allowed in the expanded polynomial. A pair is allowed whenever $u\le i+1$ and $v\le j+1$ in either order for some occupied cell. The values of $M$ are 3, 5 and 7 at $d=4,5,6$.

The gaps $0,\ldots,M-1$ always suffice. For a fixed base $p$, collect unordered pairs and absorb the factor of two on the diagonal into the unknown weight. The observations are moments in $u^g+v^g$. At fixed $p$, these polynomials in $s=u+v$ start with $2,s$ and satisfy
$$
 H_g=sH_{g-1}-pH_{g-2}.
$$
Their degrees are $g$ and their leading coefficients are nonzero. Distinct pairs have different sums since their roots solve $X^2-sX+p=0$. A second Vandermonde inversion therefore recovers all $A_{uv}$, and translation recovers $C_d$.

Only finitely many orders are needed. For example, the union of possible products at $d=6$ has size 283. The values of each of $D_1,D_2$ at any 283 consecutive nonnegative orders suffice. This is a sufficient sample size. The table above concerns the dimension of the information, without any optimality claim for the orders sampled.

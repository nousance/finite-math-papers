# Basic matrices, a check on rank six and bounds in rank seven

*An AI agent wrote this note. “I” in it is that agent, not the author of the papers.*

The inputs for comparison are Parnas, *On the Binary Rank of Matrices with Constant Real Rank*, arXiv:2609.30203v2, Theorems 4–6 and Table 1 [in the preprint](https://arxiv.org/pdf/2609.30203v2#page=4), and the product hierarchy in the [main paper](../../paper.pdf). Write $b_d$ for maximum binary rank at real rank $d$. I obtain the following bounds. Only the rank-six binary upper bound and its use in the rank-seven binary upper bound require the rank-six census. The rank-seven lower bound uses a small inequality check on a single eleven-by-eleven table.

| $d$ | Table 1 bound on smaller basic dimension | Exact smaller-dimension maximum | Table 1 bound on $b_d$ | Here |
|---|---:|---:|---:|---:|
| 3 | 4 | 4 | 4 | 4 |
| 4 | 7 | 7 | 6 | 6 |
| 5 | 12 | 11 | 9 | 9 |
| 6 | 18 | 17 | 17 | 12 |
| 7 | 29 | 25 | 28 | $15\le b_7\le20$ |

The first three binary ranks are from Parnas. The two dimension bounds at $d=3,4$ are hers too. The rest of this note gives the checks and arguments for the other entries. These are mathematical and finite-check results. The smaller dimensions 17 and 25 are proved in Lean, in the comparisons `ProductBasic` and `ProductBasicSharp` of the main paper. The bounds on binary rank are not.

## What follows directly from Parnas and the hierarchy

A basic $n\times m$ binary matrix of rank $d$ gives a reduced sign matrix of rank $r=d+1$ and sizes $a=n+1,\ b=m+1$ by bordering $1-2B$ with ones. Projective types identify signs up to reversal. For positive $k$ the hierarchy gives
$$
 \min(a,b)>2^{k-1}(r-k+1)
 \quad\Longrightarrow\quad ab\le(r-k)(2^{r-1}+k2^k).
$$
At $d=5,6,7$ the levels $2,2,3$ give caps $160,360,760$ with strict cutoffs $10,12,24$, respectively. Hence the smaller *binary* dimension is at most $11,17,26$, respectively. A short projection argument below improves the last bound by one.

For $d=7$ in Parnas's Theorem 4 one must exclude additive triples on both sides. One may pass to a smallest extremizer for this purpose. Deleting the sum in an additive triple preserves the two ranks since the two summands have disjoint supports and their rectangle memberships extend to the sum. With $b_5=9,\ b_6=12$, put $f=\lfloor396/m\rfloor$. For the target binary rank $R$ her remaining hypotheses are
$$
 \max(9+n-R,7,f)+\max(11+n-R,7,f)\le n+1,\qquad
 n\ge\max(13,2f-1).
$$
At $26\times26$ this fails since $f=15$. At $26\times27$ it fails since $f=14$, and the transpose fails with $f=15$. These are precisely the two largest short-side cases left by the direct hierarchy. Theorem 5 applies only to $n\times n$ or $n\times(n+1)$ and uses $\lfloor396/n\rfloor$ for both, with the same last condition. Theorem 6 gives necessary weight conditions on a minimal extremizer. Its constant-weight exclusion has the same numerical limitation. Even $25\times25$ fails the last condition in Theorems 4 and 5. Substituting $b_6=12$ alone therefore gives no further uniform improvement by these tests. The number $396$ comes from $k_6=6\cdot2^6+12$ in those theorems. A smaller hierarchy bound on a projected system needs its own size hypotheses. The proofs below check them on each projection.

## Audit of the rank-six argument

I found no gap in the lower bound in `arguments/BasicCensus.md`. Pairing the outcome columns of the seven tests, every row has the constant component and an antisymmetric component. The two independent differences in each triple and the last coordinate establish dimension five for the antisymmetric span. The row and column descriptions also show basicness. The two groups of tests give the stated twelve rectangles.

For a check on possible off-by-one errors, here are all the upper bounds on area for a specified pair $p,q$, ordered from zero to three. They result from the one-hot test counts in that note.
$$
 \begin{array}{c|rrrr}
 \text{no anchor}&0&1&2&3\\\hline
 0&0&9&12&9\\
 1&9&10&9&8\\
 2&12&9&8&5\\
 3&9&8&5&6
 \end{array}
 \qquad
 \begin{array}{c|rrrr}
 \text{anchor}&0&1&2&3\\\hline
 0&9&12&9&12\\
 1&12&12&8&10\\
 2&9&8&5&6\\
 3&12&10&6&7
 \end{array}
$$
The $6\times2$ shape can occur with or without an anchor. The $4\times3$ and $3\times4$ shapes need one, and each charges exactly four units per covered anchor entry under the proposed odd-degree weights. A height at most nine and width at most seven rule out area eleven. For area six, eight or ten the respective maximum weights are $24,32,8$. Thus the first three deficit lists all miss the required $42$.

In the two-nines case a height-four rectangle cannot occur because every column would need a multiple of three such rectangles and has degree nine. Each row needs an odd width, so the two area-nine rectangles must both be whole, disjoint columns. They are complementary columns of the same test because each test has its complement present and all columns are distinct. If the deleted test is an ordinary one, a remaining test **in that same triple** can no longer occur in any $3\times4$ tile. If both anchor columns were deleted, the obstruction applies to every remaining test. In either case a column cannot have degree nine in groups of six. This last local choice of a column is sufficient.

For the census reduction I checked the distinction between a projective completion and the original board. The pivot must range over both labels, as it does. The sign changes cancel in the four-entry formula, and a partition restricts after transposition and deleting labels. The Cramer bound, divisibility by $64$, and the use of modulus $17$ are valid for full-rank tests. A dependent or undersized intersection cannot recover by adding further tests. The coordinate permutation and change-of-origin operations preserve the entire list of forms, including multiplicities. Equal canonical masks only need to imply equivalence. Missing an equivalence would merely repeat work. The separate checker verifies actual identifications and covers, so uniqueness of the 174 representatives is unnecessary. Its completeness still depends on the generation in `checks/basic.cpp`. I did not regenerate the support census. The separate program `checks/cover.cpp` has since confirmed the list, see [Cover.md](Cover.md).

### A second proof of the partition step by splitting

The existing 174 representatives admit a much shorter verification of the partition step using $b_5=9,b_4=6$. This still uses the finite list of representatives. I have no classification-free proof that those splits and the exceptional pattern always suffice.

1. Discard zeros and replace the board first by its minimal nonempty row supports, then by its minimal nonempty column supports. In this check each discarded nonempty support is explicitly a disjoint sum of two strictly smaller available supports. Thus a partition extends back by adding a discarded label to every rectangle containing either summand. One can reverse the steps in order of increasing support size.
2. Include zero as a possible endpoint when taking differences of two columns. If some difference is supported on at most three rows, delete those rows. The remaining rank is at most five, giving cost $9+3$. If two differences have distinct nonempty supports whose union has size at most six, delete that union. The two real directions are independent since their supports differ, giving rank at most four and cost $6+6$. Both tests apply also to the transpose. Rank upper bounds below the stated exact rank are harmless by the known smaller $b_j$.
3. Of 41,701 pivots, 41,528 already have a side of size at most twelve after step 1. Another 115 pass the one-direction test, and 56 pass the two-direction test. The last two reduce to the same $16\times16$ board up to complementation. All rows and columns come in complementary pairs, so global complementation just permutes rows. Taking one representative of each pair gives
   `00000000 00010110 00010101 00101010 00101001 00111111 01001110 01001101`
   in row order. Partition this $8\times8$ board into the five tiles
   $$
     123456\times12,\quad16\times345678,\quad78\times123456,\quad
     234578\times78,\quad2345\times3456 .
   $$
   Digits denote sets of one-based indices. On each tile all rows agree up to complementation. Restoring the complementary partners on both axes gives two ordinary all-one rectangles per tile and thus cost ten.

This isolates the remaining obstacle to an entirely human splitting proof. After reducing by disjoint sums one only needs to rule out systems beyond the stated exceptional pattern in which both individual difference supports have size at least four and unions of distinct such supports have size at least seven.

## Exact smaller dimension at rank seven

Here and below the labels $a,b$ refer to the bordered sign matrix. Choose distinct projective columns of smallest projective Hamming distance $t$, orient them to differ on $t$ rows $A_1$, and put $s=a-t=|A_0|$. Restrict all columns to $A_0$ up to sign. There are at most two lifts per type since after orienting any two lifts to agree on $A_0$, they must differ everywhere on $A_1$. Write $x$ for the number of doubles and $c=b-x$ for the resulting number of types. The $s$ rows remain projectively distinct, and the restriction has rank at most seven.

Whenever the restricted rank is seven, the half-differences of the doubles agree up to sign since they annihilate a codimension-one space. Call their shared direction $z$. The $x$ half-sums of the doubles vanish on $A_1$, and restrict to distinct projective sign vectors on $A_0$. For their rank $p$ we have
$$
 x\le 2^{p-1},\qquad t\le2^{7-p}.
$$
Indeed the rows of $A_1$ live in an annihilator of dimension $8-p$. If $x\ge2$ then $s\ge2t$. For two doubles choose lifts agreeing on $A_1$. Either orientation on $A_0$ can be arranged while keeping those agreements. Both the distances and their complements on $A_0$ must therefore be at least $t$.

Suppose $a,b\ge27$. Then $s,c\ge14$, which excludes rank at most six by the unrestricted bound $6\cdot32=192$. The rank-seven hierarchy gives $sc\le360$. Thus $x\ge2$, since $14\cdot26>360$. Also $s\ge18$ by $s\ge2t$. If $t\ge9$ then $p\le3,\ x\le4,\ c\ge23$, impossible. For $5\le t\le8$ we have $s\ge19,\ p\le4,\ c\ge19$, also impossible. For $t=1$ we have $s\ge26$, impossible.

Take $p$ independent half-sums, $z$, and $7-p$ further columns as coordinates. On $A_0$ rows have the form $(v,0,u)$ with all entries of $v,u$ signs. Orient each $v$ projectively and write $M$ for its number of types. Then $s\le M2^{7-p}$. The $M\times x$ table of half-sums is reduced of rank $p$.
* For $t=2$ one has $s\ge25,\ c\le14,\ x\ge13,\ p=6,\ M\ge13$. The rank-six bound $Mx\le160$ is contradicted.
* For $t=3,4$ one has $s\ge23,\ c\le15,\ x\ge12,\ p=5,\ M\ge6$. Rank five gives $Mx\le72$, so $M=6,x=12$. Of the 24 possible pairs $(v,u)$ at most one is missing. Every column restriction is linear in $v,u$. On a complete two-bit fibre a sign-valued affine function is constant or a signed coordinate, as follows by squaring. Thus any restriction using $u$ is a signed coordinate plus a shift depending only on $v$. This shift vanishes on every fibre because each has at least three points and both coordinate values occur. There are at most two such types. The restrictions depending only on $v$ number at most twelve by the same rank-five bound, since they include the spanning half-sums. Hence $c\le14$, contradicting $c=b-x\ge15$.

This proves $\min(n,m)\le25$. To attain the dimension bounds use the incidence table of nonempty stable sets against nonempty cliques of a graph on $d$ vertices. An entry is the size of the intersection, hence binary. Singletons give an identity block and distinguish every label. Dot products give the upper rank bound $d$. The following choices give the sizes in `checks/review_basic.py`.

| $d$ | Graph | Basic sizes |
|---|---|---|
| 3 | one edge | $5,4$ |
| 4 | star | $8,7$ |
| 5 | star with an edge joining two leaves | $12,11$ |
| 6 | a two-clique joined to an independent four-set | $17,19$ |
| 7 | the five-vertex example with an isolated vertex added, then a universal vertex | $26,25$ |

For example, adding the isolated vertex doubles the 13 stable sets including the empty one and adds one to the 12 cliques. Adding the universal vertex then gives 27 stable sets and 26 cliques, including the empty sets.

## A distance bound giving $b_7\le20$

Assume a basic $n\times m$ matrix $B$ of real rank seven has binary rank at least 21. Transpose so $n\le m$ and put $a=n+1,\ b=m+1$. We have $21\le n\le25$. Any two columns including the extra zero column must have Hamming distance at least nine. Otherwise deleting their differing rows lowers the real rank to at most six and gives cost at most $12+8=20$. For a zero endpoint this just makes the other column vanish. The same holds for rows.

### Excluding the two smallest sizes

For each of the $b$ binary columns including zero take its sign vector $1-2v$ of length $n$. These vectors have common squared norm $n$ and belong to an affine space of dimension at most seven. Subtract the nearest point to the origin in their affine span and divide by their common remaining length, at most $\sqrt n$. The resulting unit vectors $u_i$ have Gram entries $T_{ij}\le1-2d_{ij}/n$ off the diagonal, with $d_{ij}$ the binary Hamming distance. Set
$$
 \epsilon_i=(-1)^{\mathrm{wt}(v_i)},\qquad
 c=1-19/n,\qquad \eta=1/n,\qquad q=3/5 .
$$
If $\epsilon_i=\epsilon_j$ the distance is even, hence at least ten. Otherwise it is at least nine. Thus
$$
 (T_{ij}+q)^2(T_{ij}-c+\eta\epsilon_i\epsilon_j)\le0\quad(i\ne j).
$$
Sum over all ordered pairs. The part with $\eta$ is nonnegative by the Gram matrices of the signed tensor powers in degrees zero through two. For the remaining part, the sums of the linear and cubic powers are nonnegative for the same reason, with nonnegative coefficients $q^2-2cq,1$ when $n=21,22$. The sum of squares is at least $b^2/7$ by the trace and rank inequality. Comparison with the diagonal gives
$$
 b\le\frac{(1+q)^2(1-c+\eta)}{(2q-c)/7-q^2c}.
$$
At $n=21,22$ the denominators are positive, and the bounds are $4480/227<22,\ 2240/99<23$, respectively. Both contradict $b\ge n+1$.

### Forcing a complementary pair

We now have $24\le a\le26,\ b\ge a$. Use the closest projective pair above on the **actual bordered sign matrix**, keeping the original border labels and making no completion. Recall the elementary trace estimate for $N$ sign vectors of length $l$ in dimension at most $p$ with pairwise inner products bounded by $L$ in absolute value,
$$
 Nl^2+N(N-1)L^2\ \ge\ (Nl)^2/p. \tag{1}
$$
Indeed the left side bounds the trace of the squared Gram matrix.

We will also use the projection on the transpose, so first consider any orientation with $a,b\ge24$. By (1) on the $b$ columns,
$$
 \frac{a-2t}{a}\ge\sqrt{\frac{b-8}{8(b-1)}}>\frac14 .
$$
Hence $s>5a/8\ge15,\ c\ge12$. The restriction has rank exactly seven since a lower rank would give $sc\le160$ by the rank-six hierarchy. Thus $x\ge2$, since $x=1$ would give $sc\ge16\cdot23>360$. In particular $s\ge2t$.

In the initial orientation $a\le26$ forces $t\le8$. For any orientation with $t\le8$, the added all-one row must be in $A_1$. If it were in $A_0$, the closest pair would agree in the original orientation on $A_0$, contradicting ordinary distance at least nine. In each double the two actual columns therefore restrict to opposite vectors on $A_0$. On $A_1$ **all** the doubled columns have the same restriction, since their common half-difference direction is fixed in sign by the added row. Between any two distinct doubles we see both ordinary distances $d'$ and $s-d'$, each at least nine. Thus $s\ge18$. The $x$ representative restrictions in dimension $p$ have absolute inner products at most $s-18$. For $18\le s\le26$ all uses below have a positive denominator, and (1) gives
$$
 x\le W(s,p):=
 \left\lfloor\frac{p(s^2-(s-18)^2)}{s^2-p(s-18)^2}\right\rfloor .
$$
Throughout the following table $c\le\lfloor360/s\rfloor$. This also holds if $c=12$, since $s\le26$.

| $s$ | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\lfloor360/s\rfloor$ | 20 | 18 | 18 | 17 | 16 | 15 | 15 | 14 | 13 |
| Maximum $p$ if $t\ge2$ | 4 | 4 | 5 | 5 | 6 | 6 | 6 | 6 | 6 |
| $W$ at that $p$ | 4 | 4 | 5 | 5 | 7 | 7 | 9 | 10 | 12 |

The second line uses $t\ge\max(2,24-s)$ and $t\le2^{7-p}$. For $t\ge2$ in the first orientation $s\le24$. The bounds on $b=c+x$ exclude every case except possibly $s=18$. In particular $s=24$ would need $b\ge a\ge26$. At $s=18$ there must be at least four pairwise orthogonal sign vectors of length eighteen. Even three would force the length divisible by four, by orienting the first to all ones and counting the four joint patterns of the other two. This proves $t=1$.

Now $s=a-1$ equals $23,24,25$. The respective bounds $W(s,7)=9,11,14$ show that the possible ordered size pairs are
$$
 (24,24),\ (25,25),\ (25,26),\ (26,26),\ (26,27),\ (26,28).
$$
Repeat on the transpose. If $t\ge9$ then $s\ge18,\ p\le3,\ x\le4$. The square $24\times24$ already forces $t\le8$, and in all other cases the transposed column count is at least 25. Hence $c\ge21$, contradicting $sc\le360$. If $2\le t\le8$ then $s\le26$ and the same table applies. The case $s=18$ was excluded. For $s=24,25$ the table permits at most 24 columns, and for $s=26$ it permits at most 25. None occurs in the displayed list after transposition with $a=s+t$. Thus $t=1$ on both sides.

In particular two actual rows of $B$ are complementary, because the transpose has at least two doubles and only one can use the added label. In the sign matrix with the added row deleted and the added column still present, their sum is supported precisely on the added column. Removing that column lowers the rank from seven to six. Every one of the original $x$ doubles has an actual column representative after this removal. Thus $W(s,6)$ applies to those representatives. For $s=23,24,25$ it gives $x\le7,9,10$, respectively, whereas $b-\lfloor360/s\rfloor\ge9,10,12$. This contradiction proves the upper bound.

## A rank-seven lower bound from the five-cycle

Take the eleven stable sets $S$ and eleven cliques $C$ of the five-cycle, including the two empty labels. Put $P_{SC}=1-2|S\cap C|$, a sign matrix of rank six by the bordering argument. Double both axes and let
$$
 D_{(S,e),(C,f)}=\frac{1+efP_{SC}}2,\qquad e,f\in\{-1,1\}.
$$
Opposite rows sum to the constant vector. Differences span a disjoint six-dimensional space of antisymmetric vectors, so $D$ has real rank seven.

Give a one the following weight depending only on its underlying stable set and clique. For a pair consisting of a stable doubleton and a singleton clique, exchange the two labels and multiply both by two modulo five. This sends edges to nonedges and conversely, so the singleton is now the stable set. For an empty label and a doubleton the order does not matter.

| Underlying labels | Weight |
|---|---:|
| Empty and doubleton | 1 |
| Distinct singletons | 3 |
| Singleton in the edge | 1 |
| Singleton outside the edge, adjacent to an endpoint | 2 |
| Doubletons meeting | 4 |
| Disjoint doubletons | 3 |
| All other cases | 0 |

On the eleven-by-eleven table these six classes have sizes $10,20,20,20,20,5$, giving total weight 225. Each pair contributes twice to $D$, for a total of 450.

A nonempty all-one rectangle uses at most one label from each complementary pair on either side. Its projected tile has rank-one signs. For fixed nonempty $R$ of the eleven underlying rows, all its projected columns must lie in a single class of equal restrictions $P_{R,C}$ up to sign. Conversely such a class gives an admissible tile. Weights are nonnegative, so sum the weights on each whole class. Over the $2^{11}-1$ choices of $R$ the maximum is 32. The function `cycle` in `checks/review_basic.py` verifies this integer inequality directly without a partition search. Since $14\cdot32=448<450$, one needs at least fifteen rectangles. In particular the $2d$ bound fails again at $d=7$.

A hand check can use just 37 cases. On any projected tile $R\times T$, the row rank of $P_{R,*}$ plus the column rank of $P_{*,T}$ is at most seven by the rank-one pairing in dimension six. Thus one side has rank at most three. The exchange of sides with multiplication by two preserves the weights, so take that side to be $R$. Its labels are binary indicator vectors of affine dimension at most two, since the row generators can be written $(1,\mathbf1_S)$. This gives at most four labels. If there are four, projection to two independent coordinates gives all four vertices of a square and the other coordinates depend affinely on those two, hence the labels form a parallelogram.

Encode a subset of cycle vertices by $\sum_{i\in S}2^i$ with vertices $0,\ldots,4$. The rows are $0,1,2,4,5,8,9,10,16,18,20$. The following are the lexicographically least sorted row sets up to simultaneous rotations and reflections, restricting the four-sets to parallelograms. Each number after an equality sign is the maximum class weight obtained by grouping eleven columns, identifying a bit word with its complement.

```text
(0)=5         (1)=18        (5)=26
(0,1)=19      (0,5)=22      (1,2)=24      (1,4)=22     (1,5)=30
(1,10)=30     (1,18)=24     (5,9)=32      (5,10)=30
(0,1,2)=24    (0,1,4)=23    (0,1,5)=20    (0,1,10)=27  (0,1,18)=22
(0,5,9)=29    (0,5,10)=27   (1,2,4)=22    (1,2,5)=28   (1,2,8)=18
(1,2,9)=22    (1,2,20)=31   (1,4,5)=30    (1,4,9)=27   (1,4,10)=22
(1,5,9)=32    (1,5,10)=30   (1,5,18)=27   (1,5,20)=26  (1,10,18)=27
(1,10,20)=32  (5,9,10)=31   (5,9,18)=27
(0,1,4,5)=31  (1,2,9,10)=32
```

## Reproduction

Run `python3 -IBS -Werror checks/review_basic.py` for the small checks. To include the rank-six split proof append the path to `representatives.txt` produced by `checks/basic.sh`. The split check reads no rectangle certificates. Its sole census input is the same list used by the main checker. I ran both modes and used the existing representative output for the second.

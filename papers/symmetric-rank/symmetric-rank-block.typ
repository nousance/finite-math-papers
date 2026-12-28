// Use the level estimates of Section 7.
#import "../template/article.typ": *
#set math.equation(numbering: none)

= Locating a large principal block <block-proof>

We prove @block-rate. On the pivot in @schur we shall replace about half the rows of $Z$ by
$ E^T Z=Z[I,:]+B_0^T Z[H,:], $
leaving the complementary rows $Z[H,:]$ binary. The rank of $B_0$ controls the cost of returning to $I$. To bound the rank of $E^T Z$ we fix this array among many completions and test pairs of columns.

Fix $p,D$ and the interval for $s/n$. Take $0<c≤1$ with $D c$ less than half the left endpoint, so $s/2-D u n>0$. Fix the constants in the weight bounds before those in the pivot restrictions, then take $n$ large, uniformly for $1/T_n≤u≤c$. Use $W,b,L$ from @binary-weights. Then $R=n-s$ is comparable to $s$ and $s/T=O(u s)$ for $T=T_s$.

== An estimate for uniform binary arrays

An $m times m'$ array of rank at most $r$, with boundedly many allowed values per entry, costs $O((m+m')r)$ bits for $r≥1$. Choose independent rows and columns and give their entries. Their intersection is invertible and recovers the rest by @rankfact. This works for arbitrary translates of the individual alphabets. At rank zero there is only one possible array.

#lemma(name: "two arrays of bits")[
  Denote the rank allowance in this lemma alone by $b$. Let $X$ and $Y$ be independent uniform binary arrays of sizes $v times h$ and $h times v$, with $v≥1$. Fix rational matrices $D,C,B,A$ of sizes $h times v$, $v times h$, $h times h$ and $v times v$. Suppose
  $
    min(rk C,rk D)≥v-b, quad rk B≤b.
  $
  If $F=X D+C Y+X B Y+A$ is binary with probability at least $2^(-z)$, then
  $
    v^2 ≤ 64v b+2048z.
  $
] <block-arrays>

#proof[
  Fix a $Y_*$ for which at least a fraction $2^(-z)$ of the $X$ succeed. The $v$ row tests now use independent rows of $X$, so their success probabilities have product at least $2^(-z)$. Some row therefore succeeds on at least $2^(h-z/v)$ inputs. Apply @block-affine to this row, with linear part $D+B Y_*$. Since $rk(B Y_*)≤b$, this gives a signed coordinate matrix $P$ with $rk(D-P)≤b+46z/v$. Reversing roles and transposing gives $Q$ with $Q^T$ a signed coordinate matrix and $rk(C-Q)≤b+46z/v$. These approximations to $D,C$ work for the entire family, although the two fixed arrays used to obtain them may be unrelated.

  For every successful pair,
  $
    G=F-X P-Q Y-A=X(D-P)+(C-Q)Y+X B Y.
  $
  Thus $rk G≤r=3b+92z/v$. At position $(i,j)$ there are at most six choices, namely ${-2,-1,0,1,2,3}-A_(i j)$. At most $2^(8v r)$ matrices $G$ occur. Indeed take two lists of $floor(r)$ row and column indices with a blank symbol for unused positions, and record the entries on them. The cost is at most $2 floor(r)(log_2 (v+1)+v log_2 (6))≤8v r$ bits.

  Choose $w=min(rk P,rk Q)$ independent columns of $P$ and as many independent rows of $Q$. On this square each entry of $X P+Q Y+A+G$ uses one signed bit from each array. The columns of $P$ select distinct coordinates within a row of $X$, and the rows of $Q$ select distinct coordinates within a column of $Y$. Thus the $w^2$ pairs of bits are disjoint.

  Fix one candidate $G$ and test the entries under the original product law. The two signed bits have three possible sums, so at most three of the four inputs can pass at any entry. A union over the candidates now gives
  $ 2^(-z) ≤ 2^(8v r) (3/4)^(w^2) ≤ 2^(8v r-2w^2/5). $
  Since $w≥v-2b-46z/v$, we obtain
  $ v^2-4v b-92z ≤ 2v w-v^2 ≤ w^2 ≤ 5z/2+20v r. $
  Substitute $v r=3v b+92z$ to get $v^2≤64v b+1935z$, which suffices.
]

The last bound needs no estimate for the heights of the rational coefficients. Counting possible values of $X B Y$ by rank alone would be unjustified. The residual $G$ has a bounded alphabet because the test succeeded.

== A pivot with many completions <block-pivot>

Assign each member of the family one qualifying pivot. Keep a heaviest class with fixed pivot positions and level, at logarithmic cost $O(n)$. For each such $U$ let $w(U)$ be its weight and $C(U)$ the weight of the completions assigned to it, omitting the pivot factor. By hypothesis and @qr-count, since $s/2-D u n≤j_p (U)≤s/2$,
$
 L(F) &≥ 3s^2/8+R s/2-O(u s^2), & quad F&=sum_U w(U) C(U), \
 L(P) &≤ 3s^2/8+O(u s^2), & quad P&=sum_U w(U), \
 L(C(U)) &≤ R s/2+O(u s^2).
$
The list bound applies to $C(U)$ since the entries determined by $Z$ have weights at most one.

Let $cal(U)$ consist of pivots with $C(U)≥F/(2P)$. The discarded ones contribute at most $F/2$. Divide the remaining weight by the bound on $C(U)$ and use the threshold. For some constant $K$,
$
 sum_(U in cal(U)) w(U) ≥ b^(3s^2/8-K u s^2), quad C(U) ≥ b^(R s/2-K u s^2) quad (U in cal(U)).
$

== Three simultaneous restrictions on a pivot <block-restrictions>

Consider all $s times d$ matrices $E$ of the form $mat(I_d; B_0)$ after permuting rows, with $B_0$ a signed coordinate matrix. For $p≠1/2$ admit only $B_0=0$. Use $E$ also for its column space. For two choices put
$
 d_i=dim E_i, quad l=dim(E_1 ∩ E_2), quad r_(i j)=rk(E_i^T U E_j).
$
We seek *one* $U in cal(U)$ for which every pair satisfies
$
 d_1 d_2-binom(l,2) &≤ s^2/8+A(u s^2+s r_(12)), \
 (d_1^2+d_2^2-l^2)/2 &≤ s^2/8+A(u s^2+s(r_(11)+r_(22))), \
 d_1^2/2+(rk B_0)^2/160 &≤ s^2/8+A(u s^2+s r_(11)).
$
In the last line $B_0$ belongs to $E_1$. Write $Delta$ for the left side of each line and $rho$ for the rank or sum of ranks on the right. For a fixed pair and the indicated ranks we bound the total pivot weight by
$ b^(s^2/2-Delta+A_0(s+s rho)). $
Each column of $E_i$ has at most two nonzero entries of magnitude one. Hence $E_i^T U E_j$ has integer entries between $-4$ and $4$. By @rankfact we can specify the products for this line in $O(s rho)$ bits. We calculate the saving $Delta$ once these products are fixed.

+ *One cross product.* Extend a basis of the intersection separately to bases of the two spaces and complete their union to a basis of $QQ^s$. The product prescribes $d_1 d_2$ entries of the symmetric form in this basis. Only the transposed pairs in the common square repeat, giving $Delta$ independent conditions. The solution space has dimension at most $f=binom(s+1,2)-Delta$. In the original coordinates project to the strict upper entries and use @binary-weights, allowing every diagonal. This gives weight at most $2^s b^f$.
+ *Both self products.* In the same basis the number of independent conditions is
  $ binom(d_1+1,2)+binom(d_2+1,2)-binom(l+1,2)≥Delta. $
  The same weight estimate applies.
+ *One self product.* For $p≠1/2$ take $E_2=E_1$ in the preceding count. For fair bits write $I$ for the identity positions of $E_1$, $H$ for their complement and $X=U[I,H]$. Then
  $
    U[I,I]=E_1^T U E_1-X B_0-B_0^T X^T-B_0^T U[H,H] B_0.
  $
  This leaves $binom(s+1,2)-binom(d_1+1,2)$ free bits before testing the determined block. Put $k=rk B_0$ and $v=floor(k/2)$. For $v>0$ split $2v$ independent columns of $B_0$ into sets $J_1,J_2$ of size $v$. Choose row sets $P_i$ with $B_i=B_0[P_i,J_i]$ invertible. Freeze all free bits except $X_1=X[J_1,P_2]$ and $X_2=X[J_2,P_1]$. The arrays are disjoint since $J_1$ and $J_2$ are disjoint. Up to translation the corner $U[J_1,J_2]$ is
  $ -X_1 B_2-B_1^T X_2^T. $
  Each summand is an invertible image of $v^2$ bits. By the two-cube estimate in @sharp-affine the binary test keeps a fraction at most $(3/4)^(v^2/2)≤2^(-v^2/5)$. Since $v≥k/4$ for $k≥2$, this saves at least $k^2/160$ bits up to $O(1)$.

The constant $A_0$ absorbs the diagonal cost and conversion to base $b$. Each violation needs only one pair, line and set of ranks. There are $2^(O(s log_2 s))≤b^(A_1 u s^2)$ choices including dimensions and permutations, since each column of $B_0$ has at most $2s+1$ choices. For any one choice the violating pivots have log weight at most
$ 3s^2/8-A u s^2-(A-A_0)s rho+A_0 s. $
Choose $A>K+A_0+A_1$. Since $s≤u s^2$ for large $n$, the union has smaller weight than $cal(U)$ in @block-pivot. Fix a surviving $U$ for the rest of the proof and put $V=U^(-1)$.

== A single projection for every large rectangle <block-projection>

Consider *any* two cube sets $P_1,P_2$ and $z≥u s$ with
$
 L(W(P_i))≥s/2-z, quad D_1^T V D_2=0, quad D_i="span"(P_i-P_i).
$
Thus $V$ pairs all directions on one side to zero against those on the other.

*From the inverse to the pivot.* Since $V D_2 subset.eq D_1^perp$, the dimensions of the $D_i$ sum to at most $s$. Each dimension is at least $s/2-z$ by @binary-weights, hence at most $s/2+z$. Both deficiencies are therefore at most $2z$. The decomposition before @deficiency-projection writes $D_i$ in row coordinates as the graph $y=x(J_i+R_i)$, where $rk R_i=O(z)$ and $J_i$ is a signed coordinate matrix, zero at unequal weights. In its own coordinate order $(y,x)$ each space gives
$
 E_i=mat(I; -J_i), quad D_i^perp="col" mat(I; -J_i-R_i).
$
Thus $E_i$ and $D_i^perp$ have dimension $d_i=s/2+O(z)$ and meet in codimension $rk R_i$, by restricting the top coordinates to $ker R_i$. Restore the original order in each before comparing the two sides.

The form $U$ vanishes on $D_2^perp times V D_2$, since $U V D_2=D_2$. Enlarging $V D_2$ to $D_1^perp$ adds at most $2z$ dimensions. Adjoining $E_i$ to $D_i^perp$ adds $rk R_i$ more. Each new direction raises the pairing rank by at most one, so by symmetry
$ r_(12)≤2z+rk R_1+rk R_2=O(z). $
The first inequality of @block-restrictions gives $l^2≥s^2/4-O(s z)$, using $d_1 d_2=s^2/4+O(s z)$. Factoring $s^2/4-l^2$ gives $l≥s/2-O(z)$. On $E_1 times (E_1 ∩ E_2)$ the rank is at most $r_(12)$. Enlarging the second space to $E_1$ gives $r_(11)≤r_(12)+d_1-l=O(z)$ and likewise $r_(22)=O(z)$.

*Fixing the projection.* Since $h_*≥j_p (U)≥s/2-D u n>0$, some pair in @sharp-levels attains $h_*$. Apply the preceding argument at $z=max(u s,D u n)=O(u s)$ and fix one of its spaces $E$. Write $I$ for its identity positions and $H$ for the complementary positions carrying $B_0$. We have
$
 |I|=s/2+O(u s), quad rk(E^T U E)=O(u s), quad rk B_0=O(s sqrt(u)).
$
The third restriction gives the last bound since $frac(|I|^2,2)=s^2/8+O(u s^2)$. At unequal weights $B_0=0$.

For any pair at loss $z≥u s$, apply the second restriction to $E$ and each $E_i$ above. Both self products have rank $O(z)$, so again $dim(E ∩ E_i)≥s/2-O(z)$. Consequently
$
 dim E^T D_i = dim E-dim(E ∩ D_i^perp) ≤ dim E-dim(E ∩ E_i)+rk R_i=O(z).
$
Thus $E^T P_i$ lies in an affine space of dimension $O(z)$, with values in ${-1,0,1,2}$ per coordinate. Projecting injectively onto independent coordinates proves
$
                   L(|E^T P_i|)=O(z) quad (i=1,2).
$
This bound is linear in the loss, with the same $E$ for every pair. Passing now to the coordinates $I$ would introduce the correction $B_0^T x[H]$ for each word $x$. With three possible values per coordinate this could cost another $(rk B_0)L(3)=O(s sqrt(u))$ per column.

== Fixing the projected columns <block-pieces>

We shall fix $W_0=E^T Z$ among the assigned completions and retain weight at least $b^(R|H|-O(u s^2))$.

*Recording columns.* For each completion start with the cube $X$ and put $eta=s^(-beta/2)$ as in @weighted-incidence. If some unrecorded column accepts at most $eta W(X)$ in weight from $X$, record the first such position and its column and restrict $X$ to the accepted words. Repeat until no such column remains. Pairwise compatibility keeps every unrecorded column in $X$.

Let $theta=min(w(0),w(1))>0$. Before the $k$th step the column about to be recorded is in $X$, so
$ theta^s ≤ W(X) ≤ b^s eta^(k-1), $
giving $O(s/T)$ records even if $W(X)$ drops below one. Each step has at most $R 2^s$ choices. Fix a heaviest record sequence, losing $O(s^2/T)$ in log weight. This determines $X$ and leaves $m=R-O(s/T)$ unrecorded positions. The completions still have weight at least $b^(R s/2-O(u s^2))$. All remaining columns belong to the same set $Y subset.eq X$ of words accepting more than $eta W(X)$.

*Partitioning the words.* For each nonempty $Y' subset.eq Y$, weighted compatibility density on $Y' times X$ exceeds $eta$. Use @weighted-incidence with identity maps and $Pi=U$. Its proof gives $P subset.eq Y'$ and $Q subset.eq X$ with orthogonal difference spaces under $V$, retaining a fraction at least $b^(-a)$ on each side, for one $a=O(s^(1-beta)+log_2 s)=O(u s)$. The remaining tuple determines the completion, so $W(Y)^m$ bounds the retained weight from above. Together with $W(Y)^2≤W(Y)W(X)≤b^(s+2a)$ by incidence, this gives
$ s/2-O(u s)≤L(W(Y))≤s/2+a. $

Start at $Y'=Y$, remove $P$ and repeat with $X$ unchanged. There are $O(1+s b^a)$ pieces, since after $k$ removals the unused weight is at most $b^s exp(-k b^(-a))$ and if positive at least $theta^s$. Fix this partition and its partners. Group completions by the tuple of pieces $P_i$ at the unrecorded positions. Keep a heaviest group, at cost $O(m(a+log_2 s))=O(u s^2)$ in log weight.

*Paying for the projection.* Write $Q_i$ for the partner of $P_i$. Since $W(Q_i)≥b^(-a) W(X)≥b^(-a) W(P_i)$, the loss
$ z_i=s/2+a+u s-L(W(P_i))≥u s $
gives $min(W(P_i),W(Q_i))≥b^(s/2-z_i)$. The product of the $W(P_i)$ bounds the retained completion weight from above. Hence
$
 sum_i z_i = m(s/2+a+u s)-sum_i L(W(P_i)) ≤ (m-R)s/2+O(u s^2)=O(u s^2).
$
The recorded columns are fixed. By @block-projection there are at most $product_i |E^T P_i|≤b^(O(u s^2))$ projected arrays. Fix the heaviest, using $R|H|=R s/2+O(u s^2)$ to obtain the claimed weight. Now $Z[H,:]$ determines $Z$ since $Z[I,:]=W_0-B_0^T Z[H,:]$.

== Returning to the original indices <block-return>

Order the pivot indices as $I,H$ and write $N=Z[H,:]$. Put
$
 S=mat(I,0; B_0,I), quad U'=S^T U S, quad V'=(U')^(-1), quad
 S^T Z=mat(W_0; N).
$
For $x$ supported on $I$ and $y$ on $H$, the equations $y=U' x$ and $x=V' y$ are equivalent. Thus $U'$ carries the kernel of $U'[I,I]$ bijectively onto that of $B=V'[H,H]$, with the vectors extended by zeros. Equating nullities gives
$ rk B=|H|-|I|+rk(E^T U E)=O(u s). $
Since $V'[H,:]$ has full row rank, $rk V'[H,I]≥|H|-rk B$. Thus $V'[H,I]$ has nullity at most $rk(E^T U E)=O(u s)$.

*Testing an exterior rectangle.* For disjoint sets $J_1,J_2$ of exterior positions put $W_i=W_0[:,J_i]$, $G_i=V'[H,I] W_i$, $X=N[:,J_1]^T$ and $Y=N[:,J_2]$. By @schur the corresponding rectangle in $Z^T V Z=(S^T Z)^T V'(S^T Z)$ is
$
 F=X G_2+G_1^T Y+X B Y+W_1^T V'[I,I] W_2, quad rk G_i≥rk W_i-O(u s).
$

Draw $N$ with independent Bernoulli $p$ entries. Give $F$ its product weight $w(F)$, zero on nonbinary outputs. Each retained completion gives a distinct $N$ of probability $b^(-R |H|)w(N)$. Its completion weight is at most $w(N)w(F)$, since the rectangle uses distinct unordered pairs and every omitted factor is at most one. Summing gives
$ bb(E) w(F) ≥ b^(-R |H|) dot b^(R |H|-O(u s^2))=b^(-O(u s^2)). $
Only the new experiment assumes independence.

*Fair weights.* Put $v=floor((rk W_0)/2)$. For $v>0$ split $2v$ independent columns of $W_0$ into sets $J_1,J_2$ of size $v$. Now $X,Y$ are independent uniform arrays and the expectation is the probability of a binary rectangle. Both $G_i$ have rank at least $v-O(u s)$. Thus @block-arrays gives $v^2=O(v u s+u s^2)$, whence $rk W_0=O(s sqrt(u))$, also for $v=0$.

*Unequal weights.* Here $V'=V$. Take $J_2$ to index $v=min(rk W_0,floor(R/2))$ independent columns and $J_1$ its complement. Conditional on $Y$, each row of $F$ is an affine function of a separate row of $X$ with linear part $G_2+B Y$ of rank at least $v-O(u s)$. By @sharp-contraction and conditional independence,
$ bb(E) w(F) ≤ gamma^(|J_1|(v-O(u s))). $
Since $gamma < 1$ and $|J_1|≥R/2$, the lower bound gives $v=O(u s)$. If $v=floor(R/2)$ then $rk W_0≤R≤3v$ for $R≥2$. Thus $rk W_0=O(u s)$.

*Recovering the indices.* Take any retained matrix $M$ and put $S_0=diag(S,I_R)$. The exterior block has rank at most $2 rk W_0+rk B$, by grouping terms with $W_0^T$ on the left, those with $W_0$ on the right and the term $N^T B N$. On $I$ and the exterior positions, the rank in $S_0^T M S_0$ is at most this bound plus $rk(E^T U E)+2 rk W_0$. Returning to $M$ costs at most $2 rk B_0$ since
$
 S_0^T M S_0-M=(S_0-I)^T M S_0+M(S_0-I), quad rk(S_0-I)=rk B_0.
$
This gives rank $O(s sqrt(u))$ for fair weights and $O(u s)$ otherwise. Since $|I|+R=n-s/2+O(u n)$, add or delete $O(u n)$ indices to reach $n-floor(s/2)$. Each addition raises rank by at most two, proving @block-rate.

#import "expansion-common.typ": *

= Which extra spaces appear with zeros? <extra>

On signs, $2y=x_1+x_2$ forces $y=x_1=x_2$. On the ternary grid the same equation also admits $(x_1,x_2,y)=(1,-1,0)$ and its negative. The extra words change the one-column probability, and we raise that probability to a growing power. Here the accepted signs span only part of the allowed space.

Take $D=lr({-1,0,1})$ for closure even when the zero density vanishes. Write $cal(C)_l$ for the signed copy systems $W$ of defect $d+1$ on $l$ labels. For a ternary-closed $d$-space $H$ of fair mass $b_d$ let $V$ be the span of the accepted signs. If $V≠H^perp$, the pivot bound forces $dim V=m-d-1$. Equality in that bound shows $V=W^perp$ for a unique $W in cal(C)_m$. Thus $H subset.neq W$.

== Quotient directions

Orient the blocks of $W$, including singletons, so each is constant on $W^perp$. The block-constant signs span $W^perp$. To extend this space by one dimension, add a ternary word varying within a block. Its line in the quotient by $W^perp$ specifies the extension uniquely. The orthogonal complements are exactly the ternary-closed $d$-spaces within $W$.

+ A line that contains the image of a sign word outside $W^perp$ gives a strict space with $h(H)>b_d$, as in @sixth.
+ Every other such line gives $h(H)=b_d$, with precisely $W^perp$ as its sign span. Denote this collection of spaces by $cal(N)(W)$. Each has the same support as $W$. A label absent from its equations could be flipped alone in any accepted sign vector and so would also be inactive for $W$.

Subtract the minimum within each block of an oriented ternary word. The result consists of $0,1,2$ entries with a zero in every block. Every such array occurs by translating down by one. Normalize a nonzero array by the gcd of its entries. Only simultaneous reversal remains, subtracting each entry from its block maximum. To see uniqueness, all block differences determine the quotient vector. A primitive array has differences of gcd one, so proportional primitive differences agree up to a common sign.

For block sizes $l_i$ put
$
    J(W)=product_i (3^(l_i)-2^(l_i)), quad D(W)=product_i (2^(l_i)-1).
$
There are $J(W)$ arrays with the minimum conditions. Remove zero and the $D(W)-1$ nonzero doubled binary arrays. Reversal acts freely on the remaining nonzero primitive arrays. Among these, the binary arrays give exactly the sign directions. Hence
$
  r(W)=frac(D(W)-1,2), quad
  abs(cal(N)(W))=frac(J(W)-2D(W)+1,2),
$
where $r(W)$ counts strict spaces within $W$. For example at $d=2$ the three shapes $(4),(3,2),(2,2,2)$ have respectively $18,27,36$ additional ternary directions per system.

== The full correction at the cutoff

Let $cal(B)_m$ be the signed lifts in @six-cores. In all the sums below use the *actual* one-column or one-row probability $h_n$, including the given bias before any sign changes. Take $e=1$ for the tail and zero for the point.

#corollary(number: "13")[
  With the notation of @half, for some $theta<b_d$,
  $
    R_n &= c sum_(H in cal(B)_m) h_n (H)^n
       + bold(1)_(j=1) sum_(W in cal(C)_n) h_n (W)^m \
      &quad + c sum_(W in cal(C)_m) (e-r(W)) h_n (W)^n \
      &quad + c sum_(W in cal(C)_m) sum_(H in cal(N)(W)) (h_n (H)^n - h_n (W)^n)
       + O(theta^n).
  $
] <correction>

#proof[
On the row side the only possible dimensions are $d,d+1$. Every $d$-space has weight one. At dimension $d+1$ only copy systems $W$ occur. Each contains $r(W)+abs(cal(N)(W))$ immediate predecessors. Subtracting the next tail lowers the weight by one in the point formula. Thus the net weight is $e-r(W)-abs(cal(N)(W))$.

The strict predecessors were subtracted in defining $R_n$. Their incidence still counts separately at each $W$. Each additional space in $cal(N)(W)$ belongs to just one $W$, giving the differences on the last line.

On the column side we need $d+j$ relations. For $j=1$ only leading copies enter, with no next-tail term. For $j≥2$ the list is empty. For $j=0$ transposition doubles the row contribution to the stated precision.
]

== All fixed defects for fair signs

Write $S_* (m,k)$ for the sum over partitions into $k$ blocks of the weight $product_i (2^(l_i)-1)$. For impossible indices take both partition counts to be zero. Set
$
    A_t (m) &= 2^t S(m,m-t), \
    I_d (m) &= 2^d (S_* (m,m-d-1)-S(m,m-d-1)).
$
There are $2^(d+1)$ signings of each copy partition, so $sum_W r(W)=I_d (m)$. For fair signs the differences on the last line of @correction vanish. Thus
$
   R_n &= b_d^n P_(d,j,e) (m) + O(theta^n), \
   P_(d,j,e) (m) &= c (B_d (m)-I_d (m)+e A_(d+1) (m)) \
     &quad + bold(1)_(j=1) 2^(d+1) A_(d+1) (m+1).
$
These are polynomials in $m$. Each summand is a sum of counts on bounded active supports, with a binomial coefficient for selecting that support. The copy corrections have degree at most $2d+2$. At $d≥2$ the highest degree comes from the equal-sums core with $d-2$ disjoint pairs. For $d=1$ it comes from $21111$. This gives
$
  R_n ∼ frac(2c,3 max(d-2,0)!) n^s b_d^n, quad
  s=cases(5 & quad "if" d=1,2d+4 & quad "if" d≥2).
$
For $d=2,j=0$ the polynomial is exactly the sixth row of the table in @intro. Under the alternative inputs of @converse the same full polynomial for each fixed $d,j$ is valid with error $O_A (n^(-A)b_d^n)$ for every fixed $A$. When $B<b_d$ in that argument even the error at $B$ has strictly smaller base than $b_d$.

#note[*When is the square gap needed?* The half-mass cutoff $b_d$ equals $B$ precisely at $(d,j)=(2,0),(1,1)$. For $d+j>2$ it exceeds $B$. Then @correction follows even from the non-strict part of @two-sides. The corresponding version of @local bounds failure to localize at base at most $B$, while bounded witnesses below $b_d$ have a strict gap by finiteness. This also applies to the ternary law.]

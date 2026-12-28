#import "expansion-common.typ": *

= How many sign vectors lie in the span? <span>

Let $W$ be the first $n-1$ rows of a square of our law, $S$ the number of vertices of $lr({-1,1})^n$ in their span and $X$ twice the number of rows without zeros. The square gap implies that $S$ usually equals $X$, yet a rare column pair can change the mean substantially.

#corollary(number: "10")[
  For some $c>0$, $pr(S≠X)≤exp(-c n)$ eventually. Moreover,
  $
    bb(E)S = 2(n-1)(1-rho_n)^n
       + 2^(n-1) C_2 (p_+^(n-1)+p_-^(n-1)) + O(exp(-c n)).
  $
  In particular, for fair signs $S=2(n-1)$ except with exponentially small probability, but $bb(E)S=(n-1)(n+2)+O(exp(-c n))$.
] <span-count>
For example, if $n rho_n-log n→y$, $n delta_n^2→s$ and $q=exp(-y)$, then
$
   S ⇒ 2 "Poisson"(q), quad bb(E)S → 2q+q^2 cosh(4s).
$
Indeed $X/2$ has law $"Binomial"(n-1,(1-rho_n)^n)$ and $n^2 dot (2p_±)^(n-1)→q^2 exp(±4s)$. The limiting distribution misses the contribution of a rare column pair to the mean.

#proof[
Append a fresh row. Every specified sign row has probability at least $((1-rho_n)(1/2-abs(delta_n)))^n=2^(-n)exp(-o(n))$. On the event $F$ of full row rank with no signed column pair, $S-X$ counts the extra sign rows in the span. With a zero column both counts vanish. Otherwise every extra sign row completes a pair-free singular square. @square-gap and the lower bound on each specified row give $bb(E)[1_F (S-X)]≤exp(-c n)$ after decreasing $c$.

On row rank failure, appending any sign row in the span yields rank at most $n-2$. The upper base $1/4$ for that square event makes this contribution to $bb(E)S$ exponentially small as well. The dependence estimate of @exclusion and $X≤2(n-1)$ control $bb(E)X$ on rank failure.

On full row rank with a signed column pair, the span is exactly the hyperplane enforcing that pair, so $S=2^(n-1)$. The probability of this case equals
$
 C_2 (p_+^(n-1)+p_-^(n-1))
$
up to an error of upper base at most $1/4$. For pairs sharing a column, condition on it and test both other columns. Disjoint pairs use separate columns. Opposite prescriptions on the same pair force both columns to vanish. Thus pair intersections have this bound even with bias. To see it for a column pair together with rank failure, remove one member. The remaining square must be singular, and the removed column is specified at a cost bounded by $p_n^(n-1)$ with $p_n$ the largest entry atom. The two factors each have upper base at most $1/2$. The contribution of $X$ on the pair event is exponentially small. Sum the three cases and use that a positive extra count is at least one.
]

#include "expansion-transfer.typ"

#include "expansion-cores.typ"
#include "expansion-lines.typ"
#include "expansion-windows.typ"

= The leading term and the conditional law <connections>

#let S = math.op("S")
Let $D=m-rk M$ for an $m times n$ fair sign matrix. Fix $k≥1$ and let $E$ be either $D=k$ or $D≥k$. Write $d=m-k$, $c=2$ on squares and $c=1$ otherwise. We prove the leading case of the rectangular expansion #cited("RR")[Theorem 2] and the conditional law of #cited("RW") directly. The argument uses @exponent only for square singularity.

== The first coefficient

Uniformly in $k<m≤n$, even for bounded $m$, we have
$
  pr(E)=c A_k (m) 2^(-k n) + O_k (gamma_k^n),
  quad A_k (m)=2^k S(m,d), quad 0<gamma_k<2^(-k).
$
For $m<n$ and $E=lr({D≥1})$, this is Xie’s dependence estimate #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=5")[Theorem 7 and Remark 8]], including the exponentially smaller error.

A row witness partitions the rows into $d$ nonempty blocks of copies up to sign. There are $S(m,d)$ partitions and $k$ relative signs, one for each copy of a block's least label. These are exactly the systems of $k$ relations of maximal fair mass $2^(-k)$ by @probabilities. On a square count column witnesses too, distinguishing the sides.

*Missing every witness.* First take $m=n-1$ or $m=n$. At deficits $(k,k+n-m)$ the non-strict version of @local gives upper base at most $2^(1-2k-(n-m))$ for failure to localize. This is below $2^(-k)$ except at square singularity, where @square-gap suffices. Among the bounded witnesses only the signed partitions just counted attain $2^(-k)$. Indeed on a proper rectangle a column witness of the full deficit costs at most $2^(-k-1)$ per row. All smaller masses have a common strict gap by finiteness, and there are polynomially many placements. Thus the tail without a counted witness has upper base strictly below $2^(-k)$.

For any $m<n$, append independent rows to reach $n-1$ rows. Given an original matrix of rank at most $d$, the chance that some addition fails to increase rank is at most
$
   sum_(i=0)^(n-2-m) 2^(d+i-n) < 2^(-k-1)
$
by the pivot bound, with an empty sum allowed. On successive increases the deficiency stays fixed and every row relation is an old one extended by zeros. Any new labels must therefore be singletons in a witness, whose restriction would be an original witness. The original probability of missing every witness on the tail is at most twice the bound at $m=n-1$.

*Counting once.* Let $Q(d,l)$ count full-rank $d times l$ sign matrices. At rank $d$, each row witness occurs on $Q(d,n)$ arrays by keeping one representative per block. At most one witness occurs per side since its relations fill the kernel. On a square prescribing one of each leaves exactly $Q(d,d)$ arrays, determined by their representative intersections. Thus the number at rank $d$ with a specified witness and no other on the list is
$
    Q(d,n) - (c-1) A_k (m) Q(d,d).
$
Divided by $2^(m n)$ this is $2^(-k n)(1-O_k (r_k^n))$ for some $0<r_k<1$. Indeed $1-Q(d,n)2^(-d n)$ is bounded by the dependence probability after adding rows to a square, of upper base at most $1/2$ by the prescribed-row estimate at the start of @exclusion. On a square $Q(d,d)2^(-d n)≤2^(-k d)$, and $A_k (m)=O_k (n^(2k))$ since only $2k$ labels can be active.

Summing the unique counts gives a lower bound for either $pr(E)$. Summing the individual probabilities $2^(-k n)$ and adding the bound for missing every witness gives an upper bound. A small increase of the error base absorbs polynomial factors uniformly, proving the formula.

*Fair bits.* Applying Williamson’s border construction #cited("Z")[#link("https://arxiv.org/pdf/math/9909177v1#page=18")[Proposition 11 in the preprint]] to rectangles gives the coefficient $c S(m+1,m+1-k)$ for independent fair bits, even for $m=k$. Normalize the first row and column of an $(m+1) times (n+1)$ sign array to ones by sign changes. Conditional on the original border the interior remains independent and fair. Subtract the first row from the others to get $-2$ times a fair bit array below the pivot. Rank falls by one on deleting the border, preserving deficiency. The extra column contributes $2^(-k)$, cancelling the factor $2^k$.

For square matrices of fair bits, Jain, Sah and Sawhney #cited("JSS")[abstract and §2.2, pp. 3–4] obtain the tail rate $(1/2+o(1))^(k n)$ for fixed $k$. Song and Wang #cited("SW")[#link("https://arxiv.org/pdf/2607.00495v2#page=3")[Theorem 1.1 and Remark 1.2]] extend it to $k=o(sqrt(log n))$. These fixed-$k$ multiplicities complement the rate for growing $k$ in #cited("RB") and the results on nonuniform laws in #cited("RF").

== Which term is present in an observed matrix?

Given $E$, the probability of exact deficiency $k$ and a unique witness is $1-O_k (r_k^n)$ by the same bounds, increasing $r_k$ within $(0,1)$ if necessary. Given exact deficiency and uniqueness, the side and labelled signed partition are *exactly* uniform whenever defined, by the identical counts above. Thus for every subset $cal(B)$ of the list,
$
  pr("some member of " cal(B) " occurs" ∣ E)
   = frac(abs(cal(B)), c A_k (m)) + O_k (r_k^n).
$
Only the exceptional probability enters the error, uniformly over subsets and shapes.

Uniqueness is possible on every proper rectangle since the sign cube spans. On a square a row witness at rank $d$ is unique precisely when its $d$ representative rows exhibit more than $d$ column types up to sign. There are $2^(d-1)$ possible types, so this requires $d≥3$ and then one can take $d$ independent columns and one further type. Counting both sides at their own deficiencies gives exact rank counts through rank four in @small-counts.

*Matchings.* For a lazy step with masses $w=(p,1-2p,p)$ on $-1,0,1$, $0<p≤1/32$, put $alpha=sum_i w_i^2$. A block of size $l≥2$ has mass $sum_i w_i^l≥alpha^(l-1)$ by Jensen with weights $w_i$, strictly for $l>2$. Thus the lazy mass of a witness is at least $alpha^k$, or $(2 alpha)^k$ times its fair mass. Among these spaces equality in the comparison of #cited("RS") holds exactly for $k$ disjoint pairs. These alone use $2k$ active labels since $l≤2(l-1)$. At $k=2$ each counted side has $12 binom(m,4)$ signed matchings and $4 binom(m,3)$ signed triples. The conditional probability of missing a matching is therefore $4/(3m-5)+O(r_2^n)$.

For square matrices of fair signs at $k=2$, the stronger conjecture following #cited("JSS")[#link("https://arxiv.org/pdf/2103.02467v1#page=2")[Conjecture 1.2 in the preprint]] predicts that signed triples dominate. In @gap they contribute $8 C_3$, while disjoint signed pairs give the dominant $24 C_4$. The numbered conjecture gives an upper bound compatible with both terms. The paragraph after #cited("JSS")[Conjecture 1.3, p. 2] allows several groups and leaves sign changes unspecified.

*Rare zeros.* On a square with $k=2$, let $n rho_n-log n→y$, $n delta_n^2→t$ and $q=exp(-y)$. In units of $4^(-n)$ the limiting contributions of matchings and triples are
$
   q^4 cosh^2 (4t), quad q^3 (exp(12t)+3 exp(-4t))/3,
$
respectively. At deficits $(2,2)$ and $(3,3)$ the non-strict localization above still applies, since all bounded-support masses converge to their fair values. Thus missing every leading witness at deficiency two costs upper base below $1/4$, and deficiency at least three costs at most $1/8$. Distinct witnesses on one side force the latter event. Opposite sides cost upper base at most $1/16$ by the disjoint strips of @probabilities. Hence summing the single probabilities gives the joint probabilities with $E$ up to exponentially smaller errors.

A signed block of size $l=2,3$ accepts the zero word and two opposite sign words. Adding these masses gives $rho_n^l + 2^(1-l) (1-rho_n)^l (1+sigma delta_n^2)$ with $sigma=4,-4$ for the two pair orientations and $12,-4,-4,-4$ for the four triple orientations. Since $n rho_n^2→0$, its $n$th power is asymptotic to $2^(-(l-1)n) n^(-l) q^l exp(sigma t)$. Multiply for disjoint blocks and sum over the placements above on both sides. At $y=t=0$ the conditional triple share tends to $4/7$. This is the leading transition of #cited("RE")[Theorem C], distinct from the changes after subtraction in @windows.

#note[The companion #cited("RW") gives further examples and lists the Lean comparisons for these laws and the counts in @small-counts. They are separate from the comparisons in #verification-link.]

#import "second-term-common.typ": *
#show: article.with(
  title: "The second term in the singularity probability of a random sign matrix",
  display-title: [The second term in the singularity#linebreak()probability of a random sign matrix],
  short: "The second term for sign matrices",
  category: "Probability and combinatorics",
  series: "Companion to Paper 4",
  issued: datetime(year: 2027, month: 1, day: 1),
  version: 1,
  status: "published",
  keywords: ("Bernoulli matrices", "singularity", "sign vectors", "concentration"),
  msc: ("60B20", "15B52", "60C05"),
  abstract: [
    For an $n$ by $n$ matrix of independent fair signs we isolate the contribution of signed relations on four rows or columns to the singularity probability, with error of upper exponential base strictly below $3/8$. We also estimate the probability that the span of $r<n$ independent uniform sign vectors contains another one up to sign. The proof replaces columns of a rectangular matrix by differences of two random words, conditioning each word to limit the probability of any one outcome.
  ],
)

= Introduction <intro>

#opening[
  Fill a square matrix with independent fair coin tosses, recorded as $±1$. Two equal or opposite rows make it singular. Once we exclude all such pairs among rows and columns, how often is it still singular? Consider four particular rows. In one column, six of the sixteen sign choices make their sum zero. Across $n$ columns this gives probability $(3/8)^n$. We may also change the signs of the rows before adding, or do the same with four columns. These possibilities account for the remaining singularity probability up to an exponentially smaller error. The estimate also identifies the extra vertices in a random span.
]

Let $M$ be such an $n$ by $n$ matrix. Use real rank unless a modulus is specified. Write $D_j$ for the event that the rows at $j$ distinct indices, or the columns at $j$ distinct indices, sum to zero after sign changes. We count sign choices up to simultaneous reversal.

#theorem(main: true, name: "two terms")[
  There is a $theta<3/8$ such that
  #eq[$
    pr(rk M<n)=4 binom(n,2)2^(-n)+16 binom(n,4)(3/8)^n + O(theta^n).
  $] <two>
  The same expression holds for rank $n-1$. Omitting the pair term gives $pr(rk M<n, D_2^c)$. In particular $pr(rk M<n,(D_2 union D_4)^c)=O(theta^n)$.
] <main>

#caveats[
  We give no practical onset and do not reach the next predicted base $5/16$. At $n=24$ a finite lower bound for singularity outside $D_2$ is already more than $99.94%$ of the four-row and four-column term. This lower bound gives no upper estimate at that size.
]

For independent uniform samples $X_1,…,X_r$ from $lr({-1,1})^n$, call a sign vector in their real span *extra* if it differs from every $±X_i$.

#theorem(name: "extra vertices")[
  There is a constant $nu<3/4$ such that, uniformly for $1≤r<n$,
  #eq[$
    pr("an extra vertex exists") = 4 binom(r,3)(3/4)^n + O(nu^n).
  $] <extra-prob>
  Outside an event of probability $O(nu^n)$, if there is any extra vertex then the extra vertices are one opposite pair, given by a unique signed triple of the samples up to overall sign.
] <extra>

== Previous work <prior>

Kahn, Komlós and Szemerédi #cited("KKS")[§1.1 and Corollary 4] gave the prediction behind @two and treated rectangular problems with at least a sufficiently large constant number of missing rows. Arratia and DeSalvo #cited("AD")[#link("https://arxiv.org/pdf/1105.2834v2#page=4")[Conjecture 1] and Theorem 1] gave a longer lower-bound expansion. @main implies the *first line* of their conjecture. Their next line asks for an upper base of $5/16$ after discarding $D_2$ and $D_4$. The four-term argument in Paper 4 #cited("RG")[Theorem 15] gives this bound.

Tikhomirov #cited("T") proved the base $1/2$ for singularity. Hu, Song and Wu #cited("HSW")[Corollary 1.2] obtained the leading coefficient with polynomial relative saving. Paper 4 #cited("RG")[Theorem 1] gives a strict exponential saving. Here the saving isolates the second coefficient. The sole analytic input, #input, appears below in @input. It uses Tikhomirov’s lattice estimate and precedes any bound on the largest invariant factor.

Xie #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=3")[p. 3], Theorem 3 and Remark 4] discusses the Kalai–Linial–Odlyzko span question and proves inverse-power savings through $r=n-1$. @extra gives the predicted asymptotic there. Earlier claims include the upper asymptotic in Blinovsky #cited("B")[#link("https://arxiv.org/pdf/1511.05283v7#page=4")[Theorem 2]] and the span formula in Irmatov #cited("I")[#link("https://arxiv.org/pdf/2405.05082#page=3")[Theorem 1.2]]. We make no priority claim. The proofs below use neither of those arguments. Paper 4 #cited("RG")[Two earlier claims] discusses specific steps in them.

Kahn, Komlós and Szemerédi compared random vectors with more concentrated ones. Tao and Vu #cited("TV2")[#link("https://arxiv.org/pdf/math/0501313#page=5")[§3]] explain a difficulty. A vector may hit a hyperplane more often simply by being zero, contributing nothing to the span. We control each word probability and test separately whether an old column can be removed.

== Outline of the proof <outline>

In @square we reduce the error estimate to two conditions. A deleted row lies in the span of the others, and the remaining rectangle has a large denominator. @split separates small from large prime factors of the denominator.

At large primes, @swap compares probabilities before and after replacing one column. @fresh constructs the replacement law. @removal and @uniform show how one removal works at many primes. Counting characters at small primes in @small completes the estimate. @span deduces @extra and explains the effect of rare column relations on the mean.

Throughout, logarithms are natural. For nonnegative $a_n$ put $ex(a_n)=limsup_(n→infinity) a_n^(1/n)$. Fixed shifts of the index and polynomial factors leave this base unchanged. In uniform assertions take the supremum of the specified probabilities at each size before the upper limit.

= From a square to a rectangle <square>

We allow zeros and a small bias. Original entries are independent copies of $X$ with
#eq[$
  pr(X=0)=rho, quad pr(X=±1)=(1-rho)(1/2±delta),
  quad rho→0, quad n delta^2=O(1).
$] <law>
Write $p_j,w_j$ for the probabilities that signed sums of two and four copies, respectively, vanish with $j$ minus signs. Global reversal gives $p_2=p_0$ and $w_(4-j)=w_j$.

#theorem(name: "varying law")[
  Under @law the singularity probability and the probability of rank $n-1$ both equal
  #eq[$
    2 binom(n,2)(p_0^n+p_1^n) + 2 binom(n,4)(w_0^n+4 w_1^n+3 w_2^n) + O(theta^n)
  $] <varying>
  with some $theta<3/8$. The assertions about exclusions in @main hold with these terms.
] <ternary>

The difficult case has rank $n-1$ and no relation of bounded support. We delete a row and study how the remaining columns generate integer targets.

For a full-row-rank integer matrix $A$ with $m$ rows and $N=m+1$ columns, let $E_A$ be the least positive integer $h$ for which every $h e_j$ is an integer combination of the columns. This common denominator is the largest invariant factor in the Smith normal form. Set
#eq[$
    c=log(4/3), quad C=c+10^(-11).
$] <cost>

#theorem(name: "denominator bound")[
  Let $A$ have independent original entries with $n=m+O(1)$ in @law. Then
  #eq[$
    ex(pr(rk A=m, E_A≥exp(0.66m))) ≤ exp(-C) < 3/4.
  $] <denom-est>
] <denom>

The deleted row costs upper base $1/2$. Even a small saving below $3/4$ in @denom-est therefore brings the product below $3/8$.

== The long-relation input <input>

Use #input with target space $V=0$. For each $0<zeta<1$ there is an $s$ such that for every fixed $beta>1/2$ the following event has upper base at most $zeta$. A matrix $R$ of independent original entries with both dimensions $n+O(1)$ has a real left normal $x$ with more than $s$ nonzero coordinates and
#eq[$
  sup_z pr(⟨x,Y⟩=z)>beta^n
$] <atom>
for a fresh original column $Y$. Although $x^top R=0$, the fresh test ranges over *all* centers $z$. The bound also holds after transposition.

== A row with a large coefficient <delete>

#proof(of: [@ternary and @main assuming @denom])[
  Take $zeta=1/8$ and $s≥4$ as above. Call a relation short if it involves at most $s$ rows or columns. First suppose the singular square has no short relation.

  *Two missing columns.* At rank at most $n-2$, some $n-2$ columns span all the columns. For each fixed choice, select a long left normal from these columns alone if possible. Spanning forces both omitted columns to pass its test. Dropping the spanning requirement gives cost at most $beta^(2n)$ for these independent tests outside @atom. A polynomial union and $beta↓1/2$ give upper base at most $1/4$.

  *One missing row.* At rank $n-1$ take a left normal $x$ and delete the row $y$ at an index $i$ maximizing $abs(x_i)$. The remaining $m=n-1$ rows are linearly independent. Keeping their labels, write
  $
    y=sum_(j≠i) b_j A_j, quad b_j=-x_j/x_i, quad abs(b_j)≤1.
  $
  For each $j≠i$ choose an integral $u$ with $A u=E_A e_j$. Then $E_A b_j=y u in bb(Z)$. Thus $E_A x/x_i$ has integer entries of magnitude at most $E_A$. Its scalar product with a fresh column takes at most $2n E_A+1$ values.

  Apply @atom to the full square with $-log beta>0.66$. Outside an exception of upper base $1/8$, *each* value has probability at most $beta^n$. Hence $1≤(2n E_A+1)beta^n$, forcing $E_A≥exp(0.66m)$ eventually.

  Now sum over fixed deletion indices $i$, dropping the maximizing condition. For each such $i$ we keep only the rank and denominator conditions of @denom-est on $A$ and the existence of a long right normal. Such a normal exists since deletion preserves the right kernel. Choose one from $A$ alone. The independent row at $i$ must annihilate it. Applying @atom to $A^top$ with a new $beta$ bounds this conditional cost by $beta^n$ outside the exception. By @denom and $beta↓1/2$ the upper base is at most $exp(-C)/2$.

  *Short relations.* Take a minimal one on $l$ rows, transposing if necessary. There are finitely many coefficient lines per support since the restricted columns span a hyperplane and lie on a fixed finite grid. Under fair signs, make the coefficients positive by sign changes. The antichain bound on any point probability is $2^(-l) binom(l,floor(l/2))$, at most $5/16$ for $l≥5$.

  At zero the count is even, so for three terms it is at most two of eight. For four terms equality at six requires every two-element subset to work by the antichain inequality. Thus all four magnitudes agree. Two terms cancel only at equal magnitudes, and a singleton has zero fair mass. The actual masses converge to the fair ones on this grid. After a polynomial union, all cases except $D_2,D_4$ have upper base at most $exp(-C)/2$.

  Two distinct prescriptions on one side have two pivots, so their intersection costs at most $p_*^(2n)$ where $p_*=max_x pr(X=x)→1/2$. Across sides test outside the common corner, losing at most four tests per side. The remaining tests are disjoint. Both bounds have upper base at most $1/4$. Each pair gives two prescriptions and each four-set eight. Summing on both sides gives @varying, and fair signs give @two. We may take $theta=(3/8)exp(-5 dot 10^(-12))$.

  *Lower rank.* Suppose the rank is at most $n-2$. For *every* minimal relation on at most $s$ rows, fix the support and coefficient line and delete one pivot row. The remaining $(n-1) times n$ array must be row deficient, of upper base at most $1/2$. Indeed either it has a short left relation or we can retain $n-2$ spanning columns and test both omitted columns as above. Given this array the pivot row is prescribed, at cost at most $p_*^n$. The polynomial union, transposition and the earlier case without short relations give upper base at most $1/4$ for all squares of rank at most $n-2$.
]

#include "second-term-switch.typ"
#include "second-term-law.typ"
#include "second-term-removal.typ"
#include "second-term-small.typ"
#include "second-term-span.typ"

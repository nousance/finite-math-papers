#import "../../template/article.typ": *
#let Var = math.op("Var")
#let Cov = math.op("Cov")
#let Bin = math.op("Bin")
#let E = math.bb("E")
#let gausstail = math.overline(math.Phi)
#show: article.with(
  title: "Rank distance in regular binary matrices",
  short: "Rank distance in regular binary matrices",
  category: "Probability and combinatorics",
  series: "Companion to Paper 8",
  issued: datetime(year: 2027, month: 1, day: 1),
  version: 1,
  status: "published",
  keywords: ("binary matrices", "fixed margins", "rank distance", "extreme values", "packing"),
  msc: ("05C50", "05B20", "60G70", "05D40"),
  abstract: [
    Choose a uniform binary matrix of order $n$ with all line sums $d$, with $d/n$ bounded away from zero and one. Count the tables with the same margins whose difference from it has real rank at most $r$, for fixed $r>=1$. With high probability a single set of $r+1$ rows or columns, chosen after seeing the table, accounts for almost all these neighbors. The log of the neighborhood size has a Gumbel limit after normalization. We compare it with the negative log of the largest fraction of matrices one can keep with no two neighbors. They agree to leading order but differ on the scale $sqrt(n log n)$. A third term measures the cost of allowing column erasures as well as row erasures.
  ],
)

= Introduction <intro>
#opening[
  Take a square table of zeros and ones with each row and column half full. Erase two rows. If they differed in 20 places, there are $binom(20,10)=184 thin 756$ ways to put them back. Any two fillings differ by a matrix of rank at most one. Which pair of rows gives the most fillings? Would allowing any change of rank one give many more? For a large random table one pair of rows or one pair of columns accounts for almost every change. But to keep a large family in which no such change is possible, it is worth choosing tables with unusually few fillings.
]

Let $cal(T)$ be the binary matrices of order $n$ with all line sums $d$, where a line is a row or a column. Use the uniform law on $cal(T)$. Put $p=d/n in [eta,1-eta]$ with $eta>0$ fixed. All ranks are real and logarithms natural. For a fixed integer $r>=1$ write
$ cal(B)_r (X)={Y in cal(T):rk(Y-X)<=r}. $
This includes the center. We impose no rank restriction on either table separately. Let $alpha_r$ be the largest fraction of $cal(T)$ one can keep so that every two distinct members have difference rank greater than $r$. Put $h=r+1$, $B tilde.op Bin(h,p)$ and
$ f(t)=log binom(h,t), quad mu=E f(B), quad
 tau^2=min_(a,b in bb(R)) E (f(B)-a-b B)^2. $
Here $tau>0$ since $f$ is not affine.

#theorem(main: true)[
  Put $L=sqrt(n log n)$. Uniformly in the allowed degrees as $n arrow.r infinity$,
  #eq[$ log abs(cal(B)_r (X)) &=n mu+tau sqrt(2h) L+o_pr (L),\
      -log alpha_r &=n mu+tau sqrt(2h-1) L+o(L). $] <two-scales>
  The largest fraction of $cal(B)_r (X)$ obtainable by refilling one set of $h$ rows or $h$ columns converges to one in probability.
] <main>

#caveats[
  The first estimate is in probability. The largest balls can have a different exponential rate (@block-example). The second estimate concerns the fraction kept with separation greater than $r$. Balls of radius $r$ about the kept matrices may overlap.
]

== Two different choices of a table <choices>

For $r=1$ at half density, $mu=tau=(log 2)/2$. Keeping $log$ natural in $L=sqrt(n log n)$, the typical count and the cost of separation in bits begin
$ log_2 abs(cal(B)_1 (X))=n/2+L+o_pr (L), quad
  -log_2 alpha_1=n/2+(sqrt(3))/2 L+o(L). $
For each set of $h$ rows or $h$ columns, count the possible fillings before imposing the erased line sums. Call the logarithm of this count its _score_. Restoring the sums costs only $O(log n)$ in the logarithm (@filling-size). At a random table the largest score determines the log ball size up to the same error. For separation we can search among tables whose largest score is unusually small. A lower threshold reduces the number discarded at each choice, but also reduces the number available to choose from.

== Relation to Paper 8 <prior>

The square case of Paper 8 led to this question. In _What makes a dense random regular digraph singular?_ we fix all but three rows and count the possible completions. Their differences have rank at most two. With high probability at a uniform random table, even the union over all changes of rank at most two has the same leading exponent, $3p(1-p)log 3$, as refilling those three rows. We impose no singularity condition here. The proof uses no probability estimate from Paper 8.

Bounding a family by disjoint sets of possible outcomes is a general packing method. See, for example, Fazeli, Vardy and Yaakobi #cited("FVY"). Here the sets of outcomes are determined by the remaining lines. We need their sizes even for tables chosen from a rare part of $cal(T)$.

The extreme values have a graph interpretation. Rodionov and Zhukovskii #cited("RZ") studied the maximum number of common neighbors of a fixed number of vertices in the independent-edge model. Isaev and Zhukovskii #cited("IZ") treated pairs in a dense random regular graph. Our matrices describe regular bipartite graphs with the same size on each side. Our calculation works for general functions of the number of ones on each chosen set of lines. It gives both a limiting distribution and the cost of holding all the values unusually low.

== Outline of the proof <outline>

+ *Where the neighbors are.* In @fillings we count fillings. In @geometry we show that other changes of rank at most $r$ are exponentially fewer on tables passing finitely many types of pattern tests. These two sections contain the combinatorial part.
+ *A random center.* The Gaussian comparison in @scores gives the two highest scores in @extremes. Their gap usually exceeds every fixed multiple of $log n$, so one fiber accounts for almost the entire ball (@typical).
+ *A separated family.* In @packing we add the costs of finding a table with all scores low and discarding its neighbors. @avoid-thm estimates the first cost. We condition on group totals in @groups, treat one side in @one-side and show in @two-sides why testing both sides doubles the leading cost of finding such a table.
+ *Examples.* In @uses we compare the two kinds of separation at order four and give an application to common neighbors. @indexing gives a separate method for exact counting.

= What is left after erasing lines? <fillings>

Call a set $I$ of $h$ rows or of $h$ columns an _index_, recording its side. A _fiber_ at $I$ consists of all tables that agree outside those lines. Write $F_I (X)$ for the size of the fiber through $X$. Each fiber lies in $cal(B)_r (X)$, because the changed lines of the difference sum to zero.

For rows $I$ let $t_j=sum_(i in I) X_(i j)$ be the number of ones to put back in column $j$. For a column index use the same convention on $X^top$. The score
#eq[$ S_I=sum_(j=1)^n f(t_j) $] <score>
counts the choices in logarithms before we impose the erased line sums. For $h=2$, $S_I$ is the number of disagreements times $log 2$. For $h=3$ it is the number of nonconstant positions times $log 3$.

#lemma[
  For some $c_h>0$ and every $X$ and $I$,
  #eq[$ c_h n^(-(h-1) slash 2)e^(S_I)<= F_I (X)<=e^(S_I). $] <balance>
  For each $X$ the average score over row indices alone is $n mu+O_h (1)$.
] <filling-size>

#proof[
  Split each column independently and uniformly among its $binom(h,t_j)$ choices. Each of the $h$ row sums has mean $d$ and variance at most $n/4$. With probability at least half, the sum of their squared deviations from $d$ is at most $h n/2$. This allows $O_h (n^((h-1) slash 2))$ possible vectors since the last coordinate is forced.

  Equal row sums maximize the probability. To see this, fix all but two rows. The number of ways to divide the positions where either row can take the one is a binomial coefficient. Moving the two sums toward each other only increases it. Sum over the fixed rows and repeat. This proves @balance.

  For a uniform $h$-set of rows, $t_j$ is the number of ones in $h$ draws without replacement from column $j$. Sampling with replacement gives $B$ and differs under a coupling with probability at most $binom(h,2) slash n$. The score per column is bounded, proving the average assertion.
]

Suppose erasing any $h$ rows at known positions must leave a table identifiable among the kept tables. For each fixed index the fibers through kept tables are disjoint. Sum @balance over these tables, average over row indices, then use Jensen’s inequality at each table. The kept fraction is at most
#eq[$ C_h n^((h-1) slash 2)e^(-n mu). $] <quick>
The same argument multiplies this bound by $M$ if up to $M$ kept tables are allowed per fiber. It uses no randomness assumption on the family. It applies in particular to $alpha_r$.

== When is the largest score enough? <shape>

For an integer $k$ and $gamma>0$, say $X$ passes the _pattern test_ if, on any $j<=k$ rows and on any $j<=k$ columns, each of the $2^j$ words has frequency within $gamma$ of its independent Bernoulli value. Here and below the parameter of each bit is $p$.

#theorem[
  For some $k,gamma,c>0$ depending only on $r,eta$, on every table passing the pattern test and all sufficiently large $n$,
  #eq[$ abs(abs(cal(B)_r (X))-sum_I F_I (X))<=e^((mu-c)n). $] <structure>
  At most $e^((mu-c)n)$ members of the ball lie outside the fibers. In particular,
  $ log abs(cal(B)_r (X))=max_I S_I + O_(r,eta) (log n). $
] <shape-thm>

Indeed the last implication follows from @filling-size and the polynomial number of indices. We prove the two bounds in @geometry. Their error is exponentially small even compared with the largest fiber, since the average score is $n mu+O_h (1)$.

== A table where the reduction fails <block>

#proposition[
  At density one half and $4r$ dividing $n$ there is a table with at least $exp((r+1)n log 2-O_r (log n))$ neighbors of difference rank at most $r$.
] <block-example>
#proof[
  Use two all-one diagonal blocks of size $n/2$ and zeros elsewhere. Divide each row half into $r$ groups of equal size. For $i=1,dots,r$, let $u_i$ be $+1$ on a chosen half of group $i$ in the first half of the rows, $-1$ on a chosen half of group $i$ in the other half, and zero elsewhere. Let $v_i$ be $+1$ on $n/4$ chosen columns of the first half, $-1$ on $n/4$ of the second, and zero elsewhere.

  Subtract $sum_i u_i v_i^top$. The disjoint row supports and the signs preserve binary entries, and both margins are unchanged. The changed rows identify the supports of the $u_i$ and then each $v_i$ can be read off. This gives
  $ binom(n slash (2r),n slash (4r))^(2r) binom(n slash 2,n slash 4)^(2r) $
  distinct tables. Apply Stirling’s formula.
]

On every table the union of the fibers has size at most $2 binom(n,h) 2^(r n)$, since at most $r$ bits are free per position. Thus even allowing every possible choice of erased lines misses almost the entire ball in this example. The same two-block center in fact maximizes the ball size at every fixed radius for all sufficiently large even orders. See Theorem 1.1 of _The largest rank balls in regular binary matrices_ for that separate argument.

= Why the row and column fibers dominate <geometry>

If all columns of $Y-X$ lie in a fixed subspace, each column of $X$ can be refilled inside one coset. @entropy-lemma bounds the average log number of choices. When the subspace itself can vary, we isolate two spaces on few coordinates and a small corner.

== An entropy inequality on binary words <quotient>

Write $H$ for entropy in nats, $H(p)$ for binary entropy and
$ H_j=H(Bin(j,p)), quad mu_j=j H(p)-H_j=E log binom(j,B_j), quad B_j tilde.op Bin(j,p). $
In particular $mu_1=0$, $mu_h=mu$. For a real subspace $U$ of the zero-sum hyperplane in $bb(R)^m$ put $N_U (x)=abs((x+U) inter {0,1}^m)$.

#lemma[
  For $dim U=a$ and independent Bernoulli bits $xi$ of parameter $p$,
  #eq[$ E log N_U (xi)<=mu_(a+1). $] <entropy>
  For $a>=1$ the loss is at least $eta^(a+1)log 2$ unless $U$ consists of all zero-sum vectors supported on one set of $a+1$ coordinates. In that case we have equality.
] <entropy-lemma>

#proof[
  For $C=xi+U$ the left side is $H(xi | C)$, since words in a coset have equal weight. Discard every coordinate vanishing on $U$. Each is revealed exactly and can be dropped by independence. The case $a=0$ is immediate. Otherwise choose a nonnegative nonzero vector $lambda in U^perp$ with smallest support $J$. The ones vector is available.

  *One positive sum.* Let $j=abs(J)>=2$. The projection of $U$ to $J$ equals $ker lambda_J$. Indeed a second independent annihilator on $J$ could be given a negative component and added to $lambda$ until a first zero, contradicting minimality. Thus $j<=a+1$. The kernel of the projection on $U$, restricted to the remaining positions, is a zero-sum space of dimension $a-j+1$.

  The coset determines $V=lambda dot xi$. Given $xi_J$, it tells us exactly the coset on the remaining positions modulo that kernel. By the entropy chain rule and induction,
  $ H(xi | C)<=j H(p)-H(V)+mu_(a-j+2)<=mu_j+mu_(a-j+2). $

  The last step uses $H(V)>=H_j$. Here is the chain argument, related to Madiman, Wang and Woo #cited("MWW")[Theorem 1.4]. Any $t$ values of $V$ catch at most $t$ subsets on a maximal chain in $J$, since all coefficients there are positive. A uniform chain visits a uniform subset of each size. Thus the fractions caught at the different sizes sum to at most $t$. Weighting these fractions by the binomial probabilities shows that the $t$ largest atoms of $V$ have total mass at most that of the $t$ largest binomial atoms.

  In particular the binomial law has the larger sum of $(x-u)_+$ over atom masses $x$, for each $u>0$. Integrate the difference against $dif u slash u$ from zero to one to get $H(V)-H_j>=0$. Indeed the integral for one positive mass from $epsilon<x$ is $x log(x slash epsilon)-x+epsilon$.

  *Splitting costs entropy.* The increments of $H_j$ decrease. Each is the mutual information of the first bit with the sum of $j$ bits, and adding an independent bit can only reduce this. Thus $mu_j$ is convex in $j$. For $2<=j<=a$ the loss in the preceding bound is at least
  $ mu_(a+1)-mu_a-mu_2>=mu_3-2mu_2=p(1-p)log(27 slash 16)>=eta^(a+1)log 2. $

  *The last case.* Let $j=a+1$. Unequal weights give at least $j+2$ atoms of $V$. Otherwise every maximal chain would visit the same $j+1$ values in order, forcing identical singleton weights. Every positive atom of either law has mass at least $eta^j$. For $0<u<eta^j$ the difference of the two sums of positive parts is therefore at least $u$. Integration gives loss at least $eta^j$.

  With equal weights the coset reveals the sum $S$ on $J$. Projection to $J$ is now injective on $U$, so $U$ is the graph of a linear map $D$ from the zero-sum space on $J$. Extend $D$ linearly to all words on $J$. The coset is specified by $S$ and $R=xi_(J^c)-D xi_J$. Given $xi_J$ and $R$ we recover all bits. The loss is therefore $H(xi_J | S)-H(xi_J | S,R)$. If the original map is zero we have the stated equality case.

  Otherwise choose $i,k in J$ with $D(e_i-e_k)!=0$. On the event $xi_J in {e_i,e_k}$ a coordinate of this last observation is, up to translation, $B'+c U'$ with $c!=0$, a fair bit $U'$ indexing the choice and an independent Bernoulli bit $B'$ of parameter $p$. If $abs(c)!=1$ the observation determines the choice. If $abs(c)=1$ the sole ambiguous outcome has probability $1/2$. The extra information is at least $(log 2)/2$ on this event. By the chain rule, splitting off its indicator first, the total loss is at least $2p(1-p)^(j-1)(log 2)/2>=eta^j log 2$.
]

== Counting all directions <all-directions>

#proof(of: [@shape-thm])[
  Put $Delta=eta^(r+1)log 2$. Choose $0<delta<1/4$, then an integer $K>=2$, then $k,gamma$ so that
  $ 2H(delta)+2r delta log 3<=Delta/8, quad 3^r (1-eta)^K<=delta/4, $
  $ k=r K, quad 3^r gamma<=delta/4, quad 2^k gamma r log 2<=Delta/16. $

  *A fixed space on few coordinates.* If the columns of $Y-X$ lie in a given zero-sum space $U$ of dimension $a<=r$ supported on at most $k$ rows, the number of choices is at most the product of the $N_U$ on the columns of $X$. Projection onto independent coordinates gives $N_U<=2^a$. Hence the pattern test and @entropy-lemma bound the logarithm of this product by
  $ n(mu_(a+1)+Delta/16), $
  with a saving of at least $n Delta$ outside the equality case for $a>=1$. We use the same estimate for rows.

  *Finding the two spaces.* Consider $D=Y-X$ of rank at most $r$. Each of its two spaces contains at most $3^r$ ternary vectors, by projection. Call a row or column short if it has at most $K$ nonzeros. Each particular long column forces a prescribed pattern on $K$ rows of $X$, so its multiplicity is at most $n((1-eta)^K+gamma)$. Thus at most $delta n/2$ columns are long. Likewise at most $delta n/2$ rows are long.

  Let $I$ be the indices of the long rows together with the supports of a basis for the span of the short columns, chosen among them. Define $J$ by transposing the rule. Both sizes are at most $delta n$ for large $n$. Every column outside $J$ is short and supported on $I$. Every row outside $I$ is short and supported on $J$. Thus $D[I^c,J^c]=0$.

  Let $a$ be the dimension spanned by the columns outside $J$ and $b$ that of the rows outside $I$. Then $a+b<=r$. Indeed projection of the column space onto $I^c$ has rank $b$, and its kernel contains those columns outside $J$. Both short spaces have polynomially many choices, since each has a basis of at most $r$ short ternary vectors. Thus each space uses at most $r K=k$ coordinates, though $I,J$ themselves can be larger.

  *Where the saving occurs.* If $a=r$, the short column space is the whole column space. The equality case of @entropy-lemma changes at most $h$ rows, giving a fiber. Every other such space has the stated saving. Transpose for $b=r$. If $a,b<r$, apply the product bounds separately to the two strips outside the corner $I times J$. Extending each product over all lines can only increase it. We have
  $ mu_(a+1)+mu_(b+1)<=mu-Delta $
  by the convexity calculation above for $r>=2$, and directly for $r=1$.

  The index sets cost at most $2n H(delta)+O(log n)$ in the logarithm. The corner has rank at most $r$. Recording independent rows and columns of it determines all entries via their invertible intersection. Including their positions costs at most $2r delta n log 3+O_r (log n)$. Together with the two pattern errors these costs leave a saving of at least $n Delta/2$ for large $n$.

  *Counting each neighbor once.* Two distinct fibers on the same side intersect in a filling on at most $h-1$ lines. If no lines are shared the intersection is just $X$. Otherwise its logarithmic size is at most $n(mu_(h-1)+Delta/16)$, and $mu_h-mu_(h-1)>=mu_2>=Delta$. Opposite sides intersect on at most $h^2$ cells. Summing over the polynomial number of pairs of fibers bounds the overcount. Together with the count outside all fibers this proves @structure, for example with $c=Delta/4$.
]

= Scores in a random table <scores>

For the rest of the paper we need probabilities for sets of lines. We give the comparison arguments, since fixing both margins removes some of the fluctuations and couples the two sides.

In this section and in the probability estimates below we allow *any fixed nonaffine function* $f$ on ${0,dots,h}$. Use the definitions of $mu,tau$ in the introduction and @score. The assertions about fibers and separation always use $f(t)=log binom(h,t)$.

== Removing a linear term <normalize>

Let $s=p(1-p)$. For a word $x$ of $h$ bits and weight $t$, put
#eq[$ beta=frac(Cov(f(B),B),h s), quad
      g(x)=frac(f(t)-mu-beta(t-h p),tau), quad
      W_I=sum_j g(X_(I j)). $] <residual>
Here $X_(I j)$ is the word at position $j$ on the lines of $I$. On $cal(T)$ we have $sum_j t_j=h d=n h p$. The linear term cancels and $S_I=n mu+tau W_I$ exactly. On tables without the prescribed line sums we always use the definition of $W_I$ in @residual.

Under independent bits, $g$ has mean zero, variance one and zero covariance with each bit, by symmetry. Its absolute value is at most $eta^(-h/2)$ since every word has probability at least $eta^h$. Expanding in products of the standardized bits $z_i=(x_i-p) slash sqrt(s)$ gives
$ g(x)=sum_(j=2)^h q_j sum_(A subset.eq [h], abs(A)=j) product_(i in A) z_i,
  quad sum_(j=2)^h binom(h,j)q_j^2=1. $
These products are orthonormal. Two such functions on sets meeting in $l$ positions have covariance
#eq[$ rho_l=sum_(j=2)^l binom(l,j)q_j^2<=frac(l(l-1),h(h-1)). $] <overlap>
The inequality follows by comparing the binomial coefficients at $l$ and $h$ for each $j>=2$. We will twice use
#eq[$ frac(2rho_l,1+rho_l)<=frac(l-1,h-1)<l/h quad (1<=l<h). $] <strict>
Indeed $h(h-1)+l(l-1)-2l(h-1)=(h-l)(h-l-1)>=0$. Two sets sharing one line already have zero covariance.

== Looking at a few lines <strips>

#lemma[
  Fix bounded numbers of rows and columns and condition on their common corner, assumed feasible. Let $Q$ fill the remaining segments of these lines independently, uniformly with their required weights. For any event $A$ of the segments and any fixed $D>0$,
  #eq[$ pr(A | "corner")=(1+o(1))Q(A)+O_D (n^(-D)). $] <relative>
  For large $n$ we also have $C^(-1) Q(A)<=pr(A | "corner")<=C Q(A)$. If we take only rows, up to $m=o(n)$ of them, this last bound holds with $e^(O(m^2))$ in place of $C$. Likewise for columns.
] <strip-lemma>

#proof[
  The density relative to $Q$ is proportional to the number of fillings of the remaining rectangle. After exposing $m$ lines in total, both dimensions and every margin differ from $n$ and $d$, respectively, by $O(m)$. We show that transferring one unit between two margins on the same side changes any positive count by a factor $1+O((m+1) slash n)$.

  *Two rows usually differ in many positions.* Fix two rows $i,j$ of the rectangle. When they disagree in $w<=2c n$ positions, the sets $A_1,A_0$ on which both have a one or both a zero each have size $Omega(n)$, for small $c$. In every other row $k$ count the zeros on $A_1$ and the ones on $A_0$, calling the counts $a_k,b_k$. By the margins $abs(a_k-b_k)<=w+O(m)$ and $sum a_k=Omega(n^2)$. The number of switches in rows $i,k$ moving a one in row $i$ from $A_1$ to $A_0$ is
  $ sum_k a_k b_k>=sum_k a_k^2-(w+O(m))sum_k a_k>=c_0 n^3 $
  by Cauchy–Schwarz, for some $c_0>0$ if $c$ is small. Each switch increases $w$ by two. Each target has at most $n(w+2)^2$ reverse choices. Choose $c$ so small that the reverse count divided by the forward count is at most $1/2$. Thus the number of tables at $w$ is at most half that at $w+2$ throughout this range. Iteration gives $pr(w<=c n)<=e^(-Omega(n))$ under the uniform law with those margins.

  *One transfer.* Fix all rows except $i,j$. If row $i$ takes $x$ ones on the $w$ discordant columns, its multiplicity is $binom(w,x)$ and $2x-w=O(m)$. Moving one unit from its sum to that of $j$ multiplies this by $x slash (w-x+1)=1+O((m+1) slash n)$ for $w>c n$. Sum over this range to get positivity and the lower estimate. Apply the reverse transfer to get the upper estimate. Transpose for columns.

  *Comparing two outcomes of $Q$.* The residual totals on each side are fixed, so $O(m n)$ transfers suffice, keeping every margin between its two endpoints. Thus all counts are positive and comparable within $e^(O(m^2))$.

  For bounded $m$, the histogram of each list of margins under $Q$ is within $O(sqrt(n)log n)$ per cell of its independent-bit prediction with failure smaller than every inverse power. Indeed first use independent bits and Hoeffding’s inequality, then condition on the bounded number of weights, at polynomial cost by Stirling’s formula. Sort each list for free. Between any two such outcomes only $O(sqrt(n)log n)$ transfers remain, as the number and range of values are bounded. The counts have ratio $1+o(1)$. Normalize, using the constant bound on the exceptional part, to obtain @relative.
]

In particular any fixed pattern test as in @shape fails with probability $e^(-Omega(n))$, by independent concentration, polynomial conditioning and a union bound. The maximum discrepancy in pattern counts on any bounded number of lines is $O(sqrt(n log n))$ with probability tending to one.

== The Gaussian comparison <normal>

#lemma[
  For a fixed number of indices, probabilities of joint upper tails of $W_I slash sqrt(n)$ at thresholds $O(sqrt(log n))$ are sandwiched by the corresponding centered Gaussian probabilities with thresholds shifted by $plus.minus n^(-1/2+o(1))$, up to factors $1+o(1)$ and additive errors $O_D (n^(-D))$ for any fixed $D$. Variances are one, covariances on each side are @overlap and opposite sides are independent in the Gaussian law. It also holds for any fixed number of linear combinations of these same scores with bounded coefficients.
] <normal-lemma>
#proof[
  Condition on the corner of the named lines. By @strip-lemma we may treat the remaining strips independently. Before imposing the weights each strip gives $n-O(1)$ independent trials of the full word on the named lines. If there are two strips pair their trials arbitrarily and fix the bounded number of leftover words. This leaves $n-O(1)$ independent joint words. The weight targets differ from their means by $O(1)$, so apply @cells. The zero word and singleton words give the integer coordinates needed there. Each score is orthogonal to every bit, so conditioning the Gaussian on the weights leaves the score covariances unchanged. The corner and leftover words contribute $O(1 slash sqrt(n))$ to the scaled scores. The common variance factor $1-O(1/n)$ changes the thresholds by less than this. All bounds are uniform in the corner.
]

We defer the calculation for word counts to @cells so we can also use it for a growing number of lines in @groups. The restriction to a fixed number of underlying scores matters. For instance, the common-neighbor counts for all pairs of rows sum to exactly $n binom(d,2)$, although any two different pairs have zero Gaussian covariance. For a fixed list of disjoint indices on each side the joint tail is the product of normal tails times $1+o(1)$. The threshold shifts give relative errors $o(1)$ by the normal tail estimate, and the product is at least an inverse power of $n$.

= The two largest scores <extremes>

There are many more sets of $h$ lines than there are rows. Are the highest scores distributed as if all these sets were independent? At the scale of the two largest scores, the answer is yes. Use either the rows alone or both sides. Write $m=1$ or $2$ accordingly and let $N=m binom(n,h)$. For large $n$ put
#eq[$ b=sqrt(2 log N)-frac(log log N+log(4pi),2sqrt(2 log N)), quad
 Z_I=b(W_I slash sqrt(n)-b). $] <scale>
Write $Z_((1))>=Z_((2))$ for the two largest values, counting ties.

#theorem[
  For any fixed nonaffine $f$, as $n arrow.r infinity$,
  $ pr(Z_((1))<=x) &arrow.r exp(-e^(-x)) &&(x in bb(R)),\
    pr(Z_((1))-Z_((2))>y) &arrow.r e^(-y) &&(y>=0). $
] <gumbel>

The obstacle is that overlapping high scores can occur in groups. Instead of estimating every possible group, count high indices with no high neighbor. We only need to estimate a disjoint tuple together with _one_ additional index.

== Isolating the high scores <isolate>

#proof(of: [@gumbel])[
  Fix a lower level $x$. Call an index high if $Z_I>x$. Two *distinct* indices overlap if they lie on the same side and share a line. For an ordered tuple of $k$ distinct indices without overlaps and fixed $x_i>=x$, @normal-lemma gives
  #eq[$ pr(Z_(I_i)>x_i " for every " i)
    =(1+o(1))N^(-k) exp(-sum_i x_i), $] <tuple>
  since the standard normal tail $gausstail(b+x_i slash b)$ is asymptotic to $e^(-x_i) slash N$.

  *An extra index.* We claim that the expected number of such high tuples accompanied by one further, distinct high index overlapping the tuple tends to zero. Let $l_i$ count its shared lines with tuple member $i$, zero on the opposite side. Put $j=sum_i l_i>=1$ and $c_i=rho_(l_i)$. There are $O(n^(h(k+1)-j))$ choices. The Gaussian for the tuple has identity covariance, and the extra variable has correlations $c_i$ with it.

  Put $u=b+x slash b-n^(-1/2+o(1))$ using the lower threshold in @normal-lemma and $t=1 slash (1+max_i c_i)$. Apply exponential Markov to the Gaussian vector at common threshold $u$, with coefficients $u(1-t c_i)$ on the tuple and $u t$ on the extra variable. All coefficients are nonnegative. The bound is
  $ exp(-frac(u^2,2) (k+1-(1-t)^2-sum_i (2t c_i-t^2 c_i^2))). $
  At a largest $c_i$, its loss plus $(1-t)^2$ is $2c_i slash (1+c_i)$. Each other loss is bounded by that same expression with its own $c_i$, since $t<=1 slash (1+c_i)$. The total loss is strictly below $j/h$ by @strict, uniformly since $l_i<h$. As $u^2 slash 2=h log n+O(log log n)$, multiplying the probability by the count proves the claim. Choose $D>h(k+1)$ for the additive error.

  *From isolated counts to the gap.* Count only high indices with no other high index overlapping them. For disjoint intervals above $x$, the joint factorial moments of these counts come from tuples without overlaps. Removing their isolation condition costs $o(1)$ by the extra-index estimate. There are $(1+o(1))N^k$ such ordered tuples before imposing levels. Thus by @tuple and subtraction at interval endpoints the limiting factorial moments are those of independent Poisson counts with means given by integrating $e^(-z) dif z$. These moments determine their law. For $k=1$ the extra-index estimate also says that, with probability tending to one, the isolated counts include every high index.

  Hence the two largest values converge jointly to the two largest points of that Poisson process. One can first count above $x$, then send $x$ to $-infinity$, as the limiting chance of seeing fewer than two points tends to zero. The probability of no point above $x$ is $exp(-e^(-x))$. Under $y=e^(-z)$ the process has rate one on the positive half-line. Its first two points are $E_1,E_1+E_2$ for independent exponentials of mean one. Their log ratio $log((E_1+E_2) slash E_1)$ has tail $e^(-x)$ for $x>=0$.
]

== How much does one filling family cover? <mass>

Return to the log-binomial score and both sides. Write $S_*=max_I S_I$, $F_*=max_I F_I$, and put
$ C_n=frac(sqrt(h),(2pi n s)^(r slash 2)), quad a_n=tau sqrt(n) slash b. $

#block(breakable: false)[
#corollary[
  With probability tending to one the same unique index maximizes score and size. We have
  #eq[$ abs(cal(B)_r (X))=(1+o_pr (1)) C_n e^(S_*), quad
      frac(1,a_n)log frac(F_*,abs(cal(B)_r (X))-F_*) arrow.r^"law" op("Exp")(1). $] <volume>
  The logarithm of the ball size, centered at $n mu+tau sqrt(n) b+log C_n$ and divided by $a_n$, converges to the Gumbel law of @gumbel.
] <typical>
]
#proof[
  *From the first two scores.* By @gumbel the two largest scores $S_((1)),S_((2))$ are both $n mu+o_pr (n)$. Their gap exceeds any fixed multiple of $log n$ with high probability since $a_n slash log n arrow.r infinity$. There are just $N$ indices. Thus @balance and @structure give, with high probability,
  $ log abs(cal(B)_r (X))=S_((1))+O(log n), quad
    log(abs(cal(B)_r (X))-F_*)=S_((2))+O(log n). $
  Indeed the error in @structure is negligible even compared to the second fiber. The largest score wins uniquely in size. This proves both distributional claims and the first part of @main. Use $+infinity$ for the log ratio if the remainder is zero.

  *The multiplicative constant.* In one fiber write $V=sum_j t_j (h-t_j) slash (h(h-1))$. Whenever at least a fixed positive fraction of the $t_j$ equal one,
  $ F_I=e^(S_I) frac(sqrt(h),(2pi V)^(r slash 2))(1+O(1/n)). $

  Indeed in the independent splitting of @filling-size the first $r$ line sums have covariance $V(I_r-bold(1)bold(1)^top slash h)$, of determinant $V^r slash h$. Use Fourier inversion at their mean. On $[-pi,pi]^r$ the singleton columns alone bound the modulus of the product by $e^(-c n norm(y)^2)$, since $abs(1+sum_j e^(upright(i) y_j)) slash h$ has a quadratic drop at zero and is less than one elsewhere.

  For $norm(y)<=n^(-2 slash 5)$ expand the logarithm of the centered product. The quadratic term gives the indicated Gaussian. The cubic term is imaginary of size $O(n norm(y)^3)$ and the remainder $O(n norm(y)^4)$. Taking real parts leaves relative integrated error $O(1/n)$ by the Gaussian moments of $n norm(y)^4+n^2 norm(y)^6$. The omitted region costs $e^(-Omega(n^(1 slash 5)))$.

  By @strips the singleton condition and $V=n s+O(L)$ hold simultaneously for all indices with high probability, since $E[B(h-B)]=h(h-1)s$. Thus $F_I=(1+o(1))C_n e^(S_I)$ uniformly there. The other fibers together are negligible compared to the winner, giving @volume.
]

*Choosing the lines after seeing the table matters.* For one index $I$ fixed in advance, @normal-lemma and @balance give $log F_I=n mu+O_pr (sqrt(n))$. Thus even though it gives the right leading exponent,
$ log frac(abs(cal(B)_r (X)),F_I (X))=tau sqrt(2h) L+o_pr (L). $
At $h=3$ we have $f(t)=(t-binom(t,2)) log 3$. After removing the linear part, only the three centered pair products remain, giving $tau=sqrt(3)p(1-p)log 3$. The fraction from any prescribed triple tends to zero.

= Keeping a separated family <packing>

Let $beta_m$ denote the largest fraction of $cal(T)$ identifiable after the erasure of *any* $h$ rows ($m=1$), or of *any* $h$ rows or *any* $h$ columns ($m=2$). The erased positions are given. Thus $alpha_r<=beta_2<=beta_1$.

*Why the coefficient changes.* Consider keeping only tables with $W_I<=sqrt(n)u$ at every allowed index. We expect about $N gausstail(u)$ exceedances. If avoiding them costs this much in the logarithm, we should add this to the log number of tables discarded per choice on the pattern test. The prediction is
$ n mu+tau sqrt(n)u+N gausstail(u). $
Its positive minimizer satisfies $N e^(-u^2 slash 2) slash sqrt(2pi)=tau sqrt(n)$, hence $u^2=(2h-1)log n+O(1)$. At a typical maximum, $N gausstail(u)$ is of order one and $u^2$ starts with $2h log n$. We prove the prediction by a greedy construction and an upper bound using disjoint fibers.

Write
#eq[$ u_0=sqrt((2h-1)log n), quad b_0=sqrt(n) slash u_0, quad
 c_m=frac(m,h!sqrt(2pi)). $] <critical>

#theorem[
  For $m=1,2$,
  #eq[$ -log beta_m=n mu+tau sqrt(n) u_0+
     tau b_0 (1+log(c_m slash tau))+o(b_0). $] <pack>
  The same formula holds for $-log alpha_r$ with $m=2$.
] <pack-thm>

Thus the cost of allowing the second orientation is
$ log(beta_1 slash beta_2)=tau b_0 log 2+o(b_0). $
Requiring separation for every change of rank at most $r$ costs only $o(b_0)$ more in the logarithm. This latter estimate still permits a ratio growing to infinity.

== How rare is a small maximum? <avoid>

For bounded real $x$ put
#eq[$ u=u_0+x slash u_0, quad T(x)=sqrt(n) u, quad
 Lambda=binom(n,h) gausstail(u)=(1+o(1))frac(b_0 e^(-x),h!sqrt(2pi)). $] <level>
The last equivalence uses the normal tail estimate. By @normal-lemma the expected number of exceedances on one side is $(1+o(1))Lambda$.

#theorem[
  For any fixed nonaffine $f$, use the normalized scores @residual on the $m$ sides. Uniformly for $x$ in a fixed compact interval,
  #eq[$ pr(W_I<=T(x) " for every " I)=exp(-(m+o(1))Lambda). $] <cost>
  The upper bound also holds on omitting every test meeting one specified $h$-set on one side. For $m=2$ we may in addition raise the other threshold by $O(1)$ in $W$ units. For $m=1$ the upper bound, including the omission, also holds for $-ceil(2log log n)<=x<=0$.
] <avoid-thm>

Why do we allow omissions and shifts? In the greedy construction a fiber is a set of neighbors to discard. In the converse in @charge we assign a whole fiber to each kept table, including fillings that might themselves be ineligible. Such fillings preserve all tests disjoint from the refilled lines and change tests on the other side by only a bounded amount. These are the two permissions in @avoid-thm. The factor $m$ in @cost requires proof. Two sets of tests involving disjoint collections of row indices can be separated by conditioning. The row and column tests use the very same cells. There is a second difficulty. At the typical maximum in @extremes there are order one expected exceedances. Here there are order $sqrt(n slash log n)$ for bounded $x$. The chance of none is smaller than any inverse power of $n$, so the additive errors of @normal-lemma would hide it. We prove @avoid-thm in the next three sections. First we show how this probability determines packing.

== Paying for all the discarded tables <charge>

#proof(of: [@pack-thm assuming @avoid-thm])[
  *Construction.* Restrict to tables with $W_I<=T(x)$ for all specified indices and passing the pattern test in @shape-thm. Failure of the pattern test costs at most $e^(-Omega(n))$ by @strips. So the fraction remaining is $exp(-(m+o(1))Lambda)$.

  Keep a table and discard every table in its specified fibers. For $alpha_r$ discard its whole ball. Repeat until none remain. By @balance and @structure each step removes at most
  $ m binom(n,h) exp(n mu+tau T(x))+e^((mu-c)n) $
  tables. For the fraction constructed, the negative logarithm is therefore at most
  #eq[$ n mu+tau sqrt(n)u_0+b_0 (tau x+c_m e^(-x)+o(1)). $] <objective>

  *Converse on one interval.* Consider any admissible family for $beta_m$. For each member choose a maximizing index $I$ among the allowed indices. Group together those for which
  $ T(x)<=max_J W_J<T(x+delta), quad delta=1 slash log n. $
  For fixed $I$ their fibers are disjoint. Each has size at least $c_h n^(-r slash 2)exp(n mu+tau T(x))$ by @balance. Every filling preserves the scores on disjoint sets of lines on the same side. On the opposite side it changes at most $h$ terms in each score, hence changes $W_J$ by at most $2h norm(g)_infinity$.

  By the upper bound of @avoid-thm at $x+delta$, the union of those fibers has relative size at most $exp(-(m-o(1))Lambda)$, since $e^(-delta)=1+o(1)$. Divide by the minimum fiber size and sum over the polynomial number of possible $I$. This yields @objective as a lower bound on the negative logarithm of the fraction in this interval.

  *Outside bounded intervals.* Choose a large integer $M$. Above $T(M)$ use just the minimum fiber size. This gives a cost of at least $n mu+tau sqrt(n)u_0+b_0 (tau M-o(1))$. Below $T(-M)$ take unit intervals $[-j-1,-j)$ on the $x$ scale up to $J_*=ceil(2log log n)$. The same argument, using only the side of the maximizing index, gives at least
  $ n mu+tau sqrt(n)u_0+b_0 (c_1 e^j slash 2-tau(j+1)) $
  for each such interval and all large $n$. Here the normal tail estimate in @level is still uniform since $J_*^2 slash u_0^2=o(1)$. Below $T(-J_*)$, use $max_I W_I>=-O(1)$ by @filling-size. The remaining tests cost $Omega(b_0 (log n)^2)$, more than the whole $tau sqrt(n)u_0$ term.

  *The minimum.* Adding the intervals costs $o(b_0)$ in the logarithm. Since $tau$ stays bounded above and away from zero, for $M$ large enough the outer costs exceed the minimum in @objective. The minimum of $tau x+c_m e^(-x)$ occurs at $x=log(c_m slash tau)$ and equals $tau(1+log(c_m slash tau))$. This proves @pack and completes @main subject to @avoid-thm.
]

= Making groups of rows independent <groups>

We now prove @avoid-thm. Throughout the next three sections $f$ may be any of the functions allowed there. We start on the row side. Everything in this section and the next works with the roles of rows and columns exchanged.

== Which quantities are fixed? <environment>

Set $K=ceil((log n)^(2 slash 3))$. Two properties matter. The variance error $O(K^(-2))$ in @group-normal is $o(1 slash log n)$ and $K Lambda slash L=o(1)$ for bounded $x$ in @lower-both. We may set aside a prescribed set $J$ of $o(b_0)$ rows. Partition the others into groups of size $K$ or $K+1$. Fix all rows in $J$ and the total in each column of each group. Call these data the _environment_. Under this conditioning the group fillings are independent. Each group is uniform with the given column totals and every row sum $d$.

The indices in this section are all $h$-sets of rows outside $J$, including sets meeting one group several times. The _profile_ of $I$ is the number of its rows in each group. Write
#eq[$ M_I=op("average")_(I' " of the same profile") W_(I'). $] <profile>
Permutations within the groups show that $M_I$ is the conditional expectation of $W_I$. It is determined by the environment, since in each column this average uses just the group totals. It is also the mean if we first split every column independently and uniformly within each group, before imposing the row sums.

*Two conditions.* Put $H_*=max_I abs(M_I)$. Say the environment passes the frequency test if, in any choice of at most $2h$ groups, every tuple of column totals has frequency within $n^(-1 slash 8)$ of the product of the corresponding binomial probabilities.

#lemma[
  The frequency test fails with probability at most $exp(-n^(3 slash 4-o(1)))$. For every fixed $epsilon>0$, $pr(H_*>epsilon L)=o(1)$.
] <environment-prob>

#proof[
  A choice of at most $2h$ groups uses $O_h (K)$ rows. By @strip-lemma, passing from independent bits to the regular law costs a factor at most $e^(O(K log n+K^2))$ for an upper bound, including conditioning on the row sums. Apply Hoeffding’s inequality to each frequency and sum over at most $n^(2h)(K+2)^(2h)$ tests.

  For the second claim choose a fixed integer $a>2(h+1) slash epsilon^2$. Eventually $K>=a h$, so each profile admits $a$ disjoint indices. Average their mean score over permutations within groups. It gives $M_I$. Thus $H_*>epsilon L$ requires some tuple of that kind with $abs(a^(-1)sum_(j=1)^a W_(I_j))>epsilon L$. There are at most $n^h (h(K+1))^(h a)=n^(h+o(1))$ such tuples. By @normal-lemma the Gaussian variance of the average after dividing by $sqrt(n)$ is $1/a$ by disjointness. The two tails cost $n^(-a epsilon^2 slash 2+o(1))$ in total per tuple, proving the claim.
]

The different error sizes will matter. We can afford to discard every frequency failure. We use the bound on $H_*$ only when a set of probability tending to one is enough.

== Variances given the group totals <group-normal>

#lemma[
  In every environment passing the frequency test, the comparison of @normal-lemma applies to any one or two variables $(W_I-M_I) slash sqrt(n)$ with Gaussian covariance entries differing from @overlap by $o(1 slash log n)$.
] <conditional>

#proof[
  Split the columns independently before imposing the row weights. The trials are grouped by the tuple of totals in the participating groups. The outcomes are binary words of length $O_h (K)$, with uniform splits given each tuple. Each word has probability at least $eta^(O_h (K))=n^(-o(1))$ in the original independent-bit model. Each tuple of totals has probability at least $eta^(2h(K+1))$. The frequency tolerance is a relative $o(1)$ even there, so uniform splitting leaves at least $n^(1-o(1))$ expected occurrences of each word.

  Impose the sums of all but the last row of each participating group, each at its mean. The last sum follows. We can apply @cells. In the class having a single one in a given group and no ones in the others, use the singleton on the last row as reference. The other singleton words then change the retained sums by separate coordinate units.

  It remains to compute the Gaussian covariance. On one independent Bernoulli column let $T$ be the tuple of group totals, write $g_I$ for $g$ on the chosen rows, and let $psi_I=E(g_I | T)$. As in @profile this is a profile average. Therefore
  $ Var(psi_I)=E_(I',I'')rho_(abs(I' inter I''))=O_h (K^(-2)) $
  for independent uniform indices with this profile. Indeed the covariance vanishes for fewer than two shared rows. Two specified rows of $I'$ both occur in $I''$ with probability $O_h (K^(-2))$.

  At exact product binomial proportions, the covariance per position before imposing the row weights is
  $ E Cov(g_I,g_(I') | T)=rho_(abs(I inter I'))-Cov(psi_I,psi_(I')). $
  The last term is $O_h (K^(-2))$. The corresponding covariance of a score with any row bit is zero. Indeed $g_I$ is orthogonal to the bit and to its mean given $T$, a linear combination of bits. The retained bits of a group of size $k$ have covariance block $s(I_(k-1)-bold(1)bold(1)^top slash k)$ after averaging the within-class covariances. Different groups have zero cross covariance.

  The actual proportions perturb these matrices in operator norm by $n^(-1 slash 8+o(1))$ since entries per trial are bounded and there are $n^(o(1))$ cells and coordinates. The smallest eigenvalue of the unperturbed bit block is at least $s slash (K+1)$. Taking the Schur complement to condition the Gaussian on the weights therefore leaves an error $O_h (K^(-2))+n^(-1 slash 8+o(1))=o(1 slash log n)$, as claimed.
]

This error changes a univariate tail at distance $O(sqrt(log n))$ by a relative $o(1)$. We will need only exponent estimates for pairs.

= Keeping all scores low on one side <one-side>

In this section we prove the upper bound of @cost for rows. We allow a change of law that will later let us impose column restrictions as well. All statements in this section are conditional on one row environment. Call two row indices neighbors if they use at least one common *group*, even if they share no row. Include each index in its own neighborhood $Gamma(i)$. We use lower-case $i$ to index events.

== A local probability estimate <local>

Write $P$ for the conditional product law of the groups. A second law $P_*$ on their fillings will be called admissible here if it has full support and the following property. After fixing all but at most $2h$ groups, any event of those free groups of original probability $p'$ has probability
#eq[$ (1+o(1))p'+O_D (n^(-D)) $] <local-property>
under $P_*$, for every fixed $D$, uniformly in the fixed data. In particular $P$ itself is admissible.

Let $A_i$ depend only on the groups of its index. Use at most $n^h$ such events with $p_i=P(A_i)>=n^(-O(1))$. Put
$ U=sum_i p_i, quad q=max_i sum_(j in Gamma(i)) p_j, quad
 V=sum_({i,j} " distinct neighbors") P(A_i inter A_j). $

#lemma[
  If $q=o(1)$, then
  #eq[$ exp(-(1+o(1))U)<=P_* ("none")<=exp(-(1-o(1))U+2V+o(1)). $] <absence>
] <local-absence>
#proof[
  We include the argument because $P_*$ need not have independent groups. For related bounds with a dependency graph see Janson #cited("Jan").

  Given absence on any subfamily missing $i$, the conditional probability of $A_i$ is at most $2p_i$. Prove this by induction on the size of the subfamily. First exclude its nonneighbors of $i$. The probability of $A_i$ remains $(1+o(1))p_i$, by fixing all groups outside $i$ and applying @local-property. If any neighbors remain, the chance of avoiding them all given these exclusions is at least $1-2q$ by induction and the union bound. This proves the step and even gives $(1+o(1))p_i$ as upper bound. All conditioning events stay positive. Multiplying the consecutive absence bounds gives the lower bound in @absence.

  Conversely, after excluding the nonneighbors, subtract the joint probabilities of $A_i$ with each remaining neighbor $A_j$ before dividing by the chance of the remaining exclusions, which is at most one. For each pair first exclude the events disjoint in groups from both $i,j$. By @local-property the joint probability is now at most
  $ (1+o(1))P(A_i inter A_j)+O_D (n^(-D)). $
  The rest of the nonneighbors of $i$ meet $j$ and excluding them costs a factor at most $1 slash (1-2q)$. Multiplication along any ordering gives the upper bound, since each pair enters once. Take $D>2h+1$.
]

== A uniform upper bound even for unusual means <upper-row>

Suppose the frequency test holds. Take $T=T(x)$ and $u$ as in @level, including the extended negative range of @avoid-thm. We allow $o(b_0)$ prescribed rows set aside as in @environment. Then
#eq[$ P_* (W_I<=T " for every remaining row index ")<=exp(-(1-o(1))Lambda). $] <one-bound>
In particular we do not require the means $M_I$ to be typical in this bound.

#proof[
  We may assume some filling meets the constraint. Thus $M_I<=T$ for every $I$, by the profile average. Set $z_I=u M_I slash sqrt(n)<=u^2$. The mean of $z_I$ over indices is $o(1)$. Indeed the mean of $M_I$ is the mean of $W_I$. In each column, sampling $h$ rows outside $J$ without replacement changes the mean of $g$ from zero by $O((1+abs(J)) slash n)$, by comparison with uniform sampling with replacement from all rows.

  *Choosing the events.* We need enough total probability while keeping individual events rare. The bound $e^z>=1+z$ lets us cap large positive shifts without losing the required total. For $z_I> -1$ use the event
  $ W_I-M_I>sqrt(n)(u-y_I slash u), quad y_I=min(z_I,log(1+u^2)). $
  This implies $W_I>T$. By @conditional and $abs(y_I)=O(log log n)$, its probability under $P$ is $(1+o(1))gausstail(u)e^(y_I)$ uniformly. We have $e^(y_I)>=1+z_I$ even at the cap. The discarded indices have $1+z_I<=0$. Summing gives $U>=(1-o(1))Lambda$.

  *Checking pairs.* Put $lambda=u^2 slash (2log n)=h-1/2+o(1)$. Each selected event has probability $n^(-lambda+o(1))$ and at most $O_h (K n^(h-1))$ neighbors. Thus $q=o(1)$. Distinct neighbors sharing $l>=1$ rows contribute at most
  $ n^(2h-l-2lambda slash (1+rho_l)+o(1)) $
  to $V$, by applying @conditional to the joint upper tail and bounding the Gaussian tail of the sum. This is $o(Lambda)$, since $Lambda=n^(h-lambda+o(1))$ and @strict gives
  $ h-l-lambda frac(1-rho_l,1+rho_l)<=(h-l)(1-lambda slash (h-1)). $
  For neighbors sharing no row, the count is $O_h (K n^(2h-1))$ and the joint probability at most $n^(-2lambda+o(1))$, again sufficient. Now use @absence.
]

Taking $P_*=P$ and integrating proves the one-sided upper bound. The exceptional probability in @environment-prob is negligible compared with $e^(-2Lambda)$ even at the lowest thresholds in the theorem.

== The matching one-sided lower bound <lower-row>

Take bounded $x$ with no omitted rows. Fix a sufficiently small $epsilon>0$. On the frequency test and $H_*<=2epsilon L$, every event $W_I>T$ has conditional probability between $n^(-O(1))$ and $n^(-h+1/2+1 slash 100)$, by @conditional. Thus $q=o(1)$. The sum $U$ of the conditional probabilities has unconditional mean $(1+o(1))Lambda$ by @normal-lemma. Restrict to these environments, of probability tending to one by @environment-prob, and apply the lower bound of @absence with $P_*=P$. Jensen’s inequality gives at least $exp(-(1+o(1))Lambda)$ after integration. This completes @avoid-thm for $m=1$.

= Enforcing both orientations <two-sides>

To impose the column constraints, it is tempting to condition on all of them and repeat the row proof. But this need not leave a law that satisfies @local-property. Instead we give a table a weight between zero and one. It equals one when all column scores are low and penalizes large collections of disjoint high scores. We show first that this weight barely changes local row probabilities.

Throughout this section $x$ is bounded, $T=T(x)$, $R=n^(3 slash 8)$ and $w=(log n)^2$. In particular $R=o(b_0)$ and $Lambda$ is of order $b_0$. The target in both directions is $exp(-(2+o(1))Lambda)$.

+ *Upper bound.* Start the column penalty at the allowed threshold. Every successful table keeps full weight. The mean weight costs at least $(1-o(1))Lambda$ in the negative logarithm and the row tests still cost at least that much under this weighting.
+ *Lower bound.* Start both penalties earlier, at $T-R$, so that any exceedance above $T$ costs the full $w$ if included in the collection, before capping. We bound the total mass from below, then show that a negligible fraction of it has any violation.

Subscripts $"r","c"$ distinguish rows and columns. Multiplying a probability law by a positive weight and normalizing will be called tilting.

== A sufficient condition for a tilt <tilt>

Fix a row environment and all but at most $2h$ row groups. As in @environment first draw the free entries independently by column, with the given group totals, then condition on the free row sums. Before conditioning we have $n$ independent draws. Conditioning costs at most $(n+1)^(2h(K+1))$, by balancing as in @filling-size in each group.

#lemma[
  Let $D$ be a function of the draws. Let $d_j$ be its decrease on replacing just draw $j$ so as to minimize $D$, with the original choice allowed. If uniformly
  #eq[$ sum_j d_j^2<=V<=n^(-1 slash 4+o(1)), $] <changes>
  then tilting the row law by $e^(-D)$ is admissible in @local. We can also multiply by any positive factor with ratio of maximum to minimum $1+o(1)$ across the free fillings.
] <tilt-lemma>

#proof[
  Work first on the independent draws. For $abs(t)<=n^(1 slash 10)$ put $Y=e^(t D slash 2)$ and $Y_j=e^(t(D-d_j) slash 2)$. The latter does not depend on draw $j$. With $Var_j$ denoting variance in that draw alone,
  $ Var Y<=sum_j E Var_j Y<=sum_j E (Y-Y_j)^2<=C t^2 V E Y^2, $
  since $abs(t)max_j d_j=o(1)$. The first inequality follows by conditioning on one draw at a time and using Jensen’s inequality for the variances of conditional means.

  Thus $A(t)=log E e^(t D)$ satisfies $A(t)<=2 A(t slash 2)+2 C t^2 V$. Iterating to zero gives $A(t)<=t E D+4 C t^2 V$ for either sign. Markov’s inequality at $t=plus.minus n^(1 slash 10)$ gives
  $ pr(abs(D-E D)>n^(-1 slash 20))<=e^(-Omega(n^(1 slash 20))). $
  By Cauchy–Schwarz and the bound at $t=-2$, the mass of the same exceptional set weighted by $e^(-(D-E D))$ satisfies the same estimate. Both errors remain smaller than any inverse power after imposing the free row sums. Elsewhere this weight is $1+o(1)$ uniformly. Normalizing proves @local-property, including the extra factor.
]

== A penalty for many high scores <penalty>

Define $[z]_0^1=min(1,max(0,z))$ and $phi_a (v)=([(v-a) slash R]_0^1)^2$. On side $s$ put
#eq[$ D_s (a)=min(10Lambda, w max_(cal(P)) sum_(I in cal(P)) phi_a (W_I)), quad
 Q_s (a)=e^(-D_s (a)), $] <weight>
where $cal(P)$ ranges over collections of disjoint sets of $h$ lines on that side, including the empty collection. Disjointness refers to the actual lines, even if their groups overlap.

#lemma[
  For any $a$, tilting the row law by $Q_"c" (a)$ is admissible. The transposed statement holds.
] <disjoint-tilt>
#proof[
  Replacing column draw $j$ changes $W_I$ only on column sets containing $j$, by at most $C K$. Use one maximizing collection in @weight before any replacement. The same collection gives a lower bound on the new maximum. If $j$ is unused then $d_j=0$. Otherwise, for its unique member $I$ containing $j$,
  $ d_j<=2w(C K slash R) sqrt(phi_a (W_I)), $
  because $sqrt(phi_a)$ has Lipschitz constant $1 slash R$. If any decrease is possible, the old value before the cap was at most $10Lambda+2w C K slash R$. Summing over the chosen collection gives
  $ sum_j d_j^2<=4h w(C K slash R)^2 (10Lambda+2w C K slash R)<=n^(-1 slash 4+o(1)). $
  Apply @tilt-lemma.
]

== The upper bound in @cost <upper-both>

Allow the column threshold to increase to $a=T+C$ for any fixed $C>=0$. We have
$ E Q_"c" (a)<=e^(-(1-o(1))Lambda). $
Indeed the capped part costs at most $e^(-10Lambda)$. Otherwise take a maximal disjoint collection of column sets with scores $W_I>a+R$. There are at most $10Lambda slash w$ of them. Their union meets every such set and uses $O(Lambda slash w)=o(b_0)$ columns. There are at most $exp(O(Lambda log n slash w))=e^(o(Lambda))$ choices of the union. Apply @one-bound on the remaining columns. Shifting $T$ by $C+R=o(b_0)$ preserves the tail equivalent in @level.

When all column tests pass, $Q_"c" (a)=1$. Condition on the row environment with the permitted omissions. On frequency success apply @one-bound to the row tests under the tilt by $Q_"c" (a)$, using @disjoint-tilt. Undo the normalization and average. The total probability is at most
$ e^(-(1-o(1))Lambda) E Q_"c" (a)+exp(-n^(3 slash 4-o(1)))<=e^(-(2-o(1))Lambda). $

== The lower bound in @cost <lower-both>

Now omit no lines. Put $a=T-R$ and abbreviate $Q_s=Q_s (a)$. A score is _active_ if $W_I>a$. It is a _violation_ if $W_I>T$. We will retain mass at least $e^(-(2+o(1))Lambda)$ after weighting both sides and show that an $o(1)$ fraction of it has any violation.

*1. In one environment, under an admissible tilt.* Write $p_i$ for the conditional probability of activity under the original law. Assume the individual bounds in @lower-row, so $q=o(1)$ and $U=sum_i p_i$. Since $Q_s=1$ when no score is active, @absence gives
#eq[$ E_* Q_s>=e^(-(1+o(1))U). $] <weight-lower>
We also need the fraction of this mass on violations to be small.

For a family $A$ of indices on side $s$, let $q_A$ be its weight @weight *without* the cap, restricting the maximum to $A$, and let $Z_A=E_* q_A$. For $i in A$,
$ Z_A>=Z_(A without {i})-(1+o(1))p_i Z_(A without Gamma(i)). $
Indeed the loss on adding $i$ vanishes unless $i$ is active. It is bounded by $q_(A without Gamma(i))$, a function only of groups outside $i$. Condition on these groups and use @local-property. By induction
$ Z_A >= (1-2p_i) Z_(A without {i}). $
To check the step, add the other neighbors of $i$ one at a time to $A without Gamma(i)$. The induction hypothesis gives $Z_(A without {i})>=(1-2q)Z_(A without Gamma(i))$, as required.

On a violation at $i$ one may append $i$ to any disjoint collection on $A without Gamma(i)$, so $q_A<=e^(-w)q_(A without Gamma(i))$. Using the same conditioning and the ratios just proved,
$ E_* [bold(1)[W_i>T] q_A]<=2e^(-w)p_i Z_A. $
Take all indices, sum over $i$ and restore the cap once. Since $n^h e^(-w)=o(1)$,
#eq[$ E_* [bold(1)["a violation on " s] Q_s]<=o(1) E_* Q_s+e^(-10Lambda). $] <remove>

*2. Replacing the weight by a function of the environment.* We need @weight-lower to survive a second averaging in the other orientation. The exceptional means in @environment-prob have probability $o(1)$, which could dwarf our target. A factor $G_s$ suppresses these environments. A function $J_s$ will replace the conditional lower bound and itself give an admissible tilt on the other side.

Let $H_s$ be $H_*$ on side $s$. Use
$ G_s=exp(-10Lambda [H_s slash (epsilon L)-1]_0^1) $
for a small fixed $epsilon>0$. This equals one for $H_s<=epsilon L$ and is $e^(-10Lambda)$ for $H_s>=2epsilon L$. Across fillings of at most $2h$ groups on the opposite side each profile average in @profile changes by $O(K)$, since each score changes in $O(K)$ terms. Thus the ratio for $G_s$ is $exp(O(K Lambda slash L))=1+o(1)$.

Call the environment good if $H_s<=2epsilon L$ and the frequency test holds. Define on all tables
$ hat(p)_I=gausstail((a-tilde(M)_I) slash sqrt(n)), quad
 hat(U)_s=sum_I hat(p)_I, $
where $tilde(M)_I$ clips the profile average to $[-2epsilon L,2epsilon L]$. Choose $epsilon$ so small that, for $zeta=1 slash 100$,
$ n^(-O(1))<=hat(p)_I<=n^(-h+1/2+zeta) $
everywhere, with slack in the exponent. On good environments @conditional gives $p_I=(1+o(1))hat(p)_I$ uniformly. Thus @weight-lower yields $E_* Q_s>=J_s=exp(-c_n hat(U)_s)$ there, for a deterministic $c_n=1+o(1)$ slightly above one.

Crucially $J_s$ itself gives an admissible tilt on the opposite side. For example, free at most $2h$ row groups and take $s$ to be columns. Changing column draw $j$ affects at most $O(K n^(h-1))$ labels through profiles using the column group of $j$. Each mean changes by $O(K)$. On the clipped interval the derivative of the normal tail with respect to the mean is bounded by $O(n^(-h+1/2+zeta)sqrt(log n slash n))$ by the normal density to tail ratio. Thus a draw changes $c_n hat(U)_s$ by at most $n^(-1+zeta+o(1))$. This verifies @changes even off the good environments, uniformly for $1<=c_n<=2$.

#block(breakable: false)[
*3. Using the two replacements.* Write $B_s=G_s Q_s$, $C_s=G_s J_s$, and let $V_s$ mean there is a violation on side $s$. For the opposite side $t$, take $F=B_t$ or $F=C_t$. The two estimates we need are
$ E[F B_s]&>=E[F C_s]-Delta, \
 E[F B_s bold(1)_(V_s)]&<=o(1)E[F B_s]+2Delta, quad
 Delta=e^(-10Lambda)+exp(-n^(3 slash 4-o(1))). $
]

Indeed condition on side $s$’s environment and tilt by $F$. In a good environment multiply $E_* Q_s>=J_s$ and @remove by $G_s$ times the conditional mean of $F$. This undoes the normalization. On the remaining environments either $G_s=e^(-10Lambda)$ or the frequency test fails. Integrate under the original law. All factors are at most one, and the cap error in @remove is at most $e^(-10Lambda)$.

Apply the first estimate to columns with $F=B_"r"$ and then to rows with $F=C_"c"$. This gives
$ Z=E[B_"r" B_"c"]>=E[B_"r" C_"c"]-Delta>=E[C_"r" C_"c"]-2Delta. $
With probability tending to one both frequency tests pass and both $H_s<=epsilon L$. On this set $A$, both $G_s$ equal one and
$ E[bold(1)_A (hat(U)_"r"+hat(U)_"c")]<=(1+o(1)) E[U_"r"+U_"c"]=(2+o(1))Lambda $
by @normal-lemma since $R=o(b_0)$. Jensen’s inequality conditional on $A$ gives $Z>=e^(-(2+o(1))Lambda)$. Finally take $F=B_t$ in the second estimate for each $s$. Together the violations carry at most $o(Z)+4Delta=o(Z)$. Thus the probability of no violations is at least $(1-o(1))Z$, completing @avoid-thm.

= Examples and limits <uses>

== What erasure recovery buys <erasure-example>

At order four with two ones per line the best family for erasing any three rows or any three columns has size six. One surviving row has just six possible values, and the six circulant tables attain the bound because any row or column determines a circulant. Requiring difference rank at least three cuts the maximum to *three*.

#let tile(rows) = grid(
  columns: (13pt,)*4, rows: (13pt,)*4, gutter: 1.2pt,
  ..rows.map(row => row.clusters().map(bit =>
    rect(width: 13pt, height: 13pt, fill: if bit == "1" { teal } else { soft },
      stroke: .4pt + linecol),
  )).flatten()
)
#figure(
  grid(columns: 3, gutter: 28pt,
    tile(("1010","0101","1001","0110")),
    tile(("1001","0011","0110","1100")),
    tile(("1100","1010","0101","0011"))),
  caption: [Three tables with pairwise difference rank three. Dark cells are ones. For any pair remove the final row and column of the difference. The resulting determinant has magnitude one.],
) <small>

For the upper bound subtract $1/2$ from every entry. Every row lies along one of the three orthogonal balanced sign vectors beginning with a plus. The zero column sums force the two signs of each direction to occur equally often. Thus at most two directions occur in a table. Two tables missing the same direction have difference rank at most two. Assigning one missing direction to each table proves the claim. The same description counts the tables. There are $3 dot 6$ with just one direction and $3 dot 24$ with two, giving 90 in all.

== A finite check at order fourteen <fourteen>

Take the table of order 14 with six ones per line from §14.3 of Paper 8. For a given radius $r$, take the union of the fibers through that table over *all* choices of $r+1$ rows or $r+1$ columns. Here are the exact counts from the programs described at the end of this paper. Each column counts the center once.

#figure(
  table(columns: 5, align: (left, right, right, right, right),
    table.header([Radius], [Row union], [Column union], [Either side], [Full ball]),
    [1], [7,470], [7,470], [13,635], [14,099],
    [2], [10,336,631], [10,336,631], [20,635,871], [100,620,378],
  ),
  caption: [At radius two the union covers only 20.5% of this ball. Membership depends on the rank of the difference. The new table itself need not be singular.],
) <counts>

This example concerns one specified center. @main makes a statement about large random centers. For an exact algorithm at any fixed radius, see @indexing.

== One prescribed pair is different <one-pair>

Recovery from one fixed pair of erased rows can be easier even at exponential scale. At half density, choose one table from each fiber for that pair. The fraction kept is $E(1 slash F_I)$. For $2k$ disagreements, $F_I=binom(2k,k)$. By the transfer argument in @strips, for large $n$ the probability of that many disagreements is within constant factors of $binom(n slash 2,k)^2 slash binom(n,n slash 2)$, uniformly in $k$. Taking just $k$ nearest $n/6$ gives a log fraction of at least $n log(3 slash 4)-O(log n)$ by Stirling’s formula. This is exponentially better than the cost for all pairs in @pack.

== What the three-row method can detect <measurement>

Consider any family on which *each* measurement $X ↦ P X Q$ is injective whenever $dim ker P+op("codim")op("im")Q<=r$, with real linear maps. A collision implies $rk(X-Y)<=r$ by restricting to the image of $Q$. Conversely, given such a difference take $Q$ to be the identity and choose $P$ with $ker P=op("im")(X-Y)$. The largest possible fraction is therefore $alpha_r$.

For $r=2$ this fraction is $exp(-3p(1-p)(log 3)n+o(n))$. The same exponent holds even if a subexponential number of tables per outcome is allowed, by @quick for the row erasures. Indeed, keep all other rows and the sum of the erased rows. This map has kernel dimension $h-1$ and the sum is known from the margins. If $H(p)-3p(1-p)log 3$ stays bounded below by a positive constant, this restriction alone allows exponentially larger fractions than the singularity scale $e^(-n H(p)+o(n))$ of Paper 8. It imposes no null-vector condition.

== Common neighbors <neighbors>

Take $f(t)=bold(1)[t=h]$. Then $S_I$ counts common neighbors of $h$ vertices on one side of the regular bipartite graph with incidence matrix $X$. In this case
$ mu=p^h, quad beta=p^(h-1), quad tau^2=p^h (1-p^h)-h p^(2h-1)(1-p). $
For pairs $tau=p(1-p)$. Fix $h>=2$. Write $C_max,C_min$ for the extreme counts on $m=1$ or $2$ sides. With $N=m binom(n,h)$ and $b$ from @scale, each of
$ b(frac(C_max-n p^h,tau sqrt(n))-b), quad b(frac(n p^h-C_min,tau sqrt(n))-b) $
has the standard Gumbel limit by @gumbel applied to $f$ and $-f$ respectively. The actual mean of one count is $n binom(d,h) slash binom(n,h)=n p^h+O_h (1)$. At the lower threshold @level, @avoid-thm gives for fixed $x$
$ log pr(C_max<=n p^h+tau T(x))=-(m+o(1))Lambda. $
The model is bipartite. Imposing symmetry of the matrix would require a separate argument.

#show: appendices

= A Gaussian estimate for constrained word counts <cells>

Here we prove the comparison used in @normal and @group-normal. It is the integer counts that need lattice coordinates. The scores themselves may have arbitrary real coefficients.

There are $n+O(1)$ independent trials in classes of prescribed sizes that may grow with $n$. Within each class the outcomes are words with a common probability law. Distinguish cells by their class and word, and assume there are $n^(o(1))$ cells, each of expected count at least $n^(1-o(1))$. Besides the class sizes, prescribe $n^(o(1))$ integer linear constraints on cell counts, with bounded coefficients, at feasible values differing by $O(1)$ each from their means. Eliminate a reference word per class. Assume the remaining constraint matrix contains an identity minor with one row per remaining constraint.

Center the counts at their unconditioned means and divide by $sqrt(n)$. For a fixed number of linear scores of these scaled counts with bounded coefficients, compare their joint upper tail with the Gaussian having the original scaled covariance conditioned on the homogeneous constraints. For every fixed $D>0$ we obtain lower and upper bounds by shifting the Gaussian thresholds up and down by $n^(-1/2+o(1))$, respectively, allowing factors $1+o(1)$ and additive errors $O_D (n^(-D))$. Either strict or weak threshold comparisons are allowed.

*Local probabilities.* Write $z_i$ for a scaled count and $n lambda_i$ for its original mean. On $max_i abs(z_i)<=n^(1 slash 20)$, the product multinomial probabilities are proportional to
$ (1+o(1))exp(-frac(1,2) sum_i z_i^2 slash lambda_i). $
Indeed $min_i lambda_i>=n^(-o(1))$, so Stirling’s formula and Taylor expansion give total logarithmic error $O(n^(-1 slash 2+3 slash 20+o(1)))$ after the constant terms. The linear terms cancel within each class. Conditioning the displayed Gaussian first on class sums gives the ordinary multinomial covariance and then we condition on the remaining equations.

*Lattice cells.* Use the identity columns to express the pivots in terms of free counts and then recover the reference counts. These are two stages of sums of $n^(o(1))$ terms with bounded coefficients. Thus the prescribed affine slice is a translate of the zero slice by a vector of norm $n^(-1 slash 2+o(1))$. The free integers give a tiling by equal-volume cells of scaled diameter $n^(-1 slash 2+o(1))$, with a lattice point in each cell. Equivalently round each free variable and use the equations for the rest. Near the mean the reconstructed counts are all positive. One such rounded point has probability at least $exp(-n^(o(1)))$ by Stirling’s formula.

*Tail and normalization.* By Hoeffding the probability outside the box before conditioning is $e^(-Omega(n^(1 slash 10)))$, still smaller than any inverse power after conditioning by the preceding lower bound. The centered conditioned Gaussian satisfies the same tail estimate, since each coordinate has variance at most $1+O(1/n)$. The same bounds apply with the box radius halved. On each cell in the box the Gaussian density varies by a factor $1+o(1)$, even after translating to the zero slice, and every score by at most $n^(-1 slash 2+o(1))$. This follows from the cell diameter and the displayed quadratic form. Integrate the upper and lower sums and divide by the unrestricted integral. This gives the claimed comparison also for dependent scores.

= Counting a ball exactly <indexing>

Only one feature of a typical center is needed here. It has no large square of constant entries. The chosen rows and columns need not be consecutive.

#theorem[
  Let $X$ be any binary $m times n$ table, $N=m+n$, and $k$ the least positive integer for which no $k times k$ submatrix is constant. Fix $r$. We can count all binary $Y$ with the same individual margins, by exact rank of $Y-X$ through $r$, in $N^(O_r (k))$ bit operations and polynomial space. We may fix any output entries. The same bounds hold for converting in either direction between such tables and their lexicographic indices.

  Suppose $X$ is uniform at given feasible margins, its row sums differ by at most $C log N$ and each column sum is in $[eta m,(1-eta)m]$. Then every fixed positive moment of the running time is at most $exp(O(log^2 N))$, with constants depending on $C,eta,r$ and the moment. The same holds with rows and columns exchanged.
] <algorithm>

#proof[
  To find $k$ try successive sizes. For each row set count the columns that are all zero on it, and those that are all one. Stop at the first size for which neither count ever reaches that size.

  *Why small classes suffice.* The difference $D=Y-X$ has at most $3^r$ distinct rows, since restriction to a basis of its columns distinguishes them. The same holds for the columns. Enumerate the ternary matrices $W$ of representatives with distinct rows, distinct columns and rank at most $r$. Give each row and column type a positive multiplicity with the respective totals $m,n$. Keep just the choices with weighted sums zero on each line. Repeating rows and columns preserves the rank.

  Call a type small if it occurs fewer than $k$ times. A nonzero entry of $W$ requires a constant block of $X$, so it must have at least one small endpoint. Choose the positions of all small types, as disjoint sets on each side. Where both types are small, check that adding the pattern entry gives a bit and satisfies every prescription. Where both are large, check that the prescriptions agree with $X$.

  *Two independent counts.* Each remaining row can take any large type compatible with the fixed small columns. Count these assignments by processing rows in order and keeping the number of ways to reach each vector of used capacities. Increment one permitted coordinate at a time, staying within the capacities. Do the same for columns and multiply the two final counts. For each fixed pair $a,b$ of type counts divide the sum over *all* labeled patterns, sizes and assignments by $a! b!$ before summing over the pairs. Each difference has exactly this many labelings of its equality classes.

  The patterns are bounded in number for fixed $r$. The sizes and capacity vectors have polynomially many choices. We place fewer than $2k dot 3^r$ positions explicitly. Counts have polynomial bit length and the cases can be processed one at a time. For indexing, at each free bit count completions starting with zero. Subtract this count when choosing the one branch, or add it when reading back a one. This takes at most $m n$ additional counts.

  *Why the mean cost is small.* Let $Delta$ be the range of row sums. For every positive integer $u$ we claim
  #eq[$ pr(k>u)<=2 binom(m,u)binom(n,u)2^(u Delta-eta u^2). $] <constant-square>
  Fix a square and a bit. Expose its rows in sequence. Condition on any successful history. Let $A$ be success on the next row $i$ and let $Q_j$ count disagreements with another unexposed row $j$ in the specified columns.

  Given all rows except $i,j$, the discordant positions are fixed. Their allocation is uniform at the two required weights. Allocate the surplus of at most $Delta$ bits to uniformly chosen positions and split the others equally at random. Success requires the same bit on at least $Q_j-Delta$ specified positions of this balanced split. Sampling without replacement gives $E[bold(1)_A 2^(Q_j)]<=2^Delta$ given the history. On $A$, at least $eta m u$ opposite bits in these columns are still to be allocated among the other rows. Thus their average $Q_j$ is at least $eta u$, and if none remain success is impossible. Average the expectation bound in $j$ and use convexity to bound the conditional success probability by $2^(Delta-eta u)$. Multiply over rows and take the union to get @constant-square.

  For $u$ above a sufficiently large multiple of $log N$ the tail is at most $e^(-c u^2)$. Summing $N^(O(u+1))e^(-c u^2)$ over larger $u$ gives $exp(O(log^2 N))$ by completing the square. This proves the moment bound.
]

Density alone does not ensure a small $k$. In order $4v$ take $2v$ lines of each sum $v,3v$ on each side. The number of ones in the high-by-high block minus that in the low-by-low block is $4v^2$, by subtracting the low column total from the high row total. Both blocks are constant in every realization. The other two can be filled with line sums $v$.

#verification[
  #lean-intro

  *Checked in Lean.* #comparison("BallsFilling") proves @filling-size and @quick, and that each fiber lies in the ball. #comparison("BallsEntropy") proves @entropy-lemma with its case of equality. #comparison("BallsShape") proves @shape-thm. #comparison("BallsBlock") proves @block-example and the bound for the union of the fibers after it. #comparison("BallsFour") proves that the two maxima in @erasure-example are six and three. #comparison("BallsStrip") proves @strip-lemma in all three forms, the last two for $n$ large in terms of $eta$ and the number of lines. #comparison("BallsNormal") proves @normal-lemma, together with the formulas for the variance and the covariances of the Gaussian variables. #comparison("BallsOverlap") proves the bounds in @overlap and @strict. #comparison("BallsGumbel") proves @gumbel. #comparison("BallsTypical") proves @typical and the sharp count of a fiber in its proof. #comparison("BallsMain") proves @main in all its parts, and #comparison("BallsFirst") the first estimate and the last statement by themselves. #comparison("BallsPacking") proves @pack-thm and the comparisons at the start of @packing. #comparison("BallsAvoid") proves @avoid-thm for one side and for both.

  #comparison("BallsCellCounts") proves the estimate of @cells for a growing number of cells, and #comparison("BallsLocalAbsence") proves @local-absence. #comparison("BallsEnvironment") proves @environment-prob, #comparison("BallsConditional") proves @conditional, #comparison("BallsTilt") proves @tilt-lemma and #comparison("BallsDisjointTilt") proves @disjoint-tilt. #comparison("BallsAlgorithm") proves that the algorithm of @algorithm counts, ranks and unranks correctly, and bounds the number of its cases and table entries. #comparison("BallsConstantSquare") proves the bound for constant squares there and the moments. Nothing is assumed.

  *Differences.* The Lean proof of @entropy-lemma uses the inequality of Gibbs and a bound for antichains in place of the integral. In #comparison("BallsNormal") the Gaussian law is written out as a sum of independent normal variables, and the thresholds move by a constant times $1 slash sqrt(n)$. The proof of @gumbel counts isolated high scores and uses the inequalities of Bonferroni in place of moments. The one of @typical shows only that the pattern test fails with probability $o(1)$.

  *Proved only on paper.* Every other numbered result is in Lean. Displays inside the proofs and the remarks in @uses are only partly covered. For @algorithm the cost of a single step in bit operations, the search for $k$ and the bound on space are not in Lean. The algorithm uses no asymptotic input from Paper 8.

  #lean-checks(statements: 69, "BallsFilling", "BallsEntropy", "BallsShape", "BallsBlock", "BallsFour", "BallsStrip", "BallsNormal", "BallsOverlap", "BallsGumbel", "BallsTypical", "BallsFirst", "BallsCellCounts", "BallsLocalAbsence", "BallsAlgorithm", "BallsConstantSquare", "BallsEnvironment", "BallsConditional", "BallsTilt", "BallsDisjointTilt", "BallsMain", "BallsPacking", "BallsAvoid")

  *Computed.* The program `rank_balls.py` enumerates the example in @erasure-example and the corresponding problem at radius one. The proof there is independent of the program. In @counts the columns through “Either side” come from `line_fibers.py`. For the full ball at radius two, `rank_two.cpp` classifies the possible directions of rows and columns of a ternary difference. Independently, `pivot_check.cpp` enumerates the first independent rows and extends them within their span. Both give 14,098 differences of rank one and 100,606,279 of rank two. No theorem depends on these counts. For smaller examples `rank_index.py` implements @algorithm, choosing a canonical labeling in place of factorial division.
]

#ai-disclosure()

#references()

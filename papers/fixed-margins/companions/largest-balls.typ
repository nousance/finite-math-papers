#import "../../template/article.typ": *
#let E = math.bb("E")
#let Bin = math.op("Bin")
#let Cov = math.op("Cov")
#let red = rgb("#a34722")
#show: article.with(
  title: "The largest rank balls in regular binary matrices",
  short: "The largest rank balls in regular binary matrices",
  category: "Extremal combinatorics",
  series: "Companion to Paper 8",
  issued: datetime(year: 2027, month: 1, day: 1),
  version: 1,
  status: "published",
  keywords: ("binary matrices", "fixed margins", "rank distance", "binary scalar products"),
  msc: ("05D05", "05B20", "15A03"),
  abstract: [
    For a binary square with every line sum $d$, count the changes of real rank at most $r$ preserving these sums. At half density we determine the three largest distinct counts for every fixed positive radius and all sufficiently large even orders. The maximizing table has two solid diagonal blocks. For all sufficiently large orders a single switch from this table leaves less than half as many choices. Every limiting fraction of the maximum is rational. At radius one we estimate the maximum within absolute constant factors for every degree. Two competing exponents cross near density $0.39736$ and at its complement.
  ],
)

= Introduction <intro>

#opening[
  In an eight by eight table put ones in two four by four diagonal blocks and zeros everywhere else. Keeping every line half full, there are 4,762 ways to change the table by rank at most one, including leaving it alone. Now interchange the zeros and ones in a two by two square containing two diagonally opposite ones. The count falls to 2,361. The change of four bits itself has rank one. Why does it have such a large effect on the number of further choices? At radius one each changed bit forbids a pair of labels. Among centers that cannot be obtained by permuting rows and columns of the two blocks, this single switch costs the least for all large orders.
]

Write $B_r (X)$ for the number of binary tables $Y$ with the same individual line sums as $X$ and $rk(Y-X)<=r$. The center itself counts. We impose no rank restriction on either table separately. A line is a row or column. Ranks are real. First take even order $n$ and all line sums $n/2$. Let $X_0$ have two all-one diagonal blocks of side $n/2$ and zeros elsewhere. To obtain $X_j$, turn over a $j times 2$ rectangle with half its rows and half its columns in each block. Put $K_r=(r+1)2^r$.

#theorem(main: true)[
  Fix an integer $r>=1$. For all sufficiently large even $n$ the three largest distinct values of $B_r$ occur in order at $X_0,X_2,X_4$. These are the only centers giving them, up to row and column permutations and transposition. As $n arrow.r infinity$,
  #eq[$ B_r (X_0) tilde.op
    frac(2-bold(1)[r=1],r!) frac((r+1)^((r+1) slash 2),(pi n)^r) K_r^n,
    quad frac(B_r (X_2),B_r (X_0)) arrow.r frac(r^2+11r+16,16(r+1)^2). $] <leaders>
] <main>

#caveats[
  The threshold depends on the radius. In order six $X_4$ and $X_2$ already agree up to row and column permutations. At radius $n-1$ every center gives the whole space. A random center at fixed radius typically has exponentially fewer neighbors.
]

== Three centers <pictures>

#let tile(t) = {
  let cells = range(64).map(a => {
    let i = calc.quo(a, 8)
    let j = calc.rem(a, 8)
    let flip = (i < t/2 or (i >= 4 and i < 4+t/2)) and (j == 0 or j == 4)
    let one = ((i < 4) == (j < 4)) != flip
    rect(width: 10pt, height: 10pt, fill: if one { if flip { red } else { teal } } else { soft },
      stroke: if flip { 1.45pt + red } else { .35pt + linecol })
  })
  grid(columns: (10pt,)*8, rows: (10pt,)*8, gutter: 1.1pt, ..cells)
}
#figure(
  grid(columns: 3, column-gutter: 28pt, row-gutter: 5pt, align: center,
    tile(0), tile(2), tile(4),
    [$X_0$ · 4,762], [$X_2$ · 2,361], [$X_4$ · 1,871]),
  caption: [Radius one in order eight. The dark cells are ones. Outlined cells change relative to $X_0$. The numbers count tables. @switch gives the exact formula.],
) <three>

Consider the four changed cells in the middle of @three. Select their two rows and two columns independently with probability $1/2$ each. What is the chance of never selecting both a row and a column through the same changed cell? Either we leave both rows unselected or we leave both columns unselected. The probability is $1/4+1/4-1/16=7/16$. This is exactly the limiting ratio in @leaders at radius one.

The calculation extends to every half-full table. Approximate it by a two-block pattern with as few errors as possible, allowing unequal block sizes and rectangular blocks. Select lines in the same way. The chance of avoiding every error gives the fraction of the maximum ball size up to an additive $O(1/n)$. @ratio extends the rule to every fixed radius by labeling each line with a vector.

At radius one we can vary the line sum all the way from one to $n-1$. If $d$ divides $n$, exactly $n/d$ diagonal blocks of side $d$ maximize the count among tables of line sum $d$. In the range $2d<n<3d$ we cannot have even two such blocks. The rows left over would have fewer than $d$ available columns. @degrees-thm gives the replacement for the block formula and identifies a change of shape inside this interval.

== Relation to Papers 5 and 8 <previous>

The scalar-product bound of Kupavskii and Weltge #cited("KW")[Theorem~1] and its equality case in Kupavskii and Tsarev #cited("KT")[Theorem~5 of the preprint] give the leading possibilities for a binary table of small rank. The counting companion to Paper 5, _Counting low-rank sign matrices by their row and column types_, explains the passage from types to labeled tables in §2. The difficulty here is that the entries of a difference can have either sign, depending on the center. We show that up to an error exponentially smaller than the largest count, one choice of row and column signs makes the differences binary.

Paper 8 starts from the rank of a random regular table itself. In _Rank distance in regular binary matrices_ we count differences at a uniform center. For instance, at half density the base-two logarithm of a typical radius-one count is $n/2+o(n)$ with high probability. The largest has logarithm $2n-log_2 n+O(1)$. The proofs below use no random-center results. All unmarked logarithms are natural.

== Outline of the proof <outline>

+ *Fix the radius, keep every line half full.* @signs finds the signs using a column with the most available labels. @weights brings back the margins and @leaders-proof identifies the three best positions for the marked cells. @spectrum classifies every possible limiting ratio. @fourth explains the change in fourth place at radius three.
+ *Fix radius one, vary the degree.* Start afresh in @degrees. Marking four cells gives an exact bound when $d$ divides $n$. @shapes constructs two families and optimizes over shapes. @limits gives the transition and its effect near half density. @upper supplies the matching upper bound, including the polynomial factor.

= Choosing signs once for the whole ball <signs>

Let $X$ be any binary square of order $n$, with no condition on the margins. Put $S_(i j)=1-2X_(i j)$. A matrix $D$ is a possible difference $Y-X$ precisely when $D_(i j) in {0,S_(i j)}$. We temporarily drop the requirement on the line sums of $Y$.

Choose sign lists $sigma^0,tau^0$ minimizing the number of cells with $S_(i j)!=sigma_i^0 tau_j^0$. Take any minimizer and call those cells _errors_. They will have to stay unchanged in the following count.

#theorem[
  Fix an integer $t>=1$. With at most $O_t (K_t^n e^(-c_t n))$ exceptions, $c_t>0$, every possible difference of real rank $t$ satisfies
  #eq[$ D_(i j)=sigma_i^0 tau_j^0 Z_(i j), quad
       Z_(i j) in {0,1}, quad Z_(i j)=0 " at every error". $] <fixed-signs>
  Conversely every such binary $Z$ of rank $t$ gives a possible difference. The bound is uniform in $X$.
] <one-pattern>

We first choose signs for one record of the count. We then show how to use the same minimizing signs for all records. The error is absolute. It may exceed the number of differences at a particular center. When the signs fit exactly, @fixed-signs is a bijection without exceptions. This includes $X_0$.

== Looking at one column <pivot>

#proof(of: [@one-pattern])[
  Fix $t$ rows $I$ and $t$ columns $J$ such that $P=D[I,J]$ is invertible. Record these sets and $P$. The row and column labels
  $ x_i=D[i,J], quad y_j=D[I,j] $
  determine $D_(i j)=x_i P^(-1)y_j$ by rank. Each label belongs to a fixed signed copy of the bit cube in dimension $t$, determined by $X$ at the indicated positions.

  Given the row labels, let $C_j$ be the set of labels in the cube for column $j$ giving allowed entries against every $x_i$. Record one $j_0$ with largest $abs(C_j)$ and put $B=C_(j_0)$, $b=abs(B)$. There are at most $b^n$ column assignments for each such row list. The records $(I,J,P,j_0,B)$ have only $O_t (n^(2t+1))$ possibilities.

  *The product bound.* Put $sigma_i=S_(i j_0)$ and let $A_i$ consist of the possible labels in the cube for row $i$ that pair with *every* label in $B$ into ${0,sigma_i}$. We claim
  #eq[$ abs(A_i)b<=K_t, $] <product>
  with strict inequality unless both lists of vectors span dimension $t$.

  Indeed let the two span dimensions be $a',b'$ and the rank of the pairing matrix be $u$. Multiply its entries by $sigma_i$ to make them binary. After removing repetitions its two sizes have product at most $(u+1)2^u$, by Kupavskii and Weltge #cited("KW")[Theorem~1] applied to a rank factorization. For $u=0$ the reduced table has one cell. A repetition class on the row side lies in an affine space of dimension $a'-u$ inside the ambient coordinates, so has size at most $2^(a'-u)$ by projection onto independent coordinates. The other factor is at most $2^(b'-u)$. Nonsingularity of $P$ gives $a'-u<=t-b'$, so
  $ abs(A_i)b<=(u+1)2^(a'+b'-u)<=(u+1)2^t. $

  *Equality on just one row suffices.* If @product is strict for every row, the record covers at most $(K_t-1)^n$ differences. Otherwise $B$ spans. Define
  $ A={x in bb(R)^t : x P^(-1)y in {0,1} " for all " y in B}. $
  This finite set contains $sigma_i A_i$ for every $i$ and spans by the row giving equality. Now both sides span, so the pairing table has no repetitions. Applying Kupavskii and Weltge directly to this table gives $abs(A)b=K_t$. The set of all real column labels pairing into ${0,1}$ against $A$ is exactly $B$, since adjoining any other label would violate the bound.

  *The majority in each column.* Let $tau_j$ be the majority sign among $sigma_i S_(i j)$ over $i$, breaking ties by using $+1$. Except at exponentially small cost, the labels $sigma_i x_i$ on these majority rows include every member of $A$, for each $j$. Indeed missing one letter on at least $n/2$ positions costs a factor $(1-1 slash abs(A))^(n slash 2)$ relative to $abs(A)^n$. Sum over letters and columns and retain the original bound $b^n$ for each recorded row list.

  Now $tau_j y_j$ pairs into ${0,1}$ with every member of $A$, hence belongs to $B$. This proves @fixed-signs with $sigma,tau$ in place of the required signs. Of the $abs(A)^n b^n=K_t^n$ assignments, only those giving a zero pairing at each disagreement of $sigma tau^top$ with $S$ can contribute. The majority sets and the disagreement positions are fixed by the record.

  *Changing to the minimizing signs.* Call a line bad if it has at least $rho n$ such disagreements, with $rho=1/32$. A nonzero label on a bad line would exclude at least one opposite label at each disagreement, since the opposite set spans. This costs an exponential factor, even summed over lines. So we may take all bad lines to have zero labels. If at least $rho n$ rows are bad this too gives an exponential saving, as their positions are fixed by the record.

  In the remaining records there are at most $2rho n^2$ disagreements. By minimality the two sign products differ on at most $4rho n^2$ cells. Up to a simultaneous sign reversal let the fractions of changed signs be $alpha<=1/2$ and $beta$ on rows and columns respectively. Then
  $ alpha+beta-2alpha beta<=4rho, quad alpha<=4rho, quad beta<=8rho. $
  Each line of a minimizing product has at most $n/2$ errors, by flipping its sign. A line whose sign changes therefore had at least $(1/2-8rho)n$ disagreements before the change. Every such line already carries a zero label. The two products agree wherever $D$ is nonzero. This proves @fixed-signs since the polynomial number of records is absorbed by the exponential savings. The converse follows by multiplying rows and columns by signs.
]

= Restoring the line sums <weights>

Return to half-full lines, even order $n$ and fixed radius $r>=1$. Let $H$ be the bipartite graph with the $n$ rows and $n$ columns as vertices and the errors of the chosen minimizing signs as edges. Its matching number $m$ is the largest number of errors in distinct rows and distinct columns.

Use two alphabets in dimension $r$,
$ A={0,e_1,dots,e_r}, quad Q={0,1}^r. $
Give each row an independent uniform letter from $A$ and each column one from $Q$, or exchange the alphabets. Choose the two orientations with equal probability. For row letters $L_i$ and column letters $R_j$ define
$ U= {sum_i sigma_i^0 L_i=sum_j tau_j^0 R_j=0}, quad
  V= { L_i dot R_j=0 " on all edges of " H}. $
Write $P(H)=pr(V)$. The signed sums in $U$ impose the margins. We will show how little this changes the edge calculation on the scale of the largest ball.

#theorem[
  Uniformly in the half-full center $X$, for some $c_r>0$,
  #eq[$ frac(B_r (X),B_r (X_0))=P(H)+O_r (e^(-c_r m) slash n). $] <ratio-eq>
  There exist positive constants $c,C$ depending only on $r$ such that
  $ c e^(-C m)<=frac(B_r (X),B_r (X_0))<=C e^(-c m). $
] <ratio>

The error in @ratio-eq is additive and can exceed the ratio at a typical center. For a single rectangle of errors, first expose the letters on its shorter side. The required probability on the other side is a power of the fraction of compatible letters. @leaders-proof shows why rectangles are especially favorable.

== The two alphabets <types>

By @one-pattern with $t=r$, we can count binary $Z$ with zeros at the errors. Each lower rank contributes an exponentially smaller error on the scale $K_r^n$, by the same theorem and the following type count. The zero difference contributes one.

Suppress repeated rows and columns, keeping zero types if present. A binary matrix of rank $t$ has at most $2^t$ types on either side by coordinate projection. There are only finitely many reduced tables at fixed $t$. For one with $a,b$ types there are at most $(a b)^n$ assignments, with $a b<=K_t$ as in @product.

For $t=r$ only equality matters at this precision. By Kupavskii and Tsarev #cited("KT")[Theorem~5 of the preprint] one side then has $r+1$ types, the other $2^r$. Both include zero since we could otherwise add it. The $r$ nonzero types on the small side are independent. The other side must realize every bit pattern against them. This is precisely the pairing of $A,Q$ above.

There are $2-bold(1)[r=1]$ distinct orientations. Each table using all letters in one orientation is counted $r!$ times, since the names of the $r$ basis labels are arbitrary and determine the other labels. With all letters present, the zero line sums of $D$ in @fixed-signs say exactly that the signed sum of labels on *each* side is zero, using $sigma^0$ on the rows and $tau^0$ on the columns. Indeed the opposite side spans. Keep these two vector conditions. We may then drop the requirement to use all letters at exponentially small cost since omission of any letter reduces the base.

Thus for some $c>0$
#eq[$ B_r (X)=frac(2-bold(1)[r=1],r!) K_r^n
             (pr(U inter V)+O_r (e^(-c n))). $] <labels>

== The cost of balancing <fourier>

For $L=A$ or $Q$ let $phi$ be the characteristic function of a uniform letter, $Sigma$ its covariance and
$ I_n (L)=(2pi)^(-r) integral_([ -pi,pi ]^r) abs(phi(theta))^n dif theta. $
With $n/2$ signs of each kind, the probability of zero sum is $I_n (L)$ by Fourier inversion. For $X_0$ the minimizing signs are balanced and there are no errors.

#lemma[
  $ I_n (L)=(2pi n)^(-r slash 2)(det Sigma)^(-1 slash 2)(1+O_r (1/n)). $
  If $n-a>=n/2$ independent letters remain, take any signs with imbalance $b$ in absolute value. The probability of any prescribed signed sum $v in bb(Z)^r$, divided by $I_n (L)$, is
  $ 1+O_r ((a+b^2+norm(v)^2) slash n). $
] <balance>
#proof[
  Both alphabets contain zero and the basis vectors. Thus the modulus is strictly below one off zero on the torus. Near zero
  $ log abs(phi(theta))=-theta^top Sigma theta slash 2+O_r (norm(theta)^4), $
  since the modulus is even, and the argument is $O_r (norm(theta))$. The covariance is positive definite. Integrating the Gaussian gives the first claim. Indeed on $norm(theta)<=n^(-2 slash 5)$ the relative integrated error is bounded by a constant times the Gaussian average of $n norm(theta)^4$, of order $1/n$. The omitted region costs $exp(-Omega_r (n^(1 slash 5)))$.

  In the second integral the modulus becomes $abs(phi)^(n-a)$ and the real part introduces the cosine of a phase of size $O_r ((b+norm(v)) norm(theta))$ near zero. The loss in the cosine is bounded by half the square of this phase. Also $1-abs(phi)^a<=C_r a norm(theta)^2$. Integrate both errors against the modulus to power $n-a$, whose second moment integral is $O_r (I_n (L) slash n)$ by the same Gaussian bound. If $a=b=norm(v)=0$ the integrals agree exactly.
]

The covariance matrices for $A$ and $Q$ are $I_r slash (r+1)-bold(1)bold(1)^top slash (r+1)^2$ and $I_r slash 4$. Their determinants are $(r+1)^(-r-1)$ and $4^(-r)$. Inserting these in @labels gives the first equivalent in @leaders.

== Counting errors by disjoint pairs <cover>

#proof(of: [@ratio])[
  A single edge forbids a positive fraction of pairs. The $m$ disjoint edges therefore give $P(H)<=e^(-c m)$ for some $c>0$. We compare $pr(U inter V)$ with $I_n (A) I_n (Q) P(H)$. Work in either orientation. The product of the integrals is of order $n^(-r)$, so even the crude bound $pr(U inter V)<=pr(V)$ suffices when $m>=n/16$, after decreasing $c$.

  *Expose a cover.* Otherwise reveal the letters on the endpoints of a largest matching. They cover every edge by maximality. The probability of satisfying the internal edges is at most $e^(-c m)$. Given these letters, the only remaining requirements of $V$ are lists of permitted letters at individual vertices. If $l$ such lists are restrictive, passing them all costs at most $e^(-c' l)$ for some $c'>0$. For $l>=n/4$ we again use the crude bound.

  *Balance the rest.* Reveal the letters on the $l$ restricted lists. At most $m+l$ letters on either side have now been fixed. Each original sign list has imbalance at most $2m$. Indeed a line outside the cover has at most $m$ disagreements and exactly half ones, bounding the imbalance on the opposite side. Thus both the remaining imbalance and the required vector norm are $O_r (m+l)$. The remaining letters are unrestricted and independent. By @balance each of the two signed sum probabilities divided by its $I_n$ differs from one by $O_r ((m+l)^2 slash n)$, and is uniformly bounded above by a constant by integrating the modulus alone.

  The resulting error in the ratio, after averaging, is at most a constant times
  $ e^(-c m) max_(l>=0) e^(-c' l) frac((m+l)^2,n), $
  plus exponentially small terms. This proves @ratio-eq with a smaller exponent constant and hence also the upper bound.

  *Lower bound.* For $m<n/16$ remove the matching endpoints. Delete further lines separately on each side to make the two remaining sign lists balanced. Each list originally had imbalance at most $2m$, so at least $n-4m$ positions remain per side. Require zero labels at the deleted positions. All errors are now covered. The two remaining lists balance at cost of order $n^(-r)$ by @balance, giving $B_r (X) slash B_r (X_0)>=c e^(-C m)$ directly by counting assignments using every letter on the remaining positions. The omissions there cost exponentially less than the balance probabilities. For $m>=n/16$ the center alone suffices for a larger $C$.
]

The estimate is also relative when $m=o(sqrt(n))$. Requiring zero letters on the matching endpoints gives $P(H)>=K_r^(-m)$. Given $V$, the chance of $l>=u$ is thus at most $min(1,K_r^m e^(-c' u))$ in each orientation. Hence $E[(m+l)^2 | V]=O_r (m^2)$ for $m>=1$, by summing past a sufficiently large multiple of $m$. Averaging the two balance estimates conditional on $V$ gives relative error $O_r (m^2 slash n)$ in this range, since the exponential remainders stay negligible.

A family of centers therefore retains a positive fraction of the largest size exactly when deleting a bounded number of lines leaves a two-block pattern, meaning $S_(i j)=sigma_i tau_j$ on the remaining positions. One implication takes the endpoints of the matching. Conversely extend the remaining signs arbitrarily. Since every line is half full, the remaining sign lists have bounded imbalance. The same deletion construction gives a positive fraction.

= Where four forbidden cells cost least <leaders-proof>

At $X_j$ the error graph is the rectangle itself once $n>4j$. Distinct sign products disagree in at least $n$ cells, whereas this one fits outside $2j$ cells. For a fixed even $j>=2$ put $D tilde.op Bin(r,1/4)$ and
#eq[$ z_j=frac(1,2) (frac(1+3r dot 2^(-j)+r(r-1)4^(-j),(r+1)^2)
        + E (frac(1+D,r+1))^j). $] <rectangle>

#lemma[
  The value of $P$ on a $j times 2$ rectangle is $z_j$. The sequence decreases strictly with $j$.
] <rect-value>
#proof[
  Reveal the two column labels. If they are from $A$, the number of distinct nonzero labels among them is $0,1,2$ in $1,3r,r(r-1)$ ordered cases. With $s$ such labels, a row from $Q$ has compatible fraction $2^(-s)$. In the other orientation the two labels from $Q$ have $D$ common zero coordinates. The compatible fraction in $A$ is $(1+D) slash (r+1)$. Raise these fractions to the power $j$ and average. Some fractions are strictly between zero and one.
]

#proof(of: [@main])[
  Suppose first that both minimizing sign lists are balanced. On any row the errors meet equally many columns of each sign, since the row has exactly half ones. The same holds on columns. Thus every active vertex has degree at least two and even.

  *Concentrating the errors.* Suppose at least $j$ rows are active. Fix any $j$ of them and keep only two edges from each, to columns $a_i,b_i$. In one orientation let $c(y,y')$ be the fraction of row letters giving zeros against both column letters $y,y'$. For independent uniform column letters $Y_a$, the probability of satisfying these $2j$ edges is
  $ E product_(i=1)^j c(Y_(a_i),Y_(b_i))<= E c(Y_1,Y_2)^j $
  by the arithmetic-geometric mean inequality applied to the $j$-th powers of the factors. Equality requires all unordered column pairs to coincide. The factors have the same distribution, and the inequality is strict on any assignment where two factors differ. If two pairs differ, give a vertex of their symmetric difference a nonzero letter and all other columns zero letters. The two factors then differ with positive probability.

  The upper bound is the probability for a $j times 2$ rectangle. Any additional edge outside this rectangle costs strictly more, since one may place a nonzero pairing on its endpoints with every other label zero. The argument works after transposition. After averaging, we have a strict gap below $z_j$ unless the graph is exactly the rectangle. The gap is uniform at fixed $j,r$ since we used at most $2j+1$ edges to witness it.

  *Counting the active vertices.* No errors means $X_0$ up to permutations. Otherwise at least two rows are active, giving the bound $z_2$. Its equality case has one row and one column of each sign in the rectangle, hence gives $X_2$. Unless the graph is this four-cycle, at least four lines on one side are active. Indeed with at most three on either side every active degree would be two. Besides the four-cycle this allows just a six-cycle, which would force alternating signs around three rows. Now use $j=4$. The rectangle must again have balanced signs on each side and so gives $X_4$ or its transpose.

  *Unbalanced signs.* If the column signs are unbalanced then every row has an error. Take one per row, giving disjoint stars with centers in the columns. Each load $d_i$ is at most $n/2$ by minimality of the sign product. For any fixed even $j>=2$ (here $j=4$) and $n>=2j$ we can retain $2j$ of these edges with loads $e_i<=j$, since $min(d_i,j)>=2j d_i slash n$. Put $p(y)$ equal to the fraction of row letters compatible with column letter $y$. These stars have probability
  $ product_(i:e_i>0) E p(Y_i)^(e_i)<= (E p(Y_1)^j)^2 < E c(Y_1,Y_2)^j. $
  The first inequality follows by monotonicity of probability norms. For the second take $j$ independent row labels. The fraction of column labels compatible with all of them has first moment $E p(Y_1)^j$ and second moment $E c(Y_1,Y_2)^j$. Its variance is positive, since it is one for all-zero row labels and smaller otherwise. This gives a uniform gap below $z_4$. Transpose for unbalanced row signs.

  Finally @ratio-eq transfers the three separated values $1,z_2,z_4$ and the strict gap below $z_4$ to the ball sizes for large $n$. Evaluating @rectangle at $j=2$ gives the second formula in @leaders.
]

= Which fractions of the maximum can survive? <spectrum>

Still fix $r>=1$ and half-full lines. Let $cal(S)$ be the possible limits of $B_r (X) slash B_r (X_0)$ as the even order tends to infinity, with the center allowed to vary. For example, @rectangle gives infinitely many different elements, tending to $((r+1)^(-2)+4^(-r)) slash 2$. For example at radius one the two columns must both have zero labels in the limit, giving $1/4$. In general this last limit is the largest accumulation point of $cal(S)$.

To describe all the limits use a finite simple bipartite graph $G$. Give each vertex a sign and mark some rows and columns, with two rules.

+ The neighbors of each vertex have sign sum zero.
+ On each side the marked set is empty or contains both signs.

Write $P(G;R,C)$ for the same probability as in @weights, requiring also that all marked rows $R$ and marked columns $C$ receive the letter zero. In one orientation the price for these letters is $(r+1)^(-abs(R)) 2^(-r abs(C))$. After paying it, only the graph on the unmarked vertices matters.

#block(breakable: false)[
#theorem[
  Put $cal(S)_0=cal(S)$ and let $cal(S)_(j+1)$ be the set of limits of sequences of distinct elements of $cal(S)_j$. For $j>=0$, $cal(S)_j$ consists of zero and exactly those probabilities admitting a representation $P(G;R,C)$ under the two rules above with
  $ h=(abs(R)-1)_++(abs(C)-1)_+>=j. $
  Every limit is rational. For $j>=1$ the largest remaining value is
  #eq[$ frac((r+1)^(-j-1)+2^(-r(j+1)),2). $] <derived-max>
] <spectrum-thm>
]

#proof[
  *A positive limit gives finitely many marks.* By @ratio the matching numbers are bounded. Take the endpoints of a largest matching as a cover. Pass to a subsequence of constant cover size and order its vertices first on each side. Pass again so that each cover degree stays bounded or tends to infinity. Mark precisely those tending to infinity. All other vertices outside the cover have bounded degree. Removing the marks leaves boundedly many edges. Up to isolated vertices and permutations we can therefore take the remaining graph to be fixed.

  A nonzero letter at a marked vertex of degree $d'$ is compatible with its neighbors with probability at most $(1-2^(-r))^(d')$, since each alphabet has at most $2^r$ letters. Thus the limit is the probability for the remaining graph with all marked labels zero, averaged over the two orientations.

  *Arranging both signs on the marks.* The minimizing signs need not themselves satisfy the two rules. Put $p=sum_i sigma_i^0 slash 2$. In each column the sum of the row signs at the errors is $p$, by the line sum condition. All but boundedly many columns see errors only at marked rows. Hence $p=0$ if there are none. Otherwise, writing $R_+,R_-$ for the two signs of the marked rows,
  $ -abs(R_-)<p<abs(R_+). $
  Equality at either end would force each marked row to meet all or none of those columns. Its degree tends to infinity and is at most $n/2$, excluding both.

  Make exactly $abs(R_+)-p$ of the marked rows positive. This balances the entire row sign list and leaves both signs among the marks. Do the same independently for the columns. Recompute disagreements with this new sign product. Each neighborhood now has sign sum zero, and only edges incident to marks have changed. Take the resulting graph at any sufficiently late finite order. Its marked probability is the limit just obtained.

  *Realizing a marked graph.* For every pair of oppositely signed marked rows, add $floor(sqrt(n))$ pairs of new unmarked columns with opposite signs, adjacent just to those rows. Do the same for marked columns. The first rule persists. Pad both sides with isolated vertices to length $n$ and balance the sign lists. Reverse the sign product on the edges to obtain $S$. The first rule gives half-full lines. This product is uniquely minimizing for large $n$ since only $O_G (sqrt(n))$ cells were changed. Every marked degree tends to infinity, all new edges touch marks and @ratio gives the required limit. Zero is also a limit. For instance take a slowly growing number of disjoint four-cycles with both signs on both sides and $o(n)$ edges in total, and pad as above.

  *Adding marks.* Induct on $j$, starting with the characterization of $cal(S)$ just proved. A positive limit of distinct values bounds the old mark counts and the matching number away from the marks, by the same disjoint-edge estimate. Fix the old mark counts on a subsequence. Repeat the bounded-cover argument on the unmarked graph. At least one new degree must tend to infinity, since otherwise there would be only finitely many values. Add these vertices to the marks.

  If a side acquires its first marks, say the rows, they include both signs. A newly marked row meets an unbounded number of previously unmarked columns. Choose one such column outside the new marks and the endpoints of the boundedly many remaining unmarked edges. All its neighbors are newly marked rows. By the first rule their signs sum to zero. Hence the two rules persist and $h$ increases. As before, taking one late finite graph gives the limiting marked value.

  *Releasing marks.* Conversely, release one mark on a side with at least three, retaining both signs, or release both marks on a side with exactly two. This decreases $h$ by one. Take a released vertex and a partner of opposite sign among the original marks on that side. If two were released, pair them together. Attach more and more pairs of oppositely signed unmarked common neighbors, just as in the construction above. The probabilities decrease strictly to the original value. When every old mark is zero, all these edges are automatic. A released nonzero letter costs a factor strictly below one per new neighbor, and assigning just one released vertex a nonzero letter was possible. This proves the reverse inclusion. Zero persists by taking arbitrarily many marks on one side of an edgeless graph.

  Finally $h>=j>=1$ needs at least $j+1$ marks. The averaged probability of zero labels at a given total number of marks is largest when they all lie on one side, by convexity in the number on the row side. With $j+1$ on one side and no edges this gives @derived-max.
]

== Evaluating a finite pattern <partition>

Here is a way to evaluate $P(G)$ at several radii with the same finite sum. Suppose the $a$ row vertices take letters from $A$. Group those taking a common nonzero letter. With $k$ nonempty groups the sets $U_1,dots,U_k$ are disjoint and unordered. Every other row gets zero. Each group prevents the corresponding bit from being one at every column in its neighborhood $N(U_i)$. Restrictions from distinct groups use different bits, even at a common column. The probability in this orientation is therefore
$ frac(1,(r+1)^a) sum_(k=0)^min(a,r) (r)_k
   sum_({U_1,dots,U_k}) 2^(-sum_i abs(N(U_i))), $
where $(r)_k=r(r-1) dots (r-k+1)$ assigns distinct letters to the groups. Count the empty family once. Transpose and average. For marked vertices first pay for their zero letters and delete them within each orientation, before averaging.

At radius one this simply counts independent sets of $G$ and divides by $2^(abs(V(G)))$. For four forbidden cells on a square, there are seven independent sets on the four incident vertices. For two squares sharing just one row there are 29 independent sets on seven vertices. If the common row is chosen, its four neighbors are forbidden and the other two rows are free. If it is absent the remaining graph is two disjoint two-edge stars, with five choices each. This gives $4+5^2=29$.

= Radius one at every degree <degrees>

We now leave half density. Take any order $n$ and require every line sum to equal $d$. Complementing the bits preserves all distances, so we may take $d<=n/2$. At $d=0$ only one table exists. For the rest of the paper suppose $d>=1$ and put
$ M(n,d)=max_X B_1 (X), quad q=n-d, quad z=n-2d, quad R=sqrt(q z). $

#theorem[
  At every degree in this range,
  #eq[$ M(n,d)-1<=frac(n q,2d^2) (binom(2d,d)-1)^2. $] <anchor-bound>
  Equality holds exactly when $d$ divides $n$. The only centers attaining equality consist of all-one diagonal blocks of side $d$ with zeros elsewhere, up to permutations.

  More generally, with absolute comparison constants,
  #eq[$ M(n,d)-1 asymp n^2 d^(-3) e^G, $] <universal>
  where $F(u,v)=(u+v) log(u+v)-u log u-v log v$ and
  #eq[$ G=cases(
     4d log 2 quad & d<=n/3 " or " d=n/2,
     max{4(q-R slash sqrt(2))log 2, 2F(d,q-sqrt(d z))} quad & n/3<d<n/2.
  ) $] <branches>
] <degrees-thm>

At $n=2d$ the exact answer is $1+(binom(n,d)-1)^2$. At $d=o(n)$ the upper bound in @anchor-bound is asymptotically sharp. In the middle interval the power of $n$ in @universal reduces to $1/n$. @branches takes the larger of two explicit expressions because there are two ways to fit a large alternating rectangle into a regular table.

== Mark four cells <anchors>

#proof(of: [@anchor-bound and the outer cases of @universal])[
  A nonzero difference of rank one has the form $Y-X=u v^top$ with $u,v$ ternary, unique up to joint negation. Use any nonzero entry as pivot. The line sums require equally many plus and minus signs in each vector. On the selected rows and columns, where these signs are nonzero, $X$ must have zeros at equal signs and ones at opposite signs. Conversely any such choice works. We call the resulting change a move.

  Mark one selected row and one selected column of each sign. These four lines are the _anchors_. If we use $k$ rows of each sign and $l$ columns of each sign, a move has $2k^2 l^2$ choices of signed anchors, including reversal.

  Write $N_i$ for the support of row $i$ and $t_(i j)=abs(N_i without N_j)=t_(j i)$. The number of anchor choices is
  $ sum_(i,j)t_(i j)^2<=d sum_(i,j)t_(i j)=n d^2 q. $
  Indeed for given positive and negative rows the columns can be chosen in $t_(i j)^2$ ways. Each column contributes $d q$ to the sum of $t_(i j)$.

  The two marked columns determine the candidate rows and their signs. For example a positive row must show $(0,1)$ on them. The marked rows determine the candidate columns. Each of these four classes has size at most $d$. Enlarge each to all $d$ lines with a one on the opposite marked line, dropping the zero requirement on its own marked sign. Allow the four choices independently even if lists now overlap. For fixed anchors at most
  $ binom(d-1,k-1)^2 binom(d-1,l-1)^2 $
  choices remain. Divide by the marking multiplicity and sum using $binom(d-1,k-1) slash k=binom(d,k) slash d$ and Vandermonde’s identity. This gives @anchor-bound.

  Equality requires every $t_(i j)$ to be zero or $d$. Hence row supports are identical or disjoint. Each distinct support occurs exactly $d$ times by the column sums. Conversely any two of the indicated blocks give $(binom(2d,d)-1)^2$ moves by choosing nonempty row sets of equal size in the two blocks and independently doing the same for columns. This gives equality.

  For $n>=3d$ take $floor(n slash d)-1$ full blocks and a $d$-regular remainder, for instance one with $d$ consecutive ones per row shifted cyclically. The pairs of full blocks give a lower bound within an absolute factor of @anchor-bound, with ratio tending to one for $d=o(n)$. Use $binom(2d,d) asymp 4^d slash sqrt(d)$ to finish these cases.
]

#proposition[
  If a center gives at least a fraction $1-delta$ of the right side of @anchor-bound in nonzero moves, at most $25delta n$ rows are outside full blocks.
] <stability>

#proof[
  The assertion is immediate for $d=1$. Write $H=binom(2d,d)-1$ and
  $ U=sum_(k=1)^d frac(k-1,d-1) binom(d,k)^2
        =frac((d slash 2-1)binom(2d,d)+1,d-1)>= H slash 5, $
  by symmetry of the binomial coefficients. The inequality is exact at $d=2$ and follows from $(d/2-1) slash (d-1)>=1/5$ at $d>=3$. Unless both ones of an anchor square lie in full blocks, some anchored one at $(i,j)$ lies in no such block. The rows meeting column $j$ in a one and the columns meeting row $i$ in a one then contain a zero at their intersection. This zero is off both marked lines of that block. Among the enlarged choices used in the count, a fraction $(k-1)(l-1) slash (d-1)^2$ include that cell in a rectangle required to be all ones.

  If there are $t$ full blocks, just $2 binom(t,2)d^4$ signed anchor choices have both ones in full blocks. Repeating the sum gives
  $ B_1 (X)-1<=frac(n q,2d^2)(H^2-U^2)+binom(t,2) U^2. $
  Since $binom(t,2)<=(t d slash n)n q slash (2d^2)$, the assertion follows.
]

== Exact switch counts and the error in @ratio-eq <switch>

For even $s>=0$ put $c_s=binom(s,s slash 2)-1$, $a_s=c_s+c_(n-s)$. For $X_j$ with $j$ even we have
$ B_1 (X_j)=1+c_n (a_j+a_2)-a_j a_2. $
To see this, let $I times J$ be the rectangle turned over in $X_0$. A move must use rows wholly inside $I$ or wholly outside it, or columns wholly inside $J$ or wholly outside it. Otherwise its support contains a two-by-two submatrix with just one flipped bit. The four entry signs there multiply to $-1$, impossible for an outer product.

When the rows are on one side of this cut, the selected rows must balance in the original signs. There are $a_j$ such choices. Across them the column signs are unchanged or reversed on all of $J$. They still balance because $J$ was balanced, giving $c_n$ column choices. The column-first count is $c_n a_2$ and the intersection is $a_j a_2$. This proves the formula and the three numbers in @three.

Since $a_2=binom(n-2,n slash 2-1)$, substitution gives
$ frac(B_1 (X_2), B_1 (X_0))=7/16+3/(8n)+O(1 slash n^2). $
Even for four errors, the order $1/n$ of the additive error in @ratio-eq is therefore necessary.

== A search whose size depends only on the degree <bounded>

#corollary[
  For fixed $d$ we can compute $M(n,d)$ exactly and describe a maximizing center in $2^(O(d^2)) (log n)^(O(1))$ bit operations. In each residue class modulo $d$, the answer is eventually a quadratic polynomial in $floor(n slash d)$.
] <finite-search>

#proof[
  For $d$ dividing $n$ use @anchor-bound. Otherwise write $n=h d+r$, $0<r<d$, and $H=binom(2d,d)-1$. Using $h-1$ full blocks gives at least $binom(h-1,2) H^2$ moves. This is within a fraction $4d slash n$ of the upper bound. Indeed $h-1>n slash d-2$ and $h-2>n slash d-3$, and for $h=2$ the assertion is immediate. Thus @stability leaves fewer than $100d$ rows outside full blocks at any maximizer.

  Enumerate all $d$-regular remainder squares $Y$ without a full block of orders $m<100d$, $m<=n$, $m equiv r mod d$. Write $t=(n-m) slash d$. Let $F_Y$ be the number of all-one rectangles in $Y$, weighting each $a times b$ rectangle by $binom(d,a)binom(d,b)$ for $a,b>=1$. After adjoining $t$ full blocks the exact nonzero count is
  #eq[$ binom(t,2) H^2 + t F_Y + B_1 (Y)-1. $] <residual>
  Indeed a move has two all-one rectangles of the same shape and zeros across them. Each all-one rectangle lies in one block or in $Y$. In distinct components the cross terms vanish automatically. This proves @residual by considering whether zero, one or both rectangles lie in $Y$.

  Testing all squares and counting all rectangles and moves by subsets requires $2^(O(d^2))$ operations with bit lengths polynomial in $d+log n$. Return the winning remainder and the number of full blocks. For each residue the candidates have a common quadratic term. Their differences are integer affine functions of $h$, so the winning set eventually stabilizes. For instance all candidates are available at $h=99$ and their move counts are between zero and $binom(100,2)H^2$ by @anchor-bound. Thus $h>=99+4950 H^2$ suffices for the largest slope to win, breaking ties by the value at $99$.
]

= The two competing rectangles <shapes>

Assume $n/3<d<n/2$. Mark four lines as in @anchors. Use the original disjoint candidate classes determined by $(0,1)$ and $(1,0)$ on the opposite anchors. The enlargement in the preceding count ends there. For a list $U$ of candidates, possibly thinned on either side, write $a_+,a_-$ for its two row counts and $b_+,b_-$ for its column counts. All are at most $d$. The number of balanced choices, allowing an empty choice on either side and ignoring the entries of $X$, is
#eq[$ W(U)=binom(a_++a_-,a_+)binom(b_++b_-,b_-) $] <balanced>
by Vandermonde. We no longer require the anchors themselves to be selected. Call a cell a conflict if $X$ has the wrong bit for the two signs there.

== Paying for zeros in the outer corner <outside>

A large exact checkerboard has to leave a nonnegative number of zeros in the remaining corner. This prevents all four classes from reaching size $d$. Write $E$ for the number of conflicts and $C$ for the actual number of zeros in the corner *outside both* lists. Put
$ u=frac(a_+ + b_+,2), quad v=frac(a_- + b_-,2), quad x=q-u, quad y=q-v. $
The two bounds we will use are
#eq[$ C-E &<= sum_(sigma in {+,-}) (q-a_sigma)(q-b_sigma)-q z
        <= x^2+y^2-R^2, \
      log W(U) &<= F(a_+,a_-)+F(b_+,b_-)<=2F(u,v). $] <corner>
Indeed count all $n q$ zeros, subtract the zeros on the specified rows and on the specified columns, then add back their intersection. It has at most $a_+ b_++a_- b_-+E$ zeros. Use the arithmetic-geometric mean inequality on each product in the first line. For the second line use the binomial bound and concavity of $F$, taking $0 log 0=0$.

In particular when $E=0$ the point $(x,y)$ lies on or outside a circle of radius $R$, with $x,y>=z$. Since $F$ increases in both arguments, its maximum occurs on the arc itself. To see this move towards $(z,z)$, which is inside because $q>2z$.

== The maximum on the arc <arc>

#lemma[
  The maximum of $2F(q-x,q-y)$ for $x^2+y^2=R^2$ and $x,y>=z$ is the second case of @branches.
] <two-ends>
#proof[
  Take $x<=y$ by symmetry. Write $u=s+w$, $v=s-w$, $t=w slash s$ and $v_0=q slash s-1$. Along the arc
  $ w^2=R^2 slash 2-(q-s)^2, quad frac(dif t^2,dif s)=frac(q(n-2s),s^3). $
  The largest deficit is $sqrt(d z)<=q/2$, so $q/2<=s<=n/2$. Thus $0<=v_0<=1$ decreases and $t$ increases. In the interior $w'=v_0 slash t$. Differentiate and expand the logarithms to get
  $ frac(dif,dif s) frac(F(s+w,s-w),2)
  =log 2-v_0+sum_(j>=1) (frac(1,2j)-frac(v_0,2j+1))t^(2j). $
  Every summand is nondecreasing and $t<1$, so $F(s+w,s-w)$ is convex along this parametrization. The endpoints are $x=y=R slash sqrt(2)$ and $(x,y)=(z,sqrt(d z))$. They give the two displayed candidates in @branches.
]

== Building both shapes <realize>

At either endpoint put $A=floor(q-x), B=floor(q-y)$ and $c=n-A-B$. Use the same sizes $A,B$ for the signs on each side. Put zeros on equal signs and ones on opposite signs. This prescribes a square of side $A+B$.

#let example-tile(rows) = grid(
  columns: (8.6pt,)*12, rows: (8.6pt,)*12, gutter: .85pt,
  ..rows.enumerate().map(((i,row)) => row.clusters().enumerate().map(((j,cell)) => {
    let fixed = i < 8 and j < 8
    rect(width: 8.6pt, height: 8.6pt,
      fill: if cell == "1" { if fixed { teal } else { red } } else { soft },
      stroke: .3pt + linecol)
  })).flatten()
)
#figure(
  grid(columns: 2, column-gutter: 44pt, row-gutter: 4pt, align: center,
    example-tile(("000011111000","000011110100","000011110010","000011110001","111100001000","111100000100","111100000010","111100000001","100010001110","010001001101","001000101011","000100010111")),
    example-tile(("000001111100","000001110011","000001111100","000001110011","000001111100","111110000000","111110000000","111110000000","101010000011","101010001100","010100001011","010100000111")),
    [Equal classes, $4+4$], [Unequal classes, $5+3$]),
  caption: [Order 12, line sum five. Inside the prescribed square the ones are teal. The remaining ones complete the margins. The two constructions guarantee 4,761 and 3,025 moves inside their squares. Counting all moves gives 11,119 and 17,762, respectively.],
) <two-tables>

Each specified row still needs $d-B$ or $d-A$ ones, between zero and $c$. Place these consecutively, cycling through the $c$ remaining columns and continuing from row to row. Transpose these placements for the other strip. The remaining row demands in the corner now differ by at most one, and so do the column demands. Their common total $m$ satisfies
$ m=d z+2(d-A)(d-B)>=0, quad
 c^2-m=(q-A)^2+(q-B)^2-q z>=0 $
by rounding down. Thus both lists fit the corner. Cycle through its columns once again to fill the row demands and permute columns within the corner if needed to match their demands.

Independent nonempty balanced choices on both sides give $(binom(A+B,A)-1)^2$ distinct moves. Each unrounded size is at least $n/4$, so rounding costs $O(1)$ in entropy. Stirling’s formula at the better endpoint gives
$ M(n,d)-1>=c_0 e^G slash n $
for an absolute $c_0>0$. This is the lower bound in @universal. A given center may contain many competing rectangles. @upper counts all its moves together.

= Where the preferred shape changes <limits>

In @two-tables the rectangle guaranteeing more moves gives the smaller actual ball. The comparison of the two expressions in @branches concerns the leading exponential rates. Within the middle range they cross only once.

#proposition[
  There is a unique $p_* in (1/3,1/2)$ such that the first expression in the maximum in @branches is larger for $1/3<d slash n<p_*$ and the second for $p_*<d slash n<1/2$. Numerically $p_*$ is about $0.397364$.
] <crossing>
#proof[
  Put $u=sqrt(z slash d)$ and $w=u(1-u)$, so $d slash n=1 slash (2+u^2)$. Expanding $log(1-w)$ and $log(1-w slash 2)$ gives
  $ F(1,1-w)=(2-w)log 2-w^2 C(w), quad
    C(w)=sum_(j>=2) frac(1-2^(1-j),j(j-1)) w^(j-2). $
  Since $q-sqrt(d z)=d(1-w)$, subtract the first expression from the second and divide by $2d u(1-u)^2$. Rationalizing the square root gives
  $ frac(log 2, sqrt(2+2u^2)+1+u)-u C(w). $
  On $0<=w<=1/4$ we have $C>=1/4$ and $C'<=1 slash (6(1-w))<=2/9$, using $(j-2) slash (j(j-1))<=1/6$ for $j>=3$. Thus $u C(u(1-u))$ increases strictly. The difference after division decreases from a positive to a negative value as $u$ runs from zero to one. This proves uniqueness and the comparison.
]

For $z=n-2d=o(n)$, $z>=1$, the asymmetric shape gives the larger exponent. Its two capacities have sum $n-sqrt(d z)$ and difference $sqrt(d z)-z$. Taylor expansion of binary entropy about $1/2$ in @universal gives
$ log(M(n,d)-1)=(2n-sqrt(2n z))log 2-z slash 2-log n
       +O(1+z^(3 slash 2) slash sqrt(n)). $
Indeed writing the sum and difference as $S,D$ gives $2F=2 S log 2-D^2 slash S+O(D^4 slash S^3)$. At odd order one can come within $1/2$ of the half degree, but the logarithm in bits still loses $sqrt(2n)+O(1)$ against $2n-log_2 n$.

For $d$ not dividing $n$, @finite-search gives an exact algorithm. The search over remainder squares can be large. We lack a general closed formula for its answer. For radii above one the comparison in @ratio uses half-full lines.

#show: appendices

= Counting all compatible choices <upper>

We complete the upper bound in @universal for $n/3<d<n/2$. Put $T=e^G slash n$. Fix anchors as in @anchors. It suffices to bound by $O(T)$ the number of compatible balanced choices in their four classes. The final paragraph cancels the cost of naming anchors.

The issue is that a large candidate rectangle need not be free of conflicts. We first measure how much its extra size can gain. Conflicts spread across many vertices reduce the number of compatible choices directly. For the others we will remove part of the list and use the zeros left outside.

== Allowing imperfect rectangles <imperfect>

Let $t(U)=4d-abs(U)$ for any sublist, where $abs(U)$ counts all its rows and columns. We use $W,E,C,x,y$ from @outside. For an absolute $lambda>0$,
#eq[$ W(U)<=C_0 T cases(
   e^(-lambda t(U)) quad & t(U)>=4R,
   e^(-lambda n) quad & "a class has size at most " n/16.
  ) $] <coarse>
Each bound holds under its own condition. Indeed $G slash log 2$ is at least $4q-2sqrt(2) R$, which exceeds or equals $2d+q$ by $(sqrt(q)-sqrt(2z))^2$. Use $W<=2^(4d-t(U))$ in the first case and $R>=sqrt(n/2)$. In the second case one binomial in @balanced is at most $(16e)^(n slash 16)<=2^(3n slash 8)$, and the other at most $2^(2d)$. Both savings absorb the factor $n$.

#block(breakable: false)[
#lemma[
  If $t(U)<8R$ and every class has size at least $n/32$, then
  #eq[$ W(U)<=C_1 T exp(10 E slash R-C slash (100R)) $] <radial>
  for an absolute $C_1$.
] <price>
]
#proof[
  Stirling in @balanced and @corner give $W(U)<=C_2 e^(2F(u,v)) slash n$. Put $rho=sqrt(x^2+y^2)$.

  When $rho<R$ move $(x,y)$ radially out to the arc of @two-ends. Both coordinates stay at least $z$, hence finish at most $sqrt(d z)<=q/2$. The partial derivatives of $2F$ along the segment are at most $2log 17<6$. The entropy lost is therefore at most
  $ 9(R-rho)<=9(E-C) slash R $
  by @corner. This proves the required upper estimate.

  When $rho>=R$ move toward $(z,z)$ up to the arc. Both capacities increase. Each partial derivative is at least $2log(17/16)>1/10$, so the gain is at least $(rho-R) slash 10$. Since $x,y<=z+t(U) slash 2<5R$, we have $rho+R<9R$. If $C>E$, the gain is at least $(C-E) slash (90R)$ by @corner. Otherwise the bound $2F(u,v)<=G$ suffices.
]

== Removing lines with many conflicts <heavy>

For fixed anchors let $N(U)$ count all balanced choices within $U$ avoiding conflicts, allowing empty choices. We explain how to discard lines with many conflicts without having to sum over all possible large sublists.

Put $b=2^(-20)$ and let $H$ denote binary entropy. Fix $0<epsilon<1/64$ so small that
$ H(epsilon)+epsilon log 32<min(lambda/4,b slash 8192). $
Set $D=(4 slash epsilon)^(1 slash b)$. Choose $U$ among all sublists maximizing
$ N(U) D^(min(t(U) slash R,9)). $
The weight rewards deleting lines. In particular, selecting a line with many conflicts will be rare, since it requires leaving all its conflicting neighbors unused. The weight lies between one and the absolute constant $D^9$. Thus it suffices to prove $N(U)=O(T)$ at this maximizer. By @coarse we can assume $t(U)<8R$.

Let $B$ consist of lines of $U$ with more than $b R$ conflicts within $U$, put $L=U without B$ and $s=abs(B)$. In a uniform compatible balanced choice on $U$, each line of $B$ is selected with probability at most $epsilon/4$. Selecting it forbids its conflict neighbors. Forgetting those absent neighbors injects such choices into the choices on the list with the neighbors deleted. This deletion raises the capped exponent by at least $b$ since $t(U)<8R$. The maximizing property thus bounds the ratio of counts by $D^(-b)$.

Let $B_0$ consist of lines in $B$ with fewer than $b R slash 4$ conflicts to $L$. Write $g=abs(B_0)$. By Markov’s inequality at least half the choices have selected subset $J$ in $B$ satisfying
#eq[$ abs(J)<=epsilon s, quad abs(J inter B_0)<=epsilon g. $] <few>
It suffices to count these choices.

There are at most $exp(s H(epsilon))$ choices of $J$. If $t(L)>=8R$, then $t(L union J)>=(1-epsilon)t(L)>=4R$. Use @coarse on $W(L union J)$ and sum, as $s<=t(L)$. If some class of $L$ has size below $n/32$, that class in $L union J$ has size at most $n/16$ since $s<=2n$. Again @coarse suffices. We may now take $s<=t(L)<8R$ and every class of $L$ of size at least $n/32$.

== The savings from a matching and from the outer corner <payment>

Write $E,C$ for the conflicts and outside zeros of $L$. For fixed $J$ sample a uniform balanced choice in $L union J$, before imposing compatibility or requiring selection of all of $J$. We bound the joint event of compatibility and selection of $J$ under this law. There are at most $32^abs(J) W(L)$ unrestricted choices by binomial ratios.

*An omission bound.* Within a single sign class the probability of omitting $k$ specified lines is at most $(1-alpha)^k$ for $alpha=1/32$. Indeed on the row side take a uniform subset of size the negative class size. Select the positives inside it and the negatives outside it. This generates the uniform balanced choice. Both classes occupy at least an $alpha$ fraction of that side. Apply sampling without replacement, and repeat independently on the column side.

*Many disjoint conflicts.* In $L$ each line has at most $b R$ conflicts. Greedy matching gives at least $E slash (2b R)$ disjoint conflicts since each choice removes at most $2b R$ edges. At least a quarter have the same sign pair. Use these $l$ edges. Given the selected rows, if $k$ of the matched rows were selected we must avoid $k$ specified columns, at cost at most $(1-alpha)^k$. Expand this as a product of $1-alpha+alpha bold(1)["row omitted"]$ over the matched rows. Apply the omission bound term by term. This gives probability at most
$ (1-alpha^2)^l<=exp(-128 E slash R). $

*When $J$ meets $B without B_0$.* A specified vertex of this intersection requires the omission of at least $b R slash 8$ neighbors in a single sign class of $L$. This gives a second probability bound $exp(-b R slash 256)$ under the same unrestricted law. Take the geometric mean with the matching bound. By @radial the number for fixed $J$ is at most
$ C_1 T 32^abs(J) exp(-b R slash 512). $
The sum is $O(T)$ by @few, $s<8R$ and the choice of $epsilon$.

*When $J subset.eq B_0$.* Now $C>=b R g slash 8$. To see this take a row in $B_0$. It has more than $3b R slash 4$ conflicts to $B$. If at least $b R slash 4$ of these go to opposite signs, they are zeros outside $L$. Otherwise more than $b R slash 2$ go to the same sign. The same-sign column class of $L$ then has size at most $d-b R slash 2$. The row has at most $d-b R slash 2$ zeros on this class and fewer than $b R slash 4$ on the other class of $L$. Thus at least $q-d+b R slash 4$ zeros lie outside $L$. Apply the same argument to columns and divide by two for possible double counting.

Thus @radial and the matching bound give at most $C_1 T 32^abs(J) exp(-b g slash 800)$ choices per $J$. Summing over $abs(J)<=epsilon g$ costs a factor at most $exp(g(H(epsilon)+epsilon log 32))$ including the power of 32. We have proved $N(U)=O(T)$ and hence the same for the original list.

*Forgetting the anchors.* Moves with $k,l>=n/64$ each have at least a constant times $n^4$ markings, canceling the at most $n^4$ choices of anchors. The rest have at most
$ 2exp(2n H(1/64)) 2^(2d) $
choices per marking by counting the two small subsets on one side and allowing every subset on the other. Since $2H(1/64)<(log 2)/2$ and $G>=(2d+q)log 2$, even after multiplication by $n^4$ this is $O(T)$. This finishes @degrees-thm. #h(1fr)$square$

= Why the fourth center depends on the radius <fourth>

The three largest balls in @main have the same centers for every fixed radius once $n$ is large. That pattern ends with the third.

#proposition[
  Under the hypotheses of @main, fourth place goes to $X_6$ at $r=1,2$. For $r>=3$ it goes to the result of two switches on $X_0$ sharing exactly one line. Each answer is unique up to permutations and transposition.
] <fourth-place>
#proof[
  Use $j=6$ in @leaders-proof. Unbalanced signs or at least six active vertices on one side give a limiting ratio at most $z_6$, with a uniform gap unless the graph is the corresponding rectangle.

  Suppose then that the signs balance and there are at most five active vertices on each side. Direct the error edges with positive sign product from rows to columns and the others from columns to rows. At every vertex indegree equals outdegree. Decompose the edges into simple directed cycles. The signs alternate on the successive rows of a cycle. Thus the only possible lengths here are four and eight.

  Work in either orientation with $c(x,y)$ the fraction of column letters compatible with both row letters $x,y$. Put $z=E c(x,y)^2=z_2$ with independent uniform letters, using @rectangle. An eight-cycle has probability
  $ E_(x,w) (E_y c(x,y)c(y,w))^2<=z^2 $
  by Cauchy–Schwarz. Two disjoint four-cycles also have probability $z^2$. Two four-cycles sharing just a row, as in the last example of @partition, have probability
  $ E_x (E_y c(x,y)^2)^2>z^2 $
  since the inner mean varies with $x$. The same comparison holds on sharing a column. Each extra edge reduces the probability strictly. If every two cycles share two vertices, they share a pair on one side since they are edge-disjoint. A third cycle sharing two vertices with each would have to use that pair too, requiring six vertices on the other side. This leaves only the earlier cases.

  Let $m=r+1$. For a shared row labeled from $A$, the inner mean is $(r+4) slash (4m)$ at zero and $(r+7) slash (16m)$ otherwise. For a row from $Q$ with $u$ zero coordinates, sum over the common zeros with the other row to get $(u+1)(u+4) slash (4m^2)$. Square and average, using $u tilde.op Bin(r,1/2)$ in the latter case. The resulting average over orientations is
  $ f_r=frac(2r^4+57r^3+402r^2+883r+512,512m^4). $
  Expanding @rectangle gives
  $ frac(8192m^6,r)(z_6-f_r)=6775+13031r+1305r^2-1937r^3-712r^4-30r^5. $
  For example one may evaluate the binomial moments in these two expansions by writing powers as sums of falling factorials. The right side divided by $r^2$ decreases strictly and changes sign between two and three. The shared-line case is feasible by taking two rows opposite in sign to the common row and a disjoint pair of opposite columns for each switch. Their signs are forced up to permutations and simultaneous reversal. Apply @ratio-eq to finish.
]

#verification[
  #lean-intro

  *Checked in Lean.* In #comparison("RegularBalls"), `radius_one` proves @anchor-bound at every table. The statement `radius_one_eq` characterizes equality by identical or disjoint row supports. The other two statements, `blocks_dvd` and `extremizer`, prove the divisibility condition and give a table attaining equality for every positive divisor. #comparison("BallsDegrees") proves @degrees-thm in full, and #comparison("BallsOuter") adds that the bound is sharp for $d=o(n)$. #comparison("BallsStability") proves @stability. #comparison("BallsSwitch") proves the counts in @switch. #comparison("BallsFiniteSearch") proves the reduction to a finite search in @finite-search and the quadratic growth, and #comparison("BallsBitCount") proves its bound on bit operations for a program written out in the statement.

  #comparison("BallsRectangle") proves @rect-value. #comparison("BallsCorner") proves @corner, #comparison("BallsTwoEnds") proves @two-ends, #comparison("BallsCrossing") proves @crossing and #comparison("BallsPrice") proves @price. #comparison("BallsSharedLine") proves the exact comparison of the two patterns behind @fourth-place. #comparison("BallsTwoTables") proves the counts for the two tables in @realize, and #comparison("BallsNearHalf") proves the estimates near half density in @limits.

  *The half-full model.* #comparison("BallsLeaders") proves @main with @leaders, #comparison("BallsFourthPlace") proves @fourth-place, and #comparison("BallsSpectrum") proves the theorem in @spectrum with the display for the derived sets. #comparison("BallsSigns") proves @one-pattern with @fixed-signs and @product. #comparison("BallsBalance") proves the lemma in @fourier. #comparison("BallsWeights") proves the theorem in @weights with @ratio-eq and both inequalities. #comparison("BallsLabels"), #comparison("BallsRelative") and #comparison("BallsFamilies") prove the other estimates there. #comparison("BallsConcentration"), #comparison("BallsFourthPattern"), #comparison("BallsPlaces") and #comparison("BallsUniformGap") prove the comparisons of error patterns in @leaders-proof and @fourth, with a gap that is uniform in $n$. #comparison("BallsCenters") proves which tables have no errors or a rectangle of errors, and #comparison("BallsFinitePattern") the formulas in @partition. #comparison("BallsPictures"), #comparison("BallsLogarithm") and #comparison("BallsRandomCenter") prove the statements around @main in @intro. Nothing is assumed. The inequality #cited("KW")[Theorem 1] and the case of equality in #cited("KT") are taken from the Lean proofs of Paper 5.

  *Proved only on paper.* Every numbered result is in Lean. What remains are remarks and steps inside the proofs. The two scalar-product inputs to @pivot and @types are also the level-zero results in Paper 5.

  *Differences.* #comparison("RegularBalls") takes arbitrary finite index sets for the square. It counts nonidentity changes with real difference rank at most one and clears the denominator $2d^2$. The upper bound holds even above half density. For $n/2<d<n$ complementation gives a sharper estimate. In #comparison("BallsBitCount") an operation on numbers with $s$ bits in all costs $(s+1)^2$, while copying and branching are free.

  *Computed.* The programs `largest_balls.py` and `line_fibers.py` reproduce @three and @two-tables by counting balanced signed supports at radius one. The first also checks the sign change in @crossing by rational bounds on the two series for $C$ and $log 2$ and an integer square root enclosure. It puts the crossing in $(0.39736395685,0.39736395686)$. The program `pattern_ratios.py` evaluates the finite graph probabilities in @weights and @spectrum by grouping equal nonzero letters. The enclosure and the finite examples are illustrative. The proofs of the estimates and uniqueness use neither.

  #lean-checks(statements: 88, "RegularBalls", "BallsOuter", "BallsStability", "BallsSwitch", "BallsFiniteSearch", "BallsRectangle", "BallsCorner", "BallsTwoEnds", "BallsCrossing", "BallsPrice", "BallsSharedLine", "BallsDegrees", "BallsSigns", "BallsBalance", "BallsWeights", "BallsConcentration", "BallsFourthPattern", "BallsPlaces", "BallsUniformGap", "BallsCenters", "BallsLeaders", "BallsFourthPlace", "BallsSpectrum", "BallsFinitePattern", "BallsLabels", "BallsRelative", "BallsFamilies", "BallsPictures", "BallsLogarithm", "BallsRandomCenter", "BallsTwoTables", "BallsNearHalf", "BallsBitCount")
]

#ai-disclosure()

#references()

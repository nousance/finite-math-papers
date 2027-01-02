#import "../../template/article.typ": *
#let diam = math.op("diam")
#let gcd = math.op("gcd")
#show: article.with(
  title: "What makes a dense random regular digraph singular?",
  short: "Singularity of a regular digraph",
  category: "Probability and combinatorics",
  series: "Companion to Paper 8",
  issued: datetime(year: 2027, month: 1, day: 1),
  version: 1,
  status: "published",
  keywords: ("random regular digraphs", "singularity probability", "fixed margins", "integer relations"),
  msc: ("60B20", "05C80", "15B52", "05C50"),
  abstract: [
    Choose a uniform directed graph on $n$ labelled vertices with every in-degree and out-degree equal to $d$, allowing loops. For $n/6<=d<=5n/6$ its adjacency matrix is singular with probability asymptotic to $n(n-1)(e^(-1)+bold(1)[2d=n] e) slash binom(n,d)$. The contribution without two equal or complementary rows or columns is exponentially smaller. For $0<p=d/n<1$ the equivalent holds whenever $3p(1-p)log 3>=H(p)$, with $H$ binary entropy in nats, and extends a further distance of order $sqrt(n log n)$ in the degree. We fix all but three rows and count the possible null lines in a plane.
  ],
)

= Introduction <intro>
#opening[
  Suppose $n>=4$ is even and each vertex sends and receives exactly $n/2$ edges. Two vertices with the same outgoing neighbors make the adjacency matrix singular. So do two vertices with opposite lists, each vertex occurring in exactly one list. An opposite pair sums to the ones vector, also $2/n$ times the sum of all rows. Both accidents can happen with incoming edges too. Do these four possibilities explain almost all singularity? We show that they do. One consequence is a jump. Increase the common degree by one and opposite lists become impossible. The probability of singularity drops by a factor tending to $1+e^2$, about $8.39$ (@jump).
]

Choose $X$ uniformly among binary $n times n$ matrices with every line sum equal to $d$. Let $D=n-rk X$ over $bb(R)$. Two rows or two columns are _linked_ if equal or complementary. Put $p=d/n$, $s=p(1-p)$ and
$ H=H(p)=-p log p-(1-p)log(1-p), quad mu=3s log 3. $

#theorem(main: true)[
  For any fixed $nu>0$, uniformly over $0<p<1$ with $mu-H>=nu$,
  #eq[$ pr(D>=1) tilde.op pr(D=1) tilde.op
    frac(n(n-1),binom(n,d))(e^(-1)+bold(1)[2d=n] e) $] <answer>
  as $n arrow.r infinity$. For some $c=c(nu)>0$ and all large $n$,
  #eq[$ pr(D>=1 " and no link") <= e^(-n H-c n). $] <nolink>
  In particular both statements hold uniformly for $1/6<=p<=5/6$.
] <main>

#caveats[
  The strict surplus gives the exponential error in @nolink. At both endpoints and a little beyond, @endpoint-theorem gives @answer with a weaker bound on singularity without a link. The leading factor remains open at fixed densities with $mu<H$. Forbidding loops gives the same equivalent with a small relative correction (@loops). No numerical cutoff is supplied. At $n=4$, $d=2$ the expression on the right of @answer exceeds six.
]

== Relation to Paper 8 <prior>
Jain, Sah and Sawhney #cited("JSS4")[Theorem 1.1] proved exponential decay for singularity and pointed out the obstruction from identical rows. Liang, Yu and Yu #cited("LYY")[Theorem 1.1] gave an exponential bound for every corank. Paper 8, _The singularity probability of dense random regular digraphs_, gives $-n H+O_eta (log n)$ for the logarithm when $eta<=p<=1-eta$. Its Theorem A.1 also gives @answer throughout the range considered here and in a wider band at the endpoints. We give the three-row argument using only the earlier sections of Paper 8. In the strict interior it gives the exponential saving in @nolink. At the endpoints @endpoint-theorem uses a pair and then a third row, whereas Paper 8 chooses triples jointly.

For the proof fix $0<eta<=1/2$ with $eta<=p<=1-eta$. The condition of @main implies this for some $eta=eta(nu)$. Call an event _negligible_ if its probability is at most $e^(-n H-c n)$ for some fixed $c>0$ and all large $n$. Such bounds survive polynomial unions after decreasing $c$. Put
$ Z=X-p bold(1) bold(1)^top, quad
  cal(E)={D=1 " and every minor of order " n-2 " of " Z " is nonzero"}. $

*Why this event?* Paper 8, Theorem 1.1 at deficiency two, makes $D>=2$ negligible. With $D=1$ a vanishing minor of order $n-2$ puts some $e_i-e_j$ in the centered row or column space, as explained after its Theorem 14.1. This gives the sparse vector condition of Lemma 14.2 there. Thus $D=1$ with a vanishing minor and no link is negligible. A link forces a vanishing minor for $n>=4$, by taking both linked rows or columns. Theorem 14.1 and §14.2 of Paper 8 give @answer for the part with a vanishing minor. To prove @main it remains to show $pr(cal(E))$ is negligible.

== Outline of the proof <outline>
Expose all but three rows. For each column with one or two ones still to place there are three choices. On $cal(E)$ outside a negligible event the mixed columns give at least $exp((mu-epsilon)n)$ regular completions for any fixed $epsilon>0$. The loss is affordable for $epsilon<nu$ (@surplus). For a suitable triple only $e^(o(n))$ completions survive our tests.

There are two reasons for this small number. The right null vectors all lie in one plane. If two of their lines differ, an integer calculation keeps the lines apart. If the lines coincide, typically the three rows differ only by a permutation. We give the plane argument first in @plane and finish the count in @count. It costs a common divisor of two differences. We show how to choose the rows to keep this cost small in @arithmetic, using a concentration bound proved in @atom. The consequences for degree changes and loops are in @effects. At the endpoints, we gain extra choices by selecting rows with more disagreements than usual (@endpoints).

#let entropy-gap() = {
  let w = 368pt
  let x(p) = 40pt + w*p
  let y(g) = 83pt - 535pt*g
  let gap(p) = if p == 0 or p == 1 { 0 } else {
    3*p*(1-p)*calc.ln(3) + p*calc.ln(p) + (1-p)*calc.ln(1-p)
  }
  let mark(p, g, body, dx: 0pt, dy: 0pt, color: aside) = place(
    top + left, dx: x(p)+dx, dy: y(g)+dy,
    text(font: "Liberation Sans", size: 8.8pt, fill: color, body),
  )
  block(width: 100%, height: 143pt, breakable: false, {
    place(top + left, dx: x(1/6), dy: 6pt,
      rect(width: w*2/3, height: y(0)-6pt, fill: soft))
    for g in (0, .05, .1) {
      place(top + left, line(start: (x(0), y(g)), end: (x(1), y(g)),
        stroke: if g == 0 { .75pt + aside } else { .5pt + linecol }))
      mark(0,g,str(g), dx: -25pt, dy: -5pt)
    }
    for p in (0, 1/6, .5, 5/6, 1) {
      place(top + left, line(start: (x(p), y(0)), end: (x(p), y(0)+4pt), stroke: .6pt + aside))
      let lab = if p == 0 { "0" } else if p == 1 { "1" } else if p == .5 { "1/2" } else if p < .5 { "1/6" } else { "5/6" }
      mark(p,0,lab,dx: if p in (0,1) { -2pt } else { -6pt },dy: 23pt)
    }
    mark(.5,0,[Degree fraction $p=d/n$],dx: -43pt,dy: 40pt)
    mark(0,.135,[$mu-H$],dx: -31pt,dy: -4pt)
    mark(.5,.069,[More choices than needed],dx: -51pt,dy: -6pt,color: teal)
    let points = range(241).map(i => (x(i/240), y(gap(i/240))))
    for (u,v) in points.windows(2) {
      place(top + left, line(start: u, end: v, stroke: (paint: teal, thickness: 1.6pt, cap: "round")))
    }
  })
}
#figure(
  entropy-gap(),
  caption: [The surplus in the exponent from three rows. Wherever the curve is positive the count gives a strict saving. The shaded interval is a convenient range with a uniform saving (@interval).],
) <surplus>

= How many null lines can occur? <plane>

On $cal(E)$ the centered matrix $Z$ has rank $n-2$, since centering removes just the constant direction. The kernel of $Z^top$ is spanned by the constants and an integer vector $a$ with
$ X^top a " constant", quad gcd{a_i-a_j:i,j<=n}=1. $
To obtain $a$, take a nonzero column of the adjugate of $X^top$, translate one entry to zero and divide by the gcd. The differences are unique up to a common sign, by Bézout’s identity. All entries are distinct. Otherwise a nonconstant relation translated to vanish at two positions would contradict the independence of the other $n-2$ centered rows.

Define $b$ the same way on the right. Let $diam(a)$ be the largest absolute difference. Both diameters are at most $e^(2n log n)$ by the cofactor formula and Hadamard’s inequality. Transpose if needed so that $diam(a)>=diam(b)$.

We use the following elementary bound. For a matrix of rank two, it replaces a count of angles by a count of slopes.

#lemma[
  Let $R$ be a real matrix of order $m$ and rank at most two, with zero diagonal. If $abs(R_(i j))<=M$ for an integer $M>=1$, and $abs(R_(i j)R_(j i))>=1$ whenever $i!=j$, then $m<=4M+2$.
] <slopes>
#proof[
  For $m>=2$ the principal minors of order two are nonzero, so the column space has dimension two. In any basis of that space choose columns $u,v$ maximizing the absolute determinant. Write column $i$ as $alpha_i u+beta_i v$. Replacing either basis column shows $max(abs(alpha_i),abs(beta_i))<=1$.

  If $abs(alpha_i)>=abs(beta_i)$ use the slope $t_i=beta_i slash alpha_i$ in $[-1,1]$. For two such indices the zero diagonal gives
  $ R_(i j)=alpha_j (t_j-t_i)v_i, quad R_(j i)=alpha_i (t_i-t_j)v_j. $
  Hence $1<=M^2 abs(t_j-t_i)^2$ for distinct indices. At most $2M+1$ slopes fit. Interchange $u,v$ to count the rest.
]

#proposition[
  Fix three ordered positions $i,j,k$ and all rows outside them. Consider completions in $cal(E)$ satisfying
  #eq[$ abs(a_i-a_j)=diam(a)>=diam(b), quad
     g=gcd(abs(a_i-a_j),abs(a_i-a_k))<=G $] <marked>
  for a fixed positive integer $G$. At most $4G n^2+2$ different right null lines of $X$ occur.
] <lines>

#proof[
  *One plane.* Take one completion per line. For each completion use the integral representative
  $ z=n b-(sum_l b_l)bold(1), quad X z=0, quad
    norm(z)_infinity<=n diam(b). $
  The $n-3$ fixed centered rows are independent and have sum zero within each row. Their orthogonal complement inside $bold(1)^perp$ is a plane containing every $z$.

  *Three integers.* Let $X'$ be a different representative and use primes for its quantities. The vector $X z'$ vanishes off the three marked positions. Its entries $x,y,w$ there are integers, at least one nonzero since the lines differ. They satisfy
  $ x+y+w=0, quad a_i x+a_j y+a_k w=0 $
  by the column sums and the constant image of $a$. Consequently
  $ (a_i-a_k) w=-(a_i-a_j)y. $
  Thus $w!=0$ and $a_i-a_j$ divides $g w$. In particular
  #eq[$ frac(diam(a),G)<=abs(w)<=n^2 diam(a'). $] <integer-gap>
  The upper bound follows from the entries of $z'$. The lower bound uses the gap of the table doing the multiplication, the upper bound that of the vector being multiplied.

  *One matrix.* Put $R_(X X')=G (X z')_k slash diam(a')$, also for $X=X'$. This has zero diagonal and rank at most two, since its columns are evaluations of the same family of linear functionals on vectors in the plane. All entries have magnitude at most $G n^2$. For $X!=X'$ the two lower bounds in @integer-gap, one in each direction, give $abs(R_(X X')R_(X' X))>=1$ by cancellation of the diameters. Apply @slopes.
]

= Counting the completions <count>

The plane argument counts lines. We next show that outside a negligible event at most six completions give the same line. The tool is a test for a short list of prescribed vectors. We give the deduction from Paper 8 so the test can also be applied to rows selected after seeing $X$.

== A test for lists of vectors <list>
#lemma[
  Fix an integer $j>=1$ and $epsilon>0$. Prescribe at most $exp((j H-epsilon)n)$ lists, each of $j$ independent rational vectors of sum zero. It is negligible that $cal(E)$ holds and the centered row space contains a whole list. The same holds for the column space.
] <list-test>
#proof[
  We give the column proof. On $cal(E)$ both parities of $a$ occur more than $floor(n^(1 slash 4))$ times outside a negligible event. See “What remains for squares” in the proof of Lemma 14.2 of Paper 8. It treats the full relation space on each side. A short parity word forces a link outside the error before any sparse-vector assumption is imposed.

  Translate and divide by an odd entry to normalize $a$ at two positions to $0,1$. Its entries now have odd denominators. When a list lies in the column space, its common orthogonal space has dimension $n-j$ and contains the normalized vector and the constants. Hence prescribing the two coordinates gives two independent equations. The solutions with odd denominators are a translate of the odd-denominator points of a rational space of dimension $n-j-2$. By the coordinate choice in Lemma 4.1 of Paper 8 these give at most $g^(n-j-2)$ reductions modulo any power of two $g$.

  Apply Lemma B in §14.1 of Paper 8 with $n$ rows and final modulus $G_*=2^floor((1-delta)n H slash log 2)$. At earlier precisions allow all normalized arrays. At the last take the union over the prescribed lists. Every array admits at most $n$ constant targets, since the sum of the targets is fixed modulo the current modulus by the row sums. Conditioning on the margins using Lemma 3.1 there, the probability is at most
  $ e^(o(n)) (exp((j H-epsilon)n) G_*^(-j-1) + e^(-omega(n))). $
  This includes the polynomial choices of pivots. Take $(j+1)delta log 2<epsilon/2$.
]

#lemma[
  Fix $h$ and $gamma>0$. Outside a negligible event on $cal(E)$, any $h$ distinct rows or any $h$ distinct columns have every pattern frequency within $gamma$ of its independent Bernoulli value. For any three row positions, fixing the other rows and the right null line leaves just permutations of the three rows.
] <patterns>
#proof[
  At any fixed length $j$ the number of ordered lists of weight-$d$ binary vectors with some atypical pattern is at most
  $ 2^(j+1) exp((j H-2gamma^2)n). $
  Indeed every such list has independent-entry probability $e^(-j n H)$, and Hoeffding’s inequality applies to the count of each pattern. Center each vector. By @list-test this excludes all atypical lists with independent centered vectors in the row space of $Z$, and likewise on the column side. For the actual rows and columns independence follows from the minor condition.

  For the final claim use this test at lengths three and four and tolerance less than $eta^4/2$. Consider another completion with the same right line. Every replacement row after centering lies in the original centered row space, since it is orthogonal to the constants and the given line. It has to be zero before centering wherever the old triple is $000$, by the column sums. Thus it cannot extend the old centered triple to an independent list of length four. Such a list would exhibit the pattern $0001$.

  Before centering, the new row is therefore an affine function of the old three bits. All eight old patterns occur. The function takes $000$ to zero and $111$ to one, and each unit vector to zero or one. It must select exactly one of the three inputs. Looking at the singleton patterns shows each input is used once.
]

*Why exclude atypical lists?* Fix all but rows $1,3,14$ in the order-14 example of Paper 8, Proposition 14.3. The original triple exhibits all eight bit patterns. Yet among $4 thin 653$ regular completions there are $18$ in $cal(E)$ with its right null line. They form three different triples up to permutation. The example illustrates why we test patterns also on a possible fourth row.

== The remaining arithmetic input <choose>

Write $g_(i j k)$ for the greatest common divisor of $abs(a_i-a_j)$ and $abs(a_i-a_k)$. To control the number of lines, we need to choose $k$ with small $g_(i j k)$ after fixing $i,j$.

#lemma[
  On $cal(E)$ outside a negligible event, for every pair $i!=j$ all but $O(sqrt(n)(log n)^21)$ positions $k$ distinct from both satisfy
  #eq[$ log g_(i j k)<=sqrt(n). $] <third>
  The same holds on the right.
] <selection>

We prove @selection in @arithmetic. For now we need just one third row for a pair attaining the diameter. In @endpoints we will need many choices.

#proof(of: [@main assuming @selection])[
  Put the larger diameter on the left. Mark two rows attaining it and any $k$ satisfying @third. For each of at most $2n^3$ choices fix the other rows. Count _all_ regular completions if any survive.

  #block(breakable: false)[
    #set par(justify: false)
    #table(columns: (1fr, 2fr, 1fr), align: left,
      tcell[Ones needed], tcell[Possible entries in the three rows], tcell[Choices],
      [0 or 3], [`000` or `111`, respectively], [1],
      [1], [`100`, `010`, `001`], [3],
      [2], [`011`, `101`, `110`], [3],
    )
  ]

  By @patterns at least $(3s-2gamma)n$ columns are mixed, since $1-p^3-(1-p)^3=3s$. Let their number be $w$. Before imposing row sums we have $3^w$ choices. There are at most $(n+1)^2$ row-sum triples because the total is fixed. Equal row sums maximize the count by the balancing argument of Lemma 3.1 of Paper 8. Thus at least $3^w slash (n+1)^2$ completions are regular.

  Among them @lines with $G=ceil(e^sqrt(n))$ and @patterns give at most $6(4G n^2+2)$ surviving completions. They have conditional probability at most
  $ 6(4G n^2+2)(n+1)^2 3^(-w)<=exp(-n(mu-2gamma log 3)+o(n)) $
  since all regular completions are equally likely. Take $2gamma log 3<nu/2$, then average and sum over the marked positions and orientations. This makes $cal(E)$ negligible, as needed in @prior. The explicit interval follows from @interval below.
]

= Choosing the third row <arithmetic>

Fix a pair $i,j$. A prime power dividing $a_i-a_j$ contributes to the common divisor only if $a_k$ lies in the same residue class too. Small classes catch few choices of $k$. Large classes are rarer as the modulus grows. The key is to bound their _total_ cost across primes, even when they contain different positions.

Write $l=log n$, $A=n slash l^10$ and $kappa=eta slash 8$. Let $pr_p$ denote the independent Bernoulli law of parameter $p$. By Lemma 3.1 of Paper 8, for $m<=n$ tending to infinity the probability of any prescribed margins on an $m times n$ table is at most $B(m)e^(o(n))$, where
$ B(m)=(2pi s m)^(-n/2)(2pi s n)^(-m/2). $
Regularity of the square has probability $B(n)e^(o(n))=n^(-n)e^(O(n))$. Conditioning on it gives the uniform regular law.

== One bound for a new column <concentration>

For residues $v_1,dots,v_n$ modulo $q$ put
#eq[$ T(v)=max_(1<=b<=n) frac(1,q) sum_(z mod q)
    exp(-kappa sum_i norm(z(v_i-v_b) slash q)^2). $] <energy>
Here $norm(x)$ is distance to the nearest integer. Translating all entries by one residue preserves $T$.

Under $pr_p$ the probability of any prescribed inner product of a column with $v$ modulo $q$ is at most $T(v)$. Indeed
$ abs(1-p+p e^(2pi i x))<=e^(-8s norm(x)^2) $
by squaring and using $abs(sin(pi x))>=2norm(x)$. At frequency $z$ put $S=sum_i norm(z v_i slash q)^2$. By the triangle inequality the mean over $b$ of the squared-distance sums in @energy is at most $4S$. By convexity their mean exponential with coefficient $-kappa$ dominates $e^(-4kappa S)$. Average over $z$ and use Fourier inversion.

#lemma[
  On $cal(E)$ outside a negligible event, simultaneously for every integer $q>=2$,
  #eq[$ T(a mod q)<=max(2 slash q,e^(-2A)). $] <anti>
] <atom-lemma>

We prove this in @atom. In particular for $q<=e^(2A)$ each column costs at most $2 slash q$ for a given array passing @anti. For primes above $e^A$ we use the bound $2e^(-A)$ and limit the prime choices by exposing some columns first.

== The price of large classes <large>

For a size threshold $r>=2$ let $Q_P (r)$ be the largest power of the prime $P$ for which some residue class of $a$ contains at least $r$ positions. Use $Q_P (r)=1$ if no positive power qualifies. All $a_i$ are distinct, so these maxima exist and only finitely many exceed one. Set
$ r_0=ceil(l^20), quad V_r=n l^8 slash r. $

#proposition[
  Outside a negligible event on $cal(E)$, for $r=r_0,2r_0,4r_0,dots<=n$,
  #eq[$ sum_P log Q_P (r)<=V_r (1+log V_r). $] <product>
] <crowding>

#proof(of: [@selection assuming @crowding])[
  Fix $N=abs(a_i-a_j)>0$. Expand $log gcd(N,abs(a_i-a_k))$ as a sum of $log P$ over the common prime powers. Sum next over $k!=i,j$.

  Powers whose class at $a_i$ contains fewer than $r_0$ positions cost at most $r_0 log N<=2r_0 n log n$ in total. Those with class size in $[r,2r)$ cost at most $2r sum_P log Q_P (r)$, since each such power divides the corresponding maximum. Summing @product over the size bands gives
  $ sum_(k in [n] without {i,j}) log gcd(N,abs(a_i-a_k))=O(n l^21). $
  Divide by $sqrt(n)$ to obtain @third.
]

== Bounding the product <exposure>

We use one elementary determinant fact here and again in @encode. If an integer square matrix $U$ has nonzero determinant $D$, its kernel modulo $q$ has size at most $abs(D)$. Indeed $x mod q ↦ U x slash q mod U bb(Z)^m$ embeds it into $bb(Z)^m slash U bb(Z)^m$, a group of order $abs(D)$ for a matrix of size $m$. Hence the rank deficit modulo a prime $P$ is at most $log abs(D) slash log P$.

#proof(of: [@crowding assuming @atom-lemma])[
  *Primes above $e^A$.* We first exclude even one such prime with a class of size $r_0$. Choose $r_0$ positions in the class. Translate $a$ modulo $P$ to vanish on them. The result is nonzero by primitivity and annihilates all differences of columns.

  Expose a base column and $n-r_0$ others. We may choose them so their differences from the base have nonzero determinant on the other $n-r_0$ rows. Indeed those centered rows are independent, and column differences span the centered column space because the mean of the columns is $p bold(1)$. Sum over the positions chosen before each exposure. After it consider only prime divisors of this determinant. There are $O(n log n)$, and for $P>e^A$ the rank deficit is $O(n log n slash A)=o(r_0)$.

  Keep the space over $bb(F)_P$ of vectors vanishing on the chosen positions and annihilating the exposed differences. Expose the remaining $r_0-1$ columns one by one under $pr_p$. The dimension can drop at most $o(r_0)$ times. Before each column choose by a fixed rule a nonzero vector $v$ in the space with $T(v)<=2e^(-A)$. Discard this history if none exists. On a surviving table the true translate qualifies by @anti. If the dimension stays the same, the chosen vector must annihilate the next difference, costing at most $2e^(-A)$ by @concentration. Thus even allowing $2^(r_0)$ sets of drop times, we pay $e^(-Omega(A r_0))$. This absorbs all choices and division by the probability of regularity. The earlier failure of @anti was charged separately.

  *Combining the smaller primes.* Fix $r$ and write $V=V_r$. The maxima below $V$ cost at most $V log V$. If the rest have log product at least $V$, form $q$ from them, stopping as soon as $log q>=V$. Start each new prime with its least power at least $V$, then add single factors up to the maximum. Each step costs at most $A$ in the logarithm, since $P<=e^A$ and if $P<V$ the first power is below $V^2$. Thus $V<=log q<=2A$.

  Each distinct prime in $q$ gives a prime power factor of size at least $V$ and a choice of $r$ positions equal modulo that factor. The number of position choices is at most
  $ binom(n,r)^(log q slash log V)<=q^(r(1-1 slash l)) $
  since $log(e n slash r)<=(1-1 slash l) log V$ eventually. For fixed sets the Chinese remainder theorem gives at most $q^(n-r+1)$ arrays. For each passing @anti, all $n$ independent columns hit a given constant target at cost at most $(2 slash q)^n$. Allow $q$ targets. Summing over all $q>=e^V$ in the range above and conditioning on regularity gives at most
  $ e^(O(n log n)) sum_(q>=e^V) q^(2-r slash l) <=e^(-Omega(r V slash l)), $
  since $r V=n l^8$. This proves @product simultaneously over the size bands.
]

= If a modular sum is too concentrated <atom>

To prove @atom-lemma we describe a violating array from a short list of its entries. We expose enough columns to identify the list and the modulus. The remaining columns pay for the description through their congruences.

== Two consequences of spread <spread>
Fix $alpha>0$ so small that $alpha log 3<H(eta)$. Outside a negligible event on $cal(E)$, distinct equal-sized subsets of the first $floor(alpha n)$ entries of $a$ have different sums. Indeed a collision gives a nonzero ternary vector of sum zero orthogonal to $a$, hence in the column space of $Z$. Apply @list-test with $j=1$ to the at most $3^floor(alpha n)$ possible differences.

Also each residue modulo each prime misses at least $l^8$ positions of $a$. For $P=2$ use the parity bound in the proof of @list-test. Otherwise subtracting a common residue gives a nonzero constant-image relation modulo an odd prime $P$, supported on $h<=l^8$ rows. For each fixed bounded $h$ this is impossible by @patterns with small enough tolerance. The zero pattern and every singleton pattern occur. For the other $h$, some $h$ differences from one column give a nonsingular square on these rows by centered independence. Its determinant is divisible by $P$, so $P<=e^(O(h log n))$. Even enumerating all supports, primes, coefficients and targets costs $e^(O(h^2 log n))=e^(o(n))$.

For each guess, the independent-entry probability per column is at most
$ frac(1,P) sum_(z mod P) abs(1-p+p e^(2pi i z slash P))^h
   <= frac(1,P)+frac(C_eta,sqrt(h)). $
Indeed apply Fourier inversion and Hölder, since each nonzero coefficient permutes residues. Bound the terms off zero by the Gaussian estimate in @concentration and sum by comparison with its integral. For $h$ above a fixed threshold this is at most $5/12$. Choose this threshold for the bounded case above. After exposing these rows, the remaining margins cost at most $B(n-h)e^(o(n))$. Since $B(n-h) slash B(n)=e^(o(n))$ and $H<=log 2$, the conditional probability after all choices is negligible.

== The short list <greedy>

Suppose @anti fails. Translate $a$ by subtracting the maximizing $a_b$ in @energy and call the residues $v$. Write
$ E_I (z)=sum_(i in I) norm(z v_i slash q)^2, quad E=E_([n]), quad
 T=T(v)=frac(1,q)sum_z e^(-kappa E(z)). $
We have $q T>2$ and $T>e^(-2A)$. We seek a small set $I$ whose random sums can reproduce almost all the entries of $v$.

Let the $xi_i$ be independent, each the difference of two independent Bernoulli bits of mean $1/4$. Put $S_I=sum_(i in I) xi_i v_i$ modulo $q$. Its return probability is
$ P(I)=pr(S_I=0)=frac(1,q)sum_(z mod q) product_(i in I) (1-3/4 sin^2(pi z v_i slash q)). $
Each factor lies between $e^(-C norm(z v_i slash q)^2)$ and one for an absolute $C$. This positive lower bound is why we chose biased bits.

Start with $I$ empty. Call an unused position $i!=b$ bad if $P(I union {i})<13P(I) slash 16$. While there are more than $n slash l^4$ bad positions, add one to $I$ as follows. Weight the frequencies proportionally to $e^(-kappa E(z))$. Minimize the mean increase of $E_I (z) slash E(z)$ under these weights, taking $0 slash 0=0$. All available increases sum to at most one, so the mean ratio through $ceil(20A)$ additions is $O(A l^4 slash n)=O(l^(-6))$. By Markov’s inequality at least nine tenths of the weight satisfies
$ E_I (z)<=l^(-4) E(z). $

*Why this stops quickly.* We claim that throughout these steps $P(I)>=c l T$ for an absolute $c>0$ and all sufficiently large $n$ depending on $eta$. If at least a tenth of the weight satisfies the ratio bound and $E>l$, the products there gain a factor at least $e^(kappa l slash 2)$ over $e^(-kappa E(z))$, which suffices.

Otherwise let $S$ be the symmetric set satisfying the ratio bound and $E<=l$. It contains zero and has size at least $0.8q T>1$. Put $j=floor(l)$. We claim that the set $j S$ of sums of $j$ members has size at least $j abs(S) slash 4$.

Indeed $sqrt(E)$ is subadditive, so all elements of $j S$ have energy at most $l^3$. Thus $j S$ contains no nonzero subgroup. Otherwise it contains a group of prime order $P$ dividing $q$. Each $v_i$ nonzero modulo $P$ contributes at least $1/16$ to the mean energy on that group. The mean squared distance on the grid of size $P$ is $(1-P^(-2))/12$ for odd $P$ and $1/8$ for two. By @spread there are at least $l^8$ such entries, a contradiction. In the group generated by $S$, take a shortest path from zero to a point at distance greater than $j$ using steps in $S$. Translates of $S$ at every third vertex through distance $j-1$ are disjoint inside $j S$.

On $j S$ we also have $E_I<=j^2 l^(-3)<=1 slash l$. Thus every product there is at least $1/2$, proving the claim. We cannot make $ceil(20A)$ additions since $(13 slash 16)^(20A)<e^(-2A)$. At every remaining good position symmetry gives
#eq[$ frac(5,8)P(I)+frac(3,8)pr(S_I=v_i)=P(I union {i})>=frac(13,16)P(I), quad
 pr(S_I=v_i)>=P(I) slash 2. $] <hit>

== From a description to a probability <encode>

*One random description.* List the positions in $I$ and the remaining bad positions, $m=O(n slash l^4)$ in all. For each choice of these indices and $b$, draw an integer matrix $F$ of size $n times m$ independently of $X$. Put the identity on the listed rows and zero at $b$. On each of the $M=n-m-1$ remaining rows independently use copies of the $xi_i$ on $I$, with zeros elsewhere. Let $z$ be the list of the true residues. Decreasing $c$ if necessary, @hit gives
#eq[$ pr_F (F z=v " modulo " q)>=(c l T)^M. $] <success>

*The first $m+1$ columns.* Let $Y$ have as rows the transposed differences of the columns of $X$ from its first column. Then $Y F$ has rational rank $m$. Otherwise for some nonzero $u$ we have $F u in ker Y=op("span"){bold(1),a}$. The identity and zero rows make $F u$ nonconstant. But the subsets of size $floor(alpha n slash 2)$ among the first $floor(alpha n)$ rows of $F$ have at most $(2n+1)^m=e^(o(n))$ different sums, fewer than the number of subsets. A collision after multiplication by $u$ contradicts @spread.

Fix $F$ and the indices. Expose the first column of $X$ and $m$ further columns giving a nonsingular square $U$ of $Y F$, summing over the choices of positions. On success $U z=0$ modulo $q$. Primitivity gives $v$ additive order $q$, so $z$ has order $q$ too. Hence $q$ divides $det U$ by the adjugate identity. Since entries have magnitude at most $n$, @exposure leaves at most $e^(O(m log n))$ choices of $q,z$ together. The first column fixes the target. Retain only guesses $v=F z$ with $T=T(v)>e^(-2A)$.

*The other $M$ columns.* For each guess we must impose the line sums and one congruence per column. We show that under $pr_p$ the conditional cost is at most
$ q n (C_eta slash sqrt(n))^(M+n-1) T^M. $
For row phases $y$ on the unit torus, column phase $u$ and residue $z'$ put
$ S_(z') (u)=sum_i norm(y_i+u+z' v_i slash q)^2, quad
 D_(z')=min_u S_(z') (u), quad D_*=min_(z') D_(z'). $
Fourier inversion and the estimate in @concentration give the upper bound
$ integral_y (frac(1,q) sum_(z') integral_u e^(-32kappa S_(z') (u)) dif u)^M dif y $
since $8s>=32kappa$. Split one column’s integrand into three factors.

+ Integrating $e^(-8kappa S_(z') (u))$ in $u$ costs at most $C_eta slash sqrt(n)$ by Hölder applied to the $n$ translated factors.
+ Bound the next factor by $e^(-16kappa D_(z'))$. Its mean over $z'$ is at most $T$. Indeed subtract the phases attaining $D_*$ from those attaining $D_(z')$. For the difference frequency, the mean over anchors of the energy in @energy is at most $4 dot 2(D_(z')+D_*)<=16D_(z')$ by the triangle inequality. Apply convexity as in @concentration.
+ The last factor is at most $e^(-8kappa D_*)$. After taking the $M$th power, its integral over $y$ is at most $q n(C_eta slash sqrt(n))^(n-1)$. Sum over the minimizing frequency and an index whose shifted phase has squared norm at most the mean. Squared distances from that phase sum to at most $4D_*$. Integrate the $n-1$ independent differences and use $M>=n/2$.

*Cancellation.* After division by the regularity probability, the cost is at most $e^(O_eta (n))T^M$, including all choices since $m log n=o(n)$. Weight each guess by $(c l T)^(-M)$ and average over $F$. On each violating table passing @spread, choose just one witness before drawing $F$. Its expected contribution is at least one by @success. In the upper bound the powers of $T$ cancel. This leaves $e^(O_eta (n))l^(-n+o(n))=e^(-omega(n))$. Adding the negligible exclusions in @spread proves @atom-lemma.

= The density range and two consequences <effects>

== Where three rows suffice <range>
#proposition[
  The inequality $mu>H$ holds on a single interval $(p_*,1-p_*)$ with $0<p_*<1/6$. In particular the gap has a positive minimum on $[1/6,5/6]$.
] <interval>
#proof[
  Put $x=abs(2p-1)$. Integration of the power series of $log((1+x)/(1-x))$ gives
  $ H=log 2-sum_(j>=1) frac(x^(2j),2j(2j-1)). $
  At $x=1$ the sum is $log 2$. Thus
  $ H slash s=4 sum_(j>=1) frac(1+x^2+dots+x^(2j-2),2j(2j-1)). $
  This increases strictly from $4log 2$ to infinity. At $p=1/6$ we have
  $ 12(mu-H)=log(5^10 slash (2^12 dot 3^7))>0. $
]

At the two zeros of the surplus there is a smaller gain from choosing an unusual triple (@endpoints). At lower densities the fraction of mixed columns is too small. Even allowing every one of their three choices gives only $exp((mu+o(1))n)$ completions for triples with frequencies tending to the product law. At a fixed $p$ with $mu<H$ we need an additional saving. Even if we allow *every* change preserving the margins and of rank at most two, the number of choices at a uniform table is still $exp((mu+o(1))n)$ with high probability. This comparison follows from Theorem 1.1 of _Rank distance in regular binary matrices_. It concerns typical tables and supplies no upper bound on the singularity event.

== Moving the degree by one <jump>
Let $n$ be even and write $S_d$ for the probability of singularity. Since $binom(n,n slash 2+1) slash binom(n,n slash 2) arrow.r 1$, @main gives
$ frac(S_(n/2+1),S_(n/2)) arrow.r frac(1,1+e^2). $
The same holds for a decrease by one. At degree $n/2$ the conditional probability of a complementary pair given singularity tends to $e^2 slash (1+e^2)$. The probability of an equal pair tends to $1 slash (1+e^2)$. This follows from the two pair probabilities and the negligible intersections in Proposition 10.1 and §14.2 of Paper 8.

== Forbidding loops <without-loops>
#corollary[
  In the range of @main let $F$ be either $D>=1$ or $D=1$. With $Z_0$ the event of a zero diagonal,
  $ frac(pr(F | Z_0),pr(F))=1+frac(1,2n^2)(frac(d,n-d))^2+o_nu (n^(-2)). $
] <loops>
#proof[
  Let $F'$ be $F$ restricted to a vanishing centered minor of order $n-2$. By @nolink the remaining part is negligible. It is invariant under column permutations, so by Proposition 13.1 of Paper 8 its probability increases by at most a polynomial factor upon conditioning on $Z_0$. This still leaves it exponentially small relative to $pr(F)$ by @answer. Thus it suffices to apply Theorem 1.3 of _Forbidding loops in a dense regular digraph_ to $F'$, with prescribed-symbol density $1-p$.
]

This is a correction to the ratio of the actual probabilities. The relative error in @answer alone could hide a term of this size.

#show: appendices

= The endpoints and a little beyond <endpoints>

At either endpoint in @interval the logarithm of the typical number of completions has leading term $n H$. We look for a pair with extra disagreements and a third row far from both. The gain pays for the common divisor in @lines.

#theorem[
  Put $R=sqrt(n log n)$. Fix $0<t<2 sqrt(2)$ and $eta>0$. Uniformly for $eta<=p<=1-eta$ with
  $ H-mu<=t s (log 3) R slash n, $
  the equivalent @answer holds and, for some $c>0$ and all large $n$,
  $ pr(D>=1 " and no link")<=e^(-n H-c R). $
  The conclusion of @loops holds too, with error uniform for fixed $eta,t$.
] <endpoint-theorem>

Thus the degree interval $[p_* n,(1-p_*) n]$ can be extended by $C R$ at each end whenever
$ 0<C<C_*=frac(2sqrt(2) p_* (1-p_*)log 3,3(1-2p_*) log 3-log((1-p_*) slash p_*)). $
Indeed use Taylor’s formula at $p_*$ and symmetry. The series in @interval gives a positive derivative. Numerically $p_* approx 0.15433$ and $C_* approx 0.70224$. This is a sufficient condition.

As in @arithmetic work on $cal(E)$ outside negligible events, in either orientation.

== Finding rows far apart <far-rows>
Put $h=floor(n slash l^2)$. For $z>0$ call two rows far if they disagree in at least $2s n+2z s R$ entries and their centered correlation $rho=⟨Z_i,Z_j⟩ slash (s n)$ has magnitude at most $l^(-2)$. Each row has at most $l^6$ others violating the correlation bound. Under $pr_p$, given a row of weight $d$, each such partner costs $e^(-Omega(n slash l^4))$ by Hoeffding’s inequality. The product for $ceil(l^6)$ partners absorbs all choices and conditioning on regularity.

For $b in {1,2}$ take $h$ disjoint groups of $b$ rows each, with the correlation bound within each group. Let $pi_z$ be the standard normal tail at $z sqrt(l)$, of order $n^(-z^2 slash 2) slash sqrt(l)$. For fixed $0<z<sqrt(2 slash b)$ we claim that all but at most $n/4$ of the other rows are far from every member of at least $h pi_z^b slash 2$ groups.

*One fresh row.* Fix the grouped rows. Impose the preceding correlation counts and the conclusion of @patterns for up to four rows only among these rows, at tolerance below $eta^4 slash 2$. A fresh uniform row of weight $d$ is far from each of $j<=4$ specified rows with probability $(1+o(1))pi_z^j$ whenever their mutual correlations obey the bound.

To verify this relative estimate, split positions by the $2^j$ bit patterns, of proportions $alpha_c$ bounded below. The probability of fresh counts $r_c=p n alpha_c+sqrt(n) x_c$ is
$ frac(product_c binom(n alpha_c,r_c),binom(n,d)), quad sum_c x_c=0. $
On $abs(x_c)<=C sqrt(l)$ Stirling’s formula gives the centered Gaussian density in all but the last coordinate times cell volume, with relative error $O_C (l^(3 slash 2) slash sqrt(n))$. The approximating Gaussian on $sum_c x_c=0$ has covariance $s(op("diag")(alpha)-alpha alpha^top)$, writing $alpha=(alpha_c)_c$. Thus the overlaps, centered at $p^2 n$ and divided by $s sqrt(n)$, have unit variances and the indicated correlations in the Gaussian approximation. We need each value at most $-z sqrt(l)$, and the correlation cutoff on the fresh row holds throughout the box. On this box the projected Gaussian density differs from the product by a factor $e^(O_C (l^(-1)))$. One cell moves each standardized overlap by $O_eta (n^(-1/2))$, changing each normal tail by a relative $O_(eta,z) (sqrt(l/n))$. Both discarded tails are $o(pi_z^4)$ for large fixed $C$, by Gaussian tails and Hoeffding’s inequality for independent bits conditioned on weight $d$ at cost $O(sqrt(n))$.

*All choices of groups.* Count the groups hit by the fresh row. Only $O(h l^6)$ ordered pairs of groups can violate the mutual correlation bound. Use a single group’s probability for their joint probability. Thus the variance is
$ o(h^2 pi_z^(2b))+O(h l^6 pi_z^b)=o(h^2 pi_z^(2b)). $
By Chebyshev the chance of missing the required count is $o(1)$. Under $pr_p$ expose the grouped rows and then $m=floor(n/4)$ more specified rows. Missing the count and having weight $d$ costs $(o(1) slash sqrt(n))^m$ on these rows. By @arithmetic the remaining margin factor satisfies $n^(-m/2) B(n-b h-m) slash B(n)=e^(O(n))$. This proves the claim even over the $e^(O(n))$ choices of positions and groups.

== Keeping a large coefficient difference <large-difference>
Sort $a$ and set aside $2h$ positions at each end. The middle range is at least $n^(-5) diam(a)$. Otherwise translate by a median and divide by an entry of largest absolute value. On the $4h$ extreme positions this gives coefficients with one pivot equal to one, others bounded by one. Against each centered column their sum of products has magnitude at most $2n^(-4)$ by $Z^top a=0$. Round the coefficients to mesh $n^(-5)$, allowing error up to $n^(-3)$ in the sums.

For fixed positions and rounded coefficients, this restriction determines each pivot bit given the others. If at most one other coefficient has magnitude at least $n^(-2)$, the remaining ones together contribute at most $1/n$. The pivot is then constant or a function of a single bit, impossible by weight and absence of links. With two such coefficients, fix all other nonpivot bits in a column. The two bits give at least three values separated by at least $n^(-2)$, by flipping them in increasing order of contribution. Only two intervals of length $2n^(-3)$ can work, one per pivot bit. Hence under $pr_p$ the nonpivot rows cost at most $(1-eta^2)^n$, and the prescribed pivot row of weight $d$ costs $e^(-n H)$. This is negligible since the positions, grid and margin ratio $B(n-4h) slash B(n)$ cost $e^(O(h log n))=e^(o(n))$.

#proof(of: [@endpoint-theorem])[
  Transpose as in @plane. Choose $0<u<sqrt(2)$ and $0<v<1 slash sqrt(2)$ with $u+2v>t$. One set of $2h$ extremes is separated from the opposite half by at least $diam(a) slash (2n^5)$, by comparison with the median. Choose $h$ disjoint far pairs between them at threshold $u$. At each step apply @far-rows to $h$ unused singletons on the extreme side. More than $n/4$ choices remain opposite.

  Apply @far-rows again to these pairs at threshold $v$. At least $n/2$ further rows each give at least $h pi_v^2 slash 2$ triples. Since $n pi_v^2$ grows faster than $sqrt(n) l^21$, @selection excludes at most $O(h sqrt(n) l^21)$ of these triples. Thus at least one has $log g_(i j k)<=sqrt(n)$. Each mixed column gives two disagreements, so $w>=3s n+(u+2v)s R$.

  In @integer-gap take $G=ceil(e^sqrt(n))$. The smaller gap loses a factor $2n^5$. Multiply the matrix in @lines by this factor to restore the product bound in @slopes. Thus @count gives probability at most
  $ exp(-mu n-(u+2v)s (log 3)R+O(sqrt(n))) $
  after all positions and orientations. Apply @prior and the proof of @loops. The slack $u+2v-t$ absorbs the errors and any polynomial factor.
]

#verification[
  #lean-intro

  *Checked in Lean.* In #comparison("RegularTriples"), `plane_bound` proves @slopes. The integer calculation in @integer-gap is `three_residuals`. The passage from the residuals to the count in @lines is `completion_bound`. The statement `triple_bound` gives the bound for a family of integer tables with common exterior rows. #comparison("SquaresLines") proves @lines, with the common plane and the bound on $z$. The two integer vectors of each table are part of its hypotheses. #comparison("SquaresRange") proves @interval.

  #comparison("SquaresVectors") proves that the two integer vectors before @slopes exist, with their uniqueness and the bound on their differences. #comparison("SquaresList") proves @list-test and #comparison("SquaresPatterns") proves both parts of @patterns. #comparison("SquaresPrior") proves the steps in @prior that lead from the event $cal(E)$ to @answer. Its last two statements assume the bound for $cal(E)$, and the last also assumes the enumeration #cited("CGM")[Theorem 1], as the hypothesis `DenseEnumeration` of Paper 8. #comparison("SquaresAtoms"), #comparison("SquaresSums") and #comparison("SquaresKernel") prove the first bound in @concentration, the first consequence in @spread and the determinant bound in @exposure. #comparison("SquaresClasses") proves the second consequence in @spread. #comparison("SquaresAtomLemma") proves @atom-lemma, #comparison("SquaresCrowding") proves the proposition in @large and #comparison("SquaresSelection") proves @selection, all three without a hypothesis. #comparison("SquaresMiddle") proves the first claim in @large-difference.

  #comparison("SquaresMain") proves @main in all its parts, and that the event $cal(E)$ is negligible. Only @answer uses `DenseEnumeration`. #comparison("SquaresJump") proves the limits in @jump under the same hypothesis.

  #comparison("SquaresEndpoints") proves @endpoint-theorem except its last sentence, and #comparison("SquaresExtension") the extension of the interval by $C_*$ after it. Their asymptotic equivalents use `DenseEnumeration`. #comparison("SquaresLoops") proves @loops and #comparison("SquaresEndpointLoops") the last sentence of @endpoint-theorem. These two also assume the Hanson–Wright inequality for fair signs, as the hypothesis `HansonWrightStatement` of the diagonal companion.

  *Proved only on paper.* Every numbered result is in Lean. The decimals of $p_*$ and $C_*$ are not. The claim of @far-rows and displays inside the proofs have no statement of their own. Paper 8 uses Canfield, Greenhill and McKay #cited("CGM")[Theorem 1] for margins and pairs. Only the loop correction needs the diagonal companion.

  *Differences.* The Lean proof of @main needs only a third row with $gcd<=e^(epsilon n)$ for a small $epsilon$, which is weaker than @selection. It uses neither the matrix nor the integral over row phases in @encode. The Lean proof of @atom-lemma follows @encode, with a finite sum in place of the integral. The proof for @far-rows uses tilted rows and a second moment in place of the local limit theorem. The statement `triple_bound` takes the common plane as a factorization and assumes $abs(z_l)<=H_0 abs(a_i-a_j)$ at each coordinate. Its upper bound is $4G n H_0+2$. Here $H_0=n$ in @lines and $H_0=2n^6$ in @endpoints. Only the third marked row needs a bound on its entries.

  *Computed.* The file `test_square_case.py` gives the exact count after @patterns. In @endpoints, `square_window.py` bounds $p_*$ and $C_*$ by rational arithmetic.

  #lean-checks(statements: 46, "RegularTriples", "SquaresLines", "SquaresRange", "SquaresVectors", "SquaresList", "SquaresPatterns", "SquaresPrior", "SquaresAtoms", "SquaresSums", "SquaresKernel", "SquaresClasses", "SquaresMain", "SquaresJump", "SquaresAtomLemma", "SquaresCrowding", "SquaresSelection", "SquaresMiddle", "SquaresEndpoints", "SquaresExtension", "SquaresLoops", "SquaresEndpointLoops")
]

#ai-disclosure()

#references()

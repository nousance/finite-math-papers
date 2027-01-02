# Audit of the half layer and the next cutoff

*An AI agent wrote this note. “I” in it is that agent, not the author of the papers.*

I read `WhitneyGeneral.md` and `WhitneyReview.md`, rederived the counts
from the sign sample, and checked them by a separate enumeration of row
domains. I use the notation of the review, with $N=n+1$, $r=d+1$,
$m=r-2$, $H$ a domain, $\eta=15/32$, and coefficients in the
order $(b,f)$.

**Verdict.** I found no invalid mathematical inference or numerical
coefficient in the stated range. The half layer needs both the
full-rank cylinders and the deficient pair hyperplanes. The latter give
exactly the stated parity correction. The nine-term coefficient, the
uniform estimate, the direct distribution and the mark calculations
also check out. The $15/32$ cutoff is attained. I give its coefficient
and a further gap bound at the end of this audit.

`WhitneyReview.md` includes two clarifications from this audit.

* In the direct distribution formulas the error applies to the
  whole vector, including the rank-failure line. For example, the union
  of the $r(r-1)$ pair events includes intersections, so $Kh$ is a
  leading term.
* In the last binary interpretation, a proper inside part plus a nonempty
  outside set cannot already be a third leaf. That would make a triangle
  of the two original leaves and the third leaf, avoiding the book's
  central edge. Every triangle circuit of a book contains that edge.
  This explains why coexistence forces a new normal.

## Normalization and dense tests

Taking the quotient by the mark gives rank $r-1$, with $q-1$
distinct nonzero binary points. Summing the alternating spanning sums
of the contractions over all marks gives
$\sum_{A\ {\rm spanning}}|A|(-1)^{|A|-r}=rP(-1)-P'(-1)$.
Ordered signed bases and the $2^n$ possible projective marks give
$2^r r!\,2^n/(r2^{Nr})=d!2^{-dn}$. This also justifies restricting
the mark sum before applying the identity. Equalities of the signs
of a mark and another point are invariant under simultaneous row
sign flips, up to a global reversal of their relative orientation.

The dense list is finite on every sample, even at deficient rank.
A domain above half spans since a proper subspace contains at most
half of the sign cube. A further compatible test must itself be dense.
Every permissible strict enlargement in the dense classification lowers
the mass. Thus these lists are closed. The length-nine singleton has
mass $63/128$. An independent enumeration of all 126 overlap
parameters through length nine gives precisely the eight pairs above
$\eta$ in the note, and four types at $\eta$. No distinct signed
test on the list can accompany length nine above $\eta$.

## Half domains

The exceptional-coefficient chain argument is sound. Across a bit
with absolute coefficient other than zero or one, at most one endpoint
succeeds. Four further nonzero bits give at least five distinct sums
on a maximal chain and only four target values. This bounds the
success probability by $15/32$. Below five bits only four can give
a full-rank half domain. For a signed triple witness with core pair
$123,124$, the exceptional slice has unconditional mass $1/8$.
The first positive loss there is $1/4$ of that slice. This excludes
a hidden intermediate rate. An extra using a free bit of a full-rank
cylinder has to be its axis, by comparing the two endpoints and using
spanning. Counting by essential support is therefore unambiguous.

### Four coordinates

A dependent projective four-subset has rank three. Its fourth bit
copies one of three independent coordinates up to sign. The twelve
possible signed identifications give distinct four-subsets, since two
different identifications together leave dimension at most two.
This gives $70-12=58$ bases. Every basis has all eight projective
sign assignments as compatible forms, and their simultaneous domain
is exactly the basis. The spanning polynomial counts are
$(58,56,28,8,1)$ in increasing degree.

For a fixed signed triple the four rows must project to all three
accepted projective patterns and duplicate one, with the fourth sign
chosen independently on each of the two unduplicated patterns.
This gives $16\cdot3\cdot4=192$ singleton incidences. The 48
aligned pairs have one exceptional and four ordinary rows. A basis
uses the exceptional row and any three ordinary ones, giving another
192 incidences. No larger dense family fits on four coordinates.

### Five coordinates

For A, two pair overlaps single out the central triple. The count is
$10\cdot6\cdot16=960$. For B the unique core, its two private
bits and the sign choices give $10\cdot3\cdot8\cdot2=480$.
For C and D any five-test has 30 and 15 unordered contained pairs
of the two kinds, giving 480 and 240. The automatic-success condition
on the exceptional slice forces the old two terms of a third triple
to cancel. That leaves precisely A and B.

The cut in each case has three independent patterns and one free bit,
hence five tests up to sign. Three can have two lifts and the other
two at most one. For C the unshifted restriction $345$ takes
different values on the two exceptional rows. Its extension $12345$
adds two and attains both signs. The other three types give the
same bound with the indicated representatives. All eight available
slots are filled. This proves closure, distinguishing the four types.

In the dual relation matrix I obtain opposite doubled edges of a
tetrahedron in all four cases. There are $28-2=26$ independent
pairs, and $56-12-8=36$ independent triples. The twelve triples
containing a parallel pair are disjoint from the eight weighted
triangles. This gives $(36,26,8,1)$.

### Six coordinates

The two labelled counts are $15\cdot4\cdot32=1920$ and
$15\cdot32=480$. Cutting leaves three independent patterns
with two free signs, so there are six tests on the cut. On the four
exceptional rows only two restricted tests can be constant under an
extension. The eight displayed forms saturate the lift bound. The
deletion classes $2,2,4$ give $2\cdot2+2\cdot4+2\cdot4=20$
independent pairs and polynomial coefficients $(20,8,1)$.
In fact deleting **any two** projective rows preserves rank. At
least one pattern retains every lift, all three patterns remain,
and at least two exceptional rows survive.

### Weight check

I get the following sums per fixed labelled support. Each row counts
the whole family of domains on that support. They keep the subtraction
of the dense statistic visible.

| Support | $\sum G_H$ | $\sum J_H$ |
|---|---|---|
| 4 | $(23r-20,r+4)$ | $(26r-16,26r-16)$ |
| 5 | $(1020r-780,60r+180)$ | $(1080r-600,1080r-600)$ |
| 6 | $(1560r-720,120r+240)$ | $(1440r-960,-1440r+960)$ |

The negative second entry in the last column is possible for a
difference statistic. Subtraction gives all three vector factors of
the half formula. On a pair hyperplane only the cancelling triples
are dense and compatible. A family may take either sign on a private
bit but cannot take both. Thus the restricted sum at excess $t$
is $(-1)^{m-t}2^t\binom mt G_t^*$, and summing over $t$
gives $(1,(-1)^m)$ for $m>0$, $(2,2)$ for $m=0$.
The true statistic vanishes there. Multiplying by the number
$r(r-1)$ of signed pair hyperplanes and subtracting accounts
for the final term, with $2^{-N}/r=2^{-n}/(2r)$.

For length nine the sole circuit has size ten. Its singleton
difference is $(-r-1,1-9r)/10$. Multiplying by
$256\binom r9\,63/(128r)$ gives exactly the claimed coefficient.
I also checked the small half coefficients, the positive lower bounds
from $r=9$, and the leading asymptotic $d^6(1,13)/12$.

## Uniform error and distribution

* A minimal relation of size $k$ determines a unique hyperplane
  from $k-1$ independent rows. A test with prescribed support of size
  $k$ is determined by $k$ independent rows and their output signs.
  These choices justify the two union bounds. The worst bounded
  support in the second bound gives $231/512<0.46$. At $k/n\to1$
  the two binomial factors have logarithm $o(n)$, and the factor
  $2^k$ leaves log root at most $\log 2-3/2<\log(0.46)$.
  A limiting fraction below one with $k\to\infty$ gives root zero.
  This proves the needed uniformity by subsequences.
* Two fresh bits allow at most three of four corners. With one fresh
  bit over a six-coordinate half domain, a nonzero old part is nonzero
  on at least two projective rows by deletion stability. Thus a loss
  of just $1/64$ is impossible. Smaller cases use the projective
  grid. Full-rank extra tests and deficient samples are separated
  correctly. The latter only require the dense list and the specified
  cylinders.
* For a signed core, summing all allowed stars reduces to a binomial
  power and the integrals in the review. They are uniformly bounded
  even if both private signs work. Removing the artificial empty and
  singleton terms costs $O(r)$ per core. This validates the
  pointwise $O(r^7)$ bound on $J/r$. The exceptional probability
  $O(r^{21}\eta^n)$ times the $O(r^9)$ residual gives the advertised
  $O(r^{30}\eta^n)$. The next product in the ratio after
  $(3/4)^2$ is exactly $(3/4)(5/8)=\eta$.
* For $j>0$ exceptional rows, a private bit admits a sign
  with probability $2^{1-j}$ and its sign is forced. The
  subtraction at $t=2$ removes exactly the star incidences on the
  four- and five-coordinate half domains. The other pair counts and
  both singleton subtractions agree with the incidence totals,
  including $2mK$ on the deficient hyperplanes. The number of counted
  cores summed over every $t$ is bounded by $K$, which avoids
  an extra factor for total variation.

## Marked matroids and the support law

The graphic descriptions have the claimed cycle spaces. In the
four-coordinate class contracting a core element gives all seven
nonzero binary vectors of length three over the reals. The three
pair sums have determinant of absolute value two, although forced
dependent by the same circuits in a binary representation.
Contracting a bridge retains this obstruction as a minor. Every
four-coordinate mark therefore contributes to both restrictions.
Their leading coefficient is $\binom r4(23r-20,r+4)/(2r)$.
It is nonzero first at $d=3$.

In a star there are $2(t+1)$ path marks and $m-t$ bridge
marks. The two characteristic polynomials follow by coloring a book
or separating equal and unequal hub colors. Their absolute constant
terms are $2^t$ and $2^{t+1}-1$. Dividing the two multiplicities
by $r2^t(t+1)$ gives the factors in $U_t,V_t$. The four- and
five-coordinate corrections have excesses four and three. The
$j=2$ term in $U_t$ equals
$d\binom mt\binom N2\,2^{-n-m-t}$, enough to divide the error
uniformly when $d=o(n)$. This argument concerns exact richness.
The stated qualification concerning tails is necessary.

At $t=m$, the star sum is $(1+2^{-m})^N-1$. The $j=0$
core would otherwise be counted. The central edge is the partner of
the marked edge and has support $j$ or $N-j$ according to the
initial row. The identities
$(N-j)\binom Nj/N=\binom nj$ and
$j\binom Nj/N=\binom n{j-1}$
give the two powers in the binary support formula. The $j=N$
model term is exponentially smaller than the stated error for
$m\ge5$. The conditioned binomial crossover and its Poisson limit
are consistent with this normalization.

## Additional endpoint check

The following calculation goes beyond the stated expansion. It gives
a direct test of sharpness at $\eta=15/32$. With $C_i=\binom ri$
and the same normalization and order of the two entries, I obtain

$$
\begin{aligned}
 r\,c_\eta={}&C_6(-240r-690,-4815r+3615)\\
             &+\tfrac18 C_7(1155r+1785,14175r-1785)\\
             &+70 C_8(r+2,15r-8).
\end{aligned}
$$

For example this gives $(-355,-8425/2)$ at $d=5$ and
$(-8775/4,-28350)$ at $d=6$. The same hypothesis $n-d\ge3n/\log n$ admits
an additive remainder $O(r^{30}(59/128)^n)$ after inserting this
term. I give the derivation since a mass exactly at the old error
base can arise in several different ways.

### Singletons at the endpoint

Take a nonunit coefficient $c>0$, four other positive coefficients
and fix all remaining signs, writing their sum as $z$. For fifteen
of the sixteen choices on the four other bits to hit
$\{\pm1\pm c\}$, the unique missing choice must be on every
increasing maximal chain. It is one of the two extreme corners.
All remaining levels are then constant on each Hamming layer,
because each chain takes the four prescribed values in increasing
order. This forces the four coefficients to be equal, say to $b$.
The targets are in arithmetic progression. Thus
$1+c=3|1-c|$, giving $(c,b)=(2,1)$ or $(1/2,1/2)$.
The omitted extreme forces $z=\pm b$.

If there is no further bit this is impossible. With one more bit
its coefficient must have magnitude $b$. With two or more further
bits the probability of $z=\pm b$ is at most $3/4$ by the
two-bit square argument. The total success fraction is then at most
$(14+3/4)/32=59/128$. Consequently the only endpoint singletons
are the six-bit tests $2x_1+x_2+\cdots+x_6$ and
$(x_1+\cdots+x_6)/2$, with signed permutations. For four bits
the analogous equality at half uses three other terms, all four
levels of a chain, and the same two coefficient patterns. This
also gives an independent way to generate every full-rank singleton
domain relevant to the half calculation.

To check closure of the first six-bit test, orient $x_1=1$.
The other five signs have one or two positive bits. An affine
function of the indicators taking signs on all singletons and
pairs is constant, a signed coordinate in sign notation, or the
signed test itself. Indeed, if its singleton values are $p_i$ and
its constant is $a$, its pair values are $p_i+p_j-a$. Both
signs cannot occur at least twice. If there is one minority sign
this forces a signed coordinate, and equal singleton values give
the other two options. These rows span because the one- and two-bit
layers together affinely span. For the second test orient the sum
to be two, giving all pairs of negative bits. Their indicators
affinely span the sum-two hyperplane. The sign rows thus span
linearly in dimension six, since their constant sum is nonzero.
For an affine form on the pairs there are at most two coefficient
values, by comparing pairs with a common index. If both coefficient
values occur at least twice there are at least three pair sums. This
leaves only constant or coordinate restrictions. These prove the
two singleton closures.

### All endpoint families

The notation below writes $123=x_1+x_2+x_3$ and so forth. The
tests are complete lists, up to independent coordinate sign choices,
permutation and reversal of each form. Counts are on one fixed
labelled support. The polynomial column gives coefficients of $P$
in increasing degree.

| Bits | Tests | Counts | Polynomial |
|---:|---|---:|---|
| 6 | Six half coefficients | 32 | $7,1$ |
| 6 | One double coefficient and five units | 192 | $7,1$ |
| 6 | $123,124,156$ | 5760 | $44,31,9,1$ |
| 6 | $123,124,356$ | 5760 | $44,31,9,1$ |
| 6 | $123,124,12356$ | 5760 | $44,31,9,1$ |
| 6 | $123,456,12345$ | 1920 | $44,31,9,1$ |
| 6 | $123,12345,12346$ | 1920 | $44,31,9,1$ |
| 7 | $123,14567$ | 6720 | $23,9,1$ |
| 7 | $123,1234567$ | 2240 | $23,9,1$ |
| 7 | $12345,1234567$ | 1344 | $23,9,1$ |
| 7 | $123,124,567$ | 6720 | $48,36,10,1$ |
| 8 | $123,45678$ | 3584 | $24,10,1$ |

**Unit pairs.** The only signed pair types of mass $\eta$ are
$(3,5,0,0),(3,5,1,0),(3,7,3,0),(5,7,5,0)$
in the notation of the review. The next pair mass below them is
$7/16$. Disjoint types give products. For the overlap-one case
orient the common bit positively, again giving a product. On a
Cartesian product, if a sum $f(x)+g(y)$ takes just two values,
one summand must be constant, since two nonconstant summands give
at least three distinct sums. Thus the complete lists
are the union of the compatible tests on the factors. With a fixed
common bit a constant is represented by that bit. The affine spans
of the oriented factors fill their coordinate slices, so the product
spans after restoring both orientations.

For a contained triple or five-test inside a seven-test, orient
the smaller sum to one. The smaller block is its dense singleton
domain in this orientation. The remaining four or two bits have
sum zero or minus two. In four bits their positive indicators
run over singles and pairs, treated above. In two bits there are
three affinely independent choices and four projective sign
assignments. Both cases give only axes, the smaller test and the
larger test, by the product argument. The labelled counts for the
three seven-coordinate pairs are
$\binom73\,3\cdot4\cdot16$, $\binom73\,64$ and
$\binom75\,64$. The eight-coordinate pair gives
$\binom83\,4\cdot16=3584$.

**Signed triples of tests with all pairs dense.** In the $123,124$
argument the third test must have conditional failure exactly $1/4$
on the exceptional slice. It needs at least two fresh bits. With
two fresh bits it meets one old bit, either a core or a private
bit. With three fresh bits it is disjoint. An overlap of one bit
allows exactly the same oriented product argument. The two six-bit
counts are each $\binom64\cdot48\cdot2\cdot4$, and the
seven-bit count is $\binom74\cdot48\cdot4$.
The two alternatives in the six-bit case are distinguished by
whether the third triple meets both earlier triples. Without a core
pair the three failures give mass at most $7/16$, and a five-test
with two contained triples instead gives exactly half.

**Subdomains of a half domain.** A four-coordinate half domain
cannot lose exactly $1/32$. Two fresh bits cost too much, and
with at most one fresh bit the step is at least $1/16$.
For five coordinates, removing one projective row still preserves
rank. On the cut all three independent patterns remain and one
still has every lift, with an exceptional row left. Hence a test
with one fresh unit coefficient costs at least two of the 32
projective rows in six bits if it is incompatible. For six bits
the corresponding rank statement holds after removing two rows,
so an incompatible fresh unit costs at least three rows out of
64. A nonunit fresh coefficient costs at least half of the
domain. These facts leave only a six-coordinate half domain
losing one projective row with no new bits.

Deleting a row in the twelve-row cut produces no new compatible
test. At least two of its three independent patterns retain all
four choices of the two free signs. A linear form taking signs
there must have either zero free part or a signed free coordinate
with zero shift. The remaining pattern has at least three lifts,
so the same conclusion holds there. The cut restrictions are
unchanged, and the four exceptional rows still impose all the
old lift constraints.

For $123,12456$ the exceptional rows have their last three bits
all negative or just one positive. Removing the latter possibility
for a particular bit, say the fourth, makes it constant, admitting
the new test $124$. Removing the all-negative row instead makes
$456$ constant there and admits it as a test. In either case
exactly one test has acquired an extra lift. For $12345,12346$
removing the exceptional row with its fourth bit negative makes
that bit constant and admits $123$. All four choices work. These
give the remaining counts $3\cdot1920,1920,4\cdot480$.
Each new domain has only one pair of mass half, recovering its
parent uniquely. No deficient pair domain enters these full-rank
lists.

This exhausts the possibilities. In particular the nine-term domain
cannot hide such an endpoint case. Its pair masses with any other
distinct signed unit test are below $\eta$, and a nonunit test
at or above $\eta$ uses at most six coordinates so leaves at least
two fresh bits for the nine-test.

### Endpoint weights and the next gap

The two-test seven-coordinate classes have relation columns of
multiplicities $1,3,5$, giving 23 bases. The disjoint cases use
products. In each of the five six-bit three-test rows, the three
fundamental relations have projective column multiplicities
$1,1,2,2,3$. Their directions form two triangles sharing one
direction. The two triangle multiplicities are three and four.
This gives 31 independent pairs and $51-3-4=44$ independent
triples. For example the $123,124,156$ directions are
$111,110,100,010,001$ with the multiplicities just listed.
The other four follow by writing the three test coefficients of
each coordinate and adjoining the three units.

Every proper subset of an endpoint list has mass greater than
$\eta$. The weight to add is therefore its ordinary subset
difference $\Delta(S)$. The prior half correction already
includes the difference on any half pair inside that list.
For checking the arithmetic, summing $\eta\Delta(S)$ on a
fixed active support gives

| Bits | First | Second |
|---:|---|---|
| 6 | $-240r-690$ | $-4815r+3615$ |
| 7 | $(1155r+1785)/8$ | $(14175r-1785)/8$ |
| 8 | $70(r+2)$ | $70(15r-8)$ |

Here a singleton uses $G(S)-G(\emptyset)$. For a pair subtract
the two singleton $G$'s and add $G(\emptyset)$. For a triple
subtract all three pair $G$'s, add all three singleton $G$'s,
and subtract $G(\emptyset)$. Each $G$ uses the corresponding
polynomial, with the unused axes as coloops. Multiplying by
$C_i/r$ gives the displayed coefficient.

For the improved remainder put $\delta=59/128>0.46$. The long
support argument is unchanged. The chain calculation and pair table
exclude singleton or pair witnesses strictly between $\delta$
and $\eta$ except for the already analyzed intersections with
half domains. In the signed triple argument the conditional failure
on the exceptional slice is zero, $1/4$, $1/2$ or one. For a
half domain the previous fresh-bit argument gives either the exact
endpoint or a mass at most $\delta$ on further loss.

A test incompatible with an endpoint domain has intersection mass
at most $\delta$. With at least two fresh bits this follows by
conditioning. With at most eight bits in total, each strict loss
is at least $1/128$. The only other case is one fresh bit added
to the disjoint eight-coordinate domain. This product retains
rank after removal of any projective row. Choose a pattern of the
second factor different up to sign from the deleted one. Both
orientations of each pattern of the first factor remain against it,
spanning all first-factor directions by differences. Every pattern
of the second factor is still represented. Thus a nonzero old
part loses at least two of the 256 projective rows after adjoining
the fresh bit. An extra pair equality is covered by the same or
stronger bounds.

Add the indicators of the endpoint domains weighted by their
differences to the pointwise approximation in the review. A sample
in such a domain either sees its exact list or witnesses one of
the smaller intersections. There are $O(r^8)$ new cylinders and
each normalized correction is bounded by eight. Consequently the
same $O(r^{21}\delta^n)$ exceptional probability and $O(r^9)$
pointwise bounds suffice. This proves the additional remainder
for the normalized pair $W$.

For the ratio let $u_\lambda=c_{\lambda,b}-c_{\lambda,f}$.
At the endpoint the coefficient becomes
$u_\eta-c_{3/4,f}u_{5/8}-c_{5/8,f}u_{3/4}$.
After removing the $3/4$ and $5/8$ terms from the dense
statistic, a nonzero remainder beyond the constant requires a
seven-test, a non-star dense pair or at least three tests forming a
dense star. Each listed witness has mass at most $9/16$. The
same polynomial count and pointwise estimates give a polynomial
times $(9/16)^n$, sufficient because $(3/4)(9/16)<\delta$.

## Independent enumeration

Run `python3 -IBS -Werror checks/half_audit.py` from the
enumeration directory. The output is retained in
`checks/half_audit.txt`.

I generated individual test masks from the coefficient classification
above and adjoined the signed pair hyperplanes. Starting with the
whole projective cube, I intersected with every generating mask and
kept each domain of mass at least $\eta$, reducing by signed
coordinate permutations. The generators are invariant as a set
under this action, so expanding a representative reaches every
orbit below it. A row set of mass at least $\eta$ is deficient
only if it lies in a pair hyperplane. Every other linear relation
has mass at most $3/8$. At full rank all visible forms on such
a row set are in the generated list.

For each retained domain I counted spanning subsets directly, and
summed the characteristic polynomial of every contraction by
subsets containing its mark. Then I applied downward inversion on
**row domains**. If $F(H)$ is the unnormalized statistic on the
whole domain, I computed
$$
 a_H=F(H)-\sum_{K\supsetneq H}a_K
$$
over the closed domains. Every such superset is an intersection of
generating masks containing $H$. Thus the coefficient contributed
by $H$ is $\lambda(H)a_H/r$ at power $\lambda(H)^n$.
The truncated inversion is exact for these powers. Any omitted
observed row set has smaller mass, so for fixed rank its exact
occupancy law only contributes smaller powers. This calculation
does not use the proposed incidence or boundary weights.

| $r$ | Closed domains of mass at least $15/32$ | Signed coordinate orbits |
|---:|---:|---:|
| 2 | 3 | 2 |
| 3 | 11 | 3 |
| 4 | 135 | 7 |
| 5 | 3,327 | 15 |
| 6 | 42,501 | 26 |
| 7 | 250,469 | 32 |

The enumeration recovered all half incidences and the direct
class probabilities above the threshold. At $d=6$ both weighted
counts agree **at every excess** with the retained
`checks/next_joint.txt` for integer bases 30 through 64 inclusive.
That file is read only after the independent enumeration. I did
not rerun its generation. I also checked the eight-bit disjoint
domain and its single-row deletions, the affine endpoint totals,
the 126 overlap parameters, the parity and probability formulas
through $r=65$, and the support identity for
$6\le d\le n\le39$. All checks passed. The arguments extending
these conclusions to arbitrary dimension are mathematical proofs
in this note and the reviewed text. No Lean check was performed.

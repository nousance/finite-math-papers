#import "../../template/article.typ": *
#let buk = "https://arxiv.org/pdf/1508.00145v5#page="
#show: article.with(
  title: "A square-root rank bound for prescribed off-diagonal entries",
  display-title: [A square-root rank bound for\ prescribed off-diagonal entries],
  short: "A square-root rank bound",
  category: "Extremal combinatorics",
  series: "Companion to Paper 11",
  issued: datetime(year: 2027, month: 1, day: 1),
  version: 4,
  status: "published",
  keywords: ("matrix rank", "few distinct entries", "primitive linear relation", "alternating matrices"),
  msc: ("05B30", "15A03", "05D05"),
  abstract: [
    Bukh conjectured that a primitive integer relation on a finite set $L$ suffices to construct zero-diagonal matrices of order $Omega_L (r^2)$ and rank at most $r$, with all off-diagonal entries in $L$. OpenAI Codex and Davis published a proof on 27 December 2026, over every field and with symmetric matrices. Hossain published a Lean proof the next day. We give a proof by a different construction, which also yields the same rank bound for alternating matrices if $L$ is prescribed above the diagonal. It uses ordered sequences of affine functions. At the first position where two sequences differ, at most one agreement between evaluations can change the entry.
  ],
)

= Introduction <intro>
#opening[
  Choose three real numbers $1$, $sqrt(2)$ and $a=(1+2sqrt(2))/4$. How large can a symmetric matrix be if its rank is at most $r$, its diagonal vanishes and each remaining entry must be one of these three numbers? The answer is $Theta(r^2)$. Our construction uses $-1-2sqrt(2)+4a=0$. Its integer coefficients sum to one. In this example the two minus signs are unavoidable. We show how to handle any number of them.
]

Let $L$ be a finite subset of a field $K$. Following Bukh #cited("Buk"), a _primitive linear relation_ on $L$ consists of integers $z_l$ satisfying
#eq[$ sum_(l in L) z_l=1 " in " bb(Z), quad sum_(l in L) z_l l=0 " in " K. $] <primitive>
A matrix is _hollow_ if its diagonal is zero. Prescribe its entries above the diagonal in $L$. Choose either symmetric reflection $A_(j i)=A_(i j)$ or alternating reflection $A_(j i)=-A_(i j)$.

#theorem(main: true)[
  If @primitive holds, there is a constant $C$ such that for every $n>=1$ and either reflection one can construct an allowed hollow matrix $A$ of order $n$ with
  #eq[$ (rk_K A)^2<=C n. $] <rank>
  If @primitive fails, every such matrix satisfies $n<=abs(L) rk_K A+1$.
] <main>

#caveats[
  The constant can depend on the relation. In the alternating case the entries below the diagonal lie in $-L$. The two reflections coincide in characteristic two. If $0 in L$ the zero matrix suffices. Even without zero, some sets allow orders much larger than quadratic.
]

== Previous work and Bukh’s conjecture <previous>
Let $N(r,L)$ be the supremum of the orders of hollow matrices of rank at most $r$ with _every_ off-diagonal entry in $L$. No symmetry is required. Bukh #cited("Buk")[#link(buk+"5")[Theorem 3]] proved that a primitive relation gives $N(r,L)=Omega_L (r^(3 slash 2))$ and that otherwise $N(r,L)=O_L (r)$. He conjectured immediately afterwards that the exponent $3/2$ could always be replaced by two.

OpenAI Codex and Davis #cited("CoDa") published a proof of this conjecture on 27 December 2026. From a primitive relation over any field they construct symmetric hollow matrices of every order $n$ with rank $O_L (sqrt(n))$ and all off-diagonal entries in $L$. Hossain #cited("HosF") published a Lean proof of this on 28 December 2026. It also proves that $n<=abs(L) r+1$ for every hollow matrix of rank at most $r$ when @primitive fails, without assuming symmetry. These results cover both directions of @main for symmetric matrices. For the alternating rule the upper entries lie in $L$ and the lower entries in $-L$, so Bukh’s condition on _all_ off-diagonal entries need not hold. The symmetric rule gives the following corollary, Bukh’s conjecture.

#corollary[
  If @primitive holds, $N(r,L)>=c_L r^2$ for all sufficiently large $r$, with $c_L>0$. Symmetric matrices suffice.
] <bukh>
#proof[
  Take $C>=1$ in @main and use the symmetric rule at $n=floor(r^2 slash C)$.
]

Bukh’s #cited("Buk")[#link(buk+"15")[Theorem 22]] already gives a quadratic lower bound when @primitive has at most one negative coefficient. Among sets admitting @primitive this covers two-letter sets and, by his Corollary 24 and scaling, rational sets. It also covers positive characteristic for the symmetric conclusion. In characteristic $p$ add multiples of $p$ to make all coefficients but one nonnegative and subtract the total added from the remaining coefficient.

Bukh #cited("Buk")[#link(buk+"23")[§7, pp. 23–24]] also gives a quadratic construction for ${x+y,3x,3y}$, with coefficients $(3,-1,-1)$. In our opening example, rational independence of $1,sqrt(2)$ forces the first two coefficients to be $-z_a slash 4$ and $-z_a slash 2$. The only possibility is $(-1,-2,4)$.

For triples admitting @primitive, Bukh #cited("Buk")[#link(buk+"17")[Theorem 26]] gives exponent $5/3$ in general. Rakhmonov and Yip #cited("RY") obtain the stronger exponent three for triples in a prime field and also give certain integer examples with cubic growth.

*How the two proofs differ.* Codex and Davis index a first matrix by binary cubic forms over finite fields of characteristic five. They then change its diagonal by Kronecker products, weighted by small tables of labels. We compare sequences of affine functions at the first position where they differ. The alternating rule, the dependence on the length of the relation in @uniform and the bound in @cover are not in #cited("CoDa") or #cited("HosF"). #link("https://github.com/1337isnot1337/solved-conjectures/blob/ae6a6773bf8adf959f0c0c1d259c8d3033445189/results/bukh-primitive-relations/README.md")[Their summary page] and #cited("HosF") also show that the exponent two is sharp for a set of four letters, ${x,y,z,2(x+y+z) slash 7}$ with indeterminates $x,y,z$ over $bb(Q)$.

== Outline of the proof <outline>
At a single position there are $q^2$ labels but each evaluation has just $q$ values. In @construction two tests for each signed difference of letters determine an entry. The first differing position supplies a fixed letter, with at most one possible correction. In @size we count the distinct rows of the matrices defined by the tests and choose the sizes of the label sets. The product of the evaluation ranges is of order $sqrt(n)$.

For the converse in @necessity, we encode the letters on a basis of rows and find an integer dependence among the encoded columns. In @examples we work out the opening example and show why no uniform improvement in the exponent is possible.

= Two tests for a signed difference <construction>

Assume @primitive and $0 in.not L$. Fix a letter $a in L$. By subtracting $a$ from the letters in the second sum of @primitive and using the first sum, we get
#eq[$ a=sum_(j=1)^w epsilon_j lambda_j, quad
     lambda_j=l_j-a, quad l_j in L, quad epsilon_j in {-1,1}. $] <signed>
For each $l!=a$ use $abs(z_l)$ copies of $l-a$ with sign opposite to $z_l$. Thus $w=sum_(l!=a) abs(z_l)>=1$.

== Labels and evaluations <labels>

Take prime powers $q_1,dots,q_k$ satisfying $q_i>=2w(k-i)$. At position $i$ the labels are the $q_i^2$ affine functions
$ z ↦ u+v z quad (u,v in bb(F)_(q_i)). $
The auxiliary fields need have no relation to $K$. Order the labels at each position in any way. Our row and column indices are all words of $k$ labels, in lexicographic order.

Fix an earlier position $i$. For every $t>i$ and $1<=j<=w$ reserve _two_ evaluation points, marked $+$ and $-$. Use different points for all $2w(k-i)$ reservations at $i$. Compare two words $x,y$ by evaluating $x_i,y_i$ at these points.

#lemma[
  If $x_i=y_i$ all evaluations agree. Otherwise at most one agrees, across all later positions, summands and signs.
] <one-match>
#proof[
  A nonzero polynomial of degree at most one has at most one root.
]

This is the projection principle in Bukh’s construction for at most one negative coefficient #cited("Buk")[#link(buk+"15")[Theorem 22]]. To allow either sign in @signed we must distinguish the two ways a comparison can succeed.

== The rule for one entry <bits>
Write $D_i=[x_i!=y_i]$, where brackets are indicators. For the symmetric rule put $s_i=D_i$. For the alternating rule take $s_i$ equal to $1,0,-1$ according as $x_i<y_i$, $x_i=y_i$, $x_i>y_i$. These are comparisons of labels in the chosen order. All signs and bits in the construction are ordinary integers.

For a fixed pair $t,j$, initialize two bits at position $t$,
$ P=[epsilon_j s_t=1], quad N=[epsilon_j s_t=-1]. $
Scan the positions before $t$ in reverse order. At $i$ do nothing if $x_i=y_i$. Otherwise put $u=D_t [s_i=1]$ and $v=D_t [s_i=-1]$. Update the two bits by the following table. An occurrence of $P$ or $N$ on the right retains its old value.

#block(breakable: false)[
  #set par(justify: false)
  #table(columns: (2fr, 1fr, 1fr), align: left,
    tcell[Agreement at $i$ for this pair], tcell[New $P$], tcell[New $N$],
    [Neither evaluation], [$u$], [$u$],
    [The $+$ evaluation], [$P$], [$v$],
    [The $-$ evaluation], [$u$], [$N$],
  )
]

Use the final difference $H_(t j)=P-N$ and set
#eq[$ A_(x y)=sum_(t=1)^k sum_(j=1)^w lambda_j H_(t j) (x,y) " in " K. $] <entry>

#proposition[
  The matrix @entry is hollow, has the chosen reflection and has entries in $L$ above the diagonal.
] <correct>
#proof[
  *Reflection.* Each bit lies in ${0,D_t}$. In particular both vanish if $x_t=y_t$. Under reversal of the words, the bits are unchanged in the symmetric case. In the alternating case reversal sends each bit $b$ to $D_t-b$, both initially and after every update. Therefore the difference changes sign. This argument uses no division by two.

  *Which letter?* Let $i$ be the first position where $x,y$ differ. Terms with $t<i$ vanish. At $t=i$ the initial bits are final, so these terms sum to $a s_i$ by @signed.

  For $t>i$, the update at $i$ is the last one that can change anything. It sets the bits equal unless an evaluation agrees. By @one-match this exception is possible for at most one pair $t,j$. On a $+$ agreement the difference becomes $P-v$, and on a $-$ agreement it becomes $u-N$. In either case it is $0$ or $s_i$. Thus the entry is $a s_i$ or $(a+lambda_j)s_i=l_j s_i$. Above the diagonal $s_i=1$.
]

= The rank bound <size>

== Counting rows by where a bit was last set <divide>
Write $Q=product_i q_i$. There are $Q^2$ words. We estimate the rank of @entry by the sum of the ranks of the two bit matrices for each $t,j$.

#lemma[
  Over $K$,
  #eq[$ rk A<=2w sum_(i=1)^k (product_(h<i) q_h) q_i^2 (1+sum_(t>i) q_t^2). $] <budget>
] <pieces>
#proof[
  Fix $t,j$ and the bit $P$. Split its matrix as a sum according to the _least_ $i<t$ where its $+$ evaluations disagree. Use $i=t$ if they all agree. In each piece keep the bit on the indicated pairs of words and set all other entries to zero.

  To specify one row of piece $i$ it suffices to give the following data about $x$.
  + One evaluation of $x_h$ at every $h<i$. These determine, for every $y$, whether the earlier tests all agree.
  + The whole label $x_i$. This determines which update applies at $i$, or the initial value if $i=t$.
  + If $i<t$, the label $x_t$, to test $D_t$.

  Indeed a failed $+$ test sets $P$ to $u$ independently of its previous value. The same count holds for $N$ with the $-$ tests. On a failed $-$ test we may also need the $+$ evaluation there, already determined by $x_i$.

  Each piece has rank at most its number of distinct rows. For $i=t$ the count is at most $(product_(h<i)q_h)q_i^2$. For $i<t$ multiply by $q_t^2$. Summing over $t$, the two bits and the $w$ signed differences gives @budget.
]

== Choosing the sizes <radices>
For $n>=2$ take $Q$ to be the least power of two at least $sqrt(n)$. We choose powers of two $q_i>=2$ of product $Q$ such that
#eq[$ 4w(k-i)<=q_i<=32w(k-i+1)^2. $] <sizes>
The factor four leaves room for the refinement below.

For $r>=1$ let $p_r$ be the least power of two at least $4w r$, and put $P_r=product_(j=1)^r p_j$, $P_0=1$. Choose $k$ by
$ 2P_(k-1)<=Q<2P_k. $
If $k=1$ use $q_1=Q$. Otherwise start with $q_i=p_(k-i)$ for $i<k$ and $q_k=2$. Distribute the remaining factor $Q slash (2P_(k-1))$ first to $q_k$, up to $p_1$, then to $q_1$. All factors are powers of two. The multiplier of $q_1$ is at most $2p_k slash p_1<=4k$. This proves @sizes.

For $r=k-i+1$, the cost in @budget of one piece divided by $Q$ is bounded by
$ frac(q_i,product_(h>i)q_h) " if " i=t, quad
  frac(q_i q_t,product_(h>i,h!=t)q_h) " if " i<t. $
In either case it is $O(w^2 r^4 2^(-r))$ by @sizes, since at least $r-2$ factors of size two or more remain in the denominator. There are $2w r$ pieces for this $i$. Summing the convergent series gives $rk A=O(w^3 Q)$. Restrict to the first $n$ words. Rank cannot increase and $Q<2sqrt(n)$. This proves @rank for both rules. For $n=1$ use the zero matrix.

== Dependence on the length of the relation <length>
The following change saves one power of $w$. It is optional for @main.

#proposition[
  With $w$ as in @signed the rank can be bounded by $C_0 w^2 sqrt(n)$ for both rules, with an absolute constant $C_0$.
] <uniform>
#proof[
  Regard a label at $t$ as the ordered pair of coefficients of its affine function. Use two copies of the bit pair for $t,j$, one per coefficient, reserving distinct points for all copies as allowed by @sizes. In a copy use $D$ indicating disagreement of _its_ coefficient in place of $D_t$.

  If $D=0$, both bits stay zero. If $D=1$ and this is the first differing coefficient of $x_t,y_t$, constant term first, initialize as in @bits. Otherwise, with $D=1$, initialize both bits to $[s_t=1]$. Apply the usual updates with $D$ throughout. Sum the differences of the two copies.

  The reflection check is unchanged. At the first unequal position exactly one copy supplies the required initial difference for each $j$. Among all later copies at most one agreement can occur. It still changes the entry by zero or $s_i lambda_j$, as in @correct.

  For $i<t$ the last item of row data in @divide now costs just $q_t$ possibilities. Thus the normalized cost of this piece loses the factor $q_t$ in its numerator, and both cases cost $O(w r^2 2^(-r))$. Sum over $4w r$ pieces and then over $r$.
]

= Why the relation is necessary <necessity>

Suppose @primitive fails. Let $A$ have order $n>=2$ and rank $r$ and satisfy the entry and reflection conditions of @main. Write $delta=1$ for symmetry or $delta=-1$ for alternation, as an integer. Consider the subgroup
$ D={sum_(l in L) z_l : z in bb(Z)^L, sum_(l in L) z_l l=0 " in " K} subset.eq bb(Z). $
It is proper since it does not contain one.

*Choose rows.* Select $r$ rows spanning the row space. On just these rows encode every column by $r abs(L)$ integers, one per row and letter. In a diagonal position use the zero vector. Above the diagonal use the unit vector of the letter. For $i>j$ use $delta e_(A_(j i))$, indexed by the upper letter.

If $n-1>r abs(L)$ the last $n-1$ encoded columns are dependent over $bb(Q)$. Clear denominators and common factors. Write $x_1=0$, with $x_2,dots,x_n$ the coprime integer coefficients obtained. Sending the unit vectors back to their letters gives $A x=0$ on the chosen rows, hence on every row. This holds in positive characteristic too.

*Subtract adjacent equations.* On row $i$ we have an integer relation on the letters. Its coefficient sum belongs to $D$, so
$ delta sum_(j<i) x_j+sum_(j>i) x_j in D. $
Taking consecutive differences gives $delta x_i-x_(i+1) in D$. Starting from $x_1=0$ we get every $x_i in D$. Coprimality would put one in $D$, a contradiction. Thus $n<=r abs(L)+1$, completing @main.

This linear bound also rules out @rank along any unbounded sequence of orders with a fixed constant when @primitive fails.

= Examples and limits <examples>

== One entry at a time <individual>

In the opening example $a=(1+2sqrt(2))/4$, so $a=(1-a)+2(sqrt(2)-a)$. Use the rule of @construction with $q_1=7,q_2=2$. This gives $196$ words. At the first position reserve $0,1$ for the two tests of $1-a$ and $2,3$ and $4,5$ for the two copies of $sqrt(2)-a$, with $+$ first in each pair.

Order each field’s elements by their representatives starting with zero, and its affine functions by the pair of coefficients, constant term first. Compare the word $(0,0)$ with the following words under symmetric reflection. Here $z$ denotes the identity function.

#block(breakable: false)[
  #set par(justify: false)
  #table(columns: (1fr, 2.8fr, .85fr), align: left,
    tcell[Other word], tcell[What happens], tcell[Entry],
    [$(0,z)$], [The first difference is at position two.], [$a$],
    [$(z,0)$], [The second labels agree, so $D_2=0$.], [$a$],
    [$(z,z)$], [Agreement at $0$ retains the plus bit for $1-a$.], [$1$],
    [$(5+z,z)$], [Agreement at $2$ retains it for $sqrt(2)-a$.], [$sqrt(2)$],
    [$(6+z,z)$], [Agreement at $1$ retains $N=0$ for $1-a$.], [$1$],
  )
]

More generally, given two words, find their first unequal position. Solving one linear equation there locates the only possible agreement. If its evaluation was reserved, compute the two bits of that one pair. This needs only a linear number of comparisons and auxiliary field operations in the word length, given a lookup from reserved points to tests.

== When the exponent is sharp <sharp>
Let $A$ be hollow of rank $r$ with entries above the diagonal in $L$ and $0 in.not L$. Write $A_(i j)=u_i dot v_j$ with $r$ coordinates. The polynomials
$ product_(l in L)(u_i dot X-l) $
are independent. Evaluated at the $v_j$ they give a triangular matrix with nonzero diagonal, using only the upper entries. Counting monomials gives
$ n<=binom(r+abs(L),abs(L)). $
This gives the polynomial bound of Bukh #cited("Buk")[Proposition 1] to leading order, even with arbitrary entries below the diagonal. Thus the exponent in @bukh is sharp for two nonzero letters whenever the relation holds.

For $L={1,2}$ over the rationals the relation is $(2,-1)$. For $L={1,3}$ it fails by reduction modulo two. Over $bb(F)_5$ the same two symbols $1,3$ admit the relation $(-1,2)$.

There is a second way to count monomials. Treat the letters as vectors over the prime field. Compare Bukh #cited("Buk")[#link(buk+"7")[Theorem 8] and #link(buk+"22")[Lemma 32]] on changing letters and restricting scalars.

#proposition[
  Let $F$ be the prime field of $K$. Put $W=op("span")_F L$ and $s=dim_F W$. Suppose there are $d$ linear forms $f_b:W -> F$ such that every letter has value one under at least one form. Then $n<=binom(s r+d,d)$, even with arbitrary entries below the diagonal.
] <cover>
#proof[
  Select independent rows from top to bottom, keeping a row whenever it increases the rank. Row $i$ is a linear combination $h_i$ over $K$ of the selected rows up to that point. In column $j$, record the entries in selected rows up through row $j$, padding the remaining places with zeros. This gives $x_j in W^r$ with $h_i (x_j)=A_(i j)$ whenever $i<=j$.

  Extend each $f_b$ linearly over $F$ to $W+sum_i h_i (W^r)$. On $W^r$, of dimension $s r$ over $F$, use the polynomials
  $ P_i (x)=product_(b=1)^d (1-f_b (h_i (x))). $
  Their degrees are at most $d$. The matrix $P_i (x_j)$ has zeros above the diagonal and ones on it. Counting monomials gives the claim.
]

Suppose $0 in.not L$ and $s=abs(L)-1$. Choose a basis from $L$. One form can take the value one on every basis letter, and a second can take that value on the remaining nonzero letter. Thus $n<=binom(s r+2,2)$. Together with @main this gives order $Theta_L (r^2)$ whenever @primitive holds in this case. It applies in particular to the opening triple, for which $s=2$.

For this triple and either reflection, one can even get $n<=binom(r+2,2)$. Send $sqrt(2)$ to $4$ in $bb(F)_7$. Since $4^2=2$ there, this defines a homomorphism on $bb(Z)[sqrt(2),1/4]$, which contains every entry. Vanishing minors still vanish, so the rank cannot increase. The upper letters reduce to just $1$ and $4$. Apply the two-letter bound.

== Why the constant matters <joint>
For a positive integer $w$ take $L={w,w+1}$ over the reals. The unique relation is $(w+1,-w)$. Taking $w$ as the distinguished letter gives the same $w$ as in @signed. In a bound at _all_ orders, the coefficient of $sqrt(n)$ must grow at least linearly with $w$, for either reflection.

Indeed take $n=2m$. Subtract row $2i$ from row $2i-1$ and keep the resulting $m$ differences on the even columns. The diagonal entries are at least $w$. All other entries have absolute value at most one, since the two rows see each other selected column on the same side of the diagonal. Scale the rows down to diagonal $w$ to obtain $B$. Pairing $B$ with the orthogonal projector onto its column space and applying Cauchy–Schwarz gives
$ rk A>=rk B>=frac(abs(op("tr") B)^2,norm(B)_F^2)>=frac(m w^2,w^2+m-1). $
Take $m=w^2$. This example concerns joint variation of $n$ and $w$. It leaves room between linear and quadratic dependence in @uniform.

#verification[
  #lean-intro

  *Checked in Lean.* In #comparison("SymmetricQuadratic"), `rank_bound` gives @rank with one constant for both rules, and `quadratic` proves @bukh. In #comparison("SymmetricCriterion"), `linear_bound` proves the obstruction in @main, `primitive_of_growth` deduces necessity even along an unbounded sequence, and `all_orders_iff` combines the two directions for either rule. This covers @main. #comparison("SymmQuadraticSteps") proves @one-match, @correct and @pieces for the matrix @entry as defined in the text.

  #comparison("SymmQuadraticLength") proves @uniform. #comparison("SymmQuadraticLimits") proves @cover, the other bounds in @sharp, the statements on the opening triple and on the small examples, and both displays in @joint. #comparison("SymmTextTable") proves the table in @individual, with the number of words and the reason in each row.

  *Proved only on paper.* The remarks have written arguments. The comparison in @previous does not assess priority.

  *Differences.* In the Lean proofs of @main and @uniform the construction prepends a position to a shorter word. It carries the ranks of the bit matrices and of the disagreement indicators through the induction. The proof here expands the same update by the last position setting each bit. The choices of sizes and constants can differ.

  *Computed.* The program `quadratic.py` implements @bits using prime auxiliary fields and can read entries by index. It is independent of the proofs.

  #lean-checks(statements: 28, "SymmetricQuadratic", "SymmetricCriterion", "SymmQuadraticLength", "SymmQuadraticLimits", "SymmTextTable", "SymmQuadraticSteps")

  *Lean work by others.* Hossain #cited("HosF") proves the bound for symmetric matrices over every field, the linear bound when @primitive fails and the four-letter example, without assumed theorems. We have not compiled that proof.
]

#ai-disclosure()

#references()

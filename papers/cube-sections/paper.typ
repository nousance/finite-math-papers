#import "../template/article.typ": *
#let release-file = release-file.with(tag: release)
#let comparison = comparison.with(tag: release)
#show: article.with(
  title: "How many different sizes can a cube section have?",
  display-title: [How many different sizes#linebreak() can a cube section have?],
  short: "How many different sizes can a cube section have?",
  category: "Combinatorics",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  version: 2,
  keywords: ("binary cube", "linear sections", "independent sets", "clique counts", "sparsity", "constraint languages"),
  msc: ("05A16", "52B05", "05C69", "15A03", "68R07", "08A70"),
  abstract: [
    A real $k$-dimensional plane meets the binary cube in at most $2^k$ points. Across all ambient dimensions only $O(2^k k^(-3 slash 2))$ positive sizes occur. Yet every integer from one through $2^k slash k^C$ occurs for an absolute $C$. One affine hyperplane in the $(k+1)$-cube suffices, even with positive integer weights of polynomial size. With at most $A$ distinct nonzero coefficient magnitudes per output in common input coordinates, the number of sizes and the length of their initial interval both have the form $2^(k-Theta(L^2 slash (log_2 L+log_2 A)))$, uniformly for $1<=A<=k$ and $L=log_2 k$.

    For integers $1<=d<=log_2 k$ the number of sizes at least $2^(k-d)$ has binary logarithm
    $ (2^d-1) log_2(k slash 2^d)+O(2^d). $
    This holds also for independent-set counts and, for $d>=3$, for sizes missed by graphs. For fixed $1<gamma<3 slash 2$ the number of sizes at least $2^k k^(-gamma)$ has binary logarithm $k-k slash (log_2 k)^(1+o(1))$. At fixed density we determine the exact power of $k$ and characterize the Boolean languages of bounded arity with polynomially many counts. Lean covers the fixed-density results and qualitative sparsity. For quantitative sparsity Lean assumes an inverse theorem of Nguyen and Vu. The paper gives an elementary proof. The uniform and intermediate estimates, the single hyperplane construction and Appendix C have written proofs only.
  ],
)
#let low(x) = $floor(#x)$

= Introduction <intro>
#opening[
  How many solutions in zeros and ones can a real linear system with $k$ degrees of freedom have? For example, $x_1+x_2+x_3=x_4+x_5+x_6+x_7$ has six degrees of freedom and 35 solutions out of a possible 64. Even allowing any number of unknowns, few integers occur as counts. For $k=10$ only 11 numbers above 512 occur #cited("GJ")[preprint, Theorem 1].
]

For a real linear subspace $V subset.eq RR^n$ of dimension $k$, the section $V inter {0,1}^n$ has at most $2^k$ points since some $k$ coordinates determine all the others. Let $S_k$ be the set of its possible sizes over all $n>=k$ and all such $V$. Put $S_k (alpha)={a in S_k : a>=alpha 2^k}$ for $0<alpha<=1$. Affine planes give the same positive sizes, since complementing coordinates can move a point of the section to the origin #cited("MW")[preprint, p. 2].

Let $Gamma(k)$ collect the numbers of independent sets of simple graphs on $k$ vertices, counting the empty set. By complementation it also collects the clique counts. Keep the coordinates $x_1,dots,x_k$ and append $x_i+x_j$ for each edge $i j$. All coordinates are binary exactly when the inputs indicate an independent set. This gives a $k$-dimensional section, so $Gamma(k) subset.eq S_k$. Put $Gamma_k (alpha)={a in Gamma(k) : a>=alpha 2^k}$. We say $f$ has order $g$ if $c g<=f<=C g$ for some $c,C>0$ and all large $k$.

*Large sizes.* If the threshold is a fixed fraction of $2^k$, we can determine the exact power of $k$.
#theorem(main: true)[
  Fix $0<alpha<=1$ and let $d=low(log_2 (1 slash alpha))$, so $2^(-d-1)<alpha<=2^(-d)$. Then $abs(S_k (alpha))$ and $abs(Gamma_k (alpha))$ both have order $k^(2^d-1)$.
] <growth>

#caveats[
  The constants in @growth depend on $alpha$. We give a uniform estimate below. For the total number of sizes we determine the order of the logarithmic deficit. Its leading constant remains open.
]

*All sizes.* Write $L=log_2 k$ and $ell=log_2 L$. Hailemeskel #cited("Hai")[Theorem 1] proved $abs(S_k)=o(2^k)$. We give a rate. For absolute $M,c>0$ and all sufficiently large $k$ we prove
$ abs(S_k (M k^(-3 slash 2))) <= 2^(k-c k slash (L ell)), quad "hence" quad abs(S_k)=O(2^k k^(-3 slash 2)). $
Fewer than $M 2^k k^(-3 slash 2)$ positive integers lie below the threshold. See @moving–@rate-scale.

*An initial interval.* Let $I_k$ be the largest integer such that $1,dots,I_k$ all belong to $S_k$. By @rate and @interval,
$ (3 slash 2)L-O(1) <= k-log_2 abs(S_k) <= k-log_2 I_k <= C L $
for an absolute $C$. Thus only a polynomial factor separates the initial interval from the whole range of integers.

Each integer from one through $2^k slash k^C$ occurs on an affine hyperplane in the $(k+1)$-cube. This is the smallest ambient cube in which a $k$-plane can vary. This is a question about coefficients of $product_i (1+x^(w_i))$. In RavenclawPrefect’s example from the answer to Ghoshal #cited("Ghs")[case $n=5$], the coefficient of $x^3$ in $(1+x)^3(1+x^2)^2$ is seven. One can choose all three units, or one of each weight in six ways. We construct such a polynomial for a prescribed coefficient by matching two rows of bits. A parity sign isolates one digit at a time. Matching equal sums makes its multiplier a sum of squares, so the digit has a strictly positive effect on the count.

*Few coefficient magnitudes.* For $1<=A<=k$ let $S_(k,A)$ consist of sizes realizable with a choice of $k$ input coordinates such that each other coordinate, written as a linear form in the inputs, uses at most $A$ distinct nonzero coefficient magnitudes. The magnitudes may differ from one form to the next. This includes $Gamma(k)$ already for $A=1$. We prove in @few-magnitudes that
$ k-log_2 abs(S_(k,A))=(1 slash 2+o(1)) L^2 slash ell quad "if" quad A<=L^(1 slash 2+o(1)). $
Ordinary graph counts give the lower bound on the number of sizes (@selectors). Our upper bound allows arbitrarily many forms of any width. Together with the interval bound this shows that ordinary graph counts account for at most a fraction $2^(-(1 slash 2-o(1))L^2 slash ell)$ of the integers through $I_k$.

Write $I_(k,A)$ for the length of the initial interval in $S_(k,A)$. Uniformly for $1<=A<=k$, both $k-log_2 abs(S_(k,A))$ and $k-log_2 I_(k,A)$ have order
$ L^2 slash (ell+log_2 A). $
We split the hyperplane equation into smaller ones by reading the weights a few binary digits at a time (@interval). Thus an interval through $2^k slash k^C$ for some fixed $C$ is possible exactly when $A>=k^epsilon$ for a fixed $epsilon>0$ and all large $k$. For a single hyperplane that same conclusion requires order $k slash L$ distinct weights.

For any fixed $0<beta<=1$, @polynomial-magnitudes gives
$ k-log_2 abs(S_(k,A)) >= (1+ceil(1 slash beta) slash 2)L-O_beta (1) quad "for" quad A<=k^beta. $
For example $A<=sqrt(k)$ gives at most $O(2^k slash k^2)$ sizes.

*How many sizes do graphs miss?* For $k>=6$ the first gap as the threshold falls is at $35 slash 64$, the density in the opening example (@thirty-five). @gap gives all ranges where graphs miss as many sizes, in order of magnitude, as they supply. See @values for leading terms.

#theorem[
  With the same notation, $abs(S_k (alpha) without Gamma_k (alpha))$ has order $k^(2^d-1)$ if
  $ alpha in (0,3 slash 16] union (1 slash 4,5 slash 16] union (1 slash 2,35 slash 64]. $
  For all other $alpha<=1 slash 2$ it is $O(k^(2^d-2))$. For $alpha>35 slash 64$ and $k>=6$ it is zero.
] <gap>

*When do exponentially many sizes occur?* The exponent in @growth is constant on each interval $(2^(-d-1),2^(-d)]$. We let $d$ grow with $k$, keeping the threshold a fixed relative distance above the lower endpoint.

#theorem[
  Fix $0<epsilon<=1 slash 2$. For integers $1<=d<=log_2 k$ put $N=2^d$ and $R=log_2(k slash N)$. For all sufficiently large $k$, uniformly for $(1 slash 2+epsilon) slash N<=alpha<=1 slash N$, the logarithms $log_2 abs(S_k (alpha))$ and $log_2 abs(Gamma_k (alpha))$ both equal
  #eq[$ (N-1)R+O_epsilon (N). $] <uniform-formula>
  For $d>=3$ the same estimate holds for $log_2 abs(S_k (alpha) without Gamma_k (alpha))$. Each logarithm has order $N(1+R)$.
] <uniform-law>

All three logarithms, in their respective ranges, are asymptotic to $(N-1)R$ when $k slash N$ tends to infinity. For instance, if $d=floor((log_2 k) slash 2)$ and $alpha=2^(-d)$, they are asymptotic to $2^(d-1) log_2 k$. Substituting this $d$ in the power of $k$ from @growth would give twice the right logarithm.

There is also a uniform order estimate without any margin. For $0<alpha<=1 slash 2$ the logarithms for all sections and for graphs have order $alpha^(-1) log_2(1+k alpha)$, with absolute constants. The same holds for the logarithm of the number missed by graphs for $alpha<=1 slash 8$. Indeed put $d=floor(log_2(1 slash alpha))$. If $2N<=k$, use the bounds at $1 slash N$ and $1 slash (2N)$ and monotonicity. Both give order $N(1+R)$. If $2N>k$, the lower bound at $2^(-floor(log_2 k))$ and the trivial upper bound $k$ give order $k$, as required.

Thus if $k alpha$ tends to infinity, only $2^(o(k))$ sizes occur above the threshold. If $k alpha$ stays bounded, there are $2^(Theta(k))$ graph counts and also $2^(Theta(k))$ sizes missed by graphs.

*Intermediate densities.* Below $1 slash k$ we can estimate how close the logarithm gets to $k$. Put $Delta_k (alpha)=k-log_2 abs(S_k (alpha))$ and use superscripts $Gamma$ and $A$ for the corresponding differences for graphs and for $S_(k,A) inter S_k (alpha)$. Fix an integer $t>=1$ and $0<epsilon<1 slash 2$. Uniformly for
$ k^(-t-1+epsilon)<=alpha<=k^(-t-epsilon), quad 1<=A<=k^(1 slash (2t)), $
we have
$ Delta_k^Gamma (alpha)=Theta_(t,epsilon) (k slash L^t), quad
  Delta_k^A (alpha)=k slash L^(t+o(1)). $
For unrestricted sections and an absolute $M$, uniformly for $M k^(-3 slash 2)<=alpha<=k^(-1-epsilon)$,
$ c k slash (L ell)<=Delta_k (alpha)<=C_epsilon k slash L. $
The lower bounds on these differences are in @rate-scale. Truncating the construction of @selectors gives the upper bounds.

== Using a density bound
We start from the argument of Hailemeskel #cited("Hai")[§§2–5]. At fixed positive density we can expose boundedly many inputs so that the remaining bits are independent at each feasible assignment. This already gives the following qualitative result.

#theorem[
  As $k arrow.r infinity$ we have $abs(S_k) slash 2^k arrow.r 0$. In particular, for any $delta>0$ and any sets $J_k$ of at least $delta 2^k$ integers, the proportion of $J_k$ that lies in $S_k$ tends to zero.
] <sparse>

Groenland and Johnston #cited("GJ")[preprint, Conjecture C, p. 14] conjectured that a positive proportion of the integers through $2^(k-M)$ is missing for each fixed $M$. Hailemeskel used @sparse to show that the proportion tends to one, also in every interval $[alpha 2^k,beta 2^k]$ with $0<alpha<beta<1$, answering their next question.

For @growth we group the assignments by which bits they force. Parities of affine forms give at most $2^d$ classes, one contributing a fixed term. A bipartite graph supplies $2^d-1$ varying exponents.

For @uniform-law we have to account for the order of the exponents. A sum of powers of two does not record which assignment gave each exponent, and carries may hide the exponents themselves. For the lower bound random offsets let us recover the labelled exponents with $O(N)$ extra bits. For the upper bound the parity classes tell us which groups of summands we can record in any order.

At the threshold of @rate one test can involve every input. Requiring $sum_i x_i=floor(k slash 2)$ leaves density of order $1 slash sqrt(k)$. We keep the value of the sum instead of exposing its inputs. Hitting a prescribed value and forcing bits both reduce the probability of success. Their joint bound and the elementary description of the distinct coefficients in @weight-list let us describe the leading digits of a count in fewer bits than they occupy.

== Previous work <previous>
Melo and Winter #cited("MW")[preprint, Conjectures 3.2 and 3.3] proposed a list above $2^(k-1)$ and conjectured that every positive integer through $2^(k-1)+2$ occurs. Groenland and Johnston #cited("GJ")[preprint, Theorems 1 and 2] disproved both and gave the exact list above half (@half).

The exposure proof of #cited("Hai")[pp. 2–3] builds on Groenland and Johnston #cited("GJ")[preprint, proofs of Lemmas 12 and 13, pp. 10–11]. At fixed positive density an antichain argument bounds the support of each test. A conditional probability bound limits the number of times we can expose two or more fresh inputs. The remaining bits contribute independently, giving polynomially many sizes. We recall this proof in @controls and use parity in @parity to find the sharp degree. Hailemeskel also notes #cited("Hai")[p. 4] that excluding each forbidden assignment by a clause of bounded width gives @sparse from Tantau’s theorem on satisfaction probabilities #cited("Tan")[Theorem 1.1 and Corollary 3.6], as in @sorting.

For graphs, Erdős and Erné’s bound on binary ones #cited("EE")[proof of Theorem 1, pp. 236–237] already gives a polynomial bound at fixed density (@erdos). Kovács and Nagy #cited("KN")[Theorem 1.3] studied the equivalent independent-set counts. Neve, Pokrovskiy and Shapiro #cited("NPS")[Theorem 1.2] give $k-log_2 abs(Gamma(k))=O((log k)^3)$. Logarithms are natural unless a base is indicated.

The companion paper _How many clique counts are possible?_ gives the asymptotic $(log_2 k)^2 slash (2 log_2 log_2 k)$ for this difference, recovered here in @selectors and @magnitudes. It treats varying thresholds for graphs and compares clique counts with numbers of open sets of finite topologies. We use the shared recovery argument of @uniform-labels for sizes missed by graphs and prove the upper bound for all sections. See @signs for earlier lists.

== Extensions to Boolean constraints <languages>
The next two results are independent of the proofs of @rate and @uniform-law. A _test_ asks whether a real affine form on binary inputs takes a binary value. Section sizes are exactly the positive solution counts of systems of tests (@as-formulas). An edge $u v$ of a graph corresponds to the test on $x_u+x_v$, or equivalently the clause $not x_u or not x_v$.

A Boolean _relation_ of arity $r$ is a set of binary $r$-tuples. A _language_ $cal(L)$ is a set of relations. Let $N_(cal(L))(k)$ collect the solution counts of finite conjunctions of these relations on $k$ variables, allowing repetitions. The density of a formula is its count divided by $2^k$.

Call $cal(L)$ _conditionally affine_ (CA) if the following holds for every relation, even after identifying coordinates. Suppose one fixing of some coordinates permits every assignment on the remaining two or more. Then every fixing of those same coordinates must leave a solution set of linear equations modulo two, possibly empty. For instance $x or y or z$ fails (CA) since fixing $x$ leaves either four pairs or three. See @formulas.

#theorem[
  Let $cal(L)$ be a language whose relations have arity at most $r$.
  + The densities of $cal(L)$ contain no infinite increasing sequence, and $abs(N_(cal(L))(k))=o(2^k)$.
  + The following are equivalent.
    - $cal(L)$ satisfies (CA).
    - For every $0<alpha<=1$, every count $a in N_(cal(L))(k)$ with $a>=alpha 2^k$ is a sum of at most $2^(r t)$ powers of two, where $t=low(log_(4 slash 3)(1 slash alpha))$.
    - For every $alpha>0$ the number of counts in $N_(cal(L))(k)$ that are at least $alpha 2^k$ is bounded by a polynomial in $k$.
  + If (CA) fails, then $r>=3$, and there is $b$ with $1<=b<=r-2$ such that for every $D$ there is $c>0$ with $abs(N_(cal(L))(k+b) inter [2^k,2^(k+b)])>=c k^D$ for all large $k$.
] <sorting>

The first part of @sorting follows from Tantau’s theorem. For unbounded arity (CA) remains necessary for polynomial growth but need no longer give short sums (@unbounded).

Write $cal(S)$ for the test densities, namely zero and all $a slash 2^k$ with $a in S_k$, $k>=1$. Write $cal(G)$ for the densities with $a in Gamma(k)$. Clauses of width at most two give exactly $cal(G) union {0}$ (@formulas). Zha’s draft #cited("Zha")[Corollary 6] gives the order type at this endpoint. We extend it to $cal(S)$ and give threshold circuits for tests. Circuit size counts gates and depth counts gates on a longest input-output path. We allow NOT and arbitrary fan-in AND and OR.

#theorem[
  + Every set $X$ with $cal(G) union {0} subset.eq X subset.eq cal(S)$ contains no infinite increasing sequence, and read from the largest element down it has the order type $omega^omega+1$.
  + Let $0<alpha<=1$. There are $h$ and $e$ such that for all $k,m,L>=1$ a circuit of depth at most $h$ and size at most $N^e$, with $N=m(k+2)L$ input bits, accepts exactly the strings that encode a system of $m$ tests on $k$ variables with at least $alpha 2^k$ solutions, where each test is given by $k+2$ integers of $L$ binary digits (@circuits).
] <test-order>

For rational $alpha$, @strict gives an effective three-way comparison and decides membership in $cal(S)$ and $cal(G)$ without a dimension bound.

== Outline
@controls proves @sparse. @parity and @fixed prove @growth. @moving–@rate-scale give the argument for @rate and the intermediate bounds, with auxiliary estimates proved in @rate-proof. @quasi refines the fixed-density estimates to eventual quasi-polynomials.

The graph comparison occupies @signs–@finish. The construction in @weighted-graphs has a matching upper bound in @few-magnitudes, and @many-weights gives the longer interval. @uniform-size proves @uniform-law, using the cuts of @cuts and the descriptions from @moving and @rate-proof. @constraint proves @sorting. @thresholds proves @test-order and @effective treats strict comparison.

= Controls <controls>
We give the qualitative version of the exposure argument #cited("Hai")[§§2–4]. Let $V$ have dimension $k$ and let $a=abs(V inter {0,1}^n)>=alpha 2^k$. Choose $k$ coordinates forming a basis of the linear forms on $V$. Call these the _inputs_. Every other coordinate is a linear form in them. A _test_ asks whether one such form takes a value in ${0,1}$. There may be arbitrarily many tests. Complementing an input or output gives an affine form, and the argument works equally well for affine forms. Under uniform binary inputs, $a slash 2^k$ is the probability that all tests pass.

Koide #cited("KoiNine")[abstract] studies a restricted family of these tests on nine inputs. Requiring a primitive integer form to take one of two consecutive integer values gives an affine test after subtracting the smaller value. Koide fixes the number of pairwise nonparallel, noncoordinate directions and asks for the largest count strictly below half. Here we allow any number of tests and count the different sizes.

#lemma[
  If a form has $m>=2$ nonzero coefficients, its test passes with probability at most $3 slash 4$. This probability tends to zero as $m arrow.r infinity$.
] <width>
#proof[
  With two nonzero coefficients and the other inputs fixed, the form takes at least three values on the four assignments, so at most three assignments give one of two prescribed values. For the second claim complement inputs until all coefficients are positive. The sets of inputs equal to one that give a fixed value contain no two comparable sets. By Sperner's theorem two values have total probability at most $2 binom(m,low(m slash 2)) 2^(-m)$.
]

Every test therefore involves boundedly many inputs in terms of $alpha$. While some test involves at least two unexposed inputs, choose it and expose all its inputs. Conditional on the inputs already exposed, the chosen test passes with probability at most $3 slash 4$. Thus the probability of passing all tests bounds the number of steps by $log_(4 slash 3)(1 slash alpha)$. We call the $h_0=O_alpha (1)$ exposed inputs _controls_ and the rest _bits_.

Similar matching arguments appear in the proofs of rationality of limiting independence densities for countable graphs #cited("BBKP")[Theorem 2.4] and hypergraphs of bounded rank #cited("BBMP")[Theorem 4, pp. 5–7]. For graphs the proof of #cited("BBMP")[Theorem 6, (3.3), pp. 7–8] already bounds the number of ones in the binary expansion of the independence density above any fixed positive threshold.

For counting, the point is that each remaining test involves at most one bit. Fix an assignment $x$ of the controls. Each bit is now free, forced to one value or impossible, independently of all the other bits. Call $x$ _feasible_ if the control-only tests pass and every bit has a possible value. Its contribution to $a$ is 2 raised to the number of free bits.

#proof(of: [@sparse])[
  By the above, a size $a>=alpha 2^k$ is a sum of at most $2^(h_0)$ powers of two with exponents at most $k$. For fixed $alpha$ there are only polynomially many such integers. At most $alpha 2^k$ positive integers lie below $alpha 2^k$. So $limsup abs(S_k) slash 2^k<=alpha$ for every $alpha>0$. The second statement follows from $abs(S_k inter J_k)<=abs(S_k)$ and $abs(J_k)>=delta 2^k$.
]

How far does exposure alone go? The sharper estimate #cited("Hai")[(3)–(4)], recalled in @effective-bounds, gives $h_0<=4(alpha^(-2)-1)$. At $alpha=4 slash sqrt(L)$ we have $2^(h_0)<=k^(1 slash 4)$, so at most $(k+2)^(k^(1 slash 4))$ sizes reach this density. This gives $abs(S_k)=O(2^k slash sqrt(L))$. At the threshold of @rate the bound on $h_0$ exceeds $k$.

*Rational forms.* For the moving threshold and the circuit encoding we will use one further observation. A test has the same solutions as one with rational coefficients. Prescribe the value 0 or 1 at every passing input, keeping the two sets separate. These linear equations on the coefficients have integer data and a real solution, so Gaussian elimination gives a rational point and rational basis of directions. Rational points are therefore dense in this affine space. Each other input rules out two affine equations, neither forced since the original form satisfies neither. The complement of this finite union of proper affine subspaces is open and dense, so contains a rational point.

= The number of varying exponents <parity>
Fix $alpha$ and $d$ as in @growth. The proof of @sparse bounds the number of exponents in terms of $alpha$. To find the right degree we will show that at most $2^d-1$ of them can vary. We first find many assignments of the controls that leave _every_ remaining bit free.

#lemma[
  Let $T$ be a positive integer. There is $eta>0$ such that no sum of at most $T$ numbers $2^(-i)$, $i>=0$, lies in $[alpha-eta,alpha)$.
] <no-approach>
#proof[
  Otherwise there is a strictly increasing sequence of such sums. Pass to a subsequence with a constant number of terms in which each exponent is constant or tends to infinity. The limit is the sum of the constant terms, which is at most every member of the subsequence. A strictly increasing sequence is smaller than its limit.
]

The obstacle is that a control assignment forcing only a few bits could still contribute appreciably to the density. We absorb such bits into the controls. Let $h_1$ bound $h_0$ in terms of $alpha$. Apply @no-approach with $T=2^(h_1)$ and choose an integer $M$ with
$ 2^(-M)<min(eta, alpha-2^(-d-1)). $
The _type_ of a bit records its possible values at each of the $2^(h_0)$ control assignments. There are at most $4^(2^(h_0))$ types. Call a type _frequent_ if it occurs at least $M$ times. Move all bits of the other types to the controls. There are still only $h=O_alpha (1)$ controls. Forcing any remaining bit now forces at least $M$ bits.

Let $Z$ be the set of feasible assignments of the $h$ controls for which every bit is free.

#lemma[We have $abs(Z)>=alpha 2^h$.] <dense-part>
#proof[
  At a feasible assignment outside $Z$ every bit of some frequent type is forced. All assignments outside $Z$ therefore contribute at most $2^(-M)$ to the density. Hence $abs(Z) slash 2^h>=alpha-2^(-M)$.

  Return to the original $h_0$ controls. Each feasible assignment leaving the frequent types free contributes $2^(-h_0) 2^(-i)$ to $abs(Z) slash 2^h$, where $i$ counts the forced bits among those moved to the controls. Thus the density of $Z$ is a sum of at most $2^(h_0)$ reciprocal powers of two. By @no-approach it cannot lie in $[alpha-eta,alpha)$.
]

To see which bits an assignment forces, consider one test involving a bit $y$. Both values of $y$ pass on $Z$, so its coefficient is $1$ or $-1$. Complement the output if necessary and write the test as $y+f(x) in {0,1}$, where $f$ is an affine function of the controls. Call $f$ a _shift_ of $y$. All shifts vanish on $Z$. On feasible assignments they take values in ${-1,0,1}$, and $y$ is free exactly when all its shifts vanish.

#lemma[
  Let $d'$ be the rank of the linear parts of all shifts. Then $d'<=d$, and on the feasible assignments the set of forced bits takes at most $2^(d')$ values.
] <classes>
#proof[
  The common zeros of the shifts form an affine space of codimension $d'$, which has at most $2^(h-d')$ points in the cube. It contains $Z$, and $abs(Z)>2^(h-d-1)$. So $d'<=d$.

  Form the matrix $f(x)$ with rows indexed by shifts and columns by feasible assignments. Fix $z in Z$. Since $f(z)=0$, the entries are evaluations of the linear parts on $x-z$. The real rank is at most $d'$. The entries are integers, so reduction modulo two cannot increase this rank. This leaves at most $2^(d')$ distinct columns modulo two. Among $-1,0,1$ only zero is even. Thus a column modulo two records exactly which shifts vanish and hence which bits are forced.
]

Call the distinct columns modulo two _classes_. We reduce only the values on feasible assignments. The shift coefficients need not be integers. The class of $Z$ is zero. If $z_c$ counts the forced bits in class $c$, then
#eq[$ a=sum_c A_c 2^(k-h-z_c), quad 0<=A_c<=2^h, quad z_0=0, $] <expansion>
where $A_c$ counts the feasible assignments in class $c$. At fixed $k$ and $alpha$ the numbers $h$ and $A_c$ have boundedly many choices. The exponent for class zero is fixed once $h$ is given. This leaves at most $2^(d')-1$ varying exponents with $k+1$ choices each, proving the following bound.

#proposition[
  The sizes in $S_k (alpha)$ for which $d'<=e$ number $O_alpha (k^(2^e-1))$. In particular $abs(S_k (alpha))=O_alpha (k^(2^d-1))$.
] <upper>

= Fixed and decreasing thresholds <graphs>
== Graphs reach the exponent <fixed>
To match @upper, we need $2^d-1$ exponents that can vary independently. A bipartite graph supplies them. Take $d$ vertices $c_1,dots,c_d$. For each $S subset.eq [d]$ take $m_S$ further vertices adjacent to $c_i$ exactly for $i in S$, with $sum_S m_S=k-d$ and no other edges. If $T subset.eq [d]$ indexes the $c_i$ omitted from the independent set, exactly $e_T=sum_(S subset.eq T)m_S$ further vertices are free. The count is
#eq[$ sum_(T subset.eq [d])2^(e_T), quad e_([d])=k-d. $] <bipartite>
This is the formula of Bonato, Brown, Kemkes and Prałat #cited("BBKP")[proof of Lemma 2.6, p. 402] with an edgeless core. See also #cited("KN")[Proposition 4.2] for partial joins. The term for $T=[d]$ already gives $2^(k-d)>=alpha 2^k$. To count distinct values put $D=2^d-1$. There are $binom(k-d+D,D)$ choices of the $m_S$. For $T!=U$ the equality $e_T=e_U$ is a nontrivial linear equation independent of the fixed sum, excluding only $O_d (k^(D-1))$ choices.

For the rest the exponents are distinct and can be read from the binary digits of the count. There are at most $(2^d)!$ ways to assign them to the subsets $T$. Each assignment recovers the $m_S$, starting with the smallest subsets. Hence $Gamma_k (alpha)$ has at least $c_d k^D$ elements for large $k$. Together with @upper and $Gamma_k (alpha) subset.eq S_k (alpha)$ this proves @growth.

For graphs alone the same neighbourhood counts give the upper bound. Choose $M$ with $2^(-d-1)+(d+1)2^(-M-1)<alpha$. At most $d$ vertices have degree at least $M$, since a random subset avoids any given $d+1$ vertices with probability $2^(-d-1)$ and contains a given high-degree vertex and none of its neighbours with probability at most $2^(-M-1)$.

Remove the $j<=d$ high-degree vertices. The remaining graph has bounded degree and bounded matching number, since $b$ disjoint edges give density at most $(3 slash 4)^b$. Thus only boundedly many vertices remain nonisolated. Fix the graph on these and the removed vertices. The rest have at most $2^j$ neighbourhoods among the removed vertices, with multiplicities of fixed sum. This gives $O_(alpha,M)(k^(2^j-1))$ counts.

== Keeping the leading digits at density $M k^(-3 slash 2)$ <moving>
Take $a in S_k$ of density $p=a 2^(-k)>=2^(-D)$, starting with $D=(3 slash 2)L-log_2 M$, where $L=log_2 k$ and $M>=1$ is an absolute constant to be fixed. We will specify $floor(a 2^(Q-k))$ in at most $Q slash 2$ bits for some $Q$ of order at least $k slash (L ell)$. We adapt the choice of scale in _How many clique counts are possible?_, using parity labels in place of a set of vertices. We state estimates from @rate-proof as needed.

*Keeping long sums.* Use rational forms as in @controls. By @few-sums with $b=40$ and $m=2 ceil(k^(1 slash 10))$, we can choose $s<=39$ of them so that subtracting their linear combinations from the other forms leaves only $O(k^(1 slash 10))$ nonzero variable coefficients in each.

For the $s$ chosen forms introduce $s$ binary variables to hold their values. Postpone the equations equating them to the forms and call these together the _vector equation_. In each remaining test subtract the combination from @few-sums and add back the same combination of new variables. Each solution extends uniquely, so the count stays $a$ while the density becomes
$ delta=p 2^(-s). $

Take the new variables as controls. Ignoring the vector equation can only raise the density, so @controls permits at most $floor(log_(4 slash 3) (1 slash delta))$ steps exposing tests with at least two fresh inputs, each step costing $O(k^(1 slash 10))$ inputs.

Now each such test uses at most one bit outside the controls. If its coefficient is nonzero and different from $plus.minus 1$, the bit has at most one possible value at each control setting. Move all such bits, at most $log_2 (1 slash delta)$, into the controls.

*Shifts.* There are now $h_0=O(k^(1 slash 10)L)$ controls. After complementing outputs where necessary, each remaining test on another bit $y$ reads $y+f(x) in {0,1}$, with $f$ affine in the controls $x$. Call $x$ feasible if it extends to a solution ignoring the vector equation. There every shift $f$ takes a value in ${-1,0,1}$. A bit is free if all its shifts vanish and otherwise a nonzero shift $f$ forces it to $(1-f(x)) slash 2$.

Consider feasible settings forcing at most $J=ceil(D+s+1)$ bits. All others contribute at most $2^(-J-1)$ to the density. Thus a fraction at least $2^(-D-s-1)$ of the enlarged cube consists of solutions with a considered setting. Take an affine basis from these settings and move all bits forced at its points into the controls. There are now
$ h<=h_0+(h_0+1)J=O(k^(1 slash 10)L^2) $
controls. No remaining shift uses a moved bit. By interpolation all these shifts vanish on all considered settings. Let $r$ be the rank of their linear parts and $u(x)$ the values of a basis of $r$ shifts. Translating by any common zero shows that all shifts are linear in $u$.

*The joint probability bound.* Call the remaining bits exterior. Let $w_i$ be their columns in the vector equation and put
$ rho=max_v "Pr"(sum_i w_i y_i=v), quad P=1 slash rho, $
where the $y_i$ are independent uniform bits. The common zero space in the old controls has codimension $r$, so at most a fraction $2^(-r)$ of their settings were considered. After fixing all final controls, dropping the exterior tests leaves an equation of probability at most $rho$. Hence
$ 2^(-D-s-1)<=2^(-r) slash P, quad r+log_2 P<=D+s+1. $

*What we can record once.* By @joint-price we can specify the feasible settings and $u$ on them in $O((h+1)^4)$ bits. Call the $d$ distinct columns $w_i$ the weights. By the proof of @coefficient-cost,
$ d=O(P^(2 slash 3))=O(k M^(-2 slash 3) 2^(-2r slash 3)). $
We can specify the weights as integer combinations of $g=O(L)$ formal generators with coefficients in $[-3,3]$. Including the relations needed to decide equality in the vector equation, this costs $O((g+h+1)^2 L+L^2+P^(2 slash 3))$ bits (@weight-list).

== Recovering leading digits <recover-digits>
Let $F(x)$ count the forced exterior bits at a feasible setting $x$. For an integer $Q$ we need only retain a set of feasible settings containing all those with $F<=Q$. Their exact contribution $a_Q$ satisfies
$ 0<=a-a_Q<=2^(k+s-Q-1), $
since at any omitted setting the conditional probability, even ignoring the vector equation, is at most $2^(-Q-1)$. Thus $a_Q$ determines $floor(a 2^(Q-k))$ up to an integer from a bounded list.

We use increasing scales $Q_0,dots,Q_n<=k$ with $Q_0>D+s+1$. Write $X_j$ for the nonempty set of feasible settings with $F<=Q_j$. Start with all bits unmarked. At stage $j$ the label records the parities of all shifts on the still unmarked bits. As in @classes, the matrix of these shifts evaluated on all feasible settings has rank at most $r$ modulo two. Take a basis from the feasible images $u(x)$ greedily in lexicographic order. Specify a parity row basis by the ternary values of its shifts on this real basis. This costs $O((r+1)^2)$ bits. Interpolate before taking parities. The basis distinguishes all the labels.

Let $N_j$ count the labels on $X_j$. Choose one representative in $X_j$ per label, and let $p_(i j)$ be the probability that unmarked bit $i$ is forced at a uniform representative. After the stage permanently mark each such bit with $sum_(l=0)^j p_(i l)>=tau$, where $0<tau<1 slash 2$. Since $sum_i p_(i j)<=Q_j$, at most $tau^(-1) sum_(l<j) Q_l$ bits were marked before stage $j$.

*Label cost.* Put $H(p)=-p log_2 p-(1-p)log_2(1-p)$ with $0 log_2 0=0$. For $n>=1$ we have
$ sum_(j=0)^n log_2 N_j <= (1+n H(tau slash n)) r. $
Index each parity row by its bit and shift, keeping repeated rows distinct. Use the same domain of feasible settings throughout. Only the list of unmarked bits shrinks, so we can choose nested row bases $B_n subset.eq dots subset.eq B_0$ by extending backwards from stage $n$. For $f in B_j$ write $q_(f j)$ for the probability that $f$ is odd at a uniform representative at this stage. Then
$ log_2 N_j <= sum_(f in B_j) H(q_(f j)). $
Indeed the $N_j$ strings on $B_j$ are distinct. Under the product of the row marginals their probabilities have arithmetic mean at most $1 slash N_j$ and geometric mean $2^(-sum_(f in B_j) H(q_(f j)))$.

Fix $f in B_0$ belonging to bit $i$, and let $j$ be its last stage in the basis. It contributes at most one there. At each earlier stage $l$ an odd $f$ forces bit $i$, so $q_(f l)<=p_(i l)$. The bit was still unmarked at the start of stage $j$, hence $sum_(l<j) q_(f l)<tau$. Pad these $j$ probabilities with zeros to length $n$. Concavity of $H$ and its increase up to one half bound their total entropy by $n H(tau slash n)$. Sum over $abs(B_0)<=r$ rows.

*Decoding at stage $j$.* Take $Q=Q_j$. List the $N_j$ labels in the parity basis and retain all feasible settings of these labels. Use the following data.

+ *Marked bits.* Record the multiset of their weights and behaviours. For one bit add a basis of its shifts as real functions. At a feasible setting all its nonzero shifts agree. Thus the sum is zero exactly when the bit is free and otherwise its sign determines the forced value. Its integer values on a basis of the feasible images of $u$ have absolute value at most $r$, so $O((1+r)log_2(2+r))$ bits suffice for the behaviour.
+ *Free unmarked bits.* A label determines all the individual shift parities on unmarked bits, hence which are free. Per label give the numbers of free unmarked bits of each weight. Their sum is at most $k$, so this costs at most $ceil(log_2 binom(k+d,d))=O(d log_2(2+k slash d))$ bits.
+ *Forced unmarked bits.* For each forced bit one shift $f$ is odd throughout the label. Thus the vector contribution of all the forced unmarked bits in generator coordinates is affine in $u$, since each such bit equals $(1-f) slash 2$. Give this total at the first points whose images on the label span the image affinely. This costs $O((r+1)g L)$ bits per label.

Why record the forced total? Take $y+x_1-x_2 in {0,1}$ and postpone $y=1$. The settings $(1,0)$ and $(0,1)$ have the same odd label. At the first $y$ is forced to zero and at the second to one. Both even settings leave it free. The forced totals pick out exactly one odd setting, giving three solutions in all.

At each retained setting start with the free counts $n_w$ and the interpolated forced total for the unmarked bits. Each marked bit of weight $w$ adds one to $n_w$ if free, adds $w$ to the total if forced to one and changes neither if forced to zero. For example, a free bit and a bit forced to one, both of weight $w!=0$, contribute $w$ or $2w$, once each.

Choosing $b_w$ of the $n_w$ free bits to equal one gives $product_w binom(n_w,b_w)$ assignments. For one nontrivial scalar equation this is Nagy’s grouping by coefficient #cited("Nag")[Lemma 2.1, (3)]. Sum over $0<=b_w<=n_w$ for which $sum_w b_w w$, the forced total, controls and constant add to zero. The relations in @weight-list decide this since each generator coefficient has absolute value at most $3k$. Summing over retained settings gives $a_Q$ without reconstructing the marking process.

== Finding an economical scale <rate-scale>
The exponent $3 slash 2$ enters through the cost $O(P^(2 slash 3))$ of the weight list. Two scales suffice since we can make the smaller label count grow more slowly in $r$ than the factor $2^(2r slash 3)$ saved on that list.

#proof(of: [@rate])[
  Fix $tau>0$ so small that $1+H(tau)<=6 slash 5$. For a large constant $C$ take
  $ Q_0=floor(k slash (C(1+r)log_2(2+r))), quad Q_1=k. $
  Choose the stage with smaller $N_j$, so $N_j<=2^(3r slash 5)$ by @recover-digits. Write $Q=Q_j$. We choose $C$ first, then $M$. The implied constants below are independent of both.

  *Marked bits.* Only stage one needs these. There are at most $T=floor(Q_0 slash tau)$ of them. Padding behaviours to their maximum length gives at most $k 2^(C_0 (1+r)log_2(2+r))$ weight and behaviour pairs for an absolute $C_0$. Thus the multiset index costs at most
  $ ceil(log_2 binom(k 2^(C_0 (1+r)log_2(2+r))+T,T))
    =O(T((1+r)log_2(2+r)+log_2(2+k slash T))) $
  by $binom(n,T)<=(e n slash T)^T$. This is $O(k(1+log C) slash C)$, at most $k slash 8$ on fixing $C$ large enough.

  *Free counts and weights.* We have $d=O(P^(2 slash 3))$ and $P^(2 slash 3)<=2^(80 slash 3) k M^(-2 slash 3) 2^(-2r slash 3)$ by @moving. Since $v log_2(2+k slash v)$ increases with $v>0$, the free counts and the weight list cost
  $ O(N_j d log_2(2+k slash d)+P^(2 slash 3))
    =O(k M^(-2 slash 3)(1+log M+r)2^(-r slash 15)) $
  bits. Dividing by $Q_0$ gives $O(C M^(-2 slash 3)(1+log M))$ since $(1+r)^2 log_2(2+r) 2^(-r slash 15)$ is bounded. Fix $M$ large enough that the cost is at most $Q_0 slash 8$.

  *Remaining data.* We have $r<=(3 slash 2)L+40$ and $N_j=O(k^(9 slash 10))$. The rest of the common data cost $O(k^(2 slash 5)L^8)$ bits by @moving. The label basis costs $O(L^2)$ bits and each label with its forced totals costs $O(L^3)$. Including parameters, $O(L)$ bits per list length and the bounded correction, these costs sum to $O(k^(9 slash 10)L^3)=o(Q_0)$ bits.

  Thus $Q slash 2$ bits suffice at some $Q>=c_0 k slash (L ell)$ for an absolute $c_0>0$. Each description allows at most $2^(k-Q)$ sizes. Summing over at most $k$ choices of $Q$ gives
  $ abs(S_k (M k^(-3 slash 2)))<=k 2^(k+1-c_0 k slash (2L ell))<=2^(k-c k slash (L ell)) $
  for some absolute $c>0$. This gives the deficit lower bound in @intro by monotonicity. Since $c k slash (L ell)>=k^(9 slash 10)$ for all large $k$, we obtain @rate on adding the positive integers below the threshold.
]

*More scales.* Let $t,epsilon$ be as in @intro. For $1<=A<=k^(1 slash (2t))$ we claim
$ Delta_k^A (k^(-t-1+epsilon))>=c_(t,epsilon) k slash (L ell)^t, quad
  Delta_k^Gamma (k^(-t-1+epsilon))>=c_(t,epsilon) k slash L^t. $
Use @moving with $D=(t+1-epsilon)L$. In @few-sums keep $m$ and take $b=40(t+1)$ so the required density is $O_t (k^(-2(t+1)))$. Rational replacement preserves zeros and coefficient equalities up to sign by imposing them as further linear equations. Thus $s=O_t (1)$, $h=O_t (k^(1 slash 10)L^2)$ and each row of exterior weights takes at most $2A+1$ values.

Apply @rank-price with $v=k slash L^(t+6)$ to the entire list of exterior weights, including repetitions. Write $a$ for the surviving rank and $d_*$ for the number of distinct surviving weights. There are surviving columns for large $k$ since $k-h>v$. Since $a$ rows determine them,
$ t log_2 d_*<=t a log_2(2A+1)<=a L slash 2+O_t (1). $
On the other hand $d_*<=abs(X+X)$ for the surviving set $X$. Hence
$ (t+1)log_2 d_* <= log_2 P + O_t (ell). $
Here using all occurrences in the Fourier estimate gives the factor $v^(a slash 2)$ even when $d_*$ is small.

In @recover-digits take $n=t$ and
$ Q_j=floor(k slash G^(t-j)), quad G=C L ell. $
Keep all bits in the marking and the labels. Choose $tau$ so small that $t H(tau slash t)<=epsilon slash (3(t+1))$. Since $r+log_2 P<=D+s+1$, some stage satisfies
$ (t+1) log_2(N_j d_*) <= (1+t H(tau slash t))r+log_2 P+O_t (ell)
  <=(t+1-epsilon slash 2)L. $
At this stage give the deleted columns and their bit behaviours individually, at cost $O_t (v L^2)=o(Q_j)$ by @joint-price. Use the $O_t (L)$ generators from @coefficient-cost for all columns and store relations as in @weight-list. Give the surviving weights directly in these generators. The free counts and forced totals now cover only the surviving unmarked bits. Add the individually recorded bits back before evaluating the binomial sum. All data except the surviving marked bits cost $O_t (v L^2+k^(2 slash 5)L^8+N_j d_* L^3)=o(Q_j)$ bits. There are $O_(t,epsilon)(Q_j slash G)$ marked bits, each costing $O_t (L ell)$ bits including its weight. Thus all data fit in $Q_j slash 2$ bits for $C$ large enough in terms of $t,epsilon$. Counting as above proves the first claim.

For graphs take $s=0$ and start by exposing edges with two fresh endpoints. The $h_0=O_t (L)$ endpoints meet every edge. Thus each marked bit needs just its neighbourhood among these endpoints, costing $O_t (L)$ bits even after further bits move to the controls. Taking $G=C L$ gives the second claim. The graph construction in @selectors bounds both differences from above.

*Polynomially many magnitudes.* More generally fix $0<beta<=1$ and put $q=ceil(1 slash beta)$ and $lambda=1+q slash 2$.

#proposition[
  Uniformly for $1<=A<=k^beta$ we have
  $ abs(S_(k,A))=O_beta (2^k k^(-lambda)). $
] <polynomial-magnitudes>
#proof[
  Take $D=lambda L-log_2 M$, where $M>=1$ will depend only on $beta$. Apply @moving with $b=ceil(40lambda)$ in @few-sums, preserving row restrictions as above. Then $s=O_beta (1)$, $h=O_beta (k^(1 slash 10)L^2)$ and $r+log_2 P<=D+s+1$. Put $delta=1-(q-1)beta>0$. By @rank-list we can give the weight list in $O_beta (k^(1-delta)L+B_0+L^2)$ bits, with
  $ d=O_beta (k^(1-delta)+B_0), quad B_0=P^(1 slash lambda)=O_beta (k M^(-1 slash lambda) 2^(-r slash lambda)). $

  Choose a fixed $n>=1$ large enough and $tau>0$ small enough in @recover-digits that $xi=(1+n H(tau slash n)) slash (n+1)<delta slash (2lambda)$. With
  $ G=C(1+r)log_2(2+r), quad Q_j=floor(k slash G^(n-j)), quad 0<=j<=n, $
  choose a stage with $N_j<=2^(xi r)=O_beta (k^(delta slash 2))$. Write $Q=Q_j$.

  As in the proof of @rate use a multiset for the marked bits. There are at most $T=floor(2Q slash (tau G))$ for $C$ sufficiently large, by summing the preceding scales. Since $k slash T=O_beta (G^(n+1))$, the multiset costs
  $ O_beta (T((1+r)log_2(2+r)+log_2(2+k slash T)))=O_beta (Q (1+log C) slash C). $
  Fix $C$ so this is at most $Q slash 8$.

  By the monotonicity and subadditivity of $v log_2(2+k slash v)$ for $v>0$ (its ratio to $v$ decreases), the free counts and the list of weights together cost
  $ O_beta (k^(1-delta slash 2)L + k M^(-1 slash lambda)(1+log M+r) 2^(-(1 slash lambda-xi)r)). $
  The first term is $o(Q_0)$. After division by $Q_0$ the second is $O_beta (M^(-1 slash lambda)(1+log M))$, since the exponential decay in $r$ absorbs $G^n (1+r)$. Fix $M$ so that the combined cost is at most $Q slash 8$ for large $k$. The remaining data cost $O_beta (k^(2 slash 5)L^8+N_j L^3)=o(Q_0)$ bits.

  Thus $Q slash 2$ bits suffice, and $Q_0$ is at least a constant times $k slash (L ell)^n$. Counting as for @rate bounds the number of sizes above or at the threshold by $2^(k-k^(9 slash 10))$ for large $k$. There are fewer than $M 2^k k^(-lambda)$ smaller positive integers.
]

= How many sizes do graphs miss? <signs>
#block(sticky: true)[
  Return to fixed $alpha$ and $d=low(log_2(1 slash alpha))$. For $alpha>1 slash 8$ the proof of @gap gives @values. At $5 slash 16$ the gap becomes linear. At $3 slash 16$ the leading cubic coefficients separate.
]

#figure(
  table(columns: (1.25fr, 1.15fr, 1.15fr, 1.25fr), align: center,
    tcell[Range of $alpha$], tcell[All sections], tcell[Graphs], tcell[Missed by graphs],
    [$(35 slash 64,1]$], [$O(1)$], [the same set], [$0$ for $k>=6$],
    [$(1 slash 2,35 slash 64]$], [$O(1)$], [$O(1)$], [$1$ for $k>=6$],
    [$(3 slash 8,1 slash 2]$], [$k+O(1)$], [$k+O(1)$], [$O(1)$],
    [$(5 slash 16,3 slash 8]$], [$3k+O(1)$], [$3k+O(1)$], [$O(1)$],
    [$(1 slash 4,5 slash 16]$], [order $k$], [order $k$], [order $k$],
    [$(3 slash 16,1 slash 4]$], [$k^3 slash 12+O(k^2)$], [$k^3 slash 12+O(k^2)$], [$O(k^2)$],
    [$(5 slash 32,3 slash 16]$], [$3k^3 slash 4+O(k^2)$], [$5k^3 slash 12+O(k^2)$], [$k^3 slash 3+O(k^2)$],
    [$(1 slash 8,5 slash 32]$], [order $k^3$], [order $k^3$], [order $k^3$],
  ),
  caption: [Numbers of sizes at least $alpha 2^k$. The implied constants depend on $alpha$.],
) <values>

The review #cited("Vol")[second paragraph] reports that Vollert’s 1987 dissertation characterizes membership in $Gamma(k)$ from $2^(k-2)$ through $2^k$ by a condition on binary digits. We have not seen the dissertation itself. Dividing the numbers of open sets in Kolli’s table for topologies on $k$ points #cited("Kol07")[Theorem 3.4, pp. 8–9] by $2^k$ gives, among others, the three families $1 slash 2+2^(-j)$, $3 slash 8+2^(-j)$ and $3 slash 8+3 dot 2^(-j)$, each for $k+O(1)$ values of $j$.

Bonato, Brown, Kemkes and Prałat #cited("BBKP")[Section 2] give, without proof, lists that contain the independence densities of all graphs with matching number one and two. The second list contains the family of @free-count, apart from stars and the graph without edges. Li #cited("Li")[Lemma 2.3] lists, up to isolated vertices, the graphs with independence density above $25 slash 64$. The lemma is stated for comparability graphs, but its proof holds for all graphs.

For upper bounds we extract the leading families of sections in @quarter and @eighth. The extra families come from @five and @four-words. At $alpha<=1 slash 8$ we use a separate construction in @cuts. We finish the proof in @finish.

*The dense part in signs.* To compare the _sets_ of sizes, we need the coefficients in @expansion as well as its exponents. Signs make the constraints on these coefficients visible. Let $U subset.eq RR^(n+1)$ be spanned by the vectors $(1,2x-1)$ with $x in V$, applying $2x-1$ coordinatewise. Then $dim U=k+1$. Its $2a$ _sign vectors_, those in ${-1,1}^(n+1)$, are precisely $plus.minus(1,2x-1)$ for points $x$ of the section. Conversely a space of dimension $k+1$ with $2a>0$ sign vectors gives a section of size $a$ by setting one coordinate to one.

Call the $n+1$ coordinate forms on $U$ its coordinates. We may negate any coordinate. Each shift $f$ of @parity becomes $(t-t') slash 2$, with $t,t'$ the coordinates for the test output and its bit $y$. Let $W subset.eq U$ be the common zero space of the shifts. Its codimension is $d'$ and its sign vectors correspond to assignments in $Z$. There are at least $alpha 2^(k+1)$ of them by @dense-part. In the case $d'=d$ needed for the leading order, $dim W=k+1-d$, so
#eq[$ p_0 := frac(abs({"sign vectors in" W}), 2^(dim W))>=2^d alpha. $] <core-density>

#lemma[
  Let $W$ be a space of dimension $m$ whose sign vectors number $p_0 2^m$ with $p_0>5 slash 8$. Then one of the following holds after changing the signs of some coordinates.
  - _Free case._ The distinct coordinates on $W$ form a basis of the linear forms, and $p_0=1$.
  - _Balanced case._ There are $m+1$ distinct coordinates. Four of them satisfy $z_1+z_2+z_3+z_4=0$, any $m$ are independent, provided one $z_i$ is omitted, and $p_0=3 slash 4$.
] <core>
#proof[
  No coordinate vanishes on $W$. Choose a basis $b_1,dots,b_m$ of the linear forms among the coordinates. The sign vectors correspond to the assignments $b in {-1,1}^m$ for which every other coordinate $t=sum_i c_i b_i$ is $plus.minus 1$. Suppose $t$ is not $plus.minus b_i$. Then it has at least two nonzero coefficients, or a single one different from $plus.minus 1$, which would give $p_0=0$.

  If some $c_i!=0$ has $abs(c_i)!=1$, then for fixed values of the other $b_j$ at most one of the two values of $b_i$ gives $t=plus.minus 1$, so $p_0<=1 slash 2$. Hence all nonzero coefficients are $plus.minus 1$. If their number $r$ is even, $t$ is even and $p_0=0$. For odd $r$ the probability that $t=plus.minus 1$ is $2^(1-r) binom(r,(r-1) slash 2)$, which decreases in $r$ and equals $3 slash 4$ for $r=3$ and $5 slash 8$ for $r=5$. So $r=3$.

  The form $t=epsilon_1 b_i+epsilon_2 b_j+epsilon_3 b_l$ fails to be $plus.minus 1$ exactly when the three terms are equal, which has probability $1 slash 4$. Suppose that there are two such forms $t,t'$ with $t'!=plus.minus t$. If they involve the same three basis elements, they do not fail together. Otherwise at least four basis elements are involved and both fail with probability at most $1 slash 8$. In each case both are $plus.minus 1$ with probability at most $1-1/4-1/4+1/8=5/8$, a contradiction. So there is at most one such form up to sign. If there is one, put $z_1,z_2,z_3=epsilon_1 b_i,epsilon_2 b_j,epsilon_3 b_l$ and $z_4=-t$.
]

We now count sign vectors away from $W$. Call two coordinates of $U$ _tied_ if they agree on $W$ up to sign. Change signs to make them agree there. Their differences then define linear forms on the quotient $U slash W$ of dimension $d'$. The set $Lambda$ of all these differences contains twice the shifts, hence spans the linear forms on the quotient.

Group sign vectors by their image $delta$ in $U slash W$. For every $lambda in Lambda$, $lambda(delta) in {-2,0,2}$ since it is a difference of signs. Write $Delta$ for the set of images and $N(delta)$ for the fibre size at $delta$. Then $N(-delta)=N(delta)$ and
#eq[$ 2a=p_0 2^(dim W)+sum_(delta in Delta, delta!=0) N(delta). $] <fibres>

#lemma[
  Let $m=dim W$ and $delta in Delta$. Say that a set of mutually tied coordinates is _forced_ at $delta$ if $lambda(delta)!=0$ for the difference $lambda$ of some two of them.
  - In the free case $N(delta)=2^(m-F(delta))$, where $F(delta)$ is the number of forced sets among all $m$ sets.
  - In the balanced case $N(delta)=R 2^(m-3-F(delta))$, where $F(delta)$ is the number of forced sets among the $m-3$ sets other than those of $z_1,dots,z_4$, and $R in {1,2,3,4,6}$.
] <fibre-size>
#proof[
  Choose a representative of each tied set. In the free case these representatives together with a basis of the linear forms on $U slash W$ form a basis on $U$. At fixed $delta$ the representatives can thus take arbitrary real values independently. Within a tied set every difference is already known. If all differences vanish, either sign works for the representative. A nonzero difference forces one sign, and it works since $delta in Delta$.

  In the balanced case the same holds for the $m-3$ other sets. The representatives of the four sets of $z_1,dots,z_4$ have a sum that vanishes on $W$, so for given $delta$ their sum is prescribed. Some of the four signs may be forced. The number of possibilities is therefore a binomial coefficient $binom(r,i)$ with $0<=r<=4$, and it is not zero.
]

= Density above one quarter <quarter>
Let $1 slash 4<alpha<=1 slash 2$, so $d=1$. By @upper the case $d'=0$ contributes only $O(1)$ sizes. For $d'=1$ and $alpha>5 slash 16$, @core-density gives $p_0>=2alpha>5 slash 8$. We can therefore use @core with $dim W=k$.

As $U slash W$ has dimension one and $Lambda$ spans its linear forms, $lambda(delta) in {-2,0,2}$ for all $lambda in Lambda$ leaves at most one nonzero element of $Delta$ up to sign. By @fibres and @fibre-size, $a$ equals $p_0 2^(k-1)$ or
#eq[$ 2^(k-1)+2^(k-F) quad (1<=F<=k) quad "or" quad 3 dot 2^(k-3)+R 2^(k-3-F) quad (0<=F<=k-3), $] <linear-list>
in the free and balanced cases respectively. A star with $F-1$ edges and $k-F$ isolated vertices gives the first list.

The balanced case requires $2alpha<=3 slash 4$. Its sizes have the form $3 dot 2^(k-3)+2^e$ or $3 dot 2^(k-3)+3 dot 2^e$ with $e>=0$. All but $O(1)$ have $e<=k-3$ and are graph counts. Take an edge $x x'$, a vertex $c$ and $k-3$ further vertices, of which $k-3-e$ are adjacent to $c$. Independent sets without $c$ number $3 dot 2^(k-3)$. Those with $c$ number $3 dot 2^e$ if $c$ sees neither endpoint of the edge and $2^e$ if it sees both.

The first list has $k$ elements, the second $2k+O(1)$, with $O(1)$ in common. All meet the threshold in their respective ranges. This proves the third and fourth rows of @values.

For these two rows the graph column also follows by deleting a vertex. Zha #cited("Zha")[proof of Lemma 32, p. 50] shows that at density above $3 slash 8$, deleting a vertex of maximum degree $Delta>=3$ leaves at most one edge. The argument extends to any fixed $alpha>5 slash 16$ for sufficiently large $Delta$. Indeed at most $2^(k-Delta-1)$ independent sets contain this vertex. After deletion the density is at least $2alpha-2^(-Delta)>5 slash 8$, whereas two edges give at most $5 slash 8$. Thus the graph is a star with isolated vertices or has the form of the construction above, with one further possibility. If the centre sees just one endpoint of the edge, the sets containing the centre number $2^(e+1)$. For bounded $Delta$ only $O(1)$ densities occur, since a matching of size $b$ bounds the density by $(3 slash 4)^b$ and the endpoints of a maximal matching meet every edge.

At $alpha=5 slash 16$ the density bound on $W$ drops to the endpoint $5 slash 8$ excluded by @core. Six signs summing to zero now give a family that graphs miss.

#proposition[
  For $k>=6$ and $0<=e<=k-6$ the integer $5 dot 2^(k-4)+15 dot 2^e$ is in $S_k$ and not in $Gamma(k)$.
] <five>
#proof[
  *The section.* Let $U$ have the $k+1$ independent coordinates $s_1,dots,s_6,y_1,dots,y_(k-5)$ and put $sigma=s_1+dots+s_6$. Append the coordinates $y_i-sigma$ for $1<=i<=F$, where $F=k-5-e>=1$. For signs $s_i$ and $y_1$ the number $sigma$ is even, and $y_1-sigma=plus.minus 1$ requires $sigma in {0,2y_1}$. If $sigma=0$, which happens for 20 choices of the $s_i$, all $y_i$ are free. For $sigma=2$ and $sigma=-2$ there are 15 choices each, and $y_1,dots,y_F$ are forced. So $U$ has $20 dot 2^(k-5)+30 dot 2^e$ sign vectors, and the section has half that size.

  *Graphs.* Put $m=k-e>=6$. Suppose $G$ has the stated count, of density $p=5 slash 16+15 dot 2^(-m)$. Its highest power-of-two divisor is $2^e$, so at least $m$ vertices are nonisolated.

  If every degree is at most three, delete edges while keeping all these vertices nonisolated. At the end every edge has an endpoint of degree one, so the nontrivial components are stars. A star on $j=2,3,4$ vertices has independence density $(2^(j-1)+1) slash 2^j<=(3 slash 4)^(j slash 2)$. Hence $p<=(3 slash 4)^(m slash 2)$. For $m=6,7,8$ this is less than $35 slash 64,55 slash 128,95 slash 256$ respectively, the three values of $p$. For $m>=9$ it is less than $5 slash 16$.

  Thus some vertex $c$ has degree at least four. At most $2^(k-5)$ independent sets contain it, so the density $q$ of $G-c$ satisfies
  $ 9 slash 16 < 2p-1 slash 16 <= q <= 2p. $
  Two disjoint edges, a triangle or a three-edge star would give density at most $9 slash 16$. Hence $G-c$ has no edges, one edge or two edges meeting at a vertex, and $q in {1,3 slash 4,5 slash 8}$. For $m=6$ the lower bound exceeds one, and for $m=7$ the interval lies strictly between $3 slash 4$ and one. For $m>=8$ the upper bound $q<=2p<3 slash 4$ forces $q=5 slash 8$.

  Exactly $15 dot 2^e$ independent sets then contain $c$. Their number is the count on a subgraph of a three-vertex path with isolated vertices added. Its odd part is at most five, a contradiction.
]

Thus for $k>=6$ and $alpha<=5 slash 16$ graphs miss at least $k-5$ sizes in $S_k (alpha)$. The exponent range is sharp. At $e=k-5$ the proposed density is $25 slash 32$, impossible since every nontrivial test passes at most three quarters of the assignments. This follows from @width for two or more inputs and by inspection otherwise. Larger exponents give density above one.

The exclusion has a counterpart for $T_0$ topologies. In Kolli’s list #cited("Kol14")[Theorem 11, Table 5] the numbers of open sets strictly between $5 dot 2^(k-4)$ and $3 dot 2^(k-3)$ exceed the lower endpoint by an integer with odd part 1, 3 or 5. For $e<=k-8$ the sizes of @five lie in this interval and their excess has odd part 15.

== Density above one half <half>
For $k>=6$, Groenland and Johnston #cited("GJ")[preprint, Theorem 1] give exactly $2^(k-1)+2^i$ for $0<=i<=k-1$ and $35 dot 2^(k-6)$ above half. Erdős and Erné #cited("EE")[p. 235] give just the first family for graphs, without proof. Thus the first gap follows from these lists. Stars with isolated vertices and the edgeless graph give the first family. The exclusion below also follows from Li’s list #cited("Li")[Lemma 2.3].

#lemma[No graph on $k>=6$ vertices has $35 dot 2^(k-6)$ independent sets.] <thirty-five>
#proof[
  Take $e=k-6$ in @five.
]

= Density above one eighth <eighth>
Let $1 slash 8<alpha<=1 slash 4$, so $d=2$. We seek the terms of order $k^3$. By @upper, $d'<=1$ accounts for only $O(k)$ sizes. For $d'=2$ we will see that three varying exponents leave very little choice for the quotient $U slash W$.

== Three directions
By @classes there are at most three nonzero classes. Record the classes in which a bit is forced as a binary vector, its _pattern_, with one entry per nonzero class.

#lemma[
  All but $O(k^2)$ of the sizes have three nonzero classes, and there are a basis $x,y$ of the linear forms on $U slash W$ and points $delta_1,delta_2,delta_3$ with
  $ Delta={0,plus.minus delta_1,plus.minus delta_2,plus.minus delta_3}, quad (x,y)(delta_1)=(2,0), (x,y)(delta_2)=(0,2), (x,y)(delta_3)=(2,2), $
  and every element of $Lambda$ is one of $0,plus.minus x,plus.minus y,plus.minus(x-y)$.
] <three>
#proof[
  With fewer than three nonzero classes at most two exponents vary in @expansion, giving $O(k^2)$ sizes. With three classes, the vector $(z_c)$ of forced-bit counts in those classes is the sum of the patterns of all bits. If they span at most two dimensions, $(z_c)$ lies in one of finitely many planes and has only $O(k^2)$ values. We may therefore assume the patterns span $RR^3$.

  Choose $delta_1,delta_2 in Delta$ from classes independent modulo two. They form a basis of $U slash W$, since independence of the integer evaluation columns modulo two implies real independence. Choose linear forms $x,y$ with $(x,y)(delta_1)=(2,0)$ and $(x,y)(delta_2)=(0,2)$. Each $lambda in Lambda$ takes values in ${-2,0,2}$ at both points, so $lambda=p x+q y$ with $p,q in {-1,0,1}$.

  Adjoining all halves of tied differences to the shift matrix leaves its rank modulo two at most two, by the real rank bound in @classes. Restriction to the shift rows already has rank two. Hence the enlarged columns still correspond exactly to the classes, and the third nonzero column is the sum of the other two. Thus for a bit whose shifts have one nonzero parity type $(p,q)$, the types $(1,0)$, $(0,1)$ and $(1,1)$ give patterns $101$, $011$ and $110$ respectively. A bit with no nonzero type contributes the zero pattern.

  We need all three types in $Lambda$. Indeed, if a bit has shifts of different nonzero types, its pattern is $111$ and the difference of the corresponding output coordinates belongs to $Lambda$ with the third type. Otherwise all three patterns $101,011,110$ are needed to span $RR^3$. Thus $Lambda$ contains $plus.minus x$, $plus.minus y$ and one of $x+y$ and $x-y$ up to sign. Negate $delta_2$ if necessary to arrange $x-y in Lambda$.

  For $delta in Delta$ the values of $x$, $y$ and $x-y$ at $delta$ now lie in ${-2,0,2}$. So $delta$ is one of the seven points listed, and all of them occur since there are three nonzero classes and $Delta=-Delta$. As $(x+y)(delta_3)=4$, the forms $plus.minus(x+y)$ are not in $Lambda$.
]

Each tied set forced somewhere is forced at two or three of $delta_1,delta_2,delta_3$ by the list in @three. Thus, whenever @fibre-size applies, the numbers $F_i=F(delta_i)$ satisfy the triangle inequalities. For $4alpha>5 slash 8$, @core applies with $dim W=k-1$, and @fibres gives
#eq[$ a=2^(k-2)+sum_(i=1)^3 2^(k-1-F_i) quad "or" quad a=3 dot 2^(k-4)+sum_(i=1)^3 R_i 2^(k-4-F_i), $] <cubic-list>
in the free and balanced cases, with $R_i in {1,2,3,4,6}$.

== The free case <free>
#lemma[
  All but $O(k^2)$ of the sizes in the free case are numbers of independent sets of the graphs of @graphs with $d=2$. There are $k^3 slash 12+O(k^2)$ such numbers.
] <free-count>
#proof[
  To realize the three exponents by a graph we need nonnegative multiplicities in @bipartite. Discard the $O(k^2)$ sizes with some $F_i=0$. Set $g_i=F_i-1$ and reorder so $g_1<=g_2<=g_3$. Then $g_3<=g_1+g_2+1$, with equality for only $O(k^2)$ sizes. For the rest put
  $ m_({1})=g_3-g_2, quad m_({2})=g_3-g_1, quad m_({1,2})=g_1+g_2-g_3, quad m_emptyset=k-2-g_3. $
  These are nonnegative with sum $k-2$. The independent sets that contain only $c_1$, only $c_2$, or both of $c_1,c_2$ number $2^(k-2-g_1)$, $2^(k-2-g_2)$ and $2^(k-2-g_3)$, as required.

  There are $binom(k+1,3)$ choices of the four multiplicities. Apart from $O(k^2)$ choices the four exponents are distinct. The largest comes from choosing neither $c_1$ nor $c_2$, and the smallest from choosing both. Thus the count determines the multiplicities up to exchanging $c_1$ and $c_2$, giving the factor of one half.
]

If $3 slash 16<alpha<=1 slash 4$, then $4alpha>3 slash 4$ and only the free case is possible. This proves the sixth row of @values.

== Between 5/32 and 3/16 <balanced>
Let $5 slash 32<alpha<=3 slash 16$. In the balanced case absorb powers of two into the exponents by writing $R_i 2^(k-4-F_i)=A_i 2^(e_i)$ with $A_i in {1,3}$. Each summand now writes a single one or a pair of adjacent ones. Discard the $O(k^2)$ sizes for which two of $k-4,e_1,e_2,e_3$ differ by less than five. For the others, order the three terms by decreasing exponent and call $A_1 A_2 A_3$ the _word_ of the size. We can read it and the exponents from the binary digits.

Each $k-4-e_i$ differs from $F_i$ by a bounded amount. Hence these three differences obey the triangle inequalities up to a constant. As in @free-count, each of the eight words gives at most $k^3 slash 12+O(k^2)$ sizes. Including the free case gives
#eq[$ abs(S_k (alpha))<=(1+8) frac(k^3,12)+O(k^2). $] <nine-twelfths>

#lemma[
  $abs(Gamma_k (alpha))=5 k^3 slash 12+O(k^2)$. In the balanced case all but $O(k^2)$ graph counts have one of the words $111$, $311$, $131$, $333$.
] <graph-words>
#proof[
  Use the graph bound in @fixed with $d=2$ and $M>=6$ large enough that $4(alpha-2^(-M))>5 slash 8$. Removing the vertices of degree at least $M$ leaves a graph $H$. If at most one vertex was removed, @fixed gives only $O(k)$ counts.

  Suppose we removed $c_1,c_2$. Independent sets containing at least one have total density at most $2^(-M)$. Hence $H$ has density at least $4(alpha-2^(-M))>5 slash 8$, whereas two edges give at most $5 slash 8$. If $c_1,c_2$ are adjacent only two exponents vary. Otherwise an edgeless $H$ gives the counts in @free.

  It remains to treat nonadjacent $c_1,c_2$ and one edge $x x'$ in $H$. Using multiplicities $m_S$ for the other $k-4$ vertices, split the count according to which of $c_1,c_2$ are chosen. It is
  $ 3 dot 2^(k-4)+j_1 2^(k-4-m_({1})-m_({1,2}))+j_2 2^(k-4-m_({2})-m_({1,2}))+j_(12) 2^(k-4-m_({1})-m_({2})-m_({1,2})), $
  where $j_1,j_2,j_(12)$ count the independent subsets of ${x,x'}$ avoiding the neighbours of $c_1$, of $c_2$, and of both respectively. Each coefficient is 1, 2 or 3. The last exponent is the smallest up to a constant. A last letter 3 therefore requires $j_(12)=3$, which forces $j_1=j_2=3$.

  For every choice of multiplicities with the exponents separated as above, all four words $111,311,131,333$ occur. Join neither, one or both of $c_1,c_2$ to both $x,x'$. Each word gives $k^3 slash 12+O(k^2)$ counts by the argument of @free-count, and the free case adds as many again.
]

Of the eight balanced words this leaves four. @words realizes them by sections and excludes graphs, giving at least $k^3 slash 3-O(k^2)$ missed sizes. With @nine-twelfths and @graph-words this gives equality throughout and the seventh row of @values.

= Four words that graphs miss <words>

#theorem[
  Let $alpha<=3 slash 16$. For every $k$, at least $2 binom(k-167,3)$ elements of $S_k (alpha)$ are not in $Gamma(k)$, where the binomial coefficient is read as zero for $k<170$.
] <four-words>

Take integers $i>=55$, $j>=i+55$, $e>=1$, $z>=0$, put $f=i+j+e+z$ and $k=f+4$. For each of the words $A B C=331$, $313$, $133$, $113$ consider
#eq[$ N=3 dot 2^f+A 2^(j+z)+B 2^(i+z)+C 2^z. $] <word-size>
The leading term puts $N$ above $3 dot 2^(k-4)$. The four places $f,j+z,i+z,z$ differ by more than 54. The separation lets us recover each term from its digits even if a graph originally expressed the count as a different sum of powers of two.

== The sections
Two differences $u,v$ will give the four terms of @word-size according to which differences vanish. Take inputs $a,b,c,d$ and $f$ further inputs $y$. Put $u=c-a$, $v=d-b$ and append the output $a+b$. Split the inputs $y$ into the following groups, appending the indicated outputs for each $y$.
#align(center, table(columns: (74pt,58pt,58pt,66pt,92pt,58pt), align: center,
  tcell[Group size], [$I$], [$J$], [$H$], [$e$], [$z$],
  tcell[Outputs], [$y+u$], [$y+v$], [$y+u-v$], [$y+u$ and $y+v$], [none],
))
Use $(I,J,H)=(i,j,0)$ for $331$, $(0,j,i)$ for $313$, $(0,i,j)$ for $133$ and $(i,0,j)$ for $113$. In the last case append also the output $a+v$. All outputs are linear, so this is a linear section of dimension $k$.

If $u=v=0$, there are three choices of $(a,b)$ and all $y$ are free. If only $u$ is nonzero there are again three choices, with $J+z$ free inputs $y$. If only $v$ is nonzero there are three choices, or one when $a+v$ is appended, with $I+z$ free.

If both differences are nonzero, the group of size $e$ forces $u=v$. Then $a+b<=1$ leaves only $a=b=0$, $c=d=1$, with $H+z$ free inputs. Summing the four contributions gives @word-size in each case.

== What a graph count would need <carry-tests>
For the exclusion, count cliques in the complement. Let $G$ be a graph on $k$ vertices with $N$ cliques, $C$ a largest clique, $Q$ the set of other vertices and $q=abs(Q)$. Each clique $S subset.eq Q$ extends freely into its $b(S)$ common neighbours in $C$. Since $b(S)+abs(S)<=abs(C)$,
#eq[$ N=sum_(S subset.eq Q "a clique")2^(b(S))<=2^k (3/4)^q. $] <erdos>
This is an argument of Erdős and Erné #cited("EE")[pp. 236–237]. Here $N>3 dot 2^(k-4)$ gives $q<=5$.

#lemma[
  If $N$ has a binary one at place $p$, there is a term in @erdos with $p-q<=b(S)<=p$.
] <digit>
#proof[
  The terms with $b(S)>p$ vanish modulo $2^(p+1)$. If there were no term as claimed, the others would sum to at most $2^q 2^(p-q-1)<2^p$.
]

#lemma[
  Let $N>3 dot 2^(k-4)$ have at least five binary ones, four of them at places that differ by more than $54$. Then $Q={x_1,x_2,p}$, where $p$ is adjacent to all of $C$ but one vertex $p'$.
] <three-outside>
#proof[
  Call a vertex of $Q$ _expensive_ if more than five vertices of $C$ are not adjacent to it. If two cliques in $Q$ contain the same expensive vertices, their values of $b$ differ by at most $5q$. By @digit the four places belong to cliques with different sets of expensive vertices, since $5q+q<=30$. So there are at least two expensive vertices.

  Terms with an expensive vertex sum to at most $2^q 2^(abs(C)-6)=2^(k-6)$. There are at most $2^(q-2)$ others. One of them is $2^(abs(C))=2^(k-q)$ and the rest are at most half as large. So
  $ N<=2^(k-6)+2^(k-3)+2^(k-q-1). $
  This is less than $3 dot 2^(k-4)$ if $q>=4$. If $q=2$ there are at most four terms and at most four binary ones. So $q=3$. If all three vertices were expensive, $N<=2^(k-6)+2^(k-3)$, which is too small. Let $p$ be the third vertex. From $N<=2^(k-6)+2^(k-3)+2^(b({p}))$ we get $2^(b({p}))>=3 dot 2^(k-6)$ and $b({p})>=k-4=abs(C)-1$.
]

We now have four contributions, one for each $S subset.eq X={x_1,x_2}$. Combine the terms for $S$ and $S union {p}$. A nonclique contributes zero. For a clique the result depends on whether $p$ and $p'$ see all of $S$. If $p$ fails to do so we get just $2^(b(S))$. If $p$ does but $p'$ fails, the two terms coincide, giving $2^(b(S)+1)$. If both do, the second term loses one common neighbour, giving $3 dot 2^(b(S)-1)$ in total.

#lemma[
  Let $N$ be as in @three-outside.
  - If $N$ has at least seven binary ones, it is divisible by three.
  - If the two lowest binary ones of $N$ are at adjacent places, $N$ has at least eight binary ones.
] <tests>
#proof[
  Suppose $p$ or $p'$ is not adjacent to some $x in X$. The two sets $S$ that contain $x$ contribute at most one power of two each and the other two at most two each. So $N$ has at most six binary ones. Otherwise each $S$ contributes zero or $3 dot 2^(b(S)-1)$. This proves the first claim.

  For the second, choose for each of the four separated places $r$ a term as in @digit and remove $p$ from its set. This gives a set $S subset.eq X$ with $r-3<=b(S)<=r+1$. The four sets are different, so they are all subsets of $X$, and $X$ is a clique. The values $b(S)$ differ by more than $50$. The digits contributed by $S$ lie at the places from $b(S)-1$ to $b(S)+1$. So digits from different $S$ are never at adjacent places, and nothing is carried. As $b(X)$ is the smallest value, the two lowest digits come from $X$. Hence $X$ contributes $3 dot 2^(b(X)-1)$, and $p$ and $p'$ are adjacent to $x_1$ and $x_2$. Then every $S$ contributes two digits.
]

#proof(of: [@four-words])[
  The numbers @word-size for $331$, $313$, $133$ and $113$ have seven, seven, seven and six binary ones. The first is congruent to $2^z$ modulo three, so it is not divisible by three. In the others the two lowest binary ones are adjacent. By @tests none is in $Gamma(k)$.

  The digits of $N$ determine the four places and the word, hence $i,j,e,z$. For $k>=170$ take a set of three elements of ${0,dots,k-168}$. The numbers $x,x',w,z$ of unused elements before, between and after them add up to $k-170$. Put $i=55+min(x,x')$, $j=110+max(x,x')$ and $e=w+1$. Then $i+j+e+z+4=k$, and at most two sets give the same parameters. The four words give at least $4 dot 1/2 binom(k-167,3)$ different sizes.
]

= Cuts and unions at density one eighth and below <cuts>

#theorem[
  For every $d>=3$ there is $c_d>0$ such that for large $k$ at least $c_d k^(2^d-1)$ elements of $S_k$ exceed $2^(k-d)$ and are not in $Gamma(k)$.
] <cut-theorem>

For $d>=3$ we can distinguish graph counts from section sizes by the gaps between binary ones. When the ones are far apart, a graph must encode sizes of unions. We will instead use sizes of cuts, whose gaps can violate an inequality for unions. Put $m=k-d$, $D=2^d-1$ and $G=3d(d+2)$.

== The form of a graph count
#lemma[
  Let $a>2^m$ have exactly $2^d$ binary ones, at places that differ pairwise by more than $G$. If $a in Gamma(k)$, there are finite sets $A_1,dots,A_d$ such that the places are $m-abs(union.big_(i in S)A_i)$ for $S subset.eq [d]$.
] <rigid>
#proof[
  Use the notation of @carry-tests for a graph with $a$ cliques. By @erdos, $q<=3d$. Let $E$ be the set of vertices of $Q$ to which more than $d+1$ vertices of $C$ are not adjacent. The terms that meet $E$ sum to at most $2^q 2^(abs(C)-d-2)=2^m slash 4$. If $abs(E)>d$ the other terms sum to at most $2^(m-1)$, a contradiction. So $abs(E)<=d$. If two cliques in $Q$ meet $E$ in the same set, their values of $b$ differ by at most $q(d+1)$. By @digit and $q(d+1)+q<=G$ the $2^d$ places belong to cliques with different intersections with $E$. So $abs(E)=d$ and all subsets of $E$ occur.

  If two vertices outside $E$ were not adjacent, the cliques avoiding $E$ would number at most $3/4 dot 2^m$ and $a<=2^m$. So the $m$ vertices outside $E$ form a clique. It contains $C$, hence equals $C$, and $Q=E$. Now @erdos has exactly $2^d$ terms, one for each subset of $E$. As $a$ has $2^d$ binary ones, the terms are distinct and are these digits. Let $A_i$ be the set of vertices of $C$ not adjacent to the $i$th vertex of $E$.
]

#lemma[
  Let $0=c_0<c_1<dots<c_D$ be the numbers $abs(union.big_(i in S)A_i)$, $S subset.eq [d]$, in increasing order. Then $c_D-c_(D-1)<=c_(d+1)-c_1$.
] <gap-test>
#proof[
  The last gap $c_D-c_(D-1)$ bounds from below the number of elements private to each $A_i$, since that number is $abs(union.big_([d])A)-abs(union.big_([d] without {i})A)$. Thus adding any new index increases a union by at least this gap. Among the $d+1$ nonempty sets $S$ with values $c_1,dots,c_(d+1)$ one contains at least two indices. Removing one leaves a nonempty set with value at least $c_1$. The decrease is therefore at most $c_(d+1)-c_1$.
]

== Sections with the opposite gap
Take inputs $x_1,dots,x_d$ and put $x_0=0$. A further input $y$ with the outputs $y+x_i-x_j$, for a fixed $j$ and all $i$ in some set, is free if $x_i=x_j$ for these $i$, and is forced to equal $x_j$ otherwise. With $m$ further inputs of this kind, the section has $sum_(S subset.eq [d])2^(m-c(S))$ points, where $S$ is the set of $i$ with $x_i=1$ and $c(S)$ is the number of forced inputs.

*Base.* We want one large final gap and a small spread among the first $d+1$ positive cut sizes. Put $p=low((d+1) slash 2)$ and $r=d+1-p$, so $p>=2$. Place $0,dots,d$ on the two sides of $K_(p,r)$, with $0$ on the side of size $p$. Compare $x_i$ and $x_j$ for each edge $i j$. The number of disagreements is the size $kappa(S)$ of the cut between $S$ and its complement.

If $S$ has $s$ elements on the first side and $s'$ on the second, then $kappa(S)=(p-s)s'+s(r-s')$ with $s<=p-1$. This is linear in $s'$. For $s=0$ it equals $p s'$. For $s>=1$ its values at $s'=0,r$ are at least $r$. Hence $kappa(S)>=p$ for $S!=emptyset$. The $d+1$ cuts isolating a single index each have size at most $r$. Complementing membership on the second side replaces $kappa$ by $p r-kappa$. Thus only $s=0,s'=r$ gives the maximum $p r$, and all other cuts have size at most $p r-p$.

*Labels.* Two smaller terms will distinguish cuts of equal size and carry the $D$ free parameters. Let $t>=1$, $N=2^d$, $R=G+1$ and $u=R N^2 t$. Use $2u$ further inputs per edge of the base. For each nonempty $T subset.eq [d]$ choose $j_T in {0,dots,t-1}$ and use $R N j_T$ inputs comparing all $x_i$, $i in T$, with $x_0$. For each $i in [d]$ use $R 2^(i-1)$ inputs comparing $x_i$ with $x_0$. These last two kinds together use fewer than $u$ inputs. If $m>=(2p r+1)u$, give the remaining inputs no outputs. Then
$ c(S)=2u kappa(S)+R(N sum_(T inter S!=emptyset)j_T+sum_(i in S)2^(i-1)). $

#proof(of: [@cut-theorem])[
  *Exclusion.* The residue of the integer $c(S) slash R$ modulo $N$ is the binary mask of $S$. Thus the $c(S)$ differ by at least $R>G$. The count $a=sum_S 2^(m-c(S))$ exceeds $2^m$ and has exactly $2^d$ binary ones. The labels change each scaled cut size by less than $u$. Hence the largest $c(S)$ exceeds all others by more than $2u p-u>=3u$, whereas the $d+1$ smallest positive values lie in $[2u p,2u r+u]$, of length at most $3u$. This violates @gap-test for the union sizes that @rigid would require.

  *Counting.* The digits of $a$ recover the $c(S)$ with their labels $S$. Subtracting the cut and mask contributions recovers $Phi(S)=sum_(T inter S!=emptyset)j_T$. Since $Phi([d])-Phi([d] without S)=sum_(emptyset!=T subset.eq S)j_T$, we recover all $j_T$ in order of increasing $abs(T)$. This gives $t^D$ different sizes. Taking $t=low(m slash ((2p r+1)R N^2))$ gives the required order of growth.
]

= Small sizes <finish>
#proof(of: [@gap])[
  The upper bound $O(k^(2^d-1))$ is @growth. For $alpha<=1 slash 8$ we have $d>=3$ and $2^(k-d)>=alpha 2^k$, and @cut-theorem gives the lower bound. For $1 slash 8<alpha<=3 slash 16$ use @four-words, for $1 slash 4<alpha<=5 slash 16$ @five, and for $1 slash 2<alpha<=35 slash 64$ @thirty-five and the list in @half. That list also covers $alpha>35 slash 64$. For $3 slash 16<alpha<=1 slash 4$ the missed sizes number $O(k^2)$ by @free, and for $5 slash 16<alpha<=1 slash 2$ they number $O(1)$ by @quarter.
]

== A small example <small>
#proposition[
  There is a linear section of dimension nine in $RR^10$ with $127$ points, and $127 in.not Gamma(9)$.
] <nine>

#proof[
  *The section.* The hyperplane $x_1+dots+x_8=2(y+z)$ has dimension nine. The three values of $y+z$ give $1+2 binom(8,2)+binom(8,4)=127$ binary points. A nine-plane in $RR^9$ contains the whole binary cube. Thus ten coordinates are necessary, and appending zeros gives every larger ambient dimension.

  *The graph.* A graph on nine vertices with 127 independent sets would be connected since counts multiply over components and 127 is prime. Reduce it to a spanning forest of stars as in @five.

  Suppose the maximum degree is at most three. The star sizes partition 9 into parts from 2 to 4. Only $4+3+2$ and $3+2+2+2$ give at least 127 independent sets, both giving 135. In the first case the four-vertex star must connect to another star through a leaf, since its centre has degree three. This edge forbids at least $4 dot 1 dot 3=12$ choices. In the second case any edge joining stars forbids at least $1 dot 1 dot 3 dot 3=9$ choices. Either leaves fewer than 127.

  Otherwise take a vertex $v$ of degree at least four. Write $A$ for the count on the other eight vertices and $B$ for the count on the at most four nonneighbours of $v$ among them. Then $A+B=127$, so $111<=A<=126$.

  If the eight-vertex graph has a vertex of degree at least four, deleting it leaves an edge since $A<128$. Counting sets without and with this vertex gives $A<=3 dot 2^5+2^3=104$. Thus all degrees are at most three. Six or more nonisolated vertices would give $A<=2^8(3 slash 4)^3=108$ by the star bound in @five.

  Hence $8$ divides $A$ and $B$ is 7 or 15. A graph on at most four vertices with an edge has at most 12 independent sets, and one on at most three with an edge has at most six. Thus only $B=7$ on four vertices is possible. But then $A<=2^4 B=112$ by restriction to these vertices, whereas $A=120$.
]

Erdős and Erné already knew the exclusion. Their table, printed without proof and with the first two row labels exchanged, gives the first missing counts above $k+1$ as 19, 29, 47, 79 and 127 for $k=5,dots,9$ #cited("EE")[Table 1]. For an independent check, @erdos gives $q<=4$ and seven binary ones require $q>=3$. The program #release-file("scripts/cube_sections/nine.py")[`nine.py`] tries every graph on $Q$ and every way to join it to $C$.

*Why nine is first.* We show that $[k+1,a_k] subset.eq Gamma(k)$ for the following endpoints, starting at $k=1$.
$ (a_1,dots,a_9)=(2,4,6,10,18,28,46,64,126). $
Proceed by induction. Adding an isolated vertex doubles a count and adding a universal vertex increments it. Thus we have the counts through $a_(k-1)+1$ and all larger even counts through $a_k$, since $2k<=a_(k-1)+2$ and $a_k<=2a_(k-1)$. For odd counts add $j$ isolated vertices and then a universal vertex. This gives
$ 2^j x+1 quad "for" quad 1<=j<=min(3,k-2), quad k-j<=x<=a_(k-j-1). $

The following are the remaining counts. In the middle column take disjoint unions, realizing the factors $3,5,7$ on two, three and four vertices respectively and the other factor by induction.
$ k & quad "Products" && "Other counts" \
  5 & quad 3 dot 5 && \
  6 & quad 3 dot 9 && 23 \
  7 & quad 3 dot {13,15} && 43 \
  8 & quad 3 dot 21 && 59 \
  9 & quad 3 dot {33,37,39,41}, quad 5 dot {19,23,25}, quad 7 dot 17 && 103,107. $

For the last column take an edge and a disjoint star on $k-3$ vertices. Add one vertex whose nonneighbours among them are $t$ independent vertices, available for $0<=t<=k-3$. The count is $3(2^(k-4)+1)+2^t$. Take $t=3,4,3$ for $k=6,7,8$ respectively and $t=2,3$ for $k=9$.

Thus $127$ is the first missing count above $10$ on nine vertices. Since $a_k>=2^(k-2)$ for $k<=8$, @nine also gives the smallest dimension with a size in $[k+1,2^(k-2)]$ missed by graphs.

== The smallest sizes <smallest>
Groenland #cited("Gro")[Problem 7.20, p. 128] and Johnston #cited("Joh")[Problem 2.20, p. 35] ask for $I_k$. Both record $I_k=Omega(2^(k slash 2))$ from the binary construction of Melo and Winter #cited("MW")[preprint, Proposition 2.7]. Erdős and Erné #cited("EE")[Theorem 2] realize every integer from $k+1$ through $2^(k-6k^(5 slash 6))$ as a graph count. For $1<=u<=k$ we get a section of size $u$ by taking a clique on $u-1$ vertices and forcing the remaining inputs to zero.

Write $I(k)$ for the end of the run of graph counts starting at $k+1$, so $I_k>=I(k)$. Neve, Pokrovskiy and Shapiro #cited("NPS")[Lemma 3.1 and proof of Theorem 4.1] distinguish counts by their low digits. For consecutive counts the companion paper corrects the high digits, giving $k-log_2 I(k)=O(L^3)$ (“An interval of exact counts”). Its own blocks give the asymptotic $L^2 slash (2 ell)$ (“Sections of the cube”). For sections we first improve the leading constant to $1 slash 4$ with affine multiplicities. A single hyperplane then gives deficit of order $L$ (@interval).

== Weighted independent sets <weighted-graphs>
Given a graph on $k-2R$ vertices, assign its vertices nonnegative integer weights $a_v$ with sum at most $2^R$. Add up the weights of the vertices in each independent set, then sum over all independent sets. The result is $sum_v a_v M_v$, where $M_v$ counts the independent sets containing $v$. This total counts solutions of the edge tests together with one equation
$ Z+W=sum_v a_v x_v-1, $
where $Z,W$ are two $R$-bit integers, both zero when $R=0$. An independent set of weight $u$ gives $u$ extensions, the pairs $(j,u-1-j)$ with $0<=j<u$. This includes $u=0$ and $u=2^R$. We use the lattice-point identity of De Loera, Escobar, Kaplan and Wang #cited("DEKW")[Example 2.4, $m=2$], summing as in their Theorem 1.1(1). Testing twice the integer difference of the two sides enforces the equation. Thus every positive total belongs to $S_k$ by @as-formulas.

Fix $1<=p<=2$. Let $G_(k,p)$ collect the positive totals over all nonnegative integers $R$ with $2R<=k$, requiring also $R<=2L^p$ if $p<2$. Write $J_(k,p)$ for the largest integer such that $1,dots,J_(k,p)$ all belong to $G_(k,p)$.

#theorem[
  For every fixed $1<=p<=2$,
  $ k-log_2 J_(k,p) <= (1 slash (2p)+o(1))L^2 slash ell. $
] <weighted-graph-counts>

#proof[
  Kovács and Nagy #cited("KN")[Lemma 4.7 and Proposition 5.6] use full transversals to prescribe binary digits up to a fixed additive constant. Neve, Pokrovskiy and Shapiro #cited("NPS")[Lemma 3.1] make incomplete transversals contribute only to higher places. As in the companion paper (“Addresses that do not contain each other”), pairs of checks make the addresses incomparable. Here a vertex weight carries one digit in a large base $F$. We arrange that the number of independent sets containing that vertex is an odd multiple of its place value.

  Take an even integer $b>=16$, put $F=2^b$ and choose $1<=N<=k$. Split $N$ into successive parts $n_1,dots,n_t$ of sizes $1,b slash 2,(b slash 2)^2,dots$, truncating the last as necessary. Put $q_i=sum_(j>i)n_j$. Use disjoint sets $P_0,dots,P_t$ of vertices with $abs(P_0)=2$ and $abs(P_i)=b n_i$ for $i>=1$. Also take address sets $V_1,dots,V_t$ and a further vertex $c$. Join every two vertices in different address sets. Join $c$ to all address vertices and all of $P_0$. All remaining edges go from address vertices to the sets $P_j$. In particular there are no edges within an address set.

  *Addresses.* Put $d_i=ceil(log_2 n_i)$ and $m_i=max(1,ceil(log_2(d_i+1)))$. Let $V_i$ consist of $d_i$ ordinary vertices and $m_i$ disjoint pairs. For $d_i>0$ put $a=2^(d_i-1)$ and give the ordinary vertices lengths $2^j$ for $0<=j<d_i-1$ and $n_i-a$ on the last one. These positive lengths have sum $n_i-1$. The ranges of subset sums $[0,a-1]$ and $[n_i-a,n_i-1]$ cover all integers from zero to $n_i-1$ since $1<=n_i-a<=a$. For each $0<=z<n_i$ choose an ordinary subset with lengths summing to $n_i-1-z$, using the empty subset for $n_i=1$. Adjoin one vertex from each pair, the choices spelling the cardinality of the ordinary subset in binary. Call the resulting nonempty address $S_(i,z)$. For fixed $i$ these form an antichain. Containment requires the same choices in the pairs, hence equal ordinary cardinalities.

  *Edges from $V_i$.* Join all of $V_i$ to all $P_j$ for $j<i-1$. In $P_(i-1)$ reserve $n_i$ digit vertices $y_(i,z)$ and $m_i$ further vertices, one per address pair. This fits since $m_i<=n_i$ and $2n_i<=abs(P_(i-1))$ even for the truncated part.
  - Join $y_(i,z)$ to $V_i without S_(i,z)$.
  - Join each pair’s reserved vertex to both members of that pair.
  - Join any spare vertices in $P_(i-1)$ to all of $V_i$.

  In $P_i$ allocate a group of size $b$ times its length to each ordinary vertex of $V_i$. Use disjoint groups, taking $b(n_i-1)$ vertices in total. Join each group to its vertex and the remaining $b$ vertices to all of $V_i$. Reusing $P_i$ in the next step prescribes edges to a different address set.

  *Place values.* Partition independent sets by their exact intersection with the address vertices. A nonempty intersection lies in a single $V_i$ and excludes $c$. Each unblocked vertex of the $P_j$ can be chosen independently. At $S_(i,z)$ the only unblocked vertex of $P_(i-1)$ is $y_(i,z)$, by the antichain property and the choices in the pairs. In $P_i$ exactly $b z$ vertices are unblocked, and all later sets are unblocked. Thus this address contributes $F^(z+q_i)$ sets containing $y_(i,z)$. Every proper nonempty subset of the address unblocks at least one more vertex, either a group of positive length or the further vertex for an omitted pair. Its contribution is therefore an even multiple of that place value. No other nonempty subset of $V_i$ can contribute.

  A nonempty subset of a later address set blocks $y_(i,z)$. At an earlier one, or when no address is used and the choice of $c$ is fixed, either the digit vertex is blocked or all of $P_i,dots,P_t$ are unblocked. Such a contribution is divisible by $F^(n_i+q_i)$. Hence the total number of sets containing $y_(i,z)$ is an odd multiple of $F^(z+q_i)$. The number containing $c$ is exactly $F^N$.

  *Filling the interval.* Give the digit vertices arbitrary weights between zero and $F-1$. Their combined contributions realize all residues modulo $F^N$. Indeed the exponents $z+q_i$ run through $0,dots,N-1$ once. After matching a target modulo $F^r$, subtract the contribution already chosen and divide the difference by $F^r$. The digit at that place can match the quotient modulo $F$ uniquely since its multiplier is odd. Later digits preserve the match.

  There are fewer than $6 F^N$ independent sets. Those using no address contribute $4F^N+F^N$ according as $c$ is absent or present. Each of the three nonempty choices in $V_1$ permits at most $4F^(N-1)$ extensions, since it blocks all of $P_1$. For $i>=2$ we have $2^(d_i),2^(m_i)<=2 n_i<=b^(i-1)$, using $d_i+1<=n_i$. Each nonempty choice in $V_i$ leaves only $P_(i-1),dots,P_t$ available and blocks at least $b$ vertices in $P_i$, giving at most $F^(N-i+1)$ extensions. Dividing the total by $F^N$ gives at most $5+12 slash F+sum_(j>=1)(b^3 slash F)^j<6$ since $b^3 slash F<=1 slash 16$.

  Put $H=6F 2^ceil(L)$ and $R=2b+ceil(L)+3$, independent of $N$. The digits contribute at most $6N F^(N+1)<=H F^N$ in total. For any integer $H F^N<=X<=H F^(N+1)$ choose the digits to give a contribution $D$ congruent to $X$ modulo $F^N$. Give $c$ the weight $(X-D) slash F^N$ in $[0,F H]$. All vertices other than $c$ and the digits have weight zero. The weights sum to at most $F H+N F<=2^R$. The intervals meet for consecutive $N$. A star with weight only on its centre covers all smaller positive values since $F H<=2^R$. To pad the graph, add vertices of weight zero joined to all old vertices. Every new independent set has weight zero.

  *Dimension.* Choose $b$ even with $b=(1+o(1))L^p slash ell^2$. Then $R<=2L^p$ eventually, even at $p=1$. The number of inputs including the two integers is
  $ b N + 3 + 2R + sum_i (d_i + 2m_i). $
  With $g=log_2 (b slash 2)=(p+o(1))ell$ the penultimate part, if present, has size $(b slash 2)^(t-2)<=k$. Thus $t<=2+L slash g$ and $sum_i d_i<=t+g t(t-1) slash 2<=(1 slash (2p)+o(1))L^2 slash ell$. Also $sum_i m_i=O(t ell)=O(L)$. Since $b+R=o(L^2 slash ell)$, all constructions through $N=floor((k-(1 slash (2p)+epsilon)L^2 slash ell) slash b)$ fit for each fixed $epsilon>0$ and all large $k$. They reach $H F^(N+1)$, whose binary logarithm exceeds $k-(1 slash (2p)+epsilon)L^2 slash ell$. Let $epsilon$ tend to zero.
]

== An interval of graph counts <selectors>
We adapt the selectors of _How many clique counts are possible?_ to the blocks of @weighted-graph-counts. For fixed $epsilon>0$ and all large $k$ we realize every integer
$ k+1<=X<=2^(k-(1 slash 2+epsilon)L^2 slash ell) $
as an independent-set count on $k$ vertices.

Choose $b$ as for $p=1$. Put $m=floor(log_2 X)-2$ and write $m=2+b N+M$ with $ceil(L)+b<=M<ceil(L)+2b$. If $N<1$, then $log_2 X=O(L)$ and the binary expansion suffices. Start with no vertices. For each digit after the leading one add an isolated vertex to double the count and, for a one, a universal vertex to increment it. This takes at most $2 floor(log_2 X)$ vertices.

For $N>=1$ omit $c$ and add $M$ extra vertices. Together with $P_0,dots,P_t$ they form an independent set $U$ of size $m$. Add a clique of selectors $s_(i,j)$ for $1<=i<=t$, $0<=j<b$. Join $s_(i,j)$ to all address vertices outside $V_i$, all but $j$ extras and all digits $y_(i,z)$ of block $i$. Add no other edges.

Deleting the edge $s_(i,j) y_(i,z)$ increases the count by an odd multiple of $2^r$ for $r=b(q_i+z)+j$, regardless of earlier such deletions. Indeed the new sets contain both endpoints, hence no other selector, and meet the addresses in a subset of $S_(i,z)$. The full address permits only $y_(i,z)$ in $P_(i-1)$, giving $F^(q_i+z) 2^j=2^r$ choices with the extras. Every proper subset, even the empty set, omits an ordinary vertex or a chosen member of a pair. This frees its group in $P_i$ or the pair’s reserved vertex in $P_(i-1)$. This selector is adjacent to neither. Hence each such subset gives an even multiple of $2^r$. For $r=0,dots,b N-1$ in turn, delete the corresponding edge if needed to match $X$ modulo $2^(r+1)$.

The resulting count $Y$ satisfies
$ Y<6 F^N (2^M+t(F-1))<=3 dot 2^m<X. $
Indeed the earlier bound $6 F^N$ applies after fixing the selector or choosing none, before counting extras. Sum $2^j$ over each block and use $t<=k$ and $2^M>=k F$. The positive multiple $X-Y$ of $F^N$ is less than $8 dot 2^m$. Write it as at most seven copies of $2^m$ and at most $m-b N=M+2$ smaller binary powers. Add a clique with one vertex per summand $2^r$, adjacent to all old vertices except $r$ members of $U$. Each adds exactly $2^r$ sets.

The correction clique uses at most $M+9$ vertices. Thus the order is at most $m+sum_i (d_i+2m_i)+b t+M+9≤k$ by the dimension estimate above, since $b t=O(L^2 slash ell^3)$ and $M=O(L)$.

To reach $k$ in either case use the observation of Erdős and Erné #cited("EE")[p. 236]. While the order is smaller, $X>=k+1$ guarantees a nonadjacent pair. Join it and add a vertex adjacent to both endpoints and all their neighbours. Replacing the pair by the new vertex gives a bijection from the lost sets to the new ones.

*Truncating at $t$ blocks.* To finish the intermediate bounds of @intro, fix $t>=1$ and $0<epsilon<1 slash 2$. We need at least $2^(k-O_(t,epsilon) (k slash L^t))$ graph counts of density at least $k^(-t-epsilon)$. Use the same selectors, taking an even $b=(1+o(1))epsilon L slash (2t)$, and put
$ B=sum_(i=1)^t (b slash 2)^(i-1), quad n=floor((k-4t ceil(L)) slash (b B+2)). $
Take $n_i=n(b slash 2)^(i-1)$, so $N=n B$, and enlarge $P_0$ to $2n$ vertices. This preserves $2 n_i<=abs(P_(i-1))$ for every block. The $t b$ selectors and $sum_i (d_i+2m_i)<=t L+O_t (ell)$ address vertices together use at most $(t+epsilon)L$ vertices for large $k$. All remaining vertices after allocating these and the $P_i$ are extras, at least $b$ by the choice of $n$.

With all selectors and address vertices absent the rest are free, giving the required density for every choice of deletions. The odd multiples above give every residue modulo $2^(b N)$ since the same argument applies with the enlarged $P_0$ and the new number of extras. As $B$ has order $L^(t-1)$,
$ k-b N=O_t (n+L+b B)=O_(t,epsilon) (k slash L^t). $
This gives the required counts. Since $Gamma(k) subset.eq S_(k,A) subset.eq S_k$, the claims follow by monotonicity.

== One hyperplane <many-weights>
Consider an affine hyperplane in the $k$-cube. If it contains a vertex, complementing the coordinates where that vertex has a one gives a linear hyperplane of dimension $k-1$ with the same count and coefficient magnitudes. Write $H_(k,A)$ for the positive counts of vertices on such hyperplanes with at most $A$ distinct nonzero coefficient magnitudes in the normal. The coefficients can be real. Ghoshal #cited("Ghs")[question] asks for the list of such counts without restricting the normal. We find the order of the logarithmic deficit of the initial interval.

Melo and Winter #cited("MW")[arXiv v1, Proposition 2.1 and (6)] already realize $k$ vertices on one hyperplane in the $k$-cube and list seven for dimension four with unrestricted ambient dimension. Their binary construction in @smallest allows several outputs. Here we prescribe one coefficient of a product of $k$ binomials, allowing the weights and the target to depend on that coefficient. A related problem of Xu #cited("XuCap")[Theorem 1.1] requires every coefficient from the constant term through the leading term to lie between one and a fixed cap and minimizes the degree for distinct positive weights.

#theorem(main: true)[
  There is an absolute $C$ such that, for all large $k$, each integer from one through $2^k slash k^C$ is a coefficient of a polynomial
  $ product_(i=1)^k (1+x^(w_i)), quad 1<=w_i<=k^C, $
  with integer weights taking $O(k slash L)$ distinct values. Equivalently it counts subsets of a labelled list of $k$ positive integers with a prescribed sum.

  More generally, uniformly for $sqrt(k L)<=A<=k$,
  $ k-log_2 abs(H_(k,A)) quad "and" quad k-log_2 max {m : {1,dots,m} subset.eq H_(k,A)} $
  both have order $L+k slash A$. For systems of tests, uniformly for $1<=A<=k$, both $k-log_2 abs(S_(k,A))$ and $k-log_2 I_(k,A)$ have order $L^2 slash (ell+log_2 A)$.
] <interval>

Thus a loss of only a polynomial factor in the length of the interval costs order $k slash L$ different weights for one hyperplane. The necessity holds even for arbitrary real weights. For systems of tests any fixed positive power of $k$ suffices.

*Plan.* Suppose we want $X$ solutions. For the low digits we can use binomial coefficients. Requiring $q$ ones among $l$ bits gives $binom(l,q)$ choices. A separate bit for each digit lets us choose $q$ and give these choices a prescribed multiplicity. The cost of the separate bits would leave too few solutions for the middle digits.

For these we use two rows of bits. At address $h$ we match their sums, giving position $h$ weight zero. Its bit can then flip. A parity sign cancels the effect of every digit except the one at $h$, and pairing the rows turns the coefficient left over into a sum of squares. Thus the same two rows can carry many middle digits. We make the digits into quotients by successive division. It will suffice that consecutive divisors differ by at most a factor $2^(O(b))$, where $b$ is the number of bits we can spend on a quotient.

#lemma[
  Let $K=floor(log_2 X)$ be sufficiently large, $p=ceil(log_2 K)$ and $p<=b<=sqrt(K)$ an integer. Then $X$ counts subsets of prescribed sum on $K+O(b)$ labelled elements. The weights and target are positive integers at most $2^(O(b))$. The weights take $O(K slash b)$ distinct values.
] <pack-equations>

Taking $b=p$ gives polynomially bounded weights. Increasing $b$ reduces the number of distinct weights at the cost of more elements. We give the construction before deducing @interval. A numerical example at the end of the section produces a coefficient of 919.

*One equation from several.* Use $n=K-256 b$ data bits and $O(b)$ extra bits. For integer affine equations $E_i=0$ let $m_i$ be one plus the sum of the absolute values of the coefficients of $E_i$, including the constant. Our budget is
$ sum_i log_2 m_i=O(b). $
Then $P=product_i m_i=2^(O(b))$. The single form $E=sum_i E_i product_(j<i) m_j$ has sum of absolute coefficients at most $P-1$ by telescoping. Its vanishing forces all the equations by reducing modulo the first radix, dividing and repeating. With $v$ bits $x_i$ in use, impose
$ E+P(sum_i x_i+Z-v)=0 $
with an unsigned $ceil(log_2(v+1))$-bit integer $Z$. Reduction modulo $P$ forces $E=0$, then $Z$ is unique. All weights are positive and the target is positive. Both are bounded by $(v+1) P$.

We use three operations. Their costs include the extra bits and the logarithms of the radices.
- A Boolean gate costs $O(1)$. For example $x+y=2z+t$ gives $z=x y$ and the parity bit $t$ uniquely.
- To impose $E_i=0$ only under a flag $d=1$, write $E_i=R-2^a (1-d)$ with $a=ceil(log_2 m_i)$. Set all $a+1$ bits of $R$ to zero under $d$ by gates. At $d=0$ the extension is unique. The cost is $O(a+1)$.
- To give an assignment multiplicity $V>=0$ under a flag, require two sufficiently wide unsigned integers to have sum $V-1$ under the flag, and set them to zero otherwise. This gives $V$ choices, including none when $V=0$, by @weighted-graphs. We use a constant number of such operations, with integer affine $V$ of size at most $2^(O(b))$.

*Multiplication tables.* We need two products of $p$-bit integers on one part of the assignments. Ordinary partial products would take $p^2$ gates. Instead, when a flag is one we use some of the data bits as entries of tables, with a unique filling for each input. When the flag is zero every entry is free. We will then use the entries for leading digits of $X$.

It suffices to square $d$-bit integers for $d=p+1$, by $2x y=(x+y)^2-x^2-y^2$. Take pairwise coprime moduli $q$ between $sqrt(4d)$ and $4d$ with product at least $2^(2d)$. We need only $O(d slash log d)$ of them. Indeed take the largest power at most $4d$ of each prime up to $4d$, stopping as soon as the product suffices. Each such power exceeds $sqrt(4d)$ by maximality. Their full product is the least common multiple of $1,dots,4d$, divisible by $binom(4d,2d)$ since each prime power contributes at most one to the exponent in the factorial quotient. This binomial coefficient is at least $2^(4d) slash (4d+1)$.

For input $H$ and proposed square $Y$ stored in $d$ and $2d$ bits respectively, take $q$ data bits $z_0,dots,z_(q-1)$ per modulus. Under the flag require
$ sum_u z_u=1, quad H equiv sum_u u z_u mod q, quad Y equiv sum_u u^2 z_u mod q. $
The first congruence chooses the table entry. The second forces $Y=H^2$ since the product of the moduli exceeds the absolute difference. Conversely this always works.

Reduce all binary place values and squares modulo $q$ in advance. Each congruence is an equation with a unique signed quotient times $q$. The quotient has polynomial size in $p$, even on arbitrary strings, so use $O(log p)$ bits with an offset. When the flag is zero, set the stored square and quotient bits to zero and leave the table bits free. The disabled equations determine their own slack bits. The sum of the absolute coefficients of each equation is polynomial in $p$. Thus the cost per modulus is $O(log p)$, hence $O(p)$ altogether. The two products use
$ W=6 sum_q q=O(p^2 slash log p) $
data bits in disjoint tables.

*The two ends of the expansion.* For $1<=l<=n$ form a list of binomial coefficients starting with $binom(l,0)=1$. Scan to the middle, keeping the next coefficient whenever it is at least $2^b$ times the last retained one. At most $1+l slash b$ remain. Consecutive retained ratios are at most $l 2^b<=2^(2b)$, by the ratio of adjacent binomial coefficients. The largest retained value is at least $2^l slash ((l+1)2^b)$.

Take four parts, selected by flags summing to one. In each inactive part set its auxiliary registers to zero by gates, leaving gate outputs and slack bits to their defining equations. This costs $O(b)$ gates in total. The inactive part itself imposes no restrictions on data bits, even those it uses as table entries or selectors. Each part uses the same $n$ data bits.
- The free part gives every assignment multiplicity $c$.
- The leading part uses the list with $l=W$. Select one retained index $i$ by flags summing to the leading flag. Impose a total of $i$ ones among the table entries. Give the assignment multiplicity $v_i$. This contributes $v_i 2^(n-W) binom(W,i)$ for index $i$.
- The low part sets aside $m=ceil(2n slash b)$ data bits and uses the list with $l=n-m$. Assign one of these $m$ bits to each retained index. Require exactly one assigned bit to be one, selecting $i$, and all unused bits of the $m$ to be zero. Require $i$ ones among the $l$ other bits. Multiplicity $u_i$ now contributes $u_i binom(l,i)$.
- The middle part matches rows and uses the two products. Its contributions will span the gap between the two lists.

The leading list has $O(1+W slash b)=O(b)$ indices, so we can pay for its flags, setting them to zero outside that part. The low list has at most $1+(n-m) slash b<=m$ indices. The unused bits there are set to zero by a single conditional sum equation. In each list the index and the multiplicity are affine sums of the selection bits. Thus even for the longer list we need only a constant number of conditional equations.

*Choosing a middle digit.* Let $M$ be the least power of two at least $max(8,n slash (12b^2))$ and put $J=2M-1$. Split the positions $1,dots,J$ into groups $N,dots,2N-1$ with $N=2^g$ for $0<=g<=log_2 M$. Use one flag per group summing to the middle flag. Under group $g$ select an address $h=N+r$ with $0<=r<N$. The flags specify $N$ by an affine sum, so this takes $O(p)$ bits, using a nonnegative binary difference for the upper bound.

*Two rows.* A row has bits $y_1,dots,y_J$ and $8J$ independent unsigned $5p$-bit integers with sum $Z$. Write
$ S=sum_(j=1)^J (j-h)y_j+Z, quad T=sum_(j=1)^J w_j y_j, quad w_j=2^floor(log_2 j). $
The first $J$ bits will carry digits. The integers in $Z$ will concentrate a finite Fourier sum near frequency zero. Use primes to denote the variables in an independent second row. Require
#eq[$ S=S', quad T equiv T' mod N, quad "and use the sign" quad sigma=(-1)^((T-T') slash N). $] <match-rows>
The condition $S=S'$ requires the product
$ h(J+sum_j (y_j-y'_j))=J h+sum_j j(y_j-y'_j)+Z-Z'. $
Store both factors in binary by equations. To obtain the divisibility condition and sign, store $T-T'$ with a power-of-two offset larger than $2J M$ and divisible by $2M$. Under group $g$ the bottom $g$ bits must vanish and bit $g$ determines the sign. This takes $O(p)$ gates by computing the suffix sums of the group flags, one per bit, and selecting bit $g$ with its own flag.

For digits $t_j>=0$ with $sum_j t_j<c$ give every match multiplicity
#eq[$ (c+sigma sum_j t_j y_j)(1+sum_j y'_j). $] <match-pay>
The two factors use independent pairs of integers. For the first pair use separate conditional equations for the two signs. This product of counts needs no arithmetic multiplication.

*Spacing the counts.* We also choose a prescribed number of ones in a separate pool of $2U$ data bits. Require their sum to equal $U+s$, where
$ U=160 b M, quad s=delta_N r, quad delta_N=floor(80 b sqrt(M slash N)). $
The second product multiplies $r$ by $delta_N$, stored by an affine sum of group flags. Moving away from the middle of the binomial row will let one group reach the scale of the next.

All four operands of the two products fit in $p$ bits since $2J<2^p$ and $b sqrt(M)=O(sqrt(K))$ for large $K$. Store the products from their doubled values using equations. The two rows, the pool and the tables are disjoint and together take
$ O(p J+b M+W)=O(K slash b)=o(K) $
bits since $p<=b<=sqrt(K)$. The remaining data are free on this part.

*Isolating a digit.* On fixing one address $h$, eliminate the deterministic variables, including the table entries. Among the remaining data, flipping $y_h$ preserves both requirements in @match-rows and reverses $sigma$, since $w_h=N$. So in the sum of @match-pay all terms with $t_j$ for $j!=h$ cancel. Flipping $y'_h$ then leaves only the term with $t_h y_h y'_h$ in the signed part.

For example, fix both rows except for $x=y_h$ and $y=y'_h$. Suppose they match and let $epsilon$ be the sign when both missing bits are zero. Write $R,R'$ for the sums in @match-pay excluding those bits. Summing over the four ways to put them back gives
$ sum_(x,y in {0,1}) (c+epsilon (-1)^(x-y) (R+t_h x))(1+R'+y)
    =2c (3+2R') + epsilon t_h. $
The other digits in $R$ have disappeared. All four assignments have the same two matching conditions, though their table entries may change.

Let $E_h$ be the expectation of $sigma y_h y'_h$ over two independent uniform rows, taking the summand to be zero if either requirement fails. The coefficient of $t_h$ in the count is therefore
#eq[$ D_h=2^(n-W) E_h 2^(-2U) binom(2U,U+s). $] <response>
This is an integer since it is a signed count. The next estimate shows why we used both rows and included $Z$. Matching makes the frequency terms nonnegative. The extra integers make the high frequencies negligible.

#lemma[
  We have $2^(-14p N+2p)<=E_h<=1$. Within a group,
  $ abs(log_2 E_(h+1)-log_2 E_h)<=4p. $
] <scales>

#proof[
  Put $Q=2^(7p)$, $D=2^(5p)$. Average over $theta=a slash Q$ with $-Q slash 2<=a<Q slash 2$ integral, and over odd $u$ between $1$ and $2N$. The average of $exp(2pi i theta(S-S'))$ tests equality since $abs(S-S')<=J^2+8J D<Q$. For an integer $t$, the average of $exp(pi i u t slash N)$ vanishes unless $N$ divides $t$, when it is $(-1)^(t slash N)$. Apply this to $t=T-T'$.

  The two rows give complex conjugates. The factor for $y_h$ in the first row is $-1 slash 2$ since we inserted $y_h$ and $w_h=N$. So $E_h$ is the average of the nonnegative expression
  $ 1/4 abs(F(theta))^(16J) product_(j!=h) cos^2 (pi ((j-h)theta+frac(u w_j,2N))),
    quad F(theta)=1/D sum_(z=0)^(D-1) exp(2pi i z theta). $
  The independent integers in $Z$ explain the factor with $F$. It lets us use only small frequencies for the estimates.

*One frequency suffices for positivity.* At $theta=1 slash Q$ and $u=1$, the power of $abs(F)$ is at least $1 slash 2$ for large $K$, since $abs(1-F)<=2pi D slash Q$ and $J<=2^p$. In later groups $w_j slash (2N)$ is an integer, so the product there is at least $1 slash 2$ by $J^3 slash Q^2=o(1)$. In earlier groups $w_j slash (2N)<=1 slash 4$, giving absolute cosines at least $1 slash 2$. The $N-1$ factors in the active group are squares of sines, each sine of magnitude at least $2 slash Q$. Including the averaging divisor $Q N$, this term alone gives at least
  $ frac(1,16 N Q^(2N-1))>=2^(-14p N+2p). $

  *Comparing neighbours.* For $abs(theta)>2^(-4p)$ geometric summation gives $abs(F(theta))<=1 slash (2D abs(theta))<=2^(-p)$. Thus these frequencies contribute at most $2^(-16p J)$, less than the single term above.

For $abs(theta)<=2^(-4p)$ the product over earlier and later groups changes by a factor between $1 slash 2$ and $2$ when $h$ increases by one in its group. Indeed at $theta=0$ the absolute cosines for the later groups are one. For earlier groups $u w_j slash (2N)$ is at distance at least $1 slash (2N)$ from a half-integer, since $u$ is odd and $N slash w_j$ even. Thus the absolute cosines are at least $1 slash N$. For either address they change from their values at zero by at most $pi J 2^(-4p)$. The resulting change in the logarithm of the product is $O(J^2 N 2^(-4p))=o(1)$.

  In the active group the factors are $sin^2(pi j theta)$ for distances $j$ in the two lists $1,dots,r$ and $1,dots,N-1-r$. Only one distance changes, from $N-1-r$ to $r+1$. For $theta!=0$ the ratio of the two absolute sines in either order is at most $2N$ by $2abs(x)<=abs(sin(pi x))<=pi abs(x)$ for $abs(x)<=1 slash 2$. At zero both products vanish when comparing two addresses. Hence the averages on the small frequencies compare within a factor $8N^2$. Allowing another factor two for the rest gives $16N^2<=2^(4p)$.
]

#proof(of: [@pack-equations])[
  *The gap between consecutive divisors.* Put $B(s)=2U-log_2 binom(2U,U+s)$. We have $B(0)<=log_2(2U+1)<=2b$. For $0<=i<U slash 2$,
  $ frac(2i,U)<= B(i+1)-B(i)=log_2 frac(U+i+1,U-i)<=frac(6(i+1),U). $
  For the lower bound use $log ((1+x) slash (1-x))>=2x$ for $0<=x<1$. For the upper use $log(1+x)<=x$ and $U-i>=U slash 2$. Since $delta_N N<=U slash 2$, within a group
  $ B(s+delta_N)-B(s)<=6 delta_N^2 N slash U<=240 b. $
  At its end for $N>=8$ we have $s>=79 b sqrt(M slash N)(N-1)$ for large $K$. Thus
  $ B(s)>=s(s-1) slash U>=0.99s^2 slash U>=28 b N. $

  In @response write $q_h=n-W-log_2 D_h=B(s)-log_2 E_h$. Each group starts with $q_h<=14b N$ and consecutive values within it differ by at most $244 b$ by @scales. From $N>=8$ the last value is at least $28b N$, reaching the upper bound on the next start. Groups with $N<=8$ start by $112b$. The last reaches $28b M>=7n slash (3b)>m$.

*Setting the digits.* Write $B_0$ for the coefficient of $c$ in the full count. The free part gives $2^n$ and on the middle part each address contributes at most $(J+1)2^n$. So $2^n<=B_0<=2^(n+3b)$. We want
  $ X=c B_0 + sum_i v_i 2^(n-W) binom(W,i) + sum_h t_h D_h + sum_j u_j binom(n-m,j), $
  where the two binomial sums use their respective retained lists. The coefficient $B_0$ is independent of the digits. The bound uses $1+J(J+1)<=2^(3b)$, since $J<2^p$ and $p<=b$.

  Divide $X$ by $B_0$ to get $c$, then the successive remainders by the coefficients of $v_i$ in decreasing order down to $2^(n-W)$. Continue with the $D_h$ in address order, keeping only new strict minima until reaching at most $2^(n-m)$. Assign zero to skipped digits. Finish with the coefficients of $u_j$ in decreasing order through one. The final remainder is zero.

  Indeed the first divisor after $B_0$ is at least $2^(n-2b)$ by the leading list bound, and the first low divisor is at least $2^(n-m-2b)$. In the middle each new minimum lowers the logarithm by at most $244 b$ by the preceding group estimates. Thus all quotients after $c$ are below $2^(250 b)$. Also $2^(253b)<=c<2^(256 b+1)$, so $sum_j t_j<c$. These bounds justify every multiplicity and we can fix all integer widths in advance.

*Cost.* In addition to the two products and $O(b)$ gates, only a constant number of equations of size $2^(O(b))$ have been used. We have $n+O(b)=K+O(b)$ bits after packing. Set aside the two rows, pool, tables, $m$ low selection bits and all auxiliary bits. Together they number $O(K slash b)$ since $b<=sqrt(K)$. All other data have the same coefficient in every equation, hence also the same final weight.
]

For $b=p$ the construction can be carried out in polynomial time in $K$ for large $K$. For each address tabulate row counts by the two sums $(S,T)$, adding the bits one at a time. Keep also the total number of ones in the $y$ positions and the counts with $y_h=1$. A bit added to the row either preserves or shifts the pair of sums, and for a new one in the $y$ positions we add the corresponding count to the total number of ones. Pairing the tables under @match-rows gives $B_0$ and @response exactly, without approximating trigonometric sums. The ranges and the number of bits in each entry are polynomial.

#proof(of: [@interval])[
  *One equation.* Taking $b=p$ in @pack-equations uses $K+O(log K)$ elements of positive integer weight at most $K^(O(1))$. The coefficient at the target counts the required subsets. For the more general assertion, given $A>=sqrt(k L)$ take
  $ b=max(p,ceil(C_0 K slash A)) $
  for a sufficiently large absolute $C_0$. For large $k$ this is at most $sqrt(K)$ whenever $K<=k$ and $K$ is large. The number of distinct weights is then at most $A-1$ by @pack-equations. Use this construction for each $X$ with $K=floor(log_2 X)$ sufficiently large. The $K+O(b)$ positions fit into $k$ whenever $K<=k-C_1 (L+k slash A)$ for a large absolute $C_1$. Use $X$ elements of weight one with target one for the finitely many small exceptions. Pad any unused positions with a common weight greater than the target.

  *Why so many weights?* A count on $k$ bits for a single nontrivial equation belongs to $S_(k-1)$, so @rate gives a deficit at least of order $L$. We prove the bound of order $k slash A$ for $sqrt(k L)<=A<=eta k slash L$ with $eta>0$ small. Complement bits to make all coefficients nonnegative. Suppose the count is at least $2^(k-D)$ with $D=floor(delta k slash A)$ for a small $delta>0$. Choose a maximal sublist of coefficients with distinct subset sums. Its length $r$ is at most $D$ by conditioning on all other bits. Every coefficient is a combination of these $r$ generators with coefficients in ${-1,0,1}$. Indeed adjoining any omitted coefficient gives two equal subset sums, exactly one of which uses that coefficient. This is the spanning argument of #cited("TV")[proof of Proposition 2.3] with the correction in #cited("DDFS")[Theorem 43 and footnote 2].

Record the distinct representations, one per distinct coefficient, and their multiplicities, as well as the coordinates of an attained target in $[-k,k]^r$. Record a basis, over the rationals, of the span of all integer relations on the generators in $[-2k,2k]^r$. Membership in this span now decides whether the coordinate sum of a subset equals the target in the original weights. This determines the count in
  $ O(A (r+L)+r^2 L)=O((eta+delta+delta^2)k) $
  bits since $A^2>=k L$. Fix $eta,delta$ so the cost is at most $k slash 2$ for large $k$. Adding the fewer than $2^(k-D)$ smaller integers proves the required bound on $abs(H_(k,A))$.

  *Systems of tests.* The lower bound for both deficits follows from @magnitudes. For $A<=C_2 L$, with $C_2$ a large absolute constant, @selectors and the cliques in @smallest give an interval with deficit $O(L^2 slash ell)$ already at $A=1$. For $A>C_2 L$ use the first assertion, writing each weight in base $R=2^(floor(log_2 A)-1)$ with digits $w_(i j)$. For the original target $T$ require
  $ Y_j=sum_i w_(i j) x_i quad "for each" j, quad sum_j R^j Y_j=T. $
  The $O(L slash log_2 A)$ integers $Y_j$ need $O(L)$ bits each and are unique. Each first equation uses at most $R-1+O(L)$ distinct nonzero magnitudes. The last uses only powers of two with exponents $O(L)$, since $R$ is dyadic. We count distinct magnitudes regardless of their size. Testing twice each difference and translating a solution to the origin preserve these bounds.

Thus $C_3 L^2 slash log_2 A$ extra inputs suffice for an absolute $C_3$. Start with $floor(k-C_3 L^2 slash log_2 A)$ bits and pad any unused inputs by tests forcing them to zero. The resulting deficit is $O(L+L^2 slash log_2 A)$, as required.
]

*A coefficient of 919.* Take two addresses and one extra bit per row. We list the choices of digit bits explicitly to illustrate the count and the packing. The large construction avoids this list.

Use rows $(x,a,z)$ and $(x',a',z')$. For $h=1,2$ take
$ S=(1-h)x+(2-h)a+z, quad T=x+2a, quad N=h. $
Impose @match-rows and pay each match $(c+sigma (t_1 x+t_2 a))(1+x'+a')$. At $h=1$ we need $a+z=a'+z'$ and the sign is $(-1)^(x-x')$. At $h=2$ the congruence modulo two forces $x=x'$, so equality of the first sums forces $z=z'$. The sign is $(-1)^(a-a')$. First omit the pair $(x,x')$ at address one or $(a,a')$ at address two.
#align(center, table(columns: (61pt, 115pt, 85pt, 98pt), align: center,
    tcell[Address], tcell[Without the pair], tcell[All matches], tcell[Contribution],
    [$1$], [$1^2+2^2+1^2=6$], [$24$], [$48c+6t_1$],
    [$2$], [$2 dot 2=4$], [$16$], [$32c+4t_2$],
))

Indeed the average of $1+x'+a'$ is two by complementation, and each match with the addressed bits omitted contributes one copy of its digit after the four choices in @match-pay are added. The multiplier six at address one is also the average of $abs(1+u)^4$ over the fourth roots of unity, namely $(16+4+0+4)/4$.

All six bits free give $64 c$. For the leading digit require $z=z'$, giving $32v$. For the last digit use a single string, giving $w$. The three contributions to the coefficient of $c$ add to $64+48+32=144$. Successive division gives
$ 919=144 dot 6+32 dot 1+6 dot 3+4 dot 1+1, $
so $c=6$, $v=w=1$, $t_1=3$, $t_2=1$ with $t_1+t_2<c$.

To obtain the actual weights, use 27 flags $f_i$. Give each a displacement $d_i$ and a payment $V_i$.
- For the free, leading and last parts take $(d_i,V_i)=(0,192),(0,16),(1,1)$ respectively.
- For address one take a flag for each of the sixteen tuples $(x,a,x',a')$, with $d_i=a'-a$. For address two take the eight with $x=x'$, with $d_i=0$. In both cases $V_i=(6+sigma (3x+a))(1+x'+a')$ with the sign above.

The first three flags regroup the $384,32,1$ choices as $2 dot 192$, $2 dot 16$ and $1$. With two bits $z,z'$ and unsigned eight-bit integers $A,B$ set
$ sum_i f_i=1, quad z-z'=sum_i d_i f_i, quad A+B=sum_i (V_i-1) f_i. $
As $1<=V_i<=192$ the last equation gives $V_i$ choices, hence $(2-abs(d_i))V_i$ altogether for flag $i$. Combine these three equations with multipliers $1,28,84$. Reduction modulo $28$ forces the first. Then the second residual lies between $-2$ and $2$, so reduction modulo three after division forces it to vanish.

Complement every flag and $z'$. The flags now have weights $28d_i+84(V_i-1)-1$, all positive. For example $(1,1,0,0)$ at address one gives $d_i=-1$, $V_i=2$ and weight $55$. Add two copies of 28 and two copies of each $84 dot 2^j$ for $0<=j<8$. For these 45 weights, $sum_i d_i=1$ and $sum_i (V_i-1)=484$. Thus the target is $29+28-27+84 dot 484=40686$. The coefficient there is 919.

*Through the centre.* For a hyperplane through the centre of the $k$-cube, vertices occur in complementary pairs. Every positive even count up to $2^k slash k^C$ occurs on such a hyperplane for large enough absolute $C$. Indeed realize half the desired count on $k-2$ bits with target $T$. Add a weight $2T+1$, so the new sum $W'$ of all weights exceeds $2T$. Finally append weight $W'-2T$ and ask for half the total, namely $W'-T$. Subsets using the last weight correspond to the old solutions, and those omitting it to their complements.

= Counting at a variable density <uniform-size>

We now prove @uniform-law. Recall $1<=d<=log_2 k$, $N=2^d$ and $R=log_2(k slash N)$. Our target is a description of a size in $(N-1)R+O_epsilon (N)$ bits, with a matching lower bound. The factor $(2^d)!$ discarded in @fixed would cost about $d N$ bits. For the upper bound, listing $N-1$ exponents in order could cost $d(N-1)$ bits too many. We first recover labels for the lower bound and then show how to forget them for the upper bound.

== Recovering labels with random offsets <uniform-labels>

In @cuts we identified every label by a residue. We now allow equal exponents and measure the extra information needed to distinguish them. The argument also works without a cut, giving the graph lower bound.

Suppose $k slash N$ is sufficiently large. Put $m=k-d$ and take the controls $x_1,dots,x_d$ with $x_0=0$ as in @cuts. For $S subset.eq [d]$ let $x_i=1$ exactly for $i in S$. Consider
#eq[$ sum_(S subset.eq [d]) 2^(m-c(S)), quad
  c(S)=b(S)+sum_(i in S) u_i+sum_(emptyset!=A subset.eq [d], A inter S!=emptyset) v_A. $] <uniform-count>
Here $b$ will be zero or the number of disagreements on fixed edges, with repetitions. Use one further input per edge as in @cuts. The $u_i$ and $v_A$ are numbers of further inputs tested against the indicated controls as in @bipartite. Leave unused inputs free. Thus @uniform-count is a section size exceeding $2^m$, and for $b=0$ it is a graph count.

Fix a small constant $delta>0$. Use at most $(1-delta)m$ edges for $b$, and take $B=floor(c_0 m slash N)$ with a constant $0<c_0<delta slash 2$. Allow $0<=v_A<B$ independently. Take independent uniform integers
$ 0<=u_i<=floor((delta m slash 6)(3 slash 4)^i). $
Their sum is at most $delta m slash 2$, so the inputs fit. We will fix the $u_i$ once for the whole family.

#lemma[
  For any fixed $tau>0$ we can choose $c_0>0$ small enough, then $k slash N$ large enough, so that at least
  $ 2^((N-1)R-O(N)) $
  distinct sizes occur with at most $tau N$ pairs of exponents at distance at most $B$. The constant may depend on $delta$ and $tau$.
] <offset-lemma>
#proof[
  Fix the $v_A$. If the first index distinguishing $S,T$ is $i$, condition on all offsets except $u_i$. The difference of the exponents is a constant plus or minus $u_i$. Hence the probability of distance at most $B$ is $O(B(4 slash 3)^i slash (delta m))$. There are $N^2 2^(-i)$ ordered pairs first differing at $i$. Summing the geometric series gives an expectation $O(c_0 N slash delta)$. Choose $c_0$ so this is at most $tau N slash 2$. Markov’s inequality and averaging give fixed offsets working for at least half the $B^(N-1)$ choices of data.

  Given the count, recover its multiset of $N$ exponents with fewer than $2N$ extra bits. Whenever two equal powers were combined, make them the children of the resulting power. Order the roots by the final binary ones. Visit each node before its two children, if any, recording one bit indicating whether it has children. This recovers the trees and all powers since children have exponent one less than their parent. With $r$ roots the forest has $2N-r$ nodes.

  First identify the exponent for $S=[d]$ by its rank in the multiset. Remove one copy. This gives the total $V=sum_A v_A$ by subtracting the known contributions to $c([d])$. For $T=[d] without S$ the unknown part of $c(S)$ is
  $ V-sum_(emptyset!=A subset.eq T) v_A. $
  Visit the nonempty $T$ in increasing order of size, breaking ties lexicographically. Only $v_T$ then remains unknown in this sum. Thus the correct exponent lies in a known interval of $B$ consecutive integers. Supply its rank among the remaining occurrences in that interval, remove one copy and continue. Writing the ranks in unary costs $O(N)$ bits in all. The first rank costs at most $N$ bits. Each later extra candidate is within $B$ of the correct exponent and is charged to a close pair that cannot recur. This proves the bound since $log_2 B=R-O(1)$.
]

== A distribution that union sizes cannot have <uniform-missed>

For $d>=3$ let $b(S)$ be the sum of $floor((1-delta)m slash 4)$ copies of the cut size on the four-cycle with indices $0,1,2,3$. For uniform $S$ the cut has size $0,2,4$ with probabilities $1 slash 8,3 slash 4,1 slash 8$. Indeed the disagreement set is uniform among the even subsets of the four edges. Thus $c(S) slash m$ differs by at most $2delta+4 slash m$ from a variable $X$ with distribution
$ "Pr"(X=0)="Pr"(X=1)=1 slash 8, quad "Pr"(X=1 slash 2)=3 slash 4. $

Take the counts of @offset-lemma with $B>=2$. At least $(1-4tau)N$ of the original terms survive as single binary ones. Indeed at most $2tau N$ leaves have another exponent within two places. In a tree with $n>=2$ leaves all exponents of leaves lie between the root exponent minus $n-1$ and the root exponent minus one. Of these $n$ leaves at most $ceil((n-1) slash 3)<=n slash 2$ can be separated by more than two places from all the others. Hence at most $4tau N$ leaves belong to trees with more than one leaf.

Suppose a graph gives such a count. Use @erdos, taking $E$ to be the vertices outside the largest clique $C$ that miss more than $d+1$ members of $C$. The first estimates in the proof of @rigid use only that the count exceeds $2^m$. They give $q=k-abs(C)<=3d$, $abs(E)<=d$ and a total of at most $2^m slash 4$ for the terms meeting $E$.

- If $abs(E)<d$, we can bound the number of such graph counts by recording nearly all of $C$ in a list of at most $N slash 2$ multiplicities. In fact the number is at most
  $ 2^(O(d^3)) binom(k+N slash 2,N slash 2)<=2^((N slash 2)R+O(N)). $
  Record the graph induced outside $C$, marking the vertices of $E$. For at most $3d(d+1)$ members of $C$ missed by a vertex outside $C union E$, give their whole neighbourhoods outside $C$. For the rest just count the occurrences of each neighbourhood on $E$. These at most $N slash 2$ numbers sum to at most $k$. This suffices for @erdos. The binomial bound follows from $binom(u,v)<=(e u slash v)^v$.
- If $abs(E)=d$, the vertices outside $E$ form a clique since they supply more than $(3 slash 4)2^m$ cliques. Hence $C$ consists of all $m$ vertices outside $E$. Also $E$ is a clique, since otherwise there are at most $3N slash 4$ terms, fewer than the number of binary ones for $tau<1 slash 16$.

In the latter case the graph count is a sum of $N$ powers with exponents $m-m Y(S)$, where
$ Y(S)=sum_(emptyset!=A subset.eq [d]) w_A bold(1)_(A inter S!=emptyset), quad
 w_A>=0, quad M:=sum_A w_A<=1. $
Here $m w_A$ counts the members of $C$ missed by exactly $A$ in $E$. Each forest has $N$ leaves and at least $(1-4tau)N$ roots. At most $4tau N$ roots per forest have more than one leaf. Thus at least $(1-12tau)N$ exponents match exactly.

This is impossible for sufficiently small fixed $delta,tau$ and large $m$. Otherwise take $delta,tau$ tending to zero and $m$ tending to infinity in such examples. Pair the remaining terms arbitrarily. This gives a coupling with $bb(E) abs(X-Y)<=2delta+4 slash m+12tau$, so the first four moments of $Y$ converge to those of $X$ by boundedness. Also $M$ tends to one, since a positive proportion of the matched values approach one. But
$ bb(E) Y=sum_A w_A (1-2^(-abs(A)))>= M slash 2+1 slash 4 sum_(abs(A)>=2) w_A. $
Since $bb(E) X=1 slash 2$, the nonsingleton weights have sum tending to zero. Hence $Y$ is uniformly close to a weighted sum of independent fair bits. For such a sum, centring gives $sum_i a_i sigma_i$ with independent uniform signs $sigma_i$. The fourth central moment is at most three times the squared variance, since
$ sum_i a_i^4+6 sum_(i<j)a_i^2 a_j^2<=3 (sum_i a_i^2)^2. $ This inequality passes to the limit. Yet $X$ has variance $1 slash 16$ and fourth central moment $1 slash 64$, a contradiction.

For large $R$ the first case accounts for less than half the sizes of @offset-lemma, since $N-1-N slash 2>=3N slash 8$ for $N>=8$. For graph counts use that lemma with $b=0$.

== Separating a dense affine subspace <uniform-core>

For the upper bound start with at least $(1 slash 2+epsilon)2^(k-d)$ solutions. We seek a slice with many solutions but no hyperplane containing almost all of them. Constants may depend on $epsilon$. Choose an affine subspace of largest codimension $e<=d+1$ containing at least
$ (1 slash 2+epsilon-epsilon 2^(e-d-2)) 2^(k-d) $
solutions. Codimension zero works and $d+1$ is impossible by the cube bound. Put $a=d-e$. Use the $e$ affine forms defining the subspace as real coordinates $z$, with $z=0$ there. Eliminate $e$ pivot inputs and impose tests that their values are binary. At $z=0$ the system on the $k-e$ other inputs has density at least $2^(-a-1)$.

By maximality no hyperplane of this slice can omit as few as
#eq[$ epsilon 2^(-2a-2) 2^(k-e) $] <allowed-loss>
of its solutions. Indeed this is the difference between the required counts at codimensions $e$ and $e+1$.

#lemma[
  We can use $s=O(1)$ extra binary inputs and $h=O(2^(a slash 32))$ binary controls $x$ including the extra inputs. The $k-e+s-h$ other bits $y_i$ are subject only to tests
  $ y_i+f(z) in {0,1} $
  with linear shifts, and one vector equation
  #eq[$ L(x,z)+sum_i w_i y_i=0 $] <uniform-vector>
  with affine $L$. All other tests involve only $x,z$. The number of solutions is unchanged. The number of nonzero $w_i$ is $O(4^a)$, with $O(2^(2a slash 3))$ distinct values, each a sum with coefficients $0,plus.minus 1$ of $O(a+1)$ common vectors.
] <uniform-shifts>
#proof[
  *Shortening the tests.* Apply @few-sums at $z=0$, with $b=256$ and $m=2 ceil(C 2^(a slash 64))$. For large absolute $C$ the required density is less than $2^(-a-1)$ since $2^(-m) binom(m,m slash 2)=O(1 slash sqrt(m))$. This gives $s<256$ forms. Subtracting the same combinations for all $z$ leaves fewer than $256m$ nonzero coefficients on the $k-e$ inputs in each other test.

  As in @moving use $s$ new binary controls to hold the selected values. Add back the combinations of the new controls, postponing just the vector equation that equates these controls to the forms. Each solution extends uniquely. At $z=0$ the enlarged system has density at least $2^(-a-s-1)$. Expose tests on two or more fresh inputs as in @controls, ignoring the vector equation. There are $O(a+1)$ steps. Move into the controls also any bit appearing with coefficient other than $0,plus.minus 1$ in the remaining tests. There are at most $a+s+1$ such bits since each has at most one value given the controls. We now have $h_0=O((a+1)2^(a slash 64))$ controls. Each test on another bit reads $y_i+f(x,z) in {0,1}$ after a possible complementation of its output.

  *Removing the dependence on $x$.* At $z=0$ consider the control settings feasible without the vector equation that force at most $J=2a+s+ceil(log_2(4 slash epsilon))$ bits. All other settings together account for at most $2^(k-e+s-J-1)$ solutions, less than @allowed-loss. Choose up to $h_0+1$ settings spanning the considered ones affinely and move all bits they force into the controls. This gives $h<=h_0+(h_0+1)J=O(2^(a slash 32))$.

  Every shift on a remaining bit vanishes at all the considered settings when $z=0$, by affine interpolation. Substitute the true selected values for the new controls in such a shift. The resulting form is affine in the $k-e$ inputs and $z$. Its restriction to $z=0$ cannot be a nonzero constant, since some solution remains. A nonconstant restriction would define a hyperplane omitting fewer solutions than @allowed-loss. Thus the restriction vanishes identically, leaving a linear form in $z$ alone. Replace the original shift by this linear form. They agree whenever the vector equation holds.

  *Weights.* At $z=0$ the greatest point probability of $sum_i w_i y_i$ with independent uniform bits is at least $2^(-a-s-1)$, by conditioning on the controls. This lower bound persists on any sublist by conditioning on the omitted bits. There are $O(4^a)$ nonzero weights by Sperner's theorem. Keeping one copy of each, we get $O(2^(2a slash 3))$ distinct weights by the Sárközy–Szemerédi theorem as stated in #cited("NV")[Theorem 1.2]. After projection this also follows from the estimate $d=O(P^(2 slash 3))$ in the proof of @coefficient-cost, valid for arbitrary $P$. For both bounds we can map the additive group generated by the weights to the integers preserving distinctness and nonzero values on the list. Use a rational basis of their rational span, clear denominators and take an integer linear combination avoiding finitely many hyperplanes. This can only increase the largest point probability. For the first bound complement bits to make all nonzero coefficients positive. For the second, replacing bits by signs preserves the largest point probability.

  Finally a maximal sublist with all subset sums different has length at most $a+s+1$. By maximality every other weight is a difference of two subset sums of this list.
]

== Parity and the coefficients of the powers <uniform-coefficients>

We can make the real coordinates discrete as follows. Keep $x$ unchanged. Take a basis of the shifts and extend it by tests on $x,z$ alone to span all the linear parts in $z$ occurring outside @uniform-vector. Use the values of these shifts and test forms as new coordinates. For each $x$ the map onto the new real coordinates is surjective, by independence of the linear parts. On feasible settings they are in ${-1,0,1}$. Directions in $z$ invisible to them affect only the vector equation. Its linear part is injective there. Indeed varying a solution in a direction also invisible to this equation would give infinitely many solutions, whereas the original solutions extend uniquely. Project @uniform-vector modulo the image of those directions. Each solution of the projected equation lifts uniquely. All weight bounds persist under projection. Write $z$ again for the at most $e$ retained coordinates. Shifts remain linear in $z$ since we took their basis first.

Call $x,z$ feasible if all tests can pass ignoring the projected vector equation. As in @classes take a basis of the shift rows modulo two on these settings. Their values modulo two give the label $lambda in H=FF_2^q$, with $q<=e$ by real rank. These labels span $H$ since the rows are independent. Each shift parity is a linear form on $H$. Let $D_i$ be the span of the parity forms of the shifts on bit $i$, using the zero space for no shifts. Then
$ y_i " is free exactly when " lambda in D_i^perp. $
Consequently the count equals
#eq[$ sum_(lambda in H) B(lambda) 2^(F(lambda)), quad
 F(lambda)=abs({i:w_i=0, lambda in D_i^perp}). $] <uniform-expansion>
Here $B(lambda)$ counts all choices for $x,z$ and the bits with nonzero weight that meet the equation and admit the other bits, at label $lambda$. Labels not attained by a feasible setting have coefficient zero. The value $F(0)$ equals $k-e+s-h$ minus the number of bits of nonzero projected weight. Thus $O(d+1)$ bits suffice to specify it.

The next estimate lets us describe a group of coefficients together, without naming the labels individually. We measure description lengths in bits. We may prefix auxiliary strings by their lengths in unary, at a cost of at most a constant factor and one bit each.

#lemma[
  Fix a coset $lambda+V$ in $H$, with $dim V=t$, and identify it with $FF_2^t$ by any affine coordinates. Suppose that on this coset all feasible $z$ lie in a linear space of dimension at most $j$. The whole tuple of coefficients $B$ in these coordinates can be specified in
  $ O((1+j+t)^4 2^(0.99(a+t))) $
  bits. In particular the full labelled table on $H$ costs $O(N)$ bits.
] <coefficient-tuples>
#proof[
  Restrict $z$ to the given space and use at most $j$ of its coordinates as coordinates there. The remaining coordinates are linear combinations of these. Requiring each such combination $u$ to satisfy $u(u-1)(u+1)=0$ keeps it ternary. No choice of basis need be recorded. We will describe a finite subset of a ternary cube on these and other coordinates.

  We use two observations from @joint-price. In $D$ coordinates taking values in ${-1,0,1}$ a set given by polynomial equations of degree at most three costs $O((1+D)^4)$ bits. Record points giving a basis for the span of the vectors of monomials through degree three. Membership in this span characterizes the set by linearity.

  If we know this set and all shifts take ternary values on it, we can select the points with labels in the prescribed coset and give their $t$ label coordinates for $O((1+D+t)^2)$ further bits. Indeed a basis modulo two of the shift rows has at most $D+1$ members by real rank. Specify each by its ternary values on a greedily chosen affine basis of the set. Interpolation gives its parity on the whole set. Every global label coordinate on this set is linear in these local parities. Thus we can give coset membership directly by affine equations on the local parities, of which $D+2$ suffice, and give the $t$ coordinates by affine functions on them. We need no list of the $q$ global coordinates. An empty set requires only a flag.

  *Direct description.* Keep all bits of nonzero weight as coordinates, so $D<=h+j+O(4^a)$. Require the binary conditions, the tests on these coordinates and the vector equation. On every other bit, existence of an allowed value is given by cubic equations as in @joint-price. Shifts are ternary on the resulting set. Apply both observations and count the points of each label. This costs $O((1+j+t)^4 2^(8a))$ bits.

  *Using the weight list.* Use only $D<=h+j$ coordinates. Describe feasibility without the vector equation, and membership and coordinates in the coset, by the same observations. To restore the equation, give each of the $O(2^(2a slash 3))$ distinct nonzero weights in the $O(a+1)$ formal generators of @uniform-shifts. As in @weight-list adjoin the $D+1$ columns for the coordinates and constant. Use one representation per weight. Record a basis of the rational span of integer relations with coefficients of absolute value at most one plus the number of bits of nonzero weight. This costs $O((D+a+1)^2(a+1))$ bits and decides every equality required.

  For each attained label in the coset, record the number of free bits of each nonzero weight. This costs $O(2^t (a+1) 2^(2a slash 3))$ bits in all. For each bit of nonzero weight forced throughout the label, choose a shift odd there. Its forced value is one half of one minus this shift. Hence the total contribution of forced bits to the equation in generator coordinates is affine on the feasible points of this label. Give this total at a greedy affine basis of at most $D+1$ points, using $O((D+1)(a+1)^2)$ bits per label. Interpolate and sum products of binomial coefficients for the free bits as in @recover-digits. This recovers $B$.

  *Combining the costs.* Put $A=1+j+t$. In the second description $D+a+1=O(A 2^(a slash 32))$ since $h=O(2^(a slash 32))$. The two observations and the relations therefore cost $O(A^4 (a+1) 2^(a slash 8))$ bits. The weight list and all $2^t$ labels together cost
  $ O(2^t ((a+1) 2^(2a slash 3)+(D+1)(a+1)^2))=O(A 2^(t+0.8a)), $
  since $(a+1)^2 2^(2a slash 3)=O(2^(0.8a))$. Using the cheaper description costs $O(A^4 2^(0.99(a+t)))$ bits since
  $ min(8a,t+0.8a)<=0.01 dot 8a+0.99(t+0.8a)<=0.99(a+t). $
  Taking $j=e$, $t=q$ and using $a+q<=d$ gives $O((1+d)^4 2^(0.99d))=O(N)$.
]

== Which labels to forget <uniform-rank>

Put $K={0} union union.big_i D_i$ in the dual of $H$. The function $F$ lies in the real span of the functions $(-1)^(u(lambda))$ for $u in K$. Indeed the average over $u in D_i$ is the indicator of $D_i^perp$. Thus a small $K$ lets us specify $F$ with few values.

A large $K$ helps in a different way. If $u in D_i$ vanishes at $lambda$, write it as a sum of shift parities on bit $i$. Those even at $lambda$ come from shifts zero there. Those odd at $lambda$ occur an even number of times. Pair them. Two odd shifts on the same bit agree on every feasible point of this label, since opposite signs force opposite values. Their difference vanishes, and its parity is the sum of their parities. Thus the real equations on $z$ holding throughout this label have rank at least
$ dim "span" {u in K:u(lambda)=0}. $
Indeed choose a basis from the displayed set of $u$. For each basis element, adding the zero shifts and the paired differences gives a real form vanishing on this label with parity $u$ on the full feasible set. Their evaluation rows are independent modulo two since the feasible labels span $H$. Hence they are independent over the reals.

Define
$ U_lambda={mu in H: u(mu)=0 " whenever " u in K " and " u(lambda)=0}, quad b_lambda=dim U_lambda. $
Thus $z$ lies in a space of dimension at most $e-q+b_lambda$. To control $b_lambda$ on average we group labels that differ in directions affecting few forms.

For $mu in H$ write $r_mu=dim "span" {u in K:u(mu)=1}$. Let $T=ceil(log_2(2d))$. Choose the largest $0<=t<=T$ for which there are $t$ independent directions with $r_mu<=4t$, and take their span $V$. The members of $K$ nonzero on $V$ span a space $W$ of dimension at most $4t^2$, by taking the union for the chosen directions. Call bit $i$ active if $D_i$ does not annihilate $V$. For every active bit $D_i subset.eq W$. Indeed adding one member nonzero on $V$ to any member zero there gives another member nonzero on $V$. Two facts follow.

+ The contribution $F_"act"$ of active bits to $F$ depends only on the values of a basis of $W$. The rest of $F$ is constant on each coset of $V$.
+ For all labels in a coset $lambda+V$ together we may use
  #eq[$ j=e-q+b_lambda+4t^2 $] <coset-dimension>
  in @coefficient-tuples. Keep only the real equations above from inactive bits. The individual shifts involved have constant parity on the coset, so the equations hold throughout it. The lost parity rank is at most $dim W$.

#lemma[
  If $abs(K)>N slash d$ and $t<T$, then
  $ 2^(-q) sum_(lambda in H) b_lambda^4=O((1+t)^4). $
] <label-moment>
#proof[
  For $lambda in H$ put $P(lambda)=abs(K)^(-1) sum_(u in K) (-1)^(u(lambda))$. By orthogonality $sum_lambda P(lambda)^2=2^q slash abs(K)<d$. Thus $M={lambda:abs(P(lambda))>=1 slash 4}$ has at most $16d$ elements.

  For $mu in U_lambda$ we have
  $ P(mu)+P(mu+lambda)=1+P(lambda), $
  since each $u$ vanishing on $lambda$ vanishes on $mu$ as well, and the other $u$ cancel on both sides.
  If $lambda in.not M$, the right hand side exceeds $3 slash 4$, so at least one of $mu,mu+lambda$ belongs to $M$. Since $lambda in U_lambda$, both are in $U_lambda$. Thus $abs(U_lambda)<=2 abs(M inter U_lambda)$.

  Take $lambda$ uniform on $H$. For each fixed $mu$,
  $ "Pr"(mu in U_lambda)=2^(-r_mu). $
  Indeed every $u in K$ with $u(mu)=1$ must take value one at $lambda$, a system of rank $r_mu$ with the solution $lambda=mu$. Thus $bb(E) abs(M inter U_lambda)=sum_(mu in M) 2^(-r_mu)$. Put $M_i={mu in M:r_mu<=4i}$. For $t<i<=T$ its span has dimension less than $i$ by maximality of $t$, so $abs(M_i)<2^i$. Each summand on $M_(i+1) without M_i$ is at most $2^(-4i)$. Counting $M_(t+1)$ first and $M without M_T$ last gives
  $ bb(E) abs(M inter U_lambda)
    <= 2^(t+1)+sum_(i=t+1)^(T-1) 2^(i+1) 2^(-4i)+16d dot 2^(-4T)=O(2^t). $

  Off $M$ we have $2^(b_lambda)<=2 abs(M inter U_lambda)$. Thus the contribution from these labels to the mean of $2^(b_lambda-t)$ is bounded. Since $b_lambda^4=O(t^4+2^(b_lambda-t))$, this proves the required bound off $M$. The contribution from $M$ to the fourth moment is at most $16d^5 2^(-q)=O(1)$ since $2^q>N slash d$.
]

== The description of a size <uniform-finish>

#proof(of: [@uniform-law, upper bound])[
  We may spend $O(N)$ auxiliary bits. This covers the parameters $e,s,h,q,t$ and the description of $F(0)$, which use $O(d+1)$ bits in all. For bounded $d$ we may simply use the full table of coefficients from @coefficient-tuples and the $2^q-1$ exponents other than $F(0)$, at most $(N-1) log_2(k+1)$ bits. Assume $d$ sufficiently large.

  If $abs(K)<=N slash d$, record $K$ by its indicator on the dual of $H$, and record the full labelled coefficient table. Give $F$ at $abs(K)$ labels chosen greedily to determine the coefficients in its expansion in the independent functions indexed by $K$. This costs at most $(N slash d) log_2(k+1)+O(N)<=(N-1)R+O(N)$ bits.

  Otherwise record $V,W$ by bases and the table for $F_"act"$, costing $O(d^2)+2^(4t^2) ceil(log_2(k+1))$ bits. If $t=T$, give also the full labelled table of $B$ and the constant part $F-F_"act"$ on each coset. This suffices since $2^(q-T)<=N slash (2d)$ and $2^(4T^2)<=N slash (2d)$ for large $d$.

  Suppose $t<T$. Choose one representative $lambda$ minimizing $b_lambda$ in each coset. The mean of $b_lambda^4$ over these representatives is at most its mean on $H$, hence $O((1+t)^4)$ by @label-moment. With $j=e-q+b_lambda+4t^2$ from @coset-dimension, the mean of $(1+j+t)^4$ is therefore $O((1+e-q+t^2)^4)$. By @coefficient-tuples we can describe each tuple $B(lambda+v)$, indexed by $v in V$ in the recorded basis, without giving $lambda$. Their total cost divided by $N=2^(q-t) 2^(e-q+a+t)$ is
  $ O((1+e-q+t^2)^4 2^(-(e-q)-0.01(a+t)))=O(1). $
  Give also the values at $lambda$ of the basis of $W$, at most $4t^2$ bits per coset and $O(N)$ bits in all. Thus we know $F_"act" (lambda+v)$ for each $v$.

  For $t>0$ sort the cosets by their values of $F-F_"act"$. Record the auxiliary data in this order and only the multiset of these values. A coset $lambda+V$ with value $b$ contributes
  $ 2^b sum_(v in V) B(lambda+v) 2^(F_"act"(lambda+v)) $
  to @uniform-expansion. The tuple and the values on the basis of $W$ give the inner sum. If two cosets tie, both sums have the same multiplier $2^b$ and their order is immaterial.

  The multiset index and any table of exponents have known lengths once their dimensions are specified. For $t=0$ the active part is empty. Omit its table and treat label zero separately with its known exponent $F(0)$, sorting the other labels by $F$. Thus the multiset length is $p=2^(q-t)$ for $t>0$ and $p=2^q-1$ for $t=0$. Its cost is
  $ log_2 binom(k+p,p)+O(1)<= p R+O(N), $
  by the binomial bound and $p log_2(N slash p)=O(N)$, with zero cost if $p=0$. For $t=0$ this finishes the proof. For $t>0$ we have $p<=N slash 2$, leaving room for the table of $F_"act"$ since $2^(4t^2)<=N slash (2d)$. In every case the description takes at most $(N-1)R+O(N)$ bits.
]

The lower bounds were proved for $R$ sufficiently large. Choose a fixed integer $C$ large enough that for $R>=C$ all the relevant logarithms are at least $N R slash 4$. For $R<C$ and large $k$ we have $d-C>=3$. Apply this bound with $d-C$ and the larger threshold $2^(-d+C)$. By inclusion the original logarithms are at least $2^(-C)N C slash 4$. This completes @uniform-law.

== Limits
The bounds in @intro leave the leading constants in $k-log_2 abs(S_k)$ and $k-log_2 I_k$ open. We do not know if either ratio to $L$ tends to a limit. At intermediate densities our unrestricted estimates differ by a factor of order $ell$. The matching estimate for weighted totals in @weighted-counts concerns a restricted class of sections. For $alpha$ in $(1 slash 4,5 slash 16]$ and for $alpha<=5 slash 32$ we do not determine the leading coefficients. We do not give the exact number of sizes in the linear range. In @uniform-law we do not determine the logarithms up to a factor tending to one when $R$ stays bounded, or the dependence on the distance from the lower endpoint when that distance shrinks relative to $2^(-d)$.

= Constraint languages <constraint>
The counting argument in @controls still works if the remaining solutions form an affine set over the field of two elements. For bounded arity, (CA) permits this reduction. Its failure produces more counts than any polynomial can bound.

For clauses of width at most two the densities above one half are $1 slash 2+2^(-j)$ for $j>=1$ #cited("Tan")[equation (2)], also the case $r=2$, $xi=0$ of Zha’s list #cited("Zha")[Theorem 8]. If all $n$ variables are essential, Tarasov #cited("Tar01")[Theorem 8, p. 112] gives the largest count $2^(n-1)+1$ for $n>=5$. Gorshkov and Tarasov #cited("GT")[Property 3 and Theorem 2, pp. 10–11, and summary, p. 18] state that the second largest is $3 dot 2^(n-3)+3$ for $n>=7$.

#note[Here is a direct proof of both extrema for $n>=5$. Put $s(m)=2^(m-1)+1$. With clauses $x or y$ along edges, a spanning star gives $s(n)$ solutions. Disjoint stars on $2$ and $n-2$ vertices give $3s(n-2)<s(n)$. Every variable is essential since any single edge can be falsified by setting just its endpoints to zero.

Discard tautologies and collapse repeated literals. Satisfying a unit leaves a nonconstant restriction by essentiality. At least one surviving clause rules out a quarter or more of that branch, giving overall density at most $3 slash 8$. Otherwise choose an inclusion-minimal family of clauses meeting every variable. Each edge has a degree-one endpoint, so the components are stars. Splitting on the centre of an $m$-vertex star gives $2^a+2^(m-1-a)<=s(m)$ solutions, where $a$ counts positive centre occurrences. For several stars multiply these bounds and merge sizes until two using $s(i)s(j)<=s(i+j)$ for $i,j>=2$. By convexity of $2^(i-1)+2^(n-i-1)$ their product is largest at $2,n-2$.

For one star, mixed centre signs give at most $2^(n-2)+2$. Otherwise one branch fixes every leaf and the other frees all. Any further clause restricting the free branch eliminates at least a quarter of it, leaving at most $3 dot 2^(n-3)+1$ solutions overall. If none does, essentiality forces the fixed branch to survive, giving $s(n)$.]

For 2-CNF with all variables essential, Lushnikov #cited("Lus")[Theorems 6, 7 and 9, pp. 89–90] states without proofs that as the number of variables grows, every sequence of densities has a subsequence approaching a dyadic limit from above. He gives gaps below fixed densities and bounds the number of binary ones in limits above each positive threshold. He attributes the two largest limits, $1 slash 2$ and $3 slash 8$, to earlier work. Trubitsin’s abstract #cited("Tru")[p. 277] reports that a monotone formula of width at most two can preserve the count and keep every variable essential if the count differs from two.

== Formulas and their counts <formulas>
A _language_ $cal(L)$ consists of Boolean _relations_ $R subset.eq {0,1}^r$ of arities $r>=1$. A _formula_ on $k$ variables is a finite set of _constraints_ $R(x_(i_1),dots,x_(i_r))$ with $R in cal(L)$. Variables may repeat or go unused. A _solution_ assigns bits to the variables so that each indicated tuple belongs to its relation.

Write $N_(cal(L))(k)$ for the set of solution counts. The _density_ of a formula of count $c$ is $c slash 2^k$. Adding an unused variable preserves density and doubles the count.

The _tests_ are the relations ${x in {0,1}^r : c_0+c_1 x_1+dots+c_r x_r in {0,1}}$ with $c_0,dots,c_r in RR$. They form a language $cal(T)$. A formula over $cal(T)$ is a system of tests in the sense of @controls, since a test applied to repeated variables is again a test. A _clause_ with $r$ literals is a relation ${0,1}^r without {xi}$, which excludes the one assignment $xi$. For $r=2$ and $xi=(1,1)$ it is the clause $not x or not y$. Let $cal(K)_2$ be the language of all clauses with one or two literals.

#lemma[
  For every $k>=1$ we have $N_(cal(T))(k)=S_k union {0}$ and $Gamma(k) subset.eq N_(cal(K)_2)(k) subset.eq N_(cal(T))(k)$. The number of independent sets of a graph on $k$ vertices is the count of the formula that has the clause $not x_u or not x_v$ for each edge $u v$.
] <as-formulas>
#proof[
  The graph of the affine forms defining the tests is a $k$-dimensional affine plane. Its cube points correspond bijectively to solutions, so every positive count belongs to $S_k$ by @intro. The constant test $2 in {0,1}$ gives zero. The converse is in @controls.

  The edge clauses describe independent sets. To express $not x or not y$, $x or y$ and $not x or y$ as tests use $x+y$, $x+y-1$ and $y-x$ respectively. For $x$ and $not x$ use $x-1$ and $-x$.
]

*Exact counts for 2-CNF.* Lushnikov #cited("Lus")[Theorem 1 and Algorithm 1, pp. 86–87] states that every positive count occurs without negations on the same variables. He gives an algorithm without a proof of correctness. We deduce this and the identity
$ N_(cal(K)_2)(k)={0,1,dots,k} union Gamma(k) quad (k>=1) $
using the bijection in Rowlands #cited("Row")[Lemma 2.6 and the observation after Definition 3.1, pp. 8–9].

Given a satisfiable 2-CNF, complement variables to make the all-zero assignment a solution. Delete variables always zero and identify those agreeing in every solution. Call a class selected if set to one. Put $u<=v$ if every solution selecting $v$ selects $u$. This is a partial order by the identifications. Two classes are incompatible if no solution selects both. Incompatibility passes upwards in both arguments.

Each solution selects a downward closed set without incompatible pairs. Conversely, after complementation each clause forces a zero, expresses an implication or forbids a pair. Thus each such set gives a unique solution by setting the deleted variables to zero and precisely the selected classes to one.

Join distinct classes if comparable or incompatible. The maximal elements of each such downward closed set form an independent set in this graph. Conversely, the downward closure of an independent set has that set as its maximal elements and cannot contain an incompatible pair by upward inheritance.

Hence every positive count is a graph count on at most $k$ vertices. If the count exceeds $k$, use Erdős and Erné’s operation #cited("EE")[p. 236] to reach exactly $k$ vertices (@selectors). For $1<=c<=k$ a clique on $c-1$ vertices with the other variables forced to zero gives count $c$. Complementing all variables makes the edge and unit clauses positive. Contradictory units give zero.

Across dimensions the densities are exactly $cal(G) union {0}$. Replace each forced zero by a disjoint triangle, which contributes the same factor $4 slash 8=1 slash 2$ #cited("BBG")[proof of Proposition 11, p. 10].

Two operations on relations play different roles. _Identifying_ coordinates removes repetitions from the variables of a constraint. For a surjection $pi:[r] arrow.r [s]$ define the _minor_ $R_pi$ to consist of the $z in {0,1}^s$ with $(z_(pi(1)),dots,z_(pi(r))) in R$. The set $cal(L)^*$ of all minors includes the original relations and their coordinate permutations. A constraint with repeated variables can be written on distinct variables using a minor, and conversely. Thus $N_(cal(L)^*)=N_(cal(L))$.

_Fixing_ coordinates leaves a smaller problem on the other variables. For $B subset.eq [r]$ and $beta in {0,1}^B$, the _restriction_ $R|_beta$ consists of the $y in {0,1}^([r] without B)$ that together with $beta$ give an element of $R$. We call the coordinates outside $B$ _free_ and the restriction _full_ if it allows every assignment to them. Restricting twice still gives a restriction of $R$.

Here _affine_ means affine over $FF_2$, the field of two elements. We allow the empty set as well as solution sets of linear equations. Minors and restrictions preserve affineness, as does conjunction of affine constraints. A nonempty affine relation has $2^e$ elements for some $e$, so a proper affine subset of ${0,1}^s$ has at most $2^(s-1)$ elements. Every subset is affine for $s<=1$. For $s=2$ the only exceptions are the three-element subsets.

A language $cal(L)$ is _conditionally affine_, or satisfies (CA), if the following implication holds for every $R in cal(L)^*$ of arity $r$ and every $B subset.eq [r]$ with $r-abs(B)>=2$. If $R|_beta$ is full for some $beta in {0,1}^B$, then $R|_(beta')$ is affine for every $beta' in {0,1}^B$.

At arity at most two this is automatic, since $B=emptyset$ and a full relation is affine. A three-literal clause fails the condition. Fixing one coordinate to disagree with the excluded assignment gives a full relation. Fixing it to agree leaves a two-literal clause with three elements.

Tests satisfy (CA) at every arity. A minor is still a test and its restrictions have the form $c'_0+sum_(i in.not B)c_i x_i in {0,1}$. If one restriction with at least two free coordinates is full, @width leaves at most one nonzero $c_i$ among them. Every fixing of the same coordinates therefore leaves a relation depending on at most one variable, hence affine.

== Exposure <exposure>
The exposure argument needs a uniform loss whenever we select a constraint. Conditional affineness supplies the same factor as for tests in @width.

#lemma[
  Let $cal(L)$ satisfy (CA). Then every restriction of a relation of $cal(L)^*$ that is not full contains at most $3 slash 4$ of the assignments of its free coordinates.
] <ratio>
#proof[
  Induct on the number $s$ of free coordinates of the restriction $Q$. For $s<=2$, $abs(Q)<=2^s-1<=(3 slash 4) 2^s$. For $s>=3$ fix one more coordinate to 0 or 1, obtaining $Q_0,Q_1$ on the same $s-1>=2$ free coordinates. If neither is full, induction bounds each by $(3 slash 4) 2^(s-1)$. If one is full, the other is affine by (CA) and proper since $Q$ is proper. Its size is at most $2^(s-2)$, so $abs(Q)<=2^(s-1)+2^(s-2)=(3 slash 4) 2^s$.
]

#theorem[
  Let $cal(L)$ satisfy (CA), and let every relation of $cal(L)$ that is not affine have arity at most $r$. Let $0<alpha<=1$ and $t=low(log_(4 slash 3)(1 slash alpha))$. Every formula over $cal(L)$ on $k$ variables with at least $alpha 2^k$ solutions has a set of at most $r t$ variables, the _controls_, such that for each assignment of the controls the number of solutions that extend it is zero or a power of two. In particular every $c in N_(cal(L))(k)$ with $c>=alpha 2^k$ is a sum of at most $2^(r t)$ powers of two.
] <power-sums>
#proof[
  Write each constraint with distinct variables and a relation of $cal(L)^*$. Minors of affine relations are affine, so every constraint whose relation is not affine has at most $r$ variables. Take the variables uniform and independent.

  Starting with $E_0=emptyset$, we expose only constraints that might still leave a nonaffine relation. Given the exposed variables $E_i$, call a constraint _eligible_ if its relation is nonaffine, at least two variables lie outside $E_i$, and no assignment to its variables in $E_i$ makes the remaining restriction full. Choose an eligible constraint $K_i$ and add its variables to $E_i$ to obtain $E_(i+1)$. When none is eligible, stop and take the final set $E$ as controls.

  For every assignment to $E_i$, the conditional probability of $K_i$ is at most $3 slash 4$ by @ratio. All preceding constraints $K_0,dots,K_(i-1)$ are decided by $E_i$. Thus adding $K_i$ reduces the probability of satisfying the chosen constraints by a factor of at most $3 slash 4$. After $i+1$ steps this probability is at most $(3 slash 4)^(i+1)$ and at least $alpha$, since every solution satisfies the chosen constraints. There are at most $t$ steps, each exposing at most $r$ variables.

  Fix any assignment $gamma$ to the controls. A constraint now gives an affine restriction if it was affine to start with or if at most one variable remains. Every other constraint stopped being eligible because some fixing of its controls gives a full restriction. By (CA) the restriction under $gamma$ is affine as well. The common solutions extending $gamma$ therefore form an affine set of size zero or a power of two. Sum over the at most $2^(r t)$ choices of $gamma$.
]

For 2-CNF the short sums already follow from Akmal and Williams #cited("AW")[proof of Theorem 3.1]. Exposing a maximal family of disjoint clauses leaves at most one fresh variable per clause. Here only the exposed constraints need bounded arity, supplied for tests by @width. We can even add arbitrary linear equations over $FF_2$ to clauses of width at most two and use $r=2$ in @power-sums, since every minor of an equation is affine.

== The converse <converse>
Suppose (CA) fails. We will use a full restriction to keep the density high and a nonaffine restriction on the same variables to encode many different counts. The key is to minimize the number of free coordinates. This leaves a particularly simple nonaffine relation.

#lemma[
  Let $s>=2$, and let $Q subset.eq {0,1}^s$ be a relation that is not affine, while every restriction of $Q$ that fixes one coordinate is affine. Then $Q$ has exactly three elements.
] <three-points>
#proof[
  Over $FF_2$ a set is affine exactly when it contains the sum of every three of its points. Indeed, translating a nonempty such set by one of its points gives a set containing zero and closed under addition. Here any three points of $Q$ that agree in some coordinate have their sum in $Q$, by affineness of that slice.

  Choose $a,b,c in Q$ with $a+b+c in.not Q$. Translate by this missing sum, so now $a+b+c=0 in.not Q$. At each coordinate exactly two of $a,b,c$ are one, since they cannot all agree. Partition the coordinates into three blocks $A,B,C$ according as $a,b,c$ respectively are zero there.

  Every $x in Q$ is constant on each block. Indeed if $x$ is one somewhere on $A$, then $x,b,c$ agree there, so $x+b+c=x+a in Q$. If $x$ were zero elsewhere on $A$, then $x,a,x+a$ would agree there and give $0 in Q$. The other blocks are symmetric.

  Thus we can read each nonempty block as one bit. With at most two bits there are only three possible nonzero points, already supplied by $a,b,c$. With three bits we have $011,101,110$. Any further point is $111$ or, up to permutation, $100$. Either implies the other by adding $101$ and $110$ in the slice with first bit one. Hence we also have $010$ by symmetry. Now $100,010,110$ agree in their last bit and sum to zero, a contradiction.
]

#theorem[
  Let $cal(L)$ be a language that does not satisfy (CA). Then there is $b>=1$ such that for every $D$ there is $c>0$ with
  $ abs(N_(cal(L))(k+b) inter [2^k,2^(k+b)])>=c k^D $
  for all large $k$. If the relations of $cal(L)$ have arity at most $r$, then $b<=r-2$.
] <necessary>
#proof[
  Choose a witness to failure of (CA) with as few free coordinates as possible. Let $R in cal(L)^*$ be its relation of arity $r'$. Fixing $B subset.eq [r']$ leaves the coordinates $Y=[r'] without B$ free, with $s=r'-abs(B)>=2$. Write $Q_gamma=R|_gamma$ for $gamma in {0,1}^B$. For some $beta,beta' in {0,1}^B$, $Q_beta$ is full and $Q_(beta')$ is nonaffine. Thus $b=abs(B)>=1$ since a full relation is affine.

  *Step 1. Fixing one more coordinate.* Every restriction of $Q_gamma$ fixing $j in Y$ to $v$ is affine. For $s=2$ only one coordinate remains. For $s>=3$ the same fixing in $Q_beta$ leaves a full relation on $s-1>=2$ coordinates. A nonaffine restriction under $(gamma,v)$ would contradict minimality of $s$.

  *Step 2. Counting the two slices.* By Step 1 and @three-points, every $Q_gamma$ is affine or has three elements. Choose $j in Y$ where the three elements of $Q_(beta')$ do not all agree. Let $d_gamma (v)$ count the elements of $Q_gamma$ taking value $v$ at $j$. Each slice count is zero or a power of two by Step 1. For a full relation both equal $2^(s-1)$. For an affine relation two positive counts must agree since the slices are translates. For a three-element relation they must be 1 and 2, in some order.

  *Step 3. Repeating a slice.* Let $h,m_1,dots,m_h>=1$, $e_0>=0$ be integers and $k=e_0+h+(s-1)(m_1+dots+m_h)$. Share one tuple $z$ of $b$ variables on $B$ across all constraints. For each $l<=h$ use the same variable $w_l$ at coordinate $j$ in $m_l$ copies of $R$. Give each copy its own block of $s-1$ variables on $Y without {j}$. Add $e_0$ unused variables, giving $k+b$ in total. With $z=gamma$ and $w_l=v$, each block in group $l$ has $d_gamma (v)$ independent choices. Thus for fixed $z=gamma$ the count is
  $ 2^(e_0) product_(l=1)^h (d_gamma (0)^(m_l)+d_gamma (1)^(m_l)). $
  This is $2^k$ if $Q_gamma$ is full, and $2^(e_0) product_l (2^(m_l)+1)$ if $Q_gamma$ has three elements. In all other cases each factor is zero or a power of two by Step 2. Let $A>=1$ and $a>=1$ count the full and three-element restrictions respectively. The total is
  $ A 2^k+a 2^(e_0) product_(l=1)^h (2^(m_l)+1)+sum_gamma theta_gamma 2^(f_gamma), quad theta_gamma in {0,1}, quad 0<=f_gamma<=k, $
  where the sum is over the other $gamma$.

  *Step 4. Recovering the repetitions.* For $m_1<dots<m_h$, the number $g=2^(e_0) product_l (2^(m_l)+1)$ determines the parameters. Recover $2^(e_0)$ as the highest power of two dividing $g$. Subtract one from the odd part. This leaves the sum of $2^(m_(l_1)+dots+m_(l_i))$ over nonempty index sets ${l_1,dots,l_i}$. Only the singleton ${1}$ gives the least exponent $m_1$, so it can be read off. Divide the odd part by $2^(m_1)+1$ and repeat.

  It remains to keep the other summands from concealing these choices. We may take $D$ to be a positive integer. Set $h=2^b+D$, $nu=low(k slash (2(s-1)h^2))$ and choose $(l-1)nu<m_l<=l nu$ for each $l$. These $nu^h$ vectors have strictly increasing entries. Since $(s-1)sum_l m_l<=(s-1)nu h^2<=k slash 2$, we have $e_0=k-h-(s-1)sum_l m_l>=0$ for $k>=2h$.

  The data $(theta_gamma,f_gamma)_gamma$ in the last sum take at most $(k+2)^(2^b)$ values, recording zero by one fixed choice of $f_gamma$. For fixed data, different vectors $m$ give different counts by Step 4. Hence at least $nu^h slash (k+2)^(2^b)$ counts occur in $[2^k,2^(k+b)]$. For large $k$ this is at least $c k^(h-2^b)=c k^D$ for some $c>0$.

  If the relations of $cal(L)$ have arity at most $r$, then so have those of $cal(L)^*$, and $b=r'-s<=r-2$.
]

#proof(of: [@sorting])[
  *Sparsity.* Let $Sigma$ be the set of densities of $cal(L)$. For $r=0$ only zero and one are possible. Otherwise write each constraint on distinct variables with a relation of $cal(L)^*$. Excluding each forbidden tuple by a clause gives width at most $r$, and unused variables leave the density unchanged. Thus $Sigma$ contains no infinite increasing sequence by Tantau #cited("Tan")[Theorem 1.1].

  For each $x$ in the closure of $Sigma$ some rational $q<x$ has $(q,x) inter Sigma=emptyset$, or an increasing sequence in $Sigma$ would approach $x$ from below. Thus $x=inf(Sigma inter (q,infinity))$, so the closure is countable. Given $epsilon>0$, cover its $i$-th element by an open interval of length $epsilon 2^(-i)$ for $i>=1$. Compactness gives a finite subcover with $m_epsilon$ intervals. An interval of length $ell$ contains at most $ell 2^k+1$ values $a slash 2^k$. Hence $abs(N_(cal(L))(k))<=epsilon 2^k+m_epsilon$, giving $abs(N_(cal(L))(k))=o(2^k)$.

  *Polynomial growth.* By @power-sums, (CA) gives the claimed short sums. Sums of at most $T$ powers of two bounded by $2^k$ give at most $(k+2)^T$ counts. Conversely, if (CA) fails, @necessary gives a single threshold $2^(-b)$ above which the number of counts on $k+b$ variables is at least $c k^D$ for all large $k$, for every $D$. This excludes any polynomial bound.

  The third item is @necessary, together with $r>=3$, since a language whose relations have arity at most two satisfies (CA) (@formulas).
]

== Arity three and Post's lattice <post>
For relations of arity at most three the condition (CA) fails only for the clauses with three literals.

#proposition[
  Let $cal(L)$ be a language whose relations have arity at most three. If $cal(L)$ contains no clause with three literals, then it satisfies (CA). If it contains one, then $2^k+Gamma(k) subset.eq N_(cal(L))(k+1)$ for every $k>=1$, and no polynomial in $k$ bounds the number of counts in $N_(cal(L))(k+1)$ that are at least $2^k$.
] <arity-three>
#proof[
  The ternary relations of $cal(L)^*$ are the relations of $cal(L)$ with permuted coordinates, and the others have arity at most two. Let $R in cal(L)^*$ and $B$ be as in the definition of (CA). If $B=emptyset$, there is nothing to prove, since a full relation is affine. Otherwise $R$ is ternary, $B$ has one element, $R|_beta$ is full for one value $beta$, and $R|_(beta')$ for the other value is a subset of ${0,1}^2$. It is affine unless it has three elements. So (CA) can fail only if $R$ has $4+3=7$ elements, that is, if $R$ is a clause with three literals.

  Let $R={0,1}^3 without {xi}$ be in $cal(L)$. Two of $xi_1,xi_2,xi_3$ are equal, say $xi_i=xi_j=sigma$, and let $l$ be the third index. For a graph on ${1,dots,k}$ take the variables $x_1,dots,x_k,w$ and, for each edge $u v$, the constraint $R$ with $w$ at the coordinate $l$ and $x_u,x_v$ at $i,j$. If $w!=xi_l$, all constraints hold, which gives $2^k$ solutions. If $w=xi_l$, the constraint of $u v$ fails exactly when $x_u=x_v=sigma$, so the solutions correspond to the independent sets ${u : x_u=sigma}$. So the count is $2^k$ plus the number of independent sets. Akmal and Williams add a variable to every clause in the same way to prove hardness #cited("AW")[proof of Proposition 7.8]. By @growth, for every $d$ the set $Gamma(k)$ has at least $c k^(2^d-1)$ elements for some $c>0$ and all large $k$.
]

For Kovács and Nagy’s Question 8.1 #cited("KN")[pp. 16–17], adjoin the same $r-2$ new vertices to every graph edge. The resulting $r$-uniform hypergraph on $k+r-2$ vertices has $(2^(r-2)-1)2^k+a$ independent sets if the graph has $a$. Only sets containing all new vertices must avoid graph edges. Thus for $r>=3$ at least $abs(Gamma(k))$ counts occur above density one half.

An operation $f:{0,1}^m arrow.r {0,1}$ _preserves_ $R$ if applying $f$ coordinatewise to any $m$ members of $R$ gives a member of $R$. A _clone_ contains all projections and is closed under composition. For a clone $C$, write $"Inv"(C)$ for the language of relations preserved by every operation of $C$. Conversely, $"Pol"(cal(L))$ is the clone of operations preserving every relation of $cal(L)$.

For Post’s classification of Boolean clones #cited("Post")[Introduction, p. 5] we follow the account and notation of Böhler, Creignou, Reith and Vollmer #cited("BCRV")[pp. 1 and 4, Figures 1 and 2]. Upright letters distinguish the names from our other notation. The clones $"E"$, $"V"$ and $"N"$ are generated by the two constants together with $and$, $or$ and $not$ respectively. For $n>=2$, $"S"_0^n$ and $"S"_1^n$ consist of the operations preserving $x_1 or dots or x_n$ and $not x_1 or dots or not x_n$ respectively #cited("Boh")[Proposition 3.20, and Figure 3.5 for the dual]. Write $"maj"$ for majority of three arguments.

#corollary[
  Let $C$ be a clone.
  + If $C$ contains the operation $x plus.o y plus.o z$, addition modulo two, then every count of $"Inv"(C)$ is zero or a power of two.
  + If $C$ contains $"maj"$, then every count of $"Inv"(C)$ on $k$ variables is the count of a formula over $cal(K)_2$ on $k$ variables. So for $0<alpha<=1$ every count $q>=alpha 2^k$ is a sum of at most $4^t$ powers of two, with $t$ as in @sorting, and there are $O(k^(2^d-1))$ such counts, with $d$ as in @growth.
  + Otherwise $"Inv"(C)$ contains a relation of arity at most four that does not satisfy (CA). There is $b in {1,2}$ such that for every $D$ there is $c>0$ with $abs(N_("Inv"(C))(k+b) inter [2^k,2^(k+b)])>=c k^D$ for all large $k$.
  So the counts of $"Inv"(C)$ above each density are sums of boundedly many powers of two, or polynomially many, exactly when $C$ contains $"maj"$ or $x plus.o y plus.o z$.
] <coclones>
#proof[
  Choosing variables in a constraint commutes with applying an operation coordinatewise. Also, preservation passes to intersections. Hence the solution relation $R subset.eq {0,1}^k$ of every formula over $"Inv"(C)$ is itself preserved by $C$.

  *Addition.* Suppose $C$ contains $x plus.o y plus.o z$ and take $a in R$ if $R$ is nonempty. For $x,y in R$ also $x plus.o y plus.o a in R$, so $R plus.o a$ is closed under addition. It is a linear subspace of $FF_2^k$, and $abs(R)$ is a power of two.

  *Majority.* Suppose $C$ contains $"maj"$ and $k>=2$. Then membership in $R$ can be tested two coordinates at a time. Indeed suppose each pair of coordinates of $x in {0,1}^k$ agrees with some element of $R$. We show by induction on $abs(I)>=2$ that some element agrees with $x$ throughout $I subset.eq [k]$. For $abs(I)>=3$ take distinct $i_1,i_2,i_3 in I$ and choose $a^l in R$ agreeing with $x$ on $I without {i_l}$. At least two agree at each coordinate of $I$, so $"maj"(a^1,a^2,a^3) in R$ agrees on all of $I$. Taking $I=[k]$ gives $x in R$.

  Each two-coordinate projection is defined by the clauses excluding the missing pairs. For $k=1$ at most two one-literal clauses suffice. Thus $R$ is the solution set of a formula over $cal(K)_2$ on the same variables. Apply @power-sums with $r=2$ for the short sums and @as-formulas and @growth for the bound $O(k^(2^d-1))$.

  *Locating the remaining clones.* Suppose $C$ contains neither operation. We use the list of all clones #cited("BCRV")[Figures 1 and 2] to place $C$ inside one of five clones. For each of these five we will give a preserved relation violating (CA).

  First discard $"BF"$, $"R"_0$, $"R"_1$, $"R"_2$, $"D"$, $"D"_1$ and $"L"$, $"L"_0$, $"L"_1$, $"L"_2$, $"L"_3$. They contain $x plus.o y plus.o z$, which preserves $0$ and $1$, is self-dual and affine.

  The clones $"M"$, $"M"_0$, $"M"_1$, $"M"_2$, $"D"_2$ and the eight clones $"S"_0^2$, $"S"_(02)^2$, $"S"_(01)^2$, $"S"_(00)^2$, $"S"_1^2$, $"S"_(12)^2$, $"S"_(11)^2$, $"S"_(10)^2$ contain $"maj"$. Indeed majority is monotone and self-dual and preserves $0$ and $1$. It preserves every binary relation, including $x or y$ and $not x or not y$. Of three pairs in the relation, at least two agree with the result in each coordinate. One therefore agrees in both.

  Of the remaining clones, $"S"_0^n$, $"S"_(02)^n$, $"S"_(01)^n$, $"S"_(00)^n$ for $n>=3$ and $"S"_0$, $"S"_(02)$, $"S"_(01)$, $"S"_(00)$ lie in $"S"_0^3$. Indeed preserving $x_1 or dots or x_n$ implies preserving its minor $x or y or z$. The other clones in this list lie in $"S"_0^n$ or in $"S"_0$, which lies in every $"S"_0^n$ #cited("BCRV")[Figures 1 and 2]. Their duals lie in $"S"_1^3$. Also $"V"_0$, $"V"_1$, $"V"_2$ lie in $"V"$, the clones $"E"_0$, $"E"_1$, $"E"_2$ and $"I"$, $"I"_0$, $"I"_1$, $"I"_2$ in $"E"$, and $"N"_2$ in $"N"$.

  *Witnesses.* Thus $C$ lies in one of $"S"_0^3$, $"S"_1^3$, $"E"$, $"V"$ and $"N"$. A relation preserved by the larger clone belongs to $"Inv"(C)$. For the first two use $x or y or z$ and $not x or not y or not z$ respectively. For $"E"$ use $not x or not y or z$. It contains $000$ and $111$ and is closed under coordinatewise $and$, since $x and y<=z$ and $x' and y'<=z'$ give $(x and x') and (y and y')<=z and z'$. Dually $"V"$ preserves $x or y or not z$. All four are three-literal clauses and fail (CA) by @formulas.

  For $"N"$ use the relation $Q subset.eq {0,1}^4$ on $(z_1,z_2,x,y)$ that allows all $x,y$ if $z_1=z_2$, requires $not x or not y$ at $(z_1,z_2)=(0,1)$ and requires $x or y$ at $(1,0)$. It contains $0000$ and $1111$ and is closed under simultaneous complementation. Thus it is preserved by the constants, projections and their negations, the operations of $"N"$ #cited("BCRV")[p. 5]. The restriction at $(0,0)$ is full and that at $(0,1)$ has three elements, violating (CA).

  In each case the single witness relation has arity at most four. Its formulas are formulas over $"Inv"(C)$, so @necessary applies with $b<=2$.

  The last statement follows, since sums of at most $T$ powers of two give at most $(k+2)^T$ counts on $k$ variables.
]

The first two cases of @coclones use known descriptions of two of Schaefer's classes. Affine relations arise in the first case and relations defined by clauses with at most two literals in the second. Böhler credits these facts to Creignou, Khanna and Sudan #cited("Boh")[Proposition 3.15]. We included the proofs for completeness.

For a fixed co-clone, the logarithm of the number of its $k$-ary relations is bounded by a polynomial in $k$ or grows exponentially. H. Chen #cited("HChe")[Theorem 4.1 and proof] gives this dichotomy over ${0,1}$, where the polynomial bound holds exactly when the clone contains $x plus.o y plus.o z$ or a near-unanimity operation of some arity. The relations preserved by all operations of an algebra are the subuniverses of its powers. Berman, Idziak, Marković, McKenzie, Valeriote and Willard #cited("BIMMVW")[Corollary 3.11 and Theorem 3.12] give the dichotomy for finite algebras.

Counting possible sizes gives a different boundary. For instance, $"S"_(00)^3$ contains the four-argument near-unanimity operation that is one when at least two arguments are one #cited("BCRV")[Figure 1]. Yet every operation of this clone preserves $x or y or z$, while $"maj"$ maps $100,010,001$ to $000$.

For any language $cal(L)$, having either operation in $"Pol"(cal(L))$ suffices for both counting bounds. Indeed $cal(L) subset.eq "Inv"("Pol"(cal(L)))$, so @coclones applies. The next two bounded-arity languages show why the converse needs the whole co-clone.

#proposition[
  Let $"P"_3$ be the set of $x in {0,1}^3$ with $x_1+x_2+x_3=0$ in $FF_2$, and let $"OR"_2$ and $"OR"_3$ be the relations $x or y$ and $x or y or z$. Then $"Pol"({"OR"_2,"P"_3})$ and $"Pol"({"OR"_2,"P"_3,"OR"_3})$ both consist of the projections. The first language satisfies (CA), and the second does not.
] <clone-bounded>
#proof[
  Let $f$ of arity $m$ preserve $"P"_3$. For $a,b in {0,1}^m$ the triples $(a_i,b_i,a_i plus.o b_i)$ lie in $"P"_3$, so $f(a) plus.o f(b) plus.o f(a plus.o b)=0$. Hence $f$ is linear over $FF_2$, $f=plus.o.big_(i in J) x_i$ with $J$ the set of $i$ for which $f$ is one at the $i$-th unit vector. Suppose that $f$ also preserves $"OR"_2$, and apply it to $m$ elements $x^1,dots,x^m$ of $"OR"_2$. If $J=emptyset$, then $f$ is zero and gives $(0,0)$. If $abs(J)$ is even and positive, all $x^i=(1,1)$ give $(0,0)$. If $abs(J)$ is odd and at least three, take $x^i=(1,0)$ and $x^(i')=(0,1)$ for two indices $i,i' in J$ and $x^l=(1,1)$ for the others. Each coordinate of the result is the sum of $abs(J)-1$ ones, which is zero. So $abs(J)=1$, and $f$ is a projection. Projections preserve every relation, so both languages have the clone of projections.

  The minors of $"OR"_2$ are $"OR"_2$ and ${1}$. Those of $"P"_3$ are affine. Restrictions of affine relations are affine, and a restriction of $"OR"_2$ to two free coordinates is $"OR"_2$ itself, which is not full. So ${"OR"_2,"P"_3}$ satisfies (CA). The clause $"OR"_3$ does not (@formulas).
]

By @sorting, at every fixed positive threshold the first language has polynomially many counts, each a sum of boundedly many powers of two. For the second language both bounds fail already at threshold $1 slash 2$. Indeed @arity-three rules out a polynomial bound there, and sums of at most $T$ powers of two would give at most $(k+2)^T$ counts on $k$ variables. So for languages of bounded arity these properties are not determined by the clone.

== Unbounded arity <unbounded>
For unbounded arity, @necessary still makes (CA) necessary for polynomial growth above each density. Tests satisfy (CA) and have short sums by @controls. The next example separates these conclusions. Equations modulo three have polynomially many large counts, yet the number of binary ones in such a count can grow without bound.

#proposition[
  Let $cal(M)$ be the language of the relations $R subset.eq {0,1}^r$, for all $r>=1$, that are given by one equation $a_1 x_1+dots+a_r x_r equiv b$ modulo three with $a_1,dots,a_r in {1,2}$ and $b in {0,1,2}$. Then $cal(M)$ satisfies (CA). For every $alpha>0$ the number of counts in $N_(cal(M))(k)$ that are at least $alpha 2^k$ is at most $sum_(c=0)^(low(log_2 (1 slash alpha))) 3^c (k+1)^(3^c-1)$. For $m equiv 3$ modulo six the equation $x_1+dots+x_m equiv 0$ modulo three has $(2^m-2) slash 3$ solutions, a number with $(m-1) slash 2$ binary ones, and the densities $(1-2^(1-m)) slash 3$ increase strictly with $m$.
] <modular>
#proof[
  *Conditional affineness.* Identifying coordinates adds coefficients, so a minor is given by $a'_1 z_1+dots+a'_s z_s equiv b$ with $a'_j in {0,1,2}$. Fixing all coordinates outside $Y$ leaves $sum_(j in Y) a'_j z_j equiv b'$. If any $a'_j$ on $Y$ is nonzero, changing $z_j$ changes the sum. A full restriction therefore requires all these coefficients to vanish. Every fixing then leaves a full or empty relation, hence an affine one.

  *Counting.* A formula over $cal(M)$ gives linear equations over $FF_3$, and we count solutions in ${0,1}^k$. A count of at least $alpha 2^k$ implies solvability. Choose $c$ equations whose left sides form a basis of the span of all left sides. The others follow. In the affine solution space of dimension $k-c$ over $FF_3$, some $k-c$ coordinates determine all others. Thus at most $2^(k-c)$ solutions are binary, giving $c<=log_2 (1 slash alpha)$.

  For fixed $c$, the binary count depends only on the right sides and the multiplicities of the possible column vectors in $FF_3^c$. The multiplicities sum to $k$, so at most $3^c (k+1)^(3^c-1)$ choices suffice.

  With $zeta=e^(2 pi i slash 3)$ the number of subsets of ${1,dots,m}$ whose size is divisible by three is $(1 slash 3)sum_(j=0)^2 (1+zeta^j)^m$. As $1+zeta$ and $1+zeta^2$ are $e^(plus.minus pi i slash 3)$, this is $(2^m+2 cos(m pi slash 3)) slash 3$, which is $(2^m-2) slash 3$ for $m equiv 3$ modulo six. Such an $m$ is odd, and $(2^m-2) slash 3=sum_(i=0)^((m-3) slash 2) 2^(2i+1)$. The density $(1-2^(1-m)) slash 3$ increases with $m$.
]

Adding a power of two raises the number of binary ones by at most one. Since $(1-2^(1-m)) slash 3>=1 slash 4$, even at threshold $1 slash 4$ the modular counts need unboundedly many powers of two. Thus with unbounded arity the polynomial bound in @sorting no longer implies the short sums, even with any bound depending only on $alpha$. The same example gives an infinite increasing sequence of densities. Whether (CA) alone ensures polynomial growth above every density remains open.

= Order type and thresholds <thresholds>
Tantau sketched well-ordering and the weak AC#super[0] threshold test for bounded arity on finite domains, asking about unbounded arity #cited("TanA")[Proposition 6.2 and discussion, v1, pp. 28–29 and v2, p. 38]. Later versions suggest the finite-language case #cited("TanA")[v3, p. 39 and v4, pp. 43–44].

Zha’s draft #cited("Zha")[Theorem 11 and p. 13] gives both results for finite languages on finite domains by expanding forbidden tuples. For tests, even with unbounded arity and coefficient size, @width bounds the support of each test at any fixed positive density.

== Order type <order-type>

Balister, Bollobás and Gunderson #cited("BBG")[Theorems 1 and 12, Question 13] proved closedness and reverse well-ordering of bounded-rank independence densities with zero and asked for the order type at rank $r>=2$. Zha’s draft #cited("Zha")[Theorem 4, Corollary 6 and p. 7] gives $omega^(omega^(r-1))+1$ for countable hypergraphs of rank at most $r$ and finite clause sets of width at most $r$, at each fixed bias in $(0,1)$. For finite graphs alone the type is $omega^omega$.

At fair bias and width two this confirms Tantau’s guess #cited("Tan")[p. 2:12]. Akmal asks for a simple description of the set of satisfaction probabilities itself at small fixed widths #cited("Akm")[Open Problem 5, p. 92]. We give a direct proof of the order type in @test-order, using graphs for the lower bound and tests for the upper bound.

For a set $X$ of real numbers with no infinite increasing sequence, every nonempty subset has a largest element. Reading downwards gives a well-order with ordinal _order type_ $"otp"(X)$. We use three facts.

+ A subset of $X$ has order type at most $"otp"(X)$.
+ Suppose $X=union.big_(m>=0) X_m$, where no $X_m$ contains an infinite increasing sequence and all elements of $X_m$ exceed all elements of $X_n$ for $m<n$. An increasing sequence in $X$ would eventually stay in one $X_m$. Thus $X$ too has no infinite increasing sequence, and $"otp"(X)$ is the supremum of the sums $"otp"(X_0)+dots+"otp"(X_n)$.
+ If a well-order of type $lambda$ maps to $X$ by a function $g$ with $g(u)>g(v)$ whenever $u$ precedes $v$, then $"otp"(X)>=lambda$.

#lemma[
  Let $T>=1$, and let $B_T$ be the set of numbers in $(0,1]$ whose binary expansion is finite and has at most $T$ ones. Every sum of at least one and at most $T$ numbers $2^(-i)$ with $i>=0$ that is at most one lies in $B_T$. The set $B_T$ contains no infinite increasing sequence, and $"otp"(B_T)<=omega^T$.
] <weight-type>
#proof[
  A sum of at most $T$ numbers $2^(-i)$ is $2^(-j)$ times a sum of as many powers of two, for large $j$. As noted after @modular, the latter has at most $T$ binary ones. This proves the first claim.

  For the order type, group the numbers by their first binary one. Let $X_m=B_T inter [2^(-m),2^(1-m))$ for $m>=0$. These sets partition $B_T$ as in the second fact. For $T=1$ each $X_m={2^(-m)}$ and $"otp"(B_1)=omega$.

  Now let $T>=2$ and assume the result for $T-1$. We have $X_0={1}$. In $X_m$ for $m>=1$, subtract $2^(-m)$. This preserves order and leaves zero and the elements of $B_(T-1)$ below $2^(-m)$. By the first fact $X_m$ has no infinite increasing sequence and $"otp"(X_m)<=omega^(T-1)+1$. Each sum through $X_n$ is at most $(omega^(T-1)+1) dot (n+1)=omega^(T-1) dot (n+1)+1<omega^T$. The second fact gives both conclusions.
]

#proof(of: [the first item of @test-order])[
  _Upper bound._ Treat the largest set $X=cal(S)$. At any fixed threshold $0<alpha<=1$, @controls and the proof of @sparse express each $a>=alpha 2^k$ in $S_k$ as a sum of at most $T$ powers of two with exponents at most $k$, for some $T$ depending only on $alpha$. Dividing by $2^k$ puts all such densities in $B_T$ by @weight-type. An infinite increasing sequence would have a positive second term $alpha$ and remain thereafter in this $B_T$, which is impossible.

  Partition the positive densities into $X_0={1}$ and $X_m=cal(S) inter [2^(-m),2^(1-m))$ for $m>=1$. Applying the preceding bound at $alpha=2^(-m)$ gives each part order type less than $omega^omega$. The same holds for each finite sum. Thus $"otp"(cal(S) without {0})<=omega^omega$ by the second fact. Appending zero gives $"otp"(cal(S))<=omega^omega+1$.

  _Lower bound._ Treat the smallest set $X=cal(G) union {0}$. For every $D>=1$ we encode lexicographically ordered $D$-tuples of nonnegative integers by decreasing graph densities. A star with $A-1>=0$ edges has $2^(A-1)+1$ independent sets, giving density $1 slash 2+2^(-A)$. Disjoint union multiplies densities. For $b=(b_1,dots,b_D)$ put $A_j=3j+b_1+dots+b_j$. The disjoint union of stars with $A_1-1,dots,A_D-1$ edges has density
  $ g(b)=product_(j=1)^D (1/2+2^(-A_j))=2^(-D) product_(j=1)^D (1+2^(1-A_j)) in cal(G). $
  The gaps of at least three in the $A_j$ make the first differing entry decisive. Suppose $b$ precedes $b'$ and let $j$ be the first index with $b_j<b'_j$. Put $A=A_j$ and $rho=2^(-A)<=1 slash 8$. The factors before $j$ agree. Since $A'_i>=A+1+3(i-j)$ for $i>=j$, the remaining factors satisfy
  $ product_(i>=j)(1+2^(1-A'_i))<=product_(l>=0)(1+rho 8^(-l))<=exp(8 rho slash 7)<=1+8/7 rho+(8/7 rho)^2<1+2 rho<=product_(i>=j)(1+2^(1-A_i)). $
  Here we used $exp(x)<=1+x+x^2$ for $0<=x<=1$ and $8 slash 7+(64 slash 49) rho<2$. So $g(b)>g(b')$. The lexicographic order on $D$-tuples of nonnegative integers has order type $omega^D$, so $"otp"(cal(G))>=omega^D$ by the third fact. Hence $"otp"(cal(G))>=omega^omega$, and with the least element $0$ we get $"otp"(cal(G) union {0})>=omega^omega+1$.
]

== Threshold locality <locality-sec>
On a finite variable set $Omega$, a _constraint_ $(Y,C)$ with $Y subset.eq Omega$ and $C subset.eq {0,1}^Y$ accepts $x$ if $x|_Y in C$. Its _width_ is $abs(Y)$. At width zero it accepts every assignment or none.

For a finite set $I$ of constraints let $"Pr"(I)$ be the fraction of assignments satisfying all of them. Removing constraints can only increase this fraction. For $H subset.eq Omega$ and $beta in {0,1}^H$, let $I|_beta$ be the constraints on $Omega without H$ obtained by substituting $beta$ in each constraint. Averaging gives
#eq[$ "Pr"(I)=2^(-abs(H)) sum_(beta in {0,1}^H) "Pr"(I|_beta). $] <average>

For $w>=1$ the set $Sigma_w$ of probabilities for width at most $w$ is the corresponding clause spectrum. Exclude each forbidden assignment by a clause, using contradictory units for an impossible constraint of width zero. Thus $Sigma_w$ contains no infinite increasing sequence #cited("Tan")[Theorem 1.1]. The same holds for $Sigma_0={0,1}$.

#theorem[
  Let $w>=0$ and $0<alpha<=1$. There is a number $s_w (alpha)>=1$ such that every finite set $I$ of constraints of width at most $w$ satisfies $"Pr"(I)>=alpha$ if and only if $"Pr"(J)>=alpha$ for every $J subset.eq I$ with at most $s_w (alpha)$ elements.
] <locality>
#proof[
  This follows from Tantau’s locality lemma #cited("Tan")[Lemma 1.5]. Lift a witnessing set of clauses to the constraints that supplied them. For completeness we give a direct induction on $w$. If $"Pr"(I)<alpha$ we seek a bounded subset with probability below $alpha$. At width zero one constraint suffices.

  Let $w>=1$ and let $alpha'$ be the largest element of $Sigma_w$ below $alpha$, which exists since $0 in Sigma_w$. Put $eta=(alpha-alpha') slash 2$ and let $s'$ be the maximum of $s_(w-1)(j eta)$ for integers $j>=1$ with $j eta<=1$.

  Choose an integer $q$ with $(1-2^(-w))^q<alpha$. Discard constraints that always hold. Take a maximal family $K$ with disjoint variable sets. If $abs(K)>=q$, any $q$ members suffice by independence since each holds with probability at most $1-2^(-w)$.

  Otherwise the variables of $K$ form a set $H$ of size at most $w(q-1)$ meeting every positive-width constraint. For each assignment $beta$ on $H$, the width of $I|_beta$ is at most $w-1$. Let $t_beta$ be the least multiple of $eta$ strictly above $"Pr"(I|_beta)$.

  If $t_beta<=1$, induction gives at most $s'$ restricted constraints with joint probability below $t_beta$. Keep one original constraint for each. For $t_beta>1$ keep none. The union $J$ of $K$ and the constraints kept over all $beta$ has size at most $q-1+2^(w(q-1)) s'$ and satisfies $"Pr"(J|_beta)<t_beta$ for every $beta$. Hence by @average
  $ "Pr"(J)<2^(-abs(H)) sum_beta t_beta<="Pr"(I)+eta<=alpha'+eta<alpha. $

  Thus $s_w (alpha)=max(q,q-1+2^(w(q-1)) s')$ suffices.
]

Zha #cited("Zha")[Lemma 5, pp. 5–6] gives locality for bounded patterns on a finite alphabet with independent variables whose laws come from a fixed finite list and have full support. The bounds are effective for rational laws and algebraic thresholds. We cite them for comparison and have not checked them.

#theorem[
  Let $0<alpha<=1$, and let $w$ be such that every test with more than $w$ nonzero coefficients passes with probability less than $alpha$, which exists by @width. Then a system of tests on $k$ variables has at least $alpha 2^k$ solutions if and only if each of its subsystems of at most $s_w (alpha)$ tests has.
] <test-locality>
#proof[
  If any test uses more than $w$ variables, it witnesses failure alone. Otherwise apply @locality on the supports of the tests.
]

== Circuits <circuits>
A system of $m$ tests on $k$ variables with integer coefficients is written as $m$ records of $(k+2)L$ bits, one for each test. The record of test $j$ holds the integers $c_(j,0),c_(j,1),dots,c_(j,k+1)$ in this order, each in binary in two's complement with $L$ digits, and the test is
#eq[$ c_(j,0)+c_(j,1)x_1+dots+c_(j,k)x_k in {0,c_(j,k+1)}. $] <integer-test>

A string of $m(k+2)L$ bits _encodes_ a system if every $c_(j,k+1)$ is nonzero. Every test with real coefficients has the same solutions as a test of the form @integer-test, by choosing a rational form as in @controls and clearing denominators.

#proof(of: [the second item of @test-order])[
  Let $w$ be as in @test-locality and $s=s_w (alpha)$. Both are fixed as the input grows. We first describe the operations we need in constant depth and polynomial size.

  Testing an $L$-bit integer for zero takes a negated OR. To check that at most $w$ of $n$ bits are one, forbid each set of $w+1$ ones by negating its AND. The AND of these conditions has size $O(n^(w+1))$. Equality compares corresponding bits. To add two integers, a position receives a carry exactly when both digits are one at some lower position and at least one digit is one at every intervening position. This gives an OR of ANDs. Thus $w$ successive additions sum up to $w+1$ integers of $L$ bits in $L+w$ bits. A Boolean function of boundedly many bits has a depth-three circuit of bounded size.

  For fixed $k,m,L$ take the AND of the following three conditions.
  + Every $c_(j,k+1)$ has a digit equal to one, so the string encodes a system.
  + For every $j$, at most $w$ of the numbers $c_(j,1),dots,c_(j,k)$ are not zero.
  + For every tuple $(j_1,dots,j_s)$ of tests, consider every tuple of sets $Y_l subset.eq {1,dots,k}$ with $abs(Y_l)<=w$. If each $Y_l$ is exactly the support of test $j_l$, require $Psi(chi_1,dots,chi_s)=1$. Here $chi_l$ is the table of test $j_l$ on $Y_l$. Its entry at $gamma in {0,1}^(Y_l)$ says whether $c_(j_l,0)+sum_(v in Y_l, gamma_v=1) c_(j_l,v)$ equals $0$ or $c_(j_l,k+1)$. For these sets $Y_l$, the function $Psi$ accepts exactly when at least a fraction $alpha$ of assignments on $Y_1 union dots union Y_s$ satisfy all the tables.

  The first condition rejects invalid encodings. If the second fails, a single wide test has probability below $alpha$. Otherwise exactly one tuple of sets gives the supports of each tuple of tests. Since the other variables are unused by these tests, the third condition requires at least $alpha 2^k$ solutions for this tuple. Repetitions allow us to represent every nonempty set of at most $s$ tests by a tuple of length $s$. Hence @test-locality proves correctness.

  The depth of the circuit is bounded in terms of $alpha$. There are $m^s$ tuples of tests and at most $(k+1)^(w s)$ tuples of sets. For each pair the tables need at most $s 2^w$ sums and comparisons of numbers of at most $L+w$ digits, the comparison of the sets of variables takes $O(k L)$ gates, and $Psi$ has at most $s 2^w$ input bits. The first two parts have size $O(m k^(w+1)L)$. So the size is at most a constant times a product of powers of $m$, $k$ and $L$, with exponents that depend only on $alpha$. As $N=m(k+2)L$ is at least $3$ and at least each of $m$, $k$ and $L$, the size is at most $N^e$ for some $e$.
]

*One circuit for each input length.* The input length alone need not determine $k,m,L$. Prefix the encoding $z$ with a header to obtain $1^k 0 1^L 0 1^m 0 z$. At most $(N'+1)^3$ triples $(k,L,m)$ give total length $N'$. For each triple take the AND of two checks. At most $N'$ literals check its header, and the circuit above checks the last $m(k+2)L$ bits. At most one header can match. The OR over triples therefore accepts exactly the headed encodings of systems with at least $alpha 2^k$ solutions. This gives one circuit per input length, of depth at most $max(h,2)+2$ and size at most $(N'+1)^3 (N'+2+N'^e)+1$.

The circuits depend on $alpha$ through $w$, $s_w (alpha)$ and $ceil(alpha 2^u)$ for $u<=w s_w (alpha)$. Our proof does not compute $s_w (alpha)$. For rational thresholds @strict gives effective circuits with other constants.

Tantau proves that the weak threshold problem for bounded-width clauses lies in DLOGTIME-uniform AC#super[0]. He credits Williams with observing that the Akmal–Williams algorithm also yields AC#super[0] circuits #cited("Tan")[Theorem 4.1 and p. 2:22]. For our fixed-length integer records we make no claim about circuit uniformity. We do not treat rational coefficients in the input or variable-length records.

== What is open <open>
Does (CA) ensure polynomial growth at every fixed density without an arity bound (@unbounded)? Even at bounded arity the exponent in @sorting can be far from sharp. Affine relations give at most $d+1$ positive counts above or at the threshold in @growth. Tests and width-two clauses give order $k^(2^d-1)$. Whenever $alpha 2^k>k$, the 2-CNF counts at or above this threshold are exactly $Gamma_k (alpha)$ (@formulas). This holds throughout @uniform-law for large $k$. What orders occur for other languages with (CA)?

For clauses of bounded width the complexity of strict comparison depends on $alpha$ #cited("Tan")[Theorem 1.11]. Which other languages admit the bounded witnesses of @strict?

#show: appendices
= Eventual quasi-polynomials <quasi>
#proposition[
  For fixed $alpha$ there are a period $P$ and polynomials $f_0,dots,f_(P-1)$ with rational coefficients, all of degree $2^d-1$ and with the same leading coefficient, such that $abs(S_k (alpha))=f_(k mod P)(k)$ for all large $k$. The same holds for $abs(Gamma_k (alpha))$, possibly with other polynomials.
]
#proof[
  We describe all eligible counts in integer addition and order, then count each by its first description. By @controls, a section of density at least $alpha$ needs only boundedly many controls, say $h$. Record the assignments passing the control-only tests, the bit types present and their multiplicities $mu_tau>=1$. Without the multiplicities only finitely many descriptions remain. A description realized by a section can be used with all positive multiplicities by duplicating or removing bits with their tests. We check the density separately.

  For $Gamma_k (alpha)$ use the endpoints of a maximal matching as controls. A matching of $b$ edges gives density at most $(3 slash 4)^b$, so there are boundedly many endpoints. Every other vertex is adjacent only to controls.

  *Testing the threshold.* For a fixed description the density is $2^(-h) sum_x 2^(-sum_(tau in F(x))mu_tau)$ over feasible $x$, where $F(x)$ is the set of forced types. Increasing any multiplicity can only decrease the density. The vectors $mu$ below the density threshold therefore form an upward closed set with finitely many minimal elements by Dickson's lemma. Thus integer addition and order suffice to test whether the density is at least $alpha$.

  *Testing equality.* Each size is a sum of boundedly many powers of two with exponents linear in $mu$. Replacing two equal powers by the next power takes boundedly many steps, with finitely many patterns of carries. Comparing the resulting binary expansions for two descriptions at the same $k$ therefore also uses only integer addition and order.

  Order description and multiplicity pairs lexicographically. Count those with $h+sum mu_tau=k$ and density at least $alpha$ that come first for their size. This is a counting function of Presburger arithmetic with parameter $k$. Woods #cited("Woo")[Theorem 1.10] gives a piecewise quasi-polynomial, hence eventually a polynomial on each residue class. By @growth each polynomial has degree $2^d-1$. Adding an unused input or isolated vertex doubles the size and preserves density. Thus both counting functions are nondecreasing. Around a full cycle of residue classes the leading coefficients must therefore agree.
]

At $alpha=2^(-d)$ let $c_d$ be the leading coefficient for either family. For $d>=3$ it may also denote the leading coefficient of their difference, positive by @gap. Subtract $(2^d-1) log_2 k$ from @uniform-formula and let $k$ tend to infinity for each $d$. This gives $log_2 c_d=-d(2^d-1)+O(2^d)$ as $d$ grows.

= Estimates for the sparsity bound <rate-proof>
The counting argument in @moving–@rate-scale gives the following bound. Here we prove the auxiliary estimates and give a second joint probability bound.

#theorem[
  There is an absolute constant $M$ such that, for all sufficiently large $k$,
  $ abs(S_k (M k^(-3 slash 2))) <= 2^(k-k^(9 slash 10)). $
  In particular $abs(S_k)=O(2^k k^(-3 slash 2))$.
] <rate>

*Intermediate densities.* The proof in @rate-scale gives the stronger bound
$ abs(S_k (M k^(-3 slash 2))) <= 2^(k-c k slash (L ell)) $
for some absolute $c>0$. The exponent in @rate is the one checked in Lean.

Keep the notation of @moving. In particular $p=a 2^(-k)>=M k^(-3 slash 2)$, $M>=1$ is fixed and $L=log_2 k$. The forms have rational coefficients, by @controls, with allowed values 0 and 1.

== Keeping the values of a few forms <few-forms>

#lemma[
  Let $m>=2$ be even and $b>=1$ an integer. Suppose a family of tests on real affine forms has density greater than
  $ (2 dot 2^(-m) binom(m,m slash 2))^b. $
  We can choose fewer than $b$ forms so that each other form, after subtraction of a linear combination of the chosen ones, has fewer than $b m$ nonzero variable coefficients.
] <few-sums>
#proof[
  Work with the matrix of variable coefficients, one row per form. Choose a largest family of at most $b$ rows for which every nontrivial linear combination has at least $b m$ nonzero entries. The empty family qualifies. If we can choose $b$ rows, they admit $m$ disjoint column bases. Indeed after deleting fewer than $m$ bases we have deleted fewer than $b m$ columns, so no dependence can arise.

  The lemma now follows from Ferber, Jain and Zhao #cited("FJZ")[preprint, Theorem 1.11, p. 5]. Replace bits by signs $2x_i-1$ and partition the columns into $m$ classes each containing a basis. Their point bound with all ranks $b$, summed over at most $2^b$ targets, contradicts the density hypothesis.

  For a direct proof, approximate the columns by rational ones preserving all equalities between subset sums. These equalities define a rational linear space, and the $m$ basis determinants stay nonzero near the given matrix. Thus the bases survive and each fibre of the original sum lies in one fibre of the new sum. Clear denominators to obtain integer columns $v_i$. Each value of $sum_i v_i x_i$ has probability at most
  $ integral_([0,1]^b) product_i abs(cos(pi ⟨v_i,t⟩)) dif t
    <= (2^(-m) binom(m,m slash 2))^b. $
  Indeed for an integer target, integrate the exponential of $2 pi$ times the imaginary unit times the scalar product of $t$ with the difference from the target. The integral selects equality. Averaging over each bit and taking absolute values gives the integrand.

  Keep only the $m$ bases and apply Hölder with exponent $m$ to the product for each basis. In the $m$th power we can drop the absolute values since $m$ is even. On expanding into exponentials, independence of the columns in each basis leaves only the constant term from every column. This gives the second inequality. There are at most $2^b$ targets, contradicting the density assumption.

  Thus fewer than $b$ rows were chosen. Adjoining another row gives a nontrivial combination with fewer than $b m$ nonzero entries. The new row has nonzero coefficient in this combination, which proves the claim.
]

For @moving take $b=40$ and $m=2 ceil(k^(1 slash 10))$. The density needed in @few-sums is $O(m^(-20))=O(k^(-2))$, less than $M k^(-3 slash 2)$ for large $k$.

== Paying for shifts and coefficients together <joint-price>
The proof of @rate in Lean uses the following reduction. Start at the $h_0$ controls in @moving and choose a maximal list of shifts $f_1,dots,f_r$ on distinct bits with independent linear parts. Move those $r$ bits into the controls. By maximality every shift on a remaining bit is affine in $(f_1,dots,f_r)$. For these choices of controls and exterior bits define $rho=1 slash P$ as in @moving. Put $t=floor(log_(4 slash 3)(1 slash delta))$.

#lemma[
  With $h$ the final number of controls,
  $ delta<=(3 slash 4)^r rho, quad r<=t<=4L, quad h=O(k^(1 slash 10)L). $
] <pay-twice>
#proof[
  First condition on the old controls, before moving the $r$ bits. Each chosen test has conditional probability at most $(1+bold(1)_(f_j=0)) slash 2$. The bits are distinct, so multiply these bounds. Expand the product and average over the old controls. Any $i$ selected shifts vanish together with probability at most $2^(-i)$, since their equations determine $i$ pivot bits. Thus the chosen tests pass with probability at most $2^(-r) (1+1 slash 2)^r$.

  Now fix all controls, including the $r$ bits. The chosen tests are decided, and the exterior bits are still independent. The vector equation holds with probability at most $rho$. Dropping all other conditions therefore gives the product bound. The bounds on $r$ and $h$ follow from $delta>=2^(-39) k^(-3 slash 2)$.
]

For either choice of controls we have the following descriptions of feasibility and behaviour. The running time to recover a count is unrestricted.

*Feasible settings.* A control-only test asks that a quadratic polynomial vanish. Include the zero shift in the list for each exterior bit. The bit has an allowed value exactly when the shifts all lie in ${0,1}$ or all in ${-1,0}$. Equivalently all pairwise differences lie in ${-1,0,1}$, a system of cubic polynomial equations.

Hence $O((h+1)^4)$ bits suffice. Map each point to the vector of its monomials of degree at most three and record feasible points whose vectors form a basis of the span of all feasible vectors. Membership in the span characterizes feasibility since the equations are linear on these vectors.

*Shifts.* On feasible settings every shift, including each chosen shift, takes values in ${-1,0,1}$. Specify the $r$ chosen shifts by their values on at most $h+1$ points spanning the feasible set affinely. Affine interpolation recovers the other values. Throughout, select spanning points greedily in lexicographic order.

Write $u(x)=(f_1 (x),dots,f_r (x))$. Each exterior shift is specified by its values at at most $r+1$ points whose images span the image of $u$ affinely. For one exterior bit keep at most $r+1$ shifts spanning its shift functions on the feasible set. All its shifts vanish exactly when these do. Otherwise any nonzero one, say $f$, forces the bit to $(1-f) slash 2$. Thus $O((r+1)^2)$ bits describe its behaviour on the whole feasible set.

== Describing the distinct coefficients <weight-list>

The vector equation still has a column $w_i$ for every exterior bit. We first describe just the distinct columns, which we call weights. We will need to tell when a sum of weights vanishes, even though their entries may require arbitrarily many digits.

#lemma[
  Let $d$ be the number of distinct $w_i$. Then
  $ d<=k^(1 slash 4)+O(P^(2 slash 3)). $
  The list of distinct coefficients can be given as integer combinations of $g=O(k^(1 slash 4))$ formal generators in $O(P^(2 slash 3)+L^2)$ bits. Their coordinates have absolute value at most $k^2$. The generators themselves need not be specified.
] <coefficient-cost>
#proof[
  Choose a maximal sublist of exterior weights with all subset sums distinct. It has size $g<=log_2 P$ since conditioning on all other bits gives $1 slash P<=2^(-g)$. Use these weights as generators. By maximality each weight is a difference of two subset sums, costing $O(g+1)$ bits separately. This is Tao and Vu’s argument #cited("TV")[proof of Proposition 2.3], with the corrected coefficient set ${-1,0,1}$ of #cited("DDFS")[Theorem 43 and footnote 2]. We need a shorter description of the whole list.

  *Few pair sums.* Choose any $v>=1$ distinct weights, keeping one occurrence of each. Their sum with independent binary multipliers has a point of probability at least $1 slash P$, again by conditioning. We first find a set $A$ of at least $3v slash 4$ of them with
  $ N=abs(A+A)=O(P slash sqrt(v)). $
  We adapt the Fourier argument of Nguyen and Vu #cited("NV")[Section 5, (10)–(20)] to the torus, stopping at the bound on an iterated sumset. Clear denominators and write $E(t)=sum_w norm(⟨w,t⟩)^2$ over the $v$ weights, with $norm(dot)$ denoting distance to the nearest integer. Since $abs(sin(pi x))>=2 norm(x)$ by concavity on $[0,1 slash 2]$, we have $cos^2(pi x)<=1-4 norm(x)^2<=exp(-4 norm(x)^2)$. Fourier inversion as in @few-sums gives
  $ 1 slash P<=integral_([0,1]^s) exp(-2E(t)) dif t. $
  For some integer $u>=1$, the set $B={t:E(t)<=u}$ in this cube has measure $mu>=exp(u) slash (8P)$. Otherwise summing over $u-1<=E<u$ bounds the integral by $sum_(u>=1) exp(2-u) slash (8P)<1 slash P$.

  Take $A$ to consist of weights with mean squared distance on $B$ at most $4u slash v$. The means sum to at most $u$, so $abs(A)>=3v slash 4$. If $v<400u$ then $N sqrt(v)<=v^(5 slash 2)<(400u)^(5 slash 2)=O(exp(u))=O(P)$.

  Otherwise put $m=floor(sqrt(v slash u) slash 20)>=sqrt(v slash u) slash 40$. For a sum of $2m$ members of $A$, repetitions allowed, the root mean square distance is at most $4m sqrt(u slash v)<=1 slash 5$ by the triangle inequalities modulo one and in $L^2(B)$. Thus the corresponding Fourier character has mean real part at least $1-2 pi^2 slash 25>1 slash 5$ on $B$, since $cos(2 pi x)>=1-2 pi^2 norm(x)^2$. By Bessel's inequality for the indicator of $B$, the integrals of distinct characters over $B$ have squared magnitudes summing to at most $mu$. Each of our integrals has magnitude at least $mu slash 5$, so there are at most $25 slash mu$ distinct sums.

  In lexicographic order $X+min Y$ and $max X+Y$ meet only at their common endpoint. Thus $abs(X+Y)>=abs(X)+abs(Y)-1$, so adding $A+A$ to itself $m$ times gives at least $m (N-1)+1$ sums. Here $N>=2 abs(A)-1>=2$, hence $N<=50 slash (m mu)=O(P slash sqrt(v))$ since $sqrt(u)exp(-u)$ is bounded. In both cases $v slash 2<=2 abs(A)-1<=N=O(P slash sqrt(v))$. Taking all distinct weights gives $d=O(P^(2 slash 3))$.

  *Recording the weights.* We adapt Green’s sampling and counting arguments #cited("Gre")[proofs of Propositions 15 and 18, pp. 8–9]. Sample $C_1,C_2 subset.eq A$ at rate $p=min(1,4 sqrt(N) slash abs(A))$ with all inclusions independent. A sum with $r$ ordered representations is missing from $C_1+C_2$ with probability $(1-p^2)^r$ since the first entries are all distinct and so are the second entries. For $p<1$, summing $r(1-p^2)^r<=r exp(-r p^2)<=1 slash p^2$ over the $N$ sums gives at most $N slash p^2=abs(A)^2 slash 16$ missed pairs in expectation. For $p=1$ none are missed.

  The union $C=C_1 union C_2$ has expected size at most $8 sqrt(N)$. By Markov's inequality we can have both $abs(C)<=16 sqrt(N)$ and at least three quarters of the pairs with sum in $C+C$, since the failure probabilities are at most $1 slash 2$ and $1 slash 4$. Choose $b in A$ by averaging so $C+C-b$ covers at least $3 abs(A) slash 4>=v slash 2$ weights.

  Record $C,b$ in generator coordinates. Specify $ceil(v slash 2)$ covered weights by a subset of the ordered pairs in $C^2$, one pair per weight. Their coordinates after subtracting $b$ are bounded by three. Number the subsets in order. By $binom(n,j)<=(e n slash j)^j$ and $abs(C)^2=O(P slash sqrt(v))$ this costs $O(v log_2 (2+P slash v^(3 slash 2)))$ bits beyond $C,b$. Repeat on the remainder. Order the weights by step and then lexicographically by recorded pair.

  Put $B=c_1 P^(2 slash 3)>=d$ for a suitable absolute $c_1$. Since the next $v$ is $floor(v slash 2)$, each interval $(B 2^(-i-1), B 2^(-i)]$ contains at most one positive $v$. There $log_2(2+P slash v^(3 slash 2))=O(i+1)$. Thus all subset indices together cost $O(B sum_(i>=0)(i+1)2^(-i))=O(B)$ bits. The lists $C,b$ cost $O(sqrt(P) log_2(2P) sum v^(-1 slash 4))=O(P^(2 slash 3))$ since $v$ at least doubles in reverse order. Lengths cost $O(L^2)$ since $P<=1 slash delta<=2^39 k^(3 slash 2)$ by conditioning on all controls. Thus the claimed bounds hold even with $d=O(P^(2 slash 3))$, $g<=log_2 P=O(L)$ and coordinates in $[-3,3]$.
]

*An alternative count.* For large $v>=sqrt(P)$ the pair-sum bound follows from Nguyen and Vu #cited("NV")[Theorem 2.1 and the torsion-free case, p. 6]. Replacing bits by signs preserves the largest point probability, at least $1 slash P>=v^(-2)$. With $epsilon=1 slash 4$ their theorem puts a set $A$ of at least $3v slash 4$ weights in a proper generalized arithmetic progression of bounded positive rank and size $O(P slash sqrt(v))$. Doubling the side lengths gives the same bound on $N=abs(A+A)$.

Let $Y$ consist of the $n<=3^g$ distinct ternary combinations of the generators. Record a basis for the rational span of the generator relations in $[-4,4]^g$, chosen from these relations, in $O(g^2)$ bits. Differences of pair sums have coefficients in this box. Thus we can test equality of pair sums and list $Y$ using the first ternary representation of each element.

Choose $t=ceil(v slash 2)$ elements of $A$. Their sumset has size at most $K t$ for $K=max(3,ceil(N slash t))$. Since $K=O(1+P slash v^(3 slash 2))=O(sqrt(v))$ and $log n=O(log v)$, we have $K=o(t slash (log n)^3)$. By Campos #cited("Camp")[Theorem 1.4, p. 3] or Liu, Mattos and Szabó #cited("LMS")[Theorem 1.2, p. 3] there are at most $2^(o(t)) binom((K t+1) slash 2,t)$ such subsets of $Y$, since the group is torsion-free. Record $K$ in $O(L)$ bits and the subset index in $O(v log_2(2+P slash v^(3 slash 2)))$ bits. Repeat as above, listing the last $O(sqrt(P))$ weights directly in $O(sqrt(P) log_2(2P))$ bits.

*Which sums vanish?* Adjoin to the $g$ generators the columns for the controls and the constant of the vector equation. Among the integer relations on these $g+h+1$ vectors, take those with coefficients of absolute value at most $k^4$. Record a basis of their rational span chosen from these relations. This costs $O((g+h+1)^2 L)$ bits.

Every evaluation of the vector equation uses coefficients within the bound because there are at most $k$ exterior bits. Thus its value is zero exactly when its coefficient vector belongs to the recorded span. We never need the actual values of the generators.

== Using the rank of the weights <rank-list>

We need two versions of the Fourier estimate in @coefficient-cost. For the intermediate estimates we can set aside a small fraction of the columns. For the bound on all sizes we will instead apply it to sublists of distinct columns.

#lemma[
  Fix $s$. Take any list of rational vectors in $RR^s$ whose sum with independent uniform binary multipliers has a point of probability at least $1 slash P$. Let $v>=1$ with either $v>=C_s log_2(2P)$ for a sufficiently large constant $C_s$, or list length at most $v$. After deleting at most $v slash 4$ entries, the set $X$ of remaining distinct vectors, of linear rank $a$, satisfies
  $ abs(X+X) = O_s (P v^(-a slash 2)). $
] <rank-price>
#proof[
  When the length is at most $v<C_s log_2(2P)$, keep everything and use $v^(2+s slash 2)=O_s (P)$. Otherwise repeat the Fourier argument of @coefficient-cost, including repetitions in $E$. Clear denominators throughout. The level set $B$ has measure $mu>=exp(u) slash (8P)$, so $u<=log(8P)$. Delete entries whose mean squared distance on $B$ exceeds $4u slash v$. There are at most $v slash 4$ since the means sum to at most $u$. If the surviving rank is zero, $X$ has at most one point and the claim follows.

  Set $m=floor(sqrt(v slash u) slash 20)>=2s+2$, increasing $C_s$ if necessary. The same character estimate and Bessel inequality give at most $25 slash mu$ sums of $m$ members of $Y=(X+X) union {0}$, since each is a sum of at most $2m$ retained vectors. The affine dimension of $Y$ is $a$, as $Y$ contains zero and all doubles.

  Subdivide the convex hull of $Y$ into $a$-simplices with disjoint interiors, using all points as vertices. To see this, lift each point to height its squared Euclidean norm, then perturb the heights slightly into general position. Every point stays strictly exposed from below by the original tangent plane translated to its new height. The lower facets project to the required simplices, since the lowest height over a given point is unique. If there are just $a+1$ points use the simplex itself.

  There are at least $abs(Y) slash (a+1)$ simplices. Each supplies $binom(m-1,a)$ different sums by taking positive multiplicities for its vertices adding to $m$. Their averages lie in its relative interior and determine all multiplicities by affine independence. Thus
  $ abs(Y) m^a = O_s (1 slash mu), quad
    abs(X+X)=O_s (P exp(-u) (u slash v)^(a slash 2))=O_s (P v^(-a slash 2)). $
]

*Recording the list.* Suppose each coordinate of the vectors takes at most $2A+1$ values, $P<=k^c$ for fixed $c$, and the list has length at most $k$. Fix a positive integer $q$. Put $U=(2A+1)^(q-1)$ and $B_0=P^(1 slash (1+q slash 2))$. Then the number $d$ of distinct weights and the cost of their list in the generators of @coefficient-cost satisfy
$ d=O_(s,q)(U+B_0), quad "cost"=O_(s,q,c)(U L+B_0+L^2). $

Indeed keep one copy of each of any $v>2U$ distinct weights. The probability hypothesis persists by conditioning on the omitted bits. Apply @rank-price with this $v$. The rank of $X$ is at least $q$, since $a$ coordinate rows determine its columns and $abs(X)>=3v slash 4>U$. Thus
$ v slash 2 <= abs(X+X) = O_(s,q)(P v^(-q slash 2)). $
This gives the bound on $d$ and the pair-sum estimate needed at each halving step in @coefficient-cost. Stop when $v<=2U$ and give those vectors directly. The subset indices now cost $O_(s,q)(v log_2(2+P slash v^(1+q slash 2)))$ per step, summing to $O_(s,q)(B_0)$ by the same geometric series. At each step the sampled set has size
$ O_(s,q)(min(v,sqrt(P) v^(-q slash 4)))=O_(s,q)(P^(1 slash (2+q slash 2))). $
There are $O_(s,q)(log_2(2P))$ steps, using $O(log_2(2P))$ bits per sampled vector or translate. Together these cost $O_(s,q)(B_0)$ since $q$ is fixed. The length fields still cost $O_c (L^2)$. The recovered generator coefficients remain bounded by three.

= Few coefficient magnitudes <few-magnitudes>
The list of weights can be the largest cost in @rate-scale. At each scale we reduce this cost by setting aside a few inputs. Each row still needed to distinguish weights reduces the probability of satisfying the equation. We sum these reductions across scales, alongside a bound on the total information in the parity labels.

#theorem[
  Let $L=log_2 k$, $ell=log_2 L$ and $theta=min(1,ell slash (2log_2(2A+1)))$. Uniformly for $1<=A<=k$,
  $ k-log_2 abs(S_(k,A))>=(1-o(1))theta (1-theta slash 2) L^2 slash ell. $
  For $A<=L^(1 slash 2+o(1))$ we have
  $ k-log_2 abs(S_(k,A))=(1 slash 2+o(1))L^2 slash ell. $
] <magnitudes>

The general bound is at least $c L^2 slash (ell+log_2 A)$ for an absolute $c>0$ and all large $k$. For $A$ bounded by a fixed power of $L$ the difference has order $L^2 slash ell$, by the graph lower bound in @selectors. For $A=k^(o(1))$ the proportion of attainable sizes tends to zero faster than any inverse power of $k$. For fixed $0<beta<=1$ and $A=floor(k^beta)$ the lower bound here is $(1 slash (2beta)+o(1))L$. The rank estimate in @polynomial-magnitudes improves it by at least $(1-o(1))L$.

For width-two clauses @formulas gives $abs(N_(cal(K)_2)(k))=abs(Gamma(k))+k+1$, so their logarithmic deficit is also $(1 slash 2+o(1)) L^2 slash ell$.

Fix $0<eta<1 slash 10$ and put
$ D=(1-5eta)theta (1-theta slash 2)L^2 slash ell. $
Here $D$ is at least a constant times $L$ uniformly in $A$, since $theta>=ell slash (2(L+2))$. We will show that at most $2^(k-k^(2eta))$ sizes in $S_(k,A)$ have density at least $2^(-D)$. This gives $k-log_2 abs(S_(k,A))>=D-1$. Taking $eta$ arbitrarily small proves the bound. When $theta=1-o(1)$ we have equality to leading order since $abs(S_(k,A))>=abs(Gamma(k))>=I(k)-k$ by @intro and @smallest, with $k-log_2 I(k)<=(1 slash 2+o(1))L^2 slash ell$ by @selectors.

== Reducing the number of shifts
Take a section of density at least $2^(-D)$ with the specified input coordinates. In the rational replacement of @controls we can retain all zero coefficients and all equalities up to sign between coefficients by imposing these additional linear equations. In @few-sums take
$ b=1+floor(100D slash (eta L)), quad m=2 ceil(k^(eta slash 20)). $
Since $2 dot 2^(-m) binom(m,m slash 2)=O(1 slash sqrt(m))<=k^(-eta slash 50)$, its $b$th power is below $2^(-D)$. Introduce $s<b$ extra binary controls as in @moving and postpone the vector equation.

The density with the extra controls is at least $2^(-D-s)$. Ignore the equation and expose tests with at least two fresh inputs, then move into the controls any remaining bit appearing with a coefficient other than $0,plus.minus 1$. As in @moving this gives $h_0=O((D+s+1)b m)$ controls. All remaining tests on exterior bits have the form $y_i+f(x) in {0,1}$ with shifts affine in the controls $x$.

As in @moving, move into the controls the bits forced on an affine basis of the feasible settings forcing at most $J=ceil(D+s+1)$ bits. This gives
$ h<=h_0+(h_0+1)J<=k^(eta slash 10), quad r+log_2 P<=D+s+1 $
for all large $k$, where $r$ is the rank of the remaining shifts and $1 slash P$ the largest point probability for the sum of the remaining weights with independent binary multipliers.

Let $u(x)$ be the values of a basis of $r$ shifts at a feasible setting of the final controls. All remaining shifts are linear in $u$. Store feasibility and $u$ as in @joint-price. Use the generators from the first paragraph of the proof of @coefficient-cost. There are at most $log_2 P$, so each weight costs $O(D)$ bits when needed. Store the relations with the controls and the constant as at the end of @weight-list, using coefficients bounded by $k$ in absolute value. The number of bits for the common data is
$ O((1+h)^4+r(h+1)+(1+D+h)^2 L)=o(k^(3eta)). $

== Counting rows across scales
Put $G=L ell^6$ and take
$ Q_j=floor(k^(3eta) G^j), quad 0<=j<=n=floor((1-3eta)L slash log_2 G). $
Start with the matrix of exterior weights. At stage $j$, while the current row space contains a nonzero vector with fewer than $H_j=Q_j slash L^8$ nonzero entries, delete the columns supporting it. Keep the deletions at subsequent stages. Each deletion step reduces the rank, so at most $s H_j$ columns have been deleted through stage $j$. Write $s_j$ for the remaining rank. Select a basis among the restricted original rows, each using at most $2A+1$ values. The entries in these rows determine each surviving column, so at most $W_j=(2A+1)^(s_j)$ distinct weights remain.

For example, suppose two rows left at stage $j-1$ differ on $q$ columns with $H_(j-1)<=q<H_j$. At stage $j$ we may delete those columns first. The rows now agree, so at most one enters the new basis. The deleted bits still carry their original weights in the equation and their shifts still enter the labels until the bits are marked. We claim
#eq[$ ell slash 2 sum_(j=0)^n s_j <= log_2 P + O(s ell). $] <row-sum>
Delete all surviving columns at stage $n+1$, so $s_(n+1)=0$. Call the columns deleted at each stage one block. For $1<=j<=n+1$, restriction from the row space after stage $j-1$ onto that after stage $j$ has kernel of dimension $d_j=s_(j-1)-s_j$. Lift a basis of this kernel to rational combinations of the original rows by Gaussian elimination. These rows vanish on all blocks after $j$. On block $j$ every nontrivial combination has at least $H_(j-1)$ nonzeros, since it is nonzero on the columns surviving stage $j-1$ and we stopped deleting at that stage.

Fix a target of probability $1 slash P$ for the full vector sum and let $E_j$ require its $d_j$ lifted equations. Expose the blocks in order, starting with block zero. Given all earlier bits, $E_j$ prescribes a target on block $j$ whose bits are still independent and uniform. If $d_j>0$, removing fewer than $H_(j-1)$ columns from this block leaves rank $d_j$. Hence we can take at least $floor(H_(j-1) slash d_j)$ disjoint column bases. Since $H_0 slash (s+1)$ tends to infinity, we can use an even number at least $H_(j-1) slash (2d_j)$. The point bound in @few-sums gives conditional probability at most $(C sqrt(d_j slash H_(j-1)))^(d_j)$.

All earlier events are decided by the earlier bits, so the bound holds also conditional on their intersection. Hitting the full target implies every $E_j$, and $d_j=0$ imposes no condition. Thus
$ 1 slash P <= "Pr"(inter.big_(j=1)^(n+1) E_j) <= product_(j:d_j>0) (C sqrt(d_j slash H_(j-1)))^(d_j). $
As $H_(j-1)=Q_(j-1) slash L^8$, $sum_j d_j=s_0<=s$ and $s=O_eta (L)$, taking logarithms gives
$ log_2 P >= 1 slash 2 sum_(j=1)^(n+1) d_j log_2 Q_(j-1)-O(s ell), $
with a loss of $O(ell)$ per row. This gives @row-sum since $log_2 Q_(j-1)>=3eta L-1+(j-1)log_2 G>=j ell$ for large $k$ and $sum_(j=1)^(n+1) j d_j=sum_(j=0)^n s_j$.

== Counting labels across scales
Use the marking procedure of @recover-digits with $tau=ell^(-2)$, counting also the bits on deleted columns throughout. Thus $X_j$ consists of feasible settings forcing at most $Q_j$ exterior bits. Write $U_j$ for the real span of $u(X_j)$. The number $M_j$ of bits marked *before* stage $j$ satisfies
$ M_j<=tau^(-1) sum_(l<j) Q_l=O(ell^2 Q_j slash G). $

#lemma[
  $ sum_(j=0)^n log_2 N_j<=(1+o(1)) r. $
] <label-sum>
#proof[
  The error factor $n H(tau slash n)$ in @recover-digits is $O(tau log_2(n slash tau))=o(1)$.
]

There is a stage $j>=3$ with
#eq[$ dim U_j-dim U_(j-3)<= L ell, quad N_j W_j<=Q_j slash L^8. $] <small-labels>
Call the stages $j>=3$ satisfying the first condition good and write $T$ for their number. The sum of the dimension increases is at most $3r$, so $n+1-T=O(L slash ell^2)=o(n)$. Give the last $floor(theta T)$ good stages weight one, the next from the end the fractional part of $theta T$ if positive, and all others zero. Write $a_j$ for these weights. On the good stages they are nondecreasing while the $s_j$ are nonincreasing. Hence
$ sum a_j=theta T, quad sum a_j s_j <= theta sum_(j " good") s_j<=theta sum s_j. $
It follows from @label-sum and @row-sum that
$ sum a_j log_2 (N_j W_j)
  <= (1+o(1))r + ell slash 2 sum s_j
  <= (1+o(1)) D, $
since $theta log_2(2A+1)<=ell slash 2$ and $s ell=o(D)$.

Number the good stages from the end starting at one. Stage number $i$ is at most $i-1+o(n)$ steps from stage $n$. Writing $t=theta T$ and $lambda=t-floor(t)$, the weighted mean of $i$ is
$ t slash 2+1 slash 2+lambda(1-lambda) slash (2t)<=t slash 2+1, $
also for $0<t<1$. Since $log_2 Q_n>=L-log_2 G-1$, the weighted mean of $log_2 Q_j-8ell$ is at least $(1-theta slash 2-o(1))L$. Thus
$ sum a_j (log_2 Q_j-8ell)
 >= (1-3eta-o(1))theta (1-theta slash 2) L^2 slash ell, $
since $log_2 G=(1+o(1))ell$. The last sum exceeds the previous upper bound, proving @small-labels.

== Reading the leading digits
Fix this stage and write $Q=Q_j$. We describe exactly the contribution from feasible $x$ with $u(x) in U_j$ and with label among the $N_j$ recorded labels. This includes $X_j$. As in @recover-digits the omitted contribution is at most $2^(k+s-Q-1)$, so $O(s+1)$ correction bits determine $floor(a 2^(Q-k))$ for the original section size $a$.

*Weights.* Record the distinct weights on surviving columns in generator coordinates. For the at most $s H_j$ deleted columns record the weights individually and the behaviour of their bits as in @joint-price, whether marked or not. By @small-labels the number of bits is
$ O(W_j D + s H_j (D+(r+1)^2))=o(Q). $ The free counts, forced totals and matrix below cover only surviving columns.

*Unmarked bits.* Give a basis of $U_j$ from $u(X_j)$, starting with a basis of $U_(j-3)$ from $u(X_(j-3))$. Give the parity basis at this stage, including any rows from deleted columns, by the ternary values of its shifts on the basis of $U_j$, using linear interpolation before taking parities. Both bases together cost $O(r^2)$ bits. List the $N_j$ labels in the parity basis. For each, give the number of free unmarked bits of each weight and the total forced ones of each weight as a function of $u$ on the retained settings of this label.

Indeed, the label determines the parity of every shift on each unmarked bit. If forced, the bit equals $(1-f(x)) slash 2$ for a shift odd throughout this label. Thus each total is affine in $u$, and we need only its values on a greedy affine basis as in @recover-digits. Using $O(L)$ bits for each length and count, the number of bits for labels and their data is $O(N_j (r+1)(W_j+1)L)=o(Q)$ by @small-labels.

*Marked bits.* We need their behaviour on the whole retained set. Use the sum of a basis of shifts from @recover-digits, now recorded on the chosen basis of $U_j$. Its values there are integers of absolute value at most $r$.

For the at most $M_j$ marked bits on surviving columns, record the indices of their weights in some order and the matrix of these values. On the first $dim U_(j-3)$ basis vectors, at most $r Q_(j-3)$ entries are nonzero, since each of those settings forces at most $Q_(j-3)$ bits. List just these entries with their positions. Give all entries on the remaining at most $L ell$ vectors. The cost is
$ O(M_j L + r Q_(j-3) L + M_j L ell^2)=o(Q), $
since $M_j=O(ell^2 Q slash G)$, $Q_(j-3)=O(Q slash G^3)$, $r=O(L^2)$ and $G=L ell^6$.

For each feasible setting test membership in $U_j$ and then read its label there. At a retained setting start with the counts for unmarked bits on surviving columns, interpolating the forced totals. Use the matrix for the marked bits on these columns and the individual records for all deleted columns. For each weight add the free bits to its free count and the bits forced to one to its forced total. This gives the binomial sum of @recover-digits.

The common data also cost $o(Q)$ since $Q>=floor(k^(3eta))$. Including the parameters and correction, at most $Q slash 2$ bits therefore suffice for large $k$. Each description allows at most $2^(k-Q)$ sizes. Summing over the at most $k$ choices of $Q$ gives at most $k 2^(k+1-floor(k^(3eta)) slash 2)<=2^(k-k^(2eta))$ sizes at or above the threshold, as required.

Fix any function $E(k)=k^(o(1))$. The same proof allows up to $E(k)$ exceptional coefficients in each form. The cutoff in $k$ may depend on $E$. Move the inputs exceptional in any of the $s$ selected forms into the controls before exposing tests. This adds at most $s E(k)$ to the bound on $h_0$ and preserves the bounds on $W_j$. We can also allow larger bounds $A_i$ in exceptional forms provided $product_i (2A_i+1)=k^(o(1))$ over those forms, uniformly over the systems counted. The extra factor in $W_j$ adds only $o(L)$ to each logarithm in the weighted average.

== Affine multiplicities <affine-multiplicities>
With only the dimension constraint $2R<=k$ in @weighted-graphs, the constant $1 slash 4$ is sharp for both the initial interval and the total number of weighted graph counts. This remains true for a larger class of tests.

Fix $1<=p<=2$ with $R$ ranging as in @weighted-graphs. Let $B_(k,A,p)$ collect the positive sums of an affine function $f$ over the solutions of systems of tests on $k-2R$ inputs. Each test uses at most $A$ nonzero coefficient magnitudes after collecting repeated inputs. The function $f$ maps the entire cube into ${0,dots,2^R}$. By imposing $Z+W=f-1$ as before we have
$ G_(k,p) subset.eq B_(k,A,p) subset.eq S_k. $

#theorem[
  Suppose $1<=A<=L^(p slash 2+o(1))$. For both $G_(k,p)$ and $B_(k,A,p)$, the number of distinct totals and the length of the initial interval each have binary logarithm
  $ k-(1 slash (2p)+o(1))L^2 slash ell. $
] <weighted-counts>

#proof[
  By @weighted-graph-counts it suffices to bound $abs(B_(k,A,p))$ from above. Fix $0<eta<1 slash 10$ and set $D=(1-5eta)L^2 slash (2p ell)$. If the weighted sum is at least $2^(k-D)$ and the ordinary count is $a_0$, then
  $ 2^(k-D)<=2^R a_0<=2^(k-R), quad a_0 slash 2^(k-2R)>=2^(R-D). $
  Thus $R<=D$, giving $R=O(L^p)$ even at $p=2$. Apply the preceding reduction to the ordinary tests, still using $k$ for the scale parameters. Extend $f$ by zero coefficients on the auxiliary controls.

  Use the same scales with $G=L^p ell^6$. In @row-sum we can replace $ell slash 2$ by $p ell slash 2$ since $log_2 Q_(j-1)>=p j ell$ eventually. As $log_2(2A+1)<=(p slash 2+o(1))ell$, this and @label-sum give
  $ sum_(j " good") log_2 (N_j W_j)<=(1+o(1))D. $
  Only $o(n)$ stages are lost. Summing $log_2 Q_j-8ell$ over the good stages, an arithmetic progression up to rounding and the omitted terms, gives $(1-9eta^2+o(1))L^2 slash (2p ell)$. This is larger, so @small-labels holds.

  In addition to the earlier data, record the constant of $f$ and its coefficients on controls, deleted bits and surviving marked bits individually. They are integers by evaluation at the origin and the unit vectors. Each has absolute value at most $2^R$, and the absolute values of the variable coefficients sum to $max f-min f<=2^R$. The cost is
  $ O((1+h+s H_j+M_j)(R+1))=o(Q) $
  since $M_j=O(ell^2 Q slash G)$. On the remaining bits record, per label and weight, the coefficient sums on free bits and on bits forced to one. The first is constant on the label. The second is affine in $u$ as for the forced totals. Give its values on a greedy affine basis of the images of all retained settings of that label, already known to the decoder. This costs $O(N_j W_j (r+1)(R+1))=o(Q)$ bits.

  Include the individually recorded bits. Let $B$ be the constant, control and forced contribution to $f$, and $C_w$ the coefficient sum on the $v_w$ free bits of weight $w$. A tuple choosing $l_w$ of these bits to be one for each $w$ and satisfying the vector equation contributes
  $ (product_w binom(v_w,l_w))(B+sum_(w:v_w>0) (l_w slash v_w) C_w). $
  Indeed each free bit of weight $w$ occurs in the same fraction $l_w slash v_w$ of the choices. This recovers the retained sum exactly.

  The omitted sum is at most $2^R 2^(k-2R+s-Q-1)$. After scaling by $2^(Q-k)$ the floors therefore differ by at most $ceil(2^(s-R-1))<=2^s$. Counting descriptions as before, with at most $k+1$ choices of $R$, gives at most $2^(k-k^(2eta))$ totals above or at the threshold. Adding at most $2^(k-D)$ smaller positive integers gives a deficit of at least $D-1$. Let $eta$ tend to zero.
]

= Strict comparison and exact densities <effective>

How can we distinguish equality from a density just above a threshold? The tests $x+y_i in {0,1}$ for $1<=i<=n$ give the independent sets of a star. Their density $1 slash 2+2^(-n-1)$ exceeds one half for every $n$. Rounding away the last term would turn a strict inequality into equality. We will keep one bit about very small contributions, recording whether any occur.

Fix $0<alpha<=1$, using terminating expansions for dyadic numbers. Define
$ H=floor(4(alpha^(-2)-1)), quad T=2^H. $
Unless a few tests already force density below $alpha$, we will need at most $H$ controls and $T$ settings. Read the digits of $alpha$ from the left, numbering the units place 0. Stop at the $(T+1)$st one, or at the last one if there are fewer. Call its position $E$ and put $J=E+T+1$.

#theorem[
  For a finite system of tests let $p$ be its density.
  + There is a subsystem of at most $T J$ tests whose density has the same comparison with $alpha$ as $p$ does, with the three possible outcomes $<$, $=$ and $>$.
  + For the encodings of @circuits each of these comparisons is decided by circuits of constant depth and polynomial size. For rational $alpha$ the circuits can be constructed effectively.
  + If $p=alpha$, the entire solution set is determined by at most $H+T(J-1)$ inputs. For each rational $alpha$ membership in $cal(S)$ and in $cal(G)$ is decidable, with no dimension given.
] <strict>

*Earlier bounds.* At $p=alpha$, @width lets us use clauses of bounded width. Tantau gives a bounded equivalent formula, effectively for dyadic $alpha$ #cited("TanA")[v4, Theorems 1.4 and 2.15 and pp. 42–43]. This bounds the number $b$ of relevant inputs. Zha’s projection #cited("Zha")[Lemma 5, pp. 5–6] gives the same conclusion. At cutoff $alpha=p$ the projected event lies inside the original and cannot have smaller probability, so the events coincide.

To recover a subsystem of the original tests, observe that some setting of the $b$ inputs allows every extension. Each test therefore uses at most one other bit by @width. Each impossible setting is witnessed by one failing test or two conflicting on a bit. Their union gives at most $2^(b+1)$ tests at equality. Below $alpha$ use @test-locality and above it take none. This gives a qualitative subsystem bound. We prove the explicit $T J$ bound directly.

== Two bounds for the construction <effective-bounds>

*Fresh inputs.* We recall the estimate of Hailemeskel #cited("Hai")[(2)–(3)]. For a test with $m>=2$ nonzero coefficients on fresh inputs, the conditional probability of passing is at most
$ 2^(-m) binom(m+1,floor((m+1) slash 2)) <= (1+m slash 4)^(-1 slash 2). $
For the first inequality subtract a new binary variable from the normalized form and count zeros. Each passing assignment has one extension. Complement variables to make the coefficients positive and apply Sperner's theorem. For the second inequality, the binomial expression agrees at $m=2j$ and $2j+1$. At $m=3$ it is $3 slash 4<=2 slash sqrt(7)$. From $2j+1$ to $2j+3$ its ratio is $(2j+3) slash (2j+4)$, at most $sqrt((2j+5) slash (2j+7))$ by squaring. This proves the bound.

Select tests with at least two fresh inputs as in @controls. If they expose $h$ inputs altogether, their joint probability is at most $(1+h slash 4)^(-1 slash 2)$. Indeed multiply the conditional bounds and use $product_i (1+m_i slash 4)>=1+sum_i m_i slash 4$. Stop immediately if $h>H$. The selected tests then have density strictly below $alpha$ and number at most $floor(H slash 2)+1<=T J$.

*Carries.* Otherwise the final $h<=H$ controls give at most $T$ feasible settings. A setting forcing $j$ bits contributes $2^(-h-j)$ to $p$. We need to know how far a small contribution can carry.

In a sum of at most $T$ inverse powers of two with total at most one, delete terms with exponent greater than $E+T$. The digits through position $E$ stay unchanged. Indeed merge equal terms in pairs until none coincide. Each merge moves a contribution one place to the left, and there are fewer than $T$ merges. No deleted term can reach position $E$ or earlier. Thus the retained sum is at least the value of the digits through $E$ and at most the original sum.

A difference between $p$ and $alpha$ through digit $E$ decides the comparison. If these digits agree, $alpha$ must terminate there since $p$ has at most $T$ ones. Then we need only check whether the retained sum already exceeds $alpha$ or any term was deleted. Feasibility and $min(j,J)$ at each feasible setting suffice for both checks.

== Subsystems and circuits <effective-circuits>

#proof(of: [the first two assertions of @strict])[
  After the early stopping case above, we have at most $T$ control settings. For each infeasible one keep a single failing control-only test, or at most two tests proving a bit has neither value available. For each feasible one keep a forcing test for each of $J$ distinct forced bits, or for all forced bits if fewer. The union has size at most $T J$. Removing the other tests cannot destroy feasibility or force additional bits. Thus the subsystem preserves feasibility and every capped count of forced bits, which proves the first assertion. Each test retained in this case uses at most $H+1$ inputs.

  A single test of width greater than $H+1$ already gives $p<alpha$. Otherwise the system passes either threshold $>=$ or $>$ exactly when all subsystems of at most $T J$ tests pass that threshold. One direction follows from monotonicity, the other from the first assertion. Apply @circuits with $w=H+1$ and $s=T J$, changing the comparison in the last table. Boolean operations on the two outputs give $=$ and $<$, retaining the validity check. Headers work in the same way.

  For $alpha=a slash b$ rational, $E<=(T+1)ceil(log_2 (b+1))$, since a positive remainder in binary long division is at least $1 slash b$ and so produces another one within $ceil(log_2 (b+1))$ digits. Every bound and every finite comparison in the construction can therefore be computed. Here effectiveness means that an algorithm writes down the circuits given $a,b,k,m,L$.
]

A sequential algorithm takes two scans. Select controls on the first scan. A test skipped then has at most one fresh input thereafter. On the second scan, tabulate allowed values for assignments to these controls. The same tables give the subsystem. For fixed rational threshold this takes $O(m(k+2)L)$ time on the dense records of @circuits when an index fits in a machine word and addition or comparison of $L$ digits costs $O(L)$. The constants depend strongly on the threshold.

*Why the shape of a test matters.* Put a new variable $z$ into each clause of the implication chain
$ x_1, quad not x_i or x_(i+1) quad (1<=i<n), quad not x_n $
by disjunction. The formula has density $1 slash 2$ and every proper subformula has larger density. Indeed at $z=0$ the chain is contradictory but removing any one clause allows a string of ones followed by zeros, possibly constant. Thus no bound of the first kind holds at one half for all clauses of width three.

== Searching over dimensions <finite-search>
Only dyadic densities occur, so Tantau’s effective bound already suffices for this search. Zha’s draft gives membership in $cal(G)$ at algebraic targets #cited("Zha")[Theorem 4(3) and p. 7] via the unsigned 2-uniform spectrum before closure with fair bits.

#proof(of: [the last assertion of @strict])[
  When $p=alpha$, every one of $alpha$ occurs through position $E$. The carry argument leaves no room for a term with exponent greater than $E+T$. Thus each feasible setting forces at most $J-1$ bits. Take the union of these sets of bits and the controls. This gives at most $H+T(J-1)$ inputs, and every other bit is free at every feasible setting. Hence these inputs determine the entire solution set.

  *Bounding the dimension.* Fix irrelevant inputs to zero and, if needed, pad with unused inputs to reach exactly $H+T(J-1)>=1$ variables. The tests remain affine and the density stays the same.

  *Listing the tables.* On these variables assign each input point one of the outcomes $0,1,$ or neither. Solve the linear equations for the first two outcomes. If consistent, check that the resulting affine space of forms forces neither zero nor one at any point marked neither. These checks suffice by the finite union argument in @controls. Enumerating intersections of the resulting tables decides membership in $cal(S)$.

  *Graphs.* Each nonisolated vertex matters, since adding it to a singleton consisting of a neighbour breaks independence. Delete isolated vertices and pad by them to the same dimension bound, then enumerate graphs to decide membership in $cal(G)$.
]

For dyadic $alpha>=alpha_0>0$ with last one at position $e$, both bounds $T J$ and $H+T(J-1)$ are $O_(alpha_0)(1+e)$. At equality any subsystem preserving density has at least $e$ relevant inputs since its reduced denominator is $2^e$. Each test uses $O_(alpha_0)(1)$ inputs by @width, so the number of tests must also grow at least linearly in $e$. The stars at the start of @effective give unbounded $e$.

#verification[
#lean-intro

*Checked in Lean.* The first six items are about #comparison("CubeSections", public: true), which has nine statements. The other fourteen have, in the order below, ten, ten, two, fifteen, eleven, seven, three, two, five, two, five, one, eleven and four.
- `growth` is @growth, for $Gamma_k (alpha)$, for linear planes and for affine planes.
- `any_window` gives $abs(J_k inter S_k) slash (delta 2^k) arrow.r 0$ for arbitrary $J_k$ and fixed $delta>0$, even for affine planes. This implies both parts of @sparse. `conjecture_C` says that at most half of the integers up to $2^(k-M)$ occur, for each fixed nonnegative integer $M$ and large $k$.
- `missed` is @cut-theorem together with the matching upper bound. With `growth` it covers $alpha<=1 slash 8$ in @gap.
- `three_sixteenths` is @four-words, and `nine` is @nine without the dimension of the ambient space.
- `initial_sizes` gives the earlier bound of graph type in @smallest, with a numerical error constant. Its proof uses the initial interval of clique counts from the companion paper, giving the earlier leading constant $1 slash 2$. The selector construction in @selectors gives a separate written proof of the leading bound for graph counts.
- `graph_sections` is $Gamma(k) subset.eq S_k$, and `finite` says that the sets of sizes are finite.
- In #comparison("CubeSectionGap", public: true), `affine` and `complement` are the remarks in the introduction on affine planes and on cliques, and `gap` is @gap for every $alpha$. `above_half` is the list of Groenland and Johnston in @half, `thirty_five` and `core` are @thirty-five and @core. The statements `five` and `five_count` give @five, the exact range and the $k-5$ lower bound. For $k<6$ the latter bound is trivial and `five` excludes these sizes even with $k-4$ truncated at zero. In @small, `small` gives @nine with minimum ambient dimension, and `initial` supplies counts 10 to 126 on nine vertices and $[k+1,2^(k-2)]$ for $k<=8$.
- #comparison("CubeSectionLeading", public: true) has one statement for each row of @values, and `free_case` and `words` for the families of sizes in @eighth. Together these contain @graph-words.
- #comparison("CubeSectionQuasi", public: true) is the proposition of @quasi, for sections and for graphs.
- #comparison("CubeSectionSteps", public: true) starts with the passage from a section to a space $U$ in @signs. It has @core with both cases described, @fibres, @fibre-size, both lists in @linear-list with their graphs, @three, and both forms of @cubic-list.
- #comparison("CubeSectionLanguages", public: true) has one statement for each item of @sorting. It also has @as-formulas, with both sentences, @ratio, @power-sums, @three-points and @necessary. `language_densities` says that $cal(S)$ is the set of densities of the tests, and that the densities of $cal(K)_2$ lie between $cal(G) union {0}$ and $cal(S)$.
- #comparison("CubeSectionCoclones", public: true) has the three items and the last sentence of @coclones. `post_case` gives the consequence of Post’s classification used here. A clone that contains neither $"maj"$ nor $x plus.o y plus.o z$ lies in one of $"S"_0^3$, $"S"_1^3$, $"E"$, $"V"$ and $"N"$. `five_case` and `coclones_of_mem` are steps.
- #comparison("CubeSectionExamples", public: true) has @arity-three, @clone-bounded and @modular.
- #comparison("CubeSectionOrderType", public: true) has @weight-type and the first item of @test-order.
- #comparison("CubeSectionThresholds", public: true) has @width, @locality, @test-locality and the second item of @test-order. `integer_tests` says that every test with real coefficients has the solutions of a test of the form @integer-test.
- #comparison("CubeSectionArity", public: true) has the conclusions after @modular. The language $cal(M)$ satisfies (CA) and has polynomially many counts above each density, but for no $T$ are its counts at least $2^k slash 4$ all sums of at most $T$ powers of two. Its densities contain an infinite increasing sequence.
- #comparison("CubeSectionRate", public: true) has both assertions of @rate, the product bound of @pay-twice and @coefficient-cost. For rational tests of density at least $k^(-3 slash 2)$ and large $k$, `few_sums` gives the consequence of @few-sums used in @moving, with at most 39 forms and $O(k^(1 slash 10))$ nonzero variable coefficients left per form. Only `rate`, `density` and `coefficient_cost` assume the inverse theorem of Nguyen and Vu #cited("NV")[Theorem 2.1, p. 6 and Section 5], named `InverseLittlewoodOfford`.
- #comparison("CubeSectionNormal", public: true) gives a system with the same count under the hypotheses of `few_sums`. It has $s<=39$ extra bits, controls, chosen shifts and one vector equation. It satisfies the product bound of @pay-twice, $r<=4L$ and $h=O(k^(1 slash 10)L)$.
- #comparison("CubeSectionStrict", public: true) has the first item of @strict, the circuits of the second for every real $0<alpha<=1$, and the bound on the number of inputs in the third, with the reduction to one dimension in @finite-search. It also has the two bounds and the lemma on carries in @effective-bounds, the bound on $E$ for rational $alpha$, the upper bound on the number of determining inputs for dyadic $alpha$ in @finite-search, the stars, and the implication chain in @effective-circuits.
- #comparison("CubeSectionSearch", public: true) gives decidability of membership in $cal(S)$ and $cal(G)$ for rational densities. For $0<a<=b$ the depth bound and size exponent are computable from $a,b$, and the three circuits for $alpha=a slash b$ from $a,b,k,m,L$. Computability here is in the sense of Mathlib. `word_injective` says that the written form of a circuit determines it.

*Proved only on paper.* No comparison states the intermediate estimates of @intro, @polynomial-magnitudes, @rank-price, the list estimate in @rank-list, @weighted-graph-counts, the construction in @selectors, @interval, @pack-equations, @scales, @magnitudes, @row-sum, @label-sum, @weighted-counts, @uniform-law, the lemmas in @uniform-size or the consequences for arbitrary thresholds, two-literal clauses and leading coefficients. In particular, `few_sums` does not give @few-sums for general $b,m$ or its application with $b=256$ in @uniform-core. The elementary proof of @coefficient-cost here, including the stronger bounds at its end, is independent of the inverse theorem assumed in Lean. No comparison states the running time of the two scans in @effective-circuits, the extension to headers or the bounds on the number of tests for dyadic thresholds at the end of @finite-search.

No comparison states @no-approach, @dense-part, @classes, @digit, @three-outside, @tests, @rigid, @gap-test, the bound in @upper for a given $d'$, or the displays @expansion, @erdos and @average. The displays @bipartite and @core-density are stated only for $d=2$. All these are steps towards results that Lean checks. Lean counts the missed sizes of @four-words but does not say that they are the numbers @word-size. @free-count is checked for $alpha>3 slash 16$, where only the free case occurs. For smaller $alpha$ `words` treats both cases together. That a section has at most $2^k$ points for every $k$ is also shown only in the text.

Every numbered lemma, theorem, corollary and proposition of @constraint and @thresholds is in a comparison. Most remarks there are not, for instance that the tests satisfy (CA), that the condition of @coclones on the clone is sufficient for every language, the conclusions after @clone-bounded, and the circuits for each input length in @circuits. Also proved only on paper are the remarks in @thresholds on the set of Balister, Bollobás and Gunderson and on the relations ${(1,dots,1)}$.

*Differences.* `CubeSections` counts the cliques of a graph in place of its independent sets. By `complement` this gives the same numbers. The Lean proof of the upper bound in @growth compares the numbers of forced bits directly and does not use the rank argument of @parity. For @quasi it does not use the theorem of Woods. In `CubeSectionSteps` tied coordinates carry a sign and are not changed.

Apart from the three statements of `CubeSectionRate` named above, no comparison assumes a cited theorem. `InverseLittlewoodOfford` is stated for signs and vectors in any torsion-free abelian group. For distinct weights in such a group, `coefficient_cost` bounds the number of possible coordinate matrices up to reordering, for $d<=2k$ and $1<=P<=2^39 k^(3 slash 2)$. Both restrictions hold in @weight-list. The product bound `pay_twice` allows arbitrary abelian groups for the weights and uses rational shifts with independent linear parts.

That $Sigma_w$ contains no infinite increasing sequence, for which the text cites Tantau, is proved in Lean by induction on $w$ with Dickson’s lemma. The proof of $o(2^k)$ in @sorting does not use that the set of densities is closed. `post_case` has a direct proof, without the list of all clones. The Lean proofs of @three-points, of @clone-bounded, of the number of solutions in @modular and of `integer_tests` also differ from those in the text. Others differ in details, such as those of @locality and of the second item of @test-order. In `CubeSectionCoclones` a clone may contain operations without arguments. The text leaves this open, and the Lean statements cover clones with and without them. In `CubeSectionThresholds`, `CubeSectionStrict` and `CubeSectionSearch` a circuit is a tree, so a gate that is used twice counts twice, and a bound on this size also bounds the size in the text. @test-locality is stated for every $s>=1$ that has the property of $s_w (alpha)$ in @locality. The digits of an integer stand with the least significant first, which the text leaves open. The computability proof in `CubeSectionSearch` searches for circuit words of bounded depth and size that give the right answer on every input. For section densities it searches for certificates of membership or nonmembership.

*Computed.* The program `threshold.py` computes the comparison in @strict on integer systems and produces a subsystem of tests. The companion program `prefix.py` replays the count recovery of @recover-digits given the controls and an integer vector equation. It uses actual weights and interpolates the forced totals in the original controls. This check concerns the decoding step only. It does not find the forms of @few-sums or the coefficient encoding of @coefficient-cost. Small cases of both programs are compared with direct counts. No Lean proof depends on a computation outside Lean. For @nine, #release-file("scripts/cube_sections/nine.py")[`nine.py`] counts the points of the hyperplane and independently checks the graph exclusion.

#lean-checks(statements: 97, "CubeSections", "CubeSectionGap", "CubeSectionLeading", "CubeSectionQuasi", "CubeSectionSteps", "CubeSectionLanguages", "CubeSectionCoclones", "CubeSectionExamples", "CubeSectionOrderType", "CubeSectionThresholds", "CubeSectionArity", "CubeSectionRate", "CubeSectionNormal", "CubeSectionStrict", "CubeSectionSearch")
]

#ai-disclosure(
  read: 31, of: 97,
  written: [The uniform estimates in @uniform-law and the intermediate ones after it, the results for few coefficient magnitudes in @magnitudes and @weighted-counts, the one-hyperplane construction in @interval and the elementary proof of @coefficient-cost have written proofs only.],
  assumed: [The Lean statements on quantitative sparsity assume the inverse theorem of Nguyen and Vu.],
)

#pagebreak(weak: true)
#references()

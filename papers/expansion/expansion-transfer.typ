#import "expansion-common.typ": *

= What the error term would imply <converse>

The strict error in the expansion for *any* fixed pair of deficits already implies the square gap. Following the two-pair construction of #cited("S")[§6], we copy a row and a column, filling their intersection consistently. Repeating the copies gives the desired rectangle. We then give a separate route to the fair-sign coefficients with weaker error.

Let $u=t+1$ and let $sigma_u$ be the probability that an i.i.d. $u times u$ square of the inherited law is singular and pair-free. Denote by $Delta_(a,b)$ the probability in either line of @expansion minus its displayed finite sum, retaining the cutoff $B$.

#theorem(name: "transfer in both directions", number: "11")[
  For fixed $a,b≥1$, each of the two discrepancies satisfies
  $
    expBase(abs(Delta_(a,b))) < B
     quad "if and only if" quad
    expBase(sigma_u) < 1/2.
  $
  This equivalence uses the analytic estimates of §§#no(<fresh>)–#no(<scalar>) and the coarse rank bounds, independently of @exponent. For fair signs, assuming #cited("HSW")[#link("https://arxiv.org/pdf/2609.39463v2#page=40")[Lemma 5.3]] and #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=3")[Theorem 3 and Remark 4]], the two formulas have error $O_A (n^(-A) B^n)$ for *every* fixed $A>0$ without using @exponent.
] <transfer>

Bases use $n$th roots, unchanged by replacing $n$ by $u=n+O(1)$. At square corank two, $B=1/8$ and the finite sum gives exactly the six polynomials in @gap. Even the weaker error fixes all their coefficients. A leading equivalent alone cannot give the strict gap.

== Keeping track of the unlisted event

A matrix is unlisted at target $v$ if neither side has a witness on the lists of @finite-sum for that target, still at cutoff $B$. Let $D_v$ be the probability of rank at most $v$ and unlisted there. Even without a strict square estimate, the incidence calculation in @probabilities gives
$
  Delta_(a,b) = D_t - f D_(t-1) + O(theta^n), quad theta<B,
$
where $f=0$ for the tail and $f=1$ for the point. Indeed the incidence error concerns only occurrences, and the two opposite strips have a strict gap in both calculations.

The next tail already has $expBase(D_(t-1))<B$. Indeed the non-strict part of @two-sides suffices in @local at these larger deficits, giving upper base $2^(1-(a+1)-(b+1))=B/4$ for failure to localize. Unlisted bounded witnesses have mass below $B$ with a uniform gap. Thus both discrepancies equal $D_t$ up to an error of base strictly below $B$.

== Duplicating rows and columns

Start with a pair-free singular $u times u$ square $S$. Exclude any relation on either side on at most $L$ coordinates, for a fixed $L$ larger than all support bounds of the lists at rank $t$. By pair-freeness a minimal such relation uses at least three coordinates. The finite antichain argument in @exclusion gives upper base at most $3/8$.

For fair signs append $a-1$ copies of the first row and $b-1$ copies of the first column, extending each copy into the new corner. For a fixed $S$ the probability cost of this particular completion is
$
    2^(-(m n-u^2)) = 2^(-(a+b-2)u-(a-1)(b-1)).
$
The completion still has rank at most $t$. Fold each left relation of support at most $L$ by adding coefficients on copies to that on the original. This gives a relation of no larger support in $S$, so the result is zero. The kernel of folding has dimension $a-1$, too small for a listed left witness. On the right it has dimension $b-1$. Thus the completion is unlisted.

For the ternary law write $w(S)$ for the probability of the particular array $S$ and $K=m n-u^2$ for the number of new entries. We can choose which row and column to copy after seeing $S$. For each of the $u^2$ choices let $f_(i j)$ be the conditional probability of the prescribed completion. Then
$
                 product_(i,j) f_(i j) = w(S)^K.
$
Each old entry supplies $u(a-1)$ factors in the row strips, $u(b-1)$ in the column strips and $(a-1)(b-1)$ in the corners as we range over the choices. Thus if $w(S)≥z^(u^2)$ for some fixed $0<z<1/2$, a choice attaining the maximum has probability at least $z^K$.

Write $p,q$ for the two sign probabilities. The total probability of squares below this weight threshold satisfies
$
  sum_(S:w(S)<z^(u^2)) w(S)
   ≤ z^(u^2/2) sum_S sqrt(w(S))
   = (sqrt(z)(sqrt(rho_n)+sqrt(p)+sqrt(q)))^(u^2).
$
The parenthesis tends to $sqrt(2z)<1$, giving upper base zero even at zero density. Different squares give different completions by restriction. Hence for some $c<1/2$,
$
    D_t ≥ z^K (sigma_u-O(c^n)).
$
If $expBase(D_t)<B$, choose $z$ close enough to $1/2$ that $expBase(D_t)/z^(a+b-2)<1/2$. This gives the desired strict bound on $sigma_u$.

Conversely, the square used in the unbordered argument of @two-sides has side $t+1$, including when redundant rows or columns were removed in @local. Thus a strict gap for this single square law suffices throughout §§#no(<localization>)–#no(<probabilities>) for $D_t$. The preceding bound on $D_(t-1)$ completes the reverse implication.

== A route through polynomial concentration and random spans

*The covering input.* For fair signs with $V=0$, #cited("HSW")[#link("https://arxiv.org/pdf/2609.39463v2#page=40")[Lemma 5.3]] permits a smaller threshold in the proof of @prescribed. We use their covering lemma without proof. Following #cited("S")[§2], we keep real representatives. For every fixed $D>1$ we obtain, outside a base-zero exception, simultaneously for all incompressible unit kernel vectors,
#eqn("15.1")[$
      cal(A)(x) ≤ L (N+1)^D 2^(-N).
$] <polynomial-atom>
This bound for $M=N+O(1)$ has two uses. The argument below takes $D=2$ and also uses #cited("X"). The polynomial correction in @fair-quarter uses $D=1+epsilon/2$ on the full square and requires only the covering input.

Decrease $alpha,nu$ if necessary to have $0<alpha≤1/4$, $0<nu≤1/2$. This enlarges the incompressible set. For the uniform law on $lr({-1,1})$, #cited("HSW")[(5.2)–(5.5)] give constants $L,C$ depending only on $alpha,nu$. With $tau$ as in @fresh they give $tau(x)≤nu/sqrt(N)$ and the following cover for any fixed $A≥1$, $D>1$ and all large $N$. Put #box[$h=(N+1)^D 2^(-N)$]. If $0<r≤nu/4$ and $J=floor(nu/r)-1≤1/h$, at most $exp(-A N)(C J)^N$ integer centers suffice to approximate all $sqrt(N)x/tau(x)$ with $r/2<tau(x)≤r$ to within one in each coordinate.

Take dyadic levels starting at $r=2h$ and ending at the first $r≥nu/sqrt(N)$. Then $r≤nu/4$ and $3≤J≤nu/(2h)≤1/h$ eventually. Since $J≤1/r$, this gives at most $exp(-A N)(C/r)^N$ balls of Euclidean radius $sqrt(N)$ per level.

Equation (5.4) of #cited("HSW") estimates concentration at zero for the integer center. We use only the cover. Each $x$ is within $2r$ of the normalized center of its ball, so choosing one original $x'$ per occupied ball gives @net. Since $tau(x')≤r<2r$, every interval of radius $2r$ has mass at most $2 L r$ for $⟨x',Y⟩$. The tube estimate of @fresh thus gives $tau≤h$ off a base-zero exception, even for $M=N-2$ since $r^(-2)≤4^N$. Now $cal(A)(x)≤cal(L)_x (s)≤L s$ for $h<s≤1$. Letting $s$ decrease to $h$ gives @polynomial-atom as in #cited("HSW")[(5.2)].

*The extra vertex.* In a pair-free singular square of side $u$, the low-rank and compressible cases have base strictly below $1/2$ by @exclusion. Apply @polynomial-atom to the square. In the remaining case its right kernel is a line with atom at most $d_u=L(u+1)^2 2^(-u)$ outside a base-zero exception. Remove any row leaving full row rank. The remaining rows determine that line, and their span contains an extra sign vector, the missing row.

For each fixed deletion keep only blocks satisfying these two conditions. The probability of an extra vector is $O_H (u^(-H))$ for every fixed $H$ by #cited("X")[#link("https://arxiv.org/pdf/2609.29756v2#page=3")[Theorem 3 and Remark 4]]. Given the block, the independent omitted row hits the span with probability at most $d_u$. Summing over $u$ deletions and taking $H$ sufficiently large yields
$
      sigma_u=O_A (u^(-A)2^(-u)) quad "for every fixed" A>0.
$

To pass to $D_t$, use the unbordered square and strips in @localization. Write $r=a+b-2$. On the pair-free singular square, the probability of a normal with a fresh atom above $d_u$ has upper base at most some $gamma<1/2$. Indeed the compressible cases have this saving by @exclusion, and @polynomial-atom treats the rest. Take $beta>1/2$ with $gamma beta^r<B$. Apply @long-relations at this $beta$ with $u$ in place of $t$ on both sides, discarding the exceptions at upper base strictly below $B$. For each choice of square there remain two contributions.

+ If some nonzero left or right normal of the pair-free singular square has an atom above $d_u$ in its fresh test, charge the $r$ fresh tests at $beta^u$ each. The joint upper base is at most $gamma beta^r$.
+ Otherwise all such atoms are at most $d_u$, giving a cost of at most $sigma_u d_u^r$. This is $O_A (n^(-A) B^n)$ for every $A>0$ since we can absorb any fixed polynomial loss in the estimate on $sigma_u$.

By @bounded-set the square and the $r$ strips suffice even in the presence of short relations, unless there is a bounded witness. The polynomial number of square positions can be absorbed by increasing the inverse-power saving. Unlisted bounded witnesses and the incidence errors are exponentially smaller. This proves the final assertion.#qed

#note[*Two roles for #cited("S")[especially §§2, 4, 6–8].* Its inverse multiplicity argument controls the polynomial loss from selecting a spanning deletion. With the HSW input it resolves the square coefficients through $C_6$ at corank two. Its local counts agree with @sixth. Here #cited("X") allows arbitrary polynomial losses. The converse above uses just one prescribed completion per initial square and requires neither external result.]

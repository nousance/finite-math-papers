#import "second-term-common.typ": *

= Which vertices appear in a span? <span>

Sample $r$ independent rows under @law. A signed triple uses three distinct row indices with coefficients $±1$, up to simultaneous reversal. It succeeds if the sum is a sign vector. Let $t_j$ be the probability that a signed sum of three original letters with $j$ minus signs is $±1$. Since $t_0=t_3$ and $t_1=t_2$, the expected number of successes is
$
   T_r=binom(r,3)(t_0^n+3t_1^n).
$
As before, an extra vertex differs from every sampled row and its negative.

#proposition[
  For each sequence satisfying @law, uniformly in $1≤r<n$, the probability of an extra sign vector is $T_r+O(nu^n)$ for some $nu<3/4$. Except with probability $O(nu^n)$ all extra sign vectors come from successful triples, at most one triple succeeds and, if one succeeds, both signs of its sum are extra.
] <triples>

#proof[
  For fair signs each triple succeeds in one coordinate with probability $3/4$. Two distinct triples have strictly smaller joint probability. On the same support their forbidden opposite pairs of assignments differ. On distinct supports force the second triple to fail. At least one letter of the first is still free, so we can arrange success there. There are finitely many overlap types and their probabilities converge to the fair ones. Even summing over all choices gives upper base below $3/4$. A triple copying a sampled row up to sign forces a nontrivial relation on at most four rows, of upper base at most $1/2$.

  Now suppose there is an extra vertex outside the signed triples. Select one, $y$, using only the sample. Pad with independent original rows to $n-1$ rows, then append $y$ to make a singular square.

  Among the first $n-1$ rows, a pair or signed four costs upper base at most $1/2$, as does a column prescription tested just on these rows. These bounds are unconditional. A row prescription involving $y$ must use a padding row, since otherwise $y$ would be a sampled row up to sign or a signed triple. Given the sample, fix the prescription and test one such padding row after exposing the others. It costs at most $p_*^n$.

  In all remaining cases the square lies outside $D_2 union D_4$. Given the first $n-1$ rows, a fresh original row equals $y$ with probability at least
  $
     ((1-rho)(1/2-abs(delta)))^n=2^(-n) exp(-o(n)).
  $
  Thus @ternary bounds the probability of these cases by $2^n exp(o(n)) O(theta^n)$. All errors admit a common base below $3/4$.
]

This proves @extra on setting $t_0=t_1=3/4$. For $r=1,2$ use $binom(r,3)=0$. For $3≤r<n$ the error is exponentially small relative to $T_r$.

== How a rare column relation changes the mean <mean>

Let $r=n-1$ and let $S$ count all sign vertices in the span. A single column relation can make $S$ exponential in $n$. The exceptional event in @triples therefore needs a separate analysis for the mean.

#corollary[
  With the probabilities of @varying and some $nu<3/4$,
  #eq[$
    bb(E) S =& 2r(1-rho)^n + 2 T_r + 2^(n-1) binom(n,2)(p_0^r+p_1^r) \
       &+ frac(3,8) 2^n binom(n,4)(w_0^r+4w_1^r+3w_2^r) + O(nu^n).
  $] <mean-full>
  In particular for fair signs,
  $
    bb(E) S=(n-1)(n+2)+8(binom(n-1,3)+binom(n,4))(3/4)^n+O(nu^n).
  $
] <expectation>

#proof[
  Write $A$ for the sample and append an independent original row to form $M$. If $A$ is row deficient and the new row hits any of its $S$ sign vertices, the rank stays below $n-1$. These hits are disjoint. Thus
  $
    ((1-rho)(1/2-abs(delta)))^n bb(E)[S 1_(rk A<n-1)] ≤ pr(rk M≤n-2).
  $
  By @delete the right side has upper base at most $1/4$. Hence the deficient part of the mean has upper base at most $1/2$.

  At full row rank the span is a hyperplane. A column pair or signed four determines it uniquely, giving $S=2^(n-1)$ or $(3/8)2^n$, respectively. No two such prescriptions can coexist. A specified prescription together with row rank failure costs upper base at most $1/4$ by deleting a pivot column and applying @ternary to the remaining square. This gives both column terms of @mean-full up to error of upper base at most $1/2$.

  At full rank without those prescriptions, linear independence makes the signed copies of zero-free rows and successful triple sums all distinct. We may count both signs of each unconditionally. Indeed there are only polynomially many candidates and the excluded cases of row rank failure or column prescriptions have upper base at most $1/2$ by @delete.

  Appending any further sign vertex gives a singular square outside $D_2 union D_4$. Testing a fresh original row as above bounds the mean number of such vertices by $2^n exp(o(n)) O(theta^n)$. Summing proves the formula.
]

== Checks at a fixed size <finite>

Let $N_2$ and $N_4$ count pair and signed four prescriptions on either side. At every $n$,
$
   pr(rk M<n, N_2=0)
     ≥ bb(E) [N_4-binom(N_4,2)-N_4 N_2].
$
This follows pointwise from two-term inclusion–exclusion. To exclude zero rows and columns as well, subtract $2n rho^n$. For the span use the same inequality with the number of successful triples and subtract every occurrence that copies a sampled row up to sign. The subtracted count can repeat the same triple.

#figure(
  table(
    columns: 4, align: (right, left, right, right),
    tcell[$n$], tcell[Target for fair signs], tcell[Reference], tcell[Lower bound / reference],
    [20], [Singular outside $D_2$], [$bb(E)N_4$], [$>0.9960$],
    [24], [Singular outside $D_2$], [$bb(E)N_4$], [$>0.9994$],
    [24], [Extra vertex, $r=23$], [$T_r$], [$0$],
    [60], [Extra vertex, $r=59$], [$T_r$], [$>0.9949$],
  ),
  caption: [Finite lower bounds, clipped at zero. At $n=24$, $T_23>7$, so the expected number of successful triples cannot serve as a probability.],
) <numbers>

For two prescriptions on the same side one sums over their overlap size and the relative signs, with one representative per overall sign. For opposite sides, condition on the intersection of their prescribed rows and columns. Enumerate the allowed columns in that corner while keeping the partial row sums. The remaining tests are disjoint. This gives @numbers and works without any asymptotic input. It does not bound the other causes from above.

#verification[
  #lean-intro

  *Checked in Lean.* None of these comparisons assumes an outside theorem.
  - #comparison("ExpansionTwoTerms") has 3 statements. They give @main and @ternary with all assertions about exclusions, for $theta=(3/8)exp(-5 dot 10^(-12))$.
  - #comparison("ExpansionDenominator") has 3. They give @denom, the inequality $exp(-C)<3/4$ and a version that is uniform over a window of laws.
  - #comparison("ExpansionExtraVertices") has 3. They give @extra and @triples, uniformly in $1≤r<n$.
  - #comparison("ExpansionVertexMean") has 3. They give both formulas of @expectation.
  - #comparison("ExpansionReplacement") has 6. They give the criterion @primitive, @orders, @remove, @new-law with $d=10^(-11)$, the bound for the large primes of @split and @fixed-primes.
  - #comparison("ExpansionReplacementTools") has 6. They give @one-char, @rect-test, @small-order with the bound @bounded, @high, the bound on sumsets in the proof of @ball and @ball itself.
  - #comparison("ExpansionLawTable") has 4 on @laws and the numerical claims after it.
  - #comparison("ExpansionSecondSteps") has 3 on assertions inside the proofs. They give the base $1/4$ at rank at most $n-2$ in @delete, the base $1/2$ for the deficient part in @mean, and the relative error after @triples.
  - #comparison("ExpansionFiniteSizes") has 6 on @finite. They give the expected numbers and the three lower bounds at every size.

  The stronger denominator estimate does not follow from the exponent bound already checked in Paper 4. The only analytic input from that paper is #input, used in @delete. There #comparison("ExpansionSteps") states it for every prescribed space and all centers. The library lemma `Prescribed.uniform_atoms` in `ExpansionProof/PrescribedProjection.lean` covers all centers. The zero-center comparison alone would not suffice for @delete.

  *Finite replacement.* In #comparison("ExpansionSwitch"), `exchange` swaps a column and a fresh word, `one_step` proves the two estimates at a fixed index and `many_steps` sums them with an exceptional term. These prove the weighted count in @reverse given the removal, loss and test bounds. The estimates supplying those hypotheses, including @new-law and @remove, are in #comparison("ExpansionReplacement").

  *Proved only on paper.* @switch and the displays @last-est and @rec have no statement of their own, because the Lean proof of @denom takes a different form there. Every other theorem, lemma, proposition and corollary is stated, but several displays inside the proofs are not. The values in @numbers and $T_23>7$ come from programs.

  *Differences.* The comparisons #comparison("ExpansionReplacement") and #comparison("ExpansionReplacementTools") bound probabilities uniformly for $rho≤w$ and $abs(delta)≤w$ with a fixed $w>0$, in place of sequences of laws. In #comparison("ExpansionSecondSteps") an upper base of at most $b$ is a bound $c^n$ for every $c>b$ and all large $n$.

  #lean-checks(statements: 40, "ExpansionSwitch", "ExpansionTwoTerms", "ExpansionDenominator", "ExpansionExtraVertices", "ExpansionVertexMean", "ExpansionReplacement", "ExpansionReplacementTools", "ExpansionLawTable", "ExpansionSecondSteps", "ExpansionFiniteSizes")

  *Reproduction.* The finite calculations use exact rational arithmetic. In the accompanying scripts, `second_term.py` computes @numbers and `test_second_term.py` checks the intersection counts by separate finite enumerations. The file `test_second_term_proof.py` reads @laws from the source, checks its inequalities with rational enclosures for logarithms, and tests the finite removal and sumset arguments in small examples. These calculations do not verify an asymptotic probability.
]

#ai-disclosure()

#references()

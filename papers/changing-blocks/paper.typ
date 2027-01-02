#import "../template/article.typ": *
#let release-file = release-file.with(tag: release)
#let comparison = comparison.with(tag: release)
#show: article.with(
  title: "Identifying mixtures when the lost labels change from group to group",
  short: "Mixtures with changing lost labels",
  category: "Probability",
  issued: datetime(year: 2027, month: 1, day: 1),
  status: "published",
  version: 2,
  keywords: ("mixture models", "identifiability", "grouped samples", "symmetric groups", "reflection groups"),
  msc: ("62E10", "20C30", "20F55", "44A60"),
  abstract: [
    Each group draws a hidden probability vector on $m$ slots. A named random block of $2<=b<m$ slots has unordered or pooled counts, the rest labelled. Every block is possible. Let $F$ be the product of factorials of the $b-1$ nearly equal parts of $m$. For $2h<F$, mixtures of at most $h$ vectors need $2h-1$ trials against each other and $2h$ against any law, as with full labels. Otherwise no size suffices. For unordered counts one factor bounds labelled total variation by the worst report error at all identifying sizes. Pooling allows this exactly for $h<2^t$, $t=m-b$. Then for two mixtures the sharp order is $(m slash t)^(2h-1)$ at fixed $h$. At the first failure for pairs, $b=2$ and $h=2^t$, the factor grows as $n^(1 slash (2t))$ even against an arbitrary law. For equal sizes our polynomial-time estimator attains minimax $W_1$ rates for unknown $h$. For $3<=h<F slash 2$ adapting sizes once cuts the optimal error at $T$ trials from order $sqrt(log(2T) slash T)$ to $T^(-1 slash 2)$ and the number of distinct sizes from order $log T$ to $log log T$. Lean verifies identification, selected fixed-size bounds and equal-size $W_1$ rates. Sharper constants, higher transport orders, uniform comparisons, count-law estimation, algorithms and adaptive gains have written proofs only.
  ],
)

= Introduction <intro>
#opening[
  Each round a player throws one of several loaded four-sided dice $n$ times. We see the counts with two labels mixed up. The pair is named and any pair can occur, independently of the die and throws. Do exact report frequencies determine the dice and their weights?

  For at most $h<=11$ dice, $2h-1$ throws suffice even if we get only the sum for the mixed pair. Two collections of twelve can agree at every size. With sums and three dice, one factor bounds labelled count distance by the worst report distance over pairs at every identifying size. For four dice the least factor grows as $n^(1 slash 4)$, even allowing any competing law (@uniform).
]

A _type_ $p=(p_1,dots,p_m)$ gives probabilities on $m$ slots. A _law_ is a Borel probability measure on the simplex $Delta$ of types. A _mixture_ is a law with finite support. Each _group_ draws one type from the law and makes $n$ independent trials with those probabilities.

Draw a _block_ $B$ of $b$ slots independently of type and trials. Every block has positive probability. Reports name $B$ and label the outside counts. Inside they give _unordered_ counts or a _pooled_ total. Groups _tell two laws apart_ if the report distributions differ.

For $2<=b<=m$ let $F(m,b)$ be the product of the factorials of the $b-1$ nearly equal integer parts of $m$.

#theorem(main: true)[
  Let $2<=b<m$ and $h>=1$. Take unordered reports in Parts 1 and 2.
  + Let $h<F(m,b) slash 2$. Groups of size $n$ tell any two different mixtures of at most $h$ types apart if and only if $n>=2h-1$. They tell every mixture of at most $h$ types apart from every other law if and only if $n>=2h$.
  + There are two different mixtures with $F(m,b) slash 2$ types each, all with equal weights, that have the same reports for every $n$. So for $h>=F(m,b) slash 2$ no group size is enough.
  + Both parts hold also for pooled reports.
] <main>

#caveats[
  The threshold is worst case. Independent types with densities almost surely allow identification against every law at size $2h$ for any $h$ (@generic). We require named blocks. For unordered reports all blocks through one slot suffice (@star), or any connected set of pairs for $b=2$ (@reflections).
]

For comparison, keeping all labels gives the sizes $2h-1$ and $2h$ #cited("VS")[Theorems 4.1–4.4], the latter against finite mixtures. Newman #cited("Newm")[Corollary A.5 and Lemma A.6] gives the second bound against arbitrary laws and shows why it suffices to check finite mixtures. See also #cited("RL")[Theorem 1.1 with blocks of size 1]. Losing the same block of $b$ labels every time raises the sizes to $b(2h-1)$ and $2b h$ and identifies types only up to renaming within it #cited("RL")[Theorem 1.1]. Changing the pair in the dice example thus halves the required group size and recovers the labels.

#figure(
  table(columns: 9, align: center,
    tcell[$m,b$], [$3,2$], [$4,2$], [$4,3$], [$5,2$], [$5,3$], [$5,4$], [$6,3$], [$6,4$],
    tcell[parts], [$3$], [$4$], [$2+2$], [$5$], [$3+2$], [$2+2+1$], [$3+3$], [$2+2+2$],
    tcell[$F(m,b) slash 2$], [$3$], [$12$], [$2$], [$60$], [$6$], [$2$], [$18$], [$4$],
  ),
  caption: [The first number of types for which no group size suffices.],
) <values>

For $b=2$ we have $F(m,b)=m!$. If $2b>=m+2$, all parts are $1$ or $2$ and $F(m,b)=2^(m-b+1)$. For $b=m-1>=3$ the first part covers only $h=1$.

At size $n$ write $"TV"_n (mu,nu)$ for the total variation distance between fully labelled count laws and $"TV"_(n,B) (mu,nu)$ for the distance between report laws given $B$. Pooling the unordered counts gives $ "TV"_(n,B)^"pooled" <= "TV"_(n,B)^"unordered" <= "TV"_n$.

#theorem[
  Let $2<=b<m$ and $1<=h<F(m,b) slash 2$. There is a constant $C$ that depends only on $m$, $b$, $h$ and $n$ such that
  #eq[$ "TV"_n (mu,nu)<=C max_B "TV"_(n,B) (mu,nu) $] <compare>
  + for all mixtures $mu$ and $nu$ of at most $h$ types, if $n>=2h-1$,
  + for all mixtures $mu$ of at most $h$ types and all laws $nu$, if $n>=2h$.
  The same constant works for both kinds of report.
] <approx>

*Which reports suffice?* Put $t=m-b$. For the two size requirements in @approx these are the exact ranges for identification and for a factor independent of $n$ (@main, @star, @uniform).

#align(center)[
  #table(
    columns: 3, align: (left, center, center),
    tcell[Conclusion], tcell[Unordered], tcell[Pooled],
    [Identification with all blocks], [$2h<F(m,b)$], [$2h<F(m,b)$],
    [Identification with all blocks through one slot], [$2h<F(m,b)$], [$h<2^t$],
    [Uniform factor in @compare with all blocks], [$2h<F(m,b)$], [$h<2^t$],
    [Uniform factor with all blocks through one slot], [$2h<F(m,b)$], [no $h>=1$],
  )
]
With all blocks at each _fixed_ such $n$, @compare has the threshold of the first row. At $2h>=F(m,b)$ interpolation separates the invisible pair of @main with full labels. Even shorter groups preserve all labelled distinctions under the type bound (@boundary, @middle-count), though the factors can differ (@sharp-three).

*What is estimated?* For the mixing law both reports give the same sharp $W_1$ exponent $1 slash (2h-1)$ for two mixtures (@rates), compared with $1 slash (b(2h-1))$ for one fixed lost block #cited("RL")[Theorem 5.1]. Estimation at a common size and allocation under a trial budget use only outside counts (@variable-risk, @variable-budget). For the labelled _count law_, estimation uniformly over sizes uses the last two rows (@count-risk). In the third row the optimal pooled factor for two mixtures has order $(m slash t)^(2h-1)$ at fixed $h$ (@visible-factor).

== Previous work <previous>
*The count behind identification.* Consider a signed measure invisible to unordered reports at all sizes. For each $B$ its average over permutations of $B$ vanishes by polynomial approximation on $Delta$. This holds also on restriction to the rearrangements of any one type. Take the partition $lambda$ of $m$ with as many parts $b-1$ as possible. Its column lengths are the $b-1$ nearly equal parts of $m$. It dominates exactly the partitions with first row shorter than $b$. By the argument of @floor the common kernel of the block averages consists of the isotypic summands of these shapes. On one rearrangement class this is the code of Liebler and Zimmermann #cited("LZ")[Corollary 2.5(2)]. Their Theorem 4.6 states that every nonzero word has at least $product_s s^(lambda_s)=F(m,b)$ nonzero entries.

Their induction uses Lemma 4.5, which requires at least as many different last entries in the support as $lambda$ has parts. Werby #cited("Wer")[Proposition 5.3] disproves this step. For $lambda=(2,1)$ we have $m=b=3$. The sole block average annihilates $123-213$, yet both terms end in $3$.

On permutations of one list of distinct entries, Werby #cited("Wer")[Theorem 1.3 and Corollary 5.2] proves the support bound for every partition. For our $lambda$ his argument also gives $F(m,b) slash 2$ points of _each sign_. Here zero outside marginals are equivalent to zero block averages, since the outside entries determine the remaining multiset. By his Corollary 5.2, multiplying each weight by the sign of its permutation lets us apply his Theorem 3.4(a) for the conjugate partition $lambda'$. The support is unchanged, so some slot takes at least $lambda'_1=ceil(m slash (b-1))$ values. Slice the _original_ weights by that slot. For $m>b$ each nonzero slice has zero outside marginals for blocks avoiding the slot. Induct using $F(m,b)=lambda'_1 F(m-1,b)$. At $m=b$ both signs must occur.

*Earlier support bounds.* A nonzero finite signed array with zero outside marginals has at least $2^t$ points of each sign. For the connection with degrees of generators see Kahle #cited("Kah")[Theorem 5 and Lemmas 9 and 12]. His erratum #cited("KahE") corrects the comparison with Ay and Knauf and the implication between corollaries in the remark on maximizing multiinformation. It leaves these results unchanged. Nunley #cited("Nun")[proof of Theorem 14, pp. 17–18] gives a short argument. Take a smallest set of slots with nonzero marginal, say $j>t$ slots. In that marginal record agreement with a fixed nonzero cell by one bit per slot. The all-ones weight is nonzero and all proper marginals vanish. Flipping any bit therefore negates the weight, giving $2^(j-1)$ patterns of each sign. Each positive pattern comes from at least one positive entry of the original array, and likewise for negative patterns.

This gives the sharp counts for pooling when $2b>=m+2$, and on the $m-1$ free coordinates in Part 2 of @star. For permutations of one list of distinct entries with $m=2t+1$, Nunley also obtains $3 dot 2^(t-1)=F(m,b) slash 2$ points of each sign. For $2b>=m+2$ the survey of Sotnikova and Valyuzhenich #cited("SV")[Theorem 1, parts 2 and 4] gives the total count for any finite alphabet. See also Valyuzhenich and Vorob’ev #cited("VV")[Theorem 3] for at least four letters. For binary points Hirao et al. #cited("HIN")[p. 1] credit Frankl and Pach with the total bound for null designs and Deza, Frankl and Singhi with the bound for each sign.

For two mixtures of at most $h$ types, encode the values in each slot by letters. Apply De, O’Donnell and Servedio #cited("DOS")[Theorem 13 in the proceedings] to the signed difference on at most $2h$ words. The total variation of the _type laws_ is at most $(2h)^(O(log(2h)))$ times the largest marginal distance on at most $floor(log_2(2h))$ slots. The same number of slots occurs in the pooling condition of @uniform for _count laws_, even as types merge.

For $b=2$, first take integer coordinates and translate them to be nonnegative. Zero outside marginals at constant coordinate sum make the generating polynomial vanish whenever two variables agree. It is divisible by the Vandermonde, whose Newton polytope has $m!$ vertices. Thus at least $m!$ terms occur by Ostrowski’s theorem and its consequence in #cited("BSV")[Proposition 3.3 and Corollary 3.5]. For real coordinates, the finitely many entries generate a free abelian group. A generic homomorphism to the integers keeps points distinct and preserves the equalities of coordinates and of sums. Alpers and Larman #cited("AL")[proof of Theorem 2.2] use a planar convex hull argument similar to the proof of @hull.

*Projections.* With no bound on $n$, the plane case goes back to Rényi #cited("Ren")[Theorem 3], who credits Hajós with the proof for unequal masses. Heppes #cited("Hep")[pp. 404–405] extended it to higher dimensions. Projections onto any $k+1$ distinct hyperplanes through the origin determine a law supported on $k$ points among all laws #cited("FMR")[Theorem 1.1]. Alternate vertices of a regular $2k$-gon show that $k$ directions can fail for $k>=2$. For finite sets see also #cited("AL")[pp. 1–2 of the preprint]. This gives $F(3,2) slash 2=3$ and the bound $abs(W) slash 2$ of @reflections for regular polygon groups with all reflections used.

For a fixed finite set, Golla #cited("Gol") takes the Cartesian product of its coordinate images. One further generic direction separates this finite list. The exceptional directions may depend on the set.

Take linear maps with independent rows drawn from a law giving zero mass to every hyperplane. By Tanguy, Flamary and Delon #cited("TFD")[Theorem 2], they almost surely determine any given finitely supported law if the target dimensions sum to more than the ambient dimension. For $d>=2$ and $l>=3$, Balan, Haghani and Singh #cited("BHa")[Proposition 3.7] recover almost every list of $l$ points in $RR^d$ up to order from the unordered values of each coordinate and of one further linear form with all coefficients nonzero. Holler, Schlüter and Wirth #cited("HScW")[Proposition 51 and Corollary 52] use $d+1$ given lines in $RR^d$, any $d$ independent. Their projections determine almost every finite set among all sets and almost every finite atomic measure among all nonnegative measures. The $m$ coordinates on $p_1+dots.c+p_m=1$ give such directions. Since $2h$ trials determine each coordinate law, this also implies @generic.

*Which cases follow.* Pooling retains a labelled projection of the type, namely the entries outside $B$ and the sum inside. Unordered counts also determine this report. Thus $2h-1$ trials determine the projected mixture among mixtures of at most $h$ types #cited("VS")[Theorem 4.1], and $2h$ trials determine it among all laws #cited("VS")[Theorem 4.3], #cited("Newm")[Corollary A.5]. When do these projections determine the original law?

Suppose the first mixture uses only permutations of one list of distinct entries and $t>=2$. Each pair of slots is visible together in some projection. Under any law with the same projections, every pair must therefore contain distinct entries from this list almost surely. The law is supported on the same rearrangement class. Thus the sign count deduced from Werby gives both sufficiency statements of @main in this case, even with pooling.

At $b=2$ Heppes gives Part 1 of @main for $h<m(m-1) slash 2$, and Ostrowski’s count gives the whole range $h<m! slash 2$ for two mixtures. Applying Fraiman, Moreno and Ransford #cited("FMRm")[Theorem 2.1] to the at most $2h$ multinomial laws gives size $2h-1$ when $h<=m(m-1) slash 4$. Indeed, orthogonal projection onto the mirror of a transposition replaces the two counts by their average. The distinct projected multinomials are linearly independent by interpolation through degree $2h-1$. Any two directions together distinguish the components, and any partition of the directions into $2h-1$ classes puts two in one class.

For any $b$, two distinct types project alike for at most $binom(m-2,b-2)$ blocks. A counting lemma of Koide #cited("Koi")[Lemma 6.1 and Corollary 3.2], and for $b=m-1$ already Holler, Schlüter and Wirth #cited("HScW")[Corollary 49], gives Part 1 for $h<m(m-1) slash (b(b-1))$. This covers $m=b+1$ in full, with $h<=2$ for $m=3$ and $h=1$ for $m>=4$. At $m=b+2$ the bound $F(m,b) slash 2$ is larger and it at least doubles with each added slot, while $m(m-1)$ grows by a factor of at most $5 slash 3$.

Koide’s criterion for two types #cited("Koi")[Theorem 5.1 and Corollary 5.2] also gives Part 1 for $h=2$ whenever $m>=b+2$. It suffices that in every partition of the blocks into two families, the outside coordinates of one family determine every vector of sum zero. If a family fails, a nonzero vector of sum zero vanishes outside each of its blocks. Thus all its blocks contain a common pair. If both families fail, a block omitting a slot of each pair belongs to neither.

In general a pooled marginal can mix rearrangement classes. In @values-lemma we find a slot with enough values using only the constant coordinate sum and the absence of singleton fibres. Thus @count allows repeated entries and several rearrangement classes at once. This gives both sizes in @main throughout $2h<F(m,b)$, including pooling and comparison with arbitrary laws.

*Rankings.* On permutations of one list of distinct entries, the outside marginals are exactly the partial information of Jagabathula and Shah #cited("JS")[Definition II.1] for the partition $(b,1^t)$. Each matrix entry gives the probability that one ordered list of $t$ slots maps to a given list of ranks. Their Theorem III.1 requires a partial assignment unique to each supported permutation and a restriction on integer relations among the weights.

For $t=1$ and $m>=4$ their Example II-C.1 gives the sharp collision at $F(m,b) slash 2=2$. Mix the identity and $(1 thin 2)(3 thin 4)$ equally, or mix $(1 thin 2)$ and $(3 thin 4)$ equally. The mean permutation matrices agree. The visible entry determines the remaining multiset, so even unordered reports agree at every size.

For $m=3$ taking complements identifies pairs with singletons. Any two distinct permutation matrices form an edge by the criterion recalled in Onn #cited("Onn")[Proposition 3.3], since their relative permutation has exactly one nontrivial cycle. An edge misses the convex hull of the remaining vertices, so any nonzero cancellation needs at least three weights of each sign.

For $t=2$ the action on _ordered_ pairs of distinct slots gives the quadratic assignment polytope. Indeed, for a permutation matrix $X$ these entries are the products $X_(i j) X_(k l)$ with $i!=k$ and $j!=l$. The omitted products are zero or single entries. Summing over $l!=j$ for fixed $k!=i$ recovers $X_(i j)$. Thus the action matrices and the tensors $X ⊗ X$ determine one another linearly. Every three vertices form a face by Maksimenko #cited("Mak")[p. 2, after Lemma 1]. This gives at least four weights of each sign, sharp on this orbit for $m>=6$.

*The invisible pairs.* The alternating sum in Part 2 of @main is the signed column sum used to make polytabloids in symmetric group modules. For the shape $(b,1^t)$, Onn #cited("Onn")[Lemma 4.6] already balances the even and odd permutations of $t+2$ names, fixing the rest. Indeed, the $t$ singleton rows specify an ordered list. At least two of the chosen names are absent from the list. Composing on the right with their transposition pairs terms of opposite sign with the same image of the list. For $b=2$ this gives our construction. For $b=2$ and for signed permutations in @reflections the two point sets occur in Ghiglione’s thesis on discrete tomography #cited("Ghi")[Theorems 3.9.2 and 3.9.7]. For arbitrary $b$, Nunley #cited("Nun")[proof of Theorem 10] uses the same even and odd permutations within $b-1$ columns for partially observed rankings.

*Exponents and rates.* Koide #cited("Koi")[Theorem 2.1 and Corollary 3.2] shows that if a fixed finite family of linear maps identifies every law on at most $h$ points among all laws, its Wasserstein distance to any competitor is bounded by a constant times the largest projected distance, at every transport order. For the outside maps on the zero-sum hyperplane it suffices to test finite supports. A common translation and scaling place them in $Delta$, where @main applies for $2h<F(m,b)$. This compares distances between _type laws_. @approx compares total variation of _count laws_ at the observed size.

For two mixtures of at most $h$ types put $d=2h-1$. Wei, Mukherjee and Nguyen #cited("WMN")[Example 5.6, (55)] bound $W_d^d$ by a constant times the total variation distance between labelled multinomial count laws at size $d$. Apply this to each pooled alphabet, subsampling to $d$ trials, then use Koide’s comparison. Thus @main and these two inverse bounds already give @transport-moment for the mixtures in Part 1 of @rates. Fitting empirical frequencies on the finite report tables gives the upper rate in Part 4. The same projection argument transfers labelled bounds against arbitrary laws in Part 2. See Koide #cited("KoiG")[proof of Theorem 5.3] for this method with separate Gaussian projections.

For scalar moments Wu and Yang #cited("WY")[preprint, Propositions 1–2 and Remark 1] give both sharp $W_1$ exponents in @rates, $1 slash (2h-1)$ for two mixtures and $1 slash (2h)$ against arbitrary laws. Heinrich and Kahn #cited("HK")[Theorem 6.3, (19)] obtain the first exponent for one-parameter families under their regularity and strong identifiability assumptions. From moments through degree $2h$, Pham, Rinaldo and Ho #cited("PRH")[Lemmas D.2 (117) and E.2 (144)] obtain the second exponent for $W_2$ on a bounded interval against arbitrary laws and on a Euclidean ball with both support sizes bounded.

*Group sizes.* Vandermeulen and Scott #cited("VS")[§§2 and 4] credit earlier cases of the labelled $2h-1$ threshold. Linear independence conditions on the component laws allow smaller groups #cited("VSa")[preprint, Theorems 4.1 and 4.2]. Rabani, Schulman and Swamy #cited("RSS")[preprint, Theorem 4.1] and Li et al. #cited("LRSS")[preprint, Theorem 6.1] already combine labelled groups of sizes $1,2,2h-1$. Fan and Li #cited("FL")[Theorems 5 and 6] use these sizes with chosen line and plane projections. Wei and Nguyen #cited("WN")[preprint, Theorem 6.2 and Example 6.8] allow unequal, uniformly bounded lengths for posterior contraction at a fixed Bernoulli mixture of known order.

Lee and Valiant #cited("LVc")[Table 1] compare adaptive and nonadaptive estimates of a class proportion for two classes of coins separated by a known gap. They may return to a coin. Lin et al. #cited("LZH")[Theorems 3.4 and 3.5] study the cost of retesting to decide between one more trial and a known fallback. In @variable-budget each group draws a fresh type after its size is chosen, and we estimate the entire law without a gap condition.

*Changing what is lost.* Yates #cited("Yat")[pp. 204–205] describes partial confounding, spreading information loss over blocks in factorial experiments. Fotakis, Kalavasis, Kontonis and Tzamos #cited("FKKT")[Definitions 3 and 9 in the proceedings] require preservation of total variation up to a constant for _all_ laws on the fine labels. With count vectors as labels this fails from degree $d(m,b)$ onwards (@linear). Bandeira et al. #cited("BBK")[Problem 2.8 and Definitions 2.9–2.11] also average invariant moments over several signals. Their Gaussian model fixes the group and projection and seeks the orbit. Here the report names a varying subgroup and we seek the labelled law. For enough items, Mao and Wu #cited("MWu")[Theorem 2.6] show that relative orders on all sets of $l$ items identify every mixture of $k$ rankings exactly when $l>=2(floor(log_2 k)+1)$. Fraiman, Moreno and Ransford #cited("FMR")[Theorem 2.1] compare laws directly. If one is supported on at most $k$ points, their total variation distance is bounded by the sum of the distances of $k+1$ projections, provided no line is orthogonal to two of the projection subspaces.

*Mixtures of products.* Kwon et al. #cited("KECM")[Theorem 4.2] bound total variation using marginal cell probabilities. Their later comparison #cited("KMCE")[Lemma 4.2] uses marginal distances, removing the dependence on alphabet size. Grouping observations gives the order needed for the product step in @visible-factor. We give a smaller explicit factor. For $t>=2h-1$ we apply the comparison to Poisson counts and then to trials given their total. For smaller $t$ we combine it with the proof of @uniform. We obtain a matching lower bound for pooling.

*Specht ideals.* The cutoff in @floor and @linear follows also from the ideal of polynomials vanishing whenever $b$ coordinates coincide. Take the lower filter of partitions with first row shorter than $b$. The complementary multiplicity patterns are exactly those with a part of size at least $b$. Haiman and Woo’s theorem, proved in #cited("MOY")[Theorem 1.1], gives a Gröbner basis of Specht polynomials for this ideal. Murai, Ohsugi and Yanagawa #cited("MOY")[Remark 1.2] credit the ideal equality in this case to Li and Li #cited("LiLi")[Theorem 1]. For the generating degree over $CC$ see also #cited("BZGS")[Proposition 3.2 and p. 11 with $s=ell=1$]. Using the Gröbner basis with a moment matrix gives another route to @algebra, @ideal and exact identification (@quant[Appendix]). We give independent proofs and count paired sets even without cancelling weights.

== Outline
@exact[Section] proves @main by counting points. @mirrors[Section] extends the argument to reflections. @approximate[Section] proves @approx by counting moments and treats the mixing law. @constant[Section] treats count laws. @limits[Section] gives open questions.

= Exact reports <exact>
Let $V_n$ be the polynomials of degree at most $n$ on $Delta$. Write $S_B$ for the group of permutations of $B$ and $U_n$ for the sum over $b$-slot blocks of the spaces of polynomials in $V_n$ fixed by $S_B$. Measures here are finite signed Borel measures on $Delta$.

#lemma[
  The probabilities of the reports of size $n$, as functions of the type, span the $S_B$-invariant members of $V_n$ if the labels in $B$ are lost, the polynomials of degree at most $n$ in the coordinates outside $B$ if $B$ is pooled, and $V_n$ if all labels are kept. So for lost labels two laws have the same reports of size $n$ if and only if they give the same integral to every member of $U_n$.
] <reports>
#proof[
  With the labels in $B$ lost, a report has probability a positive constant times the sum of $p^a$ over an $S_B$-orbit of count vectors $a$ of sum $n$. These sums span the invariant forms of degree $n$. Averaging a representative over $S_B$ gives an invariant polynomial for every invariant member of $V_n$. Its homogeneous parts are invariant, so multiplying them by powers of $p_1+dots.c+p_m=1$ gives a form of degree $n$ with the same restriction. Omitting the averaging gives the labelled case.

  For pooling the probabilities are constants times $p^a (1-s)^k$, where $a$ records the outside counts, $s$ sums the outside probabilities, $k$ counts hits in $B$ and $abs(a)+k=n$. The same homogenisation gives all polynomials of degree at most $n$ in the outside coordinates. Finally, independence and positive block probabilities make agreement of report laws equivalent to agreement for each $B$.
]

*From moments to projections.* Let $pi$ be any linear projection, in particular onto the coordinates outside $B$. Write $sigma=mu-nu$ with $mu$ supported on at most $h$ points. Suppose $sigma$ annihilates all polynomials in $pi(x)$ through degree $n$. In either case the projected laws coincide at the indicated sizes, regardless of $F(m,b)$.

- For two mixtures of at most $h$ types and $n>=2h-1$, the projected support has at most $2h$ points. A linear form separating them and Lagrange interpolation give every function there in degree at most $2h-1<=n$.
- For any $nu$ and $n>=2h$, let $P$ carry the positive part of $sigma$, taking only atoms of positive signed mass. Put $Q=pi(P)$. The nonnegative polynomial $product_(q in Q) norm(pi(x)-q)_2^2$ vanishes on $P$ and integrates to zero against $sigma$. The negative part therefore projects into $Q$ too. Interpolation now needs degree at most $abs(Q)-1$ if $sigma!=0$.

Suppose finitely many such projections together distinguish points. Even in the second case $Z="supp"(sigma)$ is finite, since it embeds into the product of the sets $Q$. Every nonempty fibre in $Z$ has zero signed mass and contains both signs. With $P$ the positive atoms,
#eq[$ "every point of" Z "agrees in each projection with a point of" P. $] <covered>

== Paired sets
Let $2<=b<=m$ and $Z subset.eq RR^m$ be finite with constant coordinate sum. The _fibre_ of $y in Z$ along a block $B$ of size $b$ consists of points in $Z$ agreeing with $y$ outside $B$. Call $Z$ _paired_ if every fibre has at least two points. For $P subset.eq Z$ call $(Z,P)$ _good_ if $Z$ is paired and every fibre meets $P$.

#lemma[
  Let $Z$ be paired and not empty. Then some coordinate takes at least $m slash (b-1)$ different values on $Z$.
] <values-lemma>
#proof[
  Suppose each coordinate takes at most $v$ values, with $v(b-1)<m$. Rank the entries in each coordinate separately, starting at $1$ for its least value. The profile of $y$ counts entries of each rank, from $v$ down to $1$. Choose $y$ with lexicographically largest profile.

  At least $b$ entries of $y$ share a rank $k$. Take $b$ of these slots as $B$ and choose another point $z$ in the fibre. The entries inside $B$ have the same sum for both points. At least one increases and so has rank above $k$ in $z$. No entry of rank above $k$ was lost, since all outside entries stayed fixed. Thus $z$ has a larger profile, a contradiction.
]

#lemma[
  If $Z$ is paired and not empty, then $abs(Z)>=F(m,b)$. If $(Z,P)$ is good and $Z$ is not empty, then $abs(P)>=F(m,b) slash 2$.
] <count>
#proof[
  Induct on $m$ for fixed $b$. When $m=b$ the only fibre is $Z$, so $abs(Z)>=2=F(b,b)$ and $abs(P)>=1$ in the good case.

  For $m>b$, choose by @values-lemma a coordinate $i$ taking at least $ceil(m slash (b-1))$ values. Slice $Z$ according to $z_i=c$. Each slice $Z_c$, with coordinate $i$ removed, is paired for $m-1$ slots, since every fibre along a block avoiding $i$ stays in its slice. Likewise $(Z_c,P inter Z_c)$ is good when $(Z,P)$ is. Adding over disjoint slices yields $abs(Z)>=ceil(m slash (b-1)) dot F(m-1,b)$ and the corresponding half bound for $P$. The product is $F(m,b)$ because increasing a smallest part by one gives it size $ceil(m slash (b-1))$.
]

#proof(of: [@main, "only if" in Part 1])[
  It suffices to give fully labelled examples at $n=2h-2$ and $n=2h-1$, since we can subsample or forget labels. Take $N=n+2$ types on a line in $Delta$ with parameters $t_1<dots.c<t_N$. By Lagrange interpolation the weights $product_(j!=i) 1 slash (t_i-t_j)$ annihilate every polynomial of degree at most $N-2=n$. Their signs alternate. After scaling, they give a difference of two mixtures with $h$ and $h$ types for $N=2h$, and $h$ and $h+1$ for $N=2h+1$.
]

#proof(of: [@main, "if" in Part 1])[
  Use the pooled reports. By @reports the outside projections satisfy the moment hypotheses above. They jointly distinguish points because every slot is visible somewhere. If $sigma!=0$, the cancellation giving @covered makes $(Z,P)$ good. But $abs(P)<=h<F(m,b) slash 2$, contrary to @count. For two mixtures already $abs(Z)<=2h<F(m,b)$ suffices.
]

#proof(of: [@main, Parts 2 and 3])[
  Split the slots into $b-1$ nearly equal parts. Let $H$ be the group of permutations preserving each part and $p$ a type with distinct entries. Put $sigma=sum_(g in H) "sgn"(g) delta_(g p)$.

  Every $b$-slot block $B$ contains two slots from one part. Their exchange $tau$ preserves the report law with labels lost in $B$ but sends $sigma$ to $-sigma$. Thus every report annihilates $sigma$. Of the $F(m,b)$ elements of $H$, half are even. Giving equal weights to the even and odd sets separately produces the two mixtures. Pooling is a function of the report with lost labels. Together with Part 1 this proves Part 3.
]

== Fewer blocks
How many different blocks must occur? Restrict the design to all blocks containing slot $1$, each with positive probability. Here the unordered counts can carry more information than their sum.

#proposition[
  + For unordered counts, Parts 1 and 2 of @main stay true.
  + For pooled counts, they stay true with $2^(m-b)$ in place of $F(m,b) slash 2$. This number is smaller than $F(m,b) slash 2$ if $2b<m+2$, and equal to it otherwise.
] <star>
#proof[
  *Unordered counts.* Let $P_B$ average labelled tables over $S_B$. Applied to the difference of two tables it distributes each orbit sum equally, so its absolute sum is twice the unordered distance.

  For a missing block $B$ let $C=B union {1}$, and let $B_i$ replace $i in B$ by slot $1$. The cosets $S_B$ and $S_B (1 thin i)=(1 thin i) S_(B_i)$ partition $S_C$. Thus
  $ P_B=(b+1)P_C-sum_(i in B)(1 thin i)P_(B_i). $
  Since $P_C=P_C P_(B_i)$ and averaging contracts the absolute sum, the worst unordered distance is at most $2b+1$ times the worst available one. This proves Part 1. Each missing report probability is a linear combination of available ones, so their invariant spaces span $U_n$ by @reports.

  *Pooled counts.* Take all projections onto $t=m-b$ of the free coordinates $p_2,dots,p_m$. Together they determine all free coordinates and thus $p_1$. A failure of identification at either size again gives finite $Z,P$ with both signs in each fibre by the argument of @covered.

  We have $abs(Z)>=2^(t+1)$ and $abs(P)>=2^t$. Indeed for $t=0$ the only fibre is $Z$. For $t>=1$ choose a coordinate taking at least two values and slice on it. Each slice satisfies the hypotheses for $t-1$ in one fewer coordinate. Induction gives the bounds, proving Part 1 of @main with $2^(m-b)$.

  For sharpness split the $2^(t+1)$ corners of a small cube in $t+1<=m-1$ free coordinates by parity of the number of upper coordinates. Each report sees at most $t$ of these coordinates, so the two halves agree. If $2b>=m+2$, all $b-1$ parts have sizes $1$ or $2$, giving $F(m,b)=2^(m-b+1)$. Otherwise some part is at least $3$ and none is zero. Then $F(m,b)$ is larger since $k!>2^(k-1)$ for $k>=3$.
]

For $m=3$ and $b=2$ the cube is a rectangle in the coordinates $(p_2,p_3)$. So two types are confused with two others, although $F(3,2) slash 2=3$.

*How many mixtures can agree?* Use all pooled blocks containing slot $1$ as in @star. Consider mixtures obtained by giving mass $1 slash s$ to each of $s$ types, allowing repetitions. For $t>=2$ and $n>=s$, three distinct such mixtures can have the same reports exactly when $s>=3 dot 2^(t-1)$. This follows from Kaneko’s bound for labelled binary tables #cited("Kan")[Lemma 2] and his construction in Section 5. His Sections 2–3 trace the minimum volume and the first gap for trades to earlier work.

Indeed, on any $t$ free coordinates the reports determine the multiset of the $s$ projected points. By @reports we know the power sums through degree $s$ of every linear form on these coordinates. Newton’s identities give its multiset of values. For any two proposed multisets a form separating all distinct points in their union exists by avoiding finitely many hyperplanes. Equality of the values with multiplicity then gives equality of the multisets.

Given three candidates, record each type as a binary column with a row for each free coordinate and each of its possible values across the candidates. The bit indicates equality to that value. Counts of columns with ones on any specified set of at most $t$ rows are now known, since these rows test at most $t$ coordinates. The columns determine the types as slot $1$ is fixed by the sum. Kaneko’s lemma therefore excludes three distinct mixtures below the stated size, with the row labels kept throughout.

At the threshold use two values in each of $t$ free coordinates and three distinct values in one further free coordinate. There is room since $m-1>=t+1$. Choose all free entries small and positive, fixing the unused ones. For each of the three values take one parity half of the binary cube, using the odd half once and the even half twice. Vary which value gets the odd half. Projections omitting the three-valued coordinate see the same two even halves and one odd half. Those including it omit a binary coordinate, so within each layer they cannot distinguish parity. Thus the three mixtures agree at every size $n$. Adding the same extra types to each list gives all larger $s$.

== Types chosen at random
Restore all blocks. Can a typical set of types realise the cancellations behind the bound $F(m,b) slash 2$?

#proposition[
  Let $2<=b<m$ and $h>=1$, and let $p_1,dots,p_h$ be independent random types whose laws have densities on $Delta$. With probability one, groups of size $2h$ tell every mixture of the types $p_1,dots,p_h$ apart from every other law, with lost labels or with pooled blocks.
] <generic>
#proof[
  Almost surely, no type can be assembled by taking coordinates from different sampled types. Indeed let $c$ be a nonconstant map from slots to ${1,dots,h}$. Fix all types except $p_s$ for $s=c(1)$. Its contribution to $sum_i (p_(c(i)))_i$ is the sum of a nonempty proper subset of its coordinates. This nonconstant linear function on $Delta$ hits any prescribed value with probability zero. Thus the sum differs from one almost surely, simultaneously for the finitely many $c$.

  Suppose a mixture $mu$ on the sampled types and a different law $nu$ have equal reports at size $2h$. The proof of @covered gives $P,Z$ without using $h<F(m,b) slash 2$. Each slot lies outside some block, so each $z in Z$ has $z_i=(p_(c(i)))_i$ with $p_(c(i)) in P$. Since $sum_i z_i=1$, the map $c$ must be constant. Thus $Z=P$ and $mu-nu$ is positive throughout its support, contradicting total mass zero.
]

The event depends only on the types, so the weights may depend on them. The theorem of Holler, Schlüter and Wirth also gives @generic (@previous). We do not claim sharpness of $2h$. With all labels kept, three or more random types need fewer trials #cited("VSa")[preprint, Theorems 4.1 and 4.2].

Even with pooling, if $m-b>=2$ and $h>=3$, the least even $n>=h$ suffices in @generic. For each block, almost surely every three projected types are linearly independent. Indeed the projections are independent draws with densities on a simplex of dimension at least two, so the third point misses the line through the first two. For $r>=3$ types of positive weight, $2r-2<=2(n-1)$, so #cited("VSa")[preprint, Theorem 4.2] determines each projected mixture among finite mixtures. For $r<=2$ use $n>=4$ and #cited("VS")[Theorem 4.3]. Newman #cited("Newm")[Lemma A.6] extends this to all laws. We now know each coordinate law, which suffices by the argument above.

For lost labels @star extends @generic to blocks through one slot. For pooling through slot $1$ it fails. At $m=3$, $b=2$, the equal mixture of $p,q$ has the same reports as the equal mixture with free coordinates $(p_2,q_3)$ and $(q_2,p_3)$. For uniform $p,q$ on $Delta$ these are two other types with positive probability.

= Reflections <mirrors>
For $b=2$ an unordered report cannot distinguish a type from its reflection exchanging two slots. Let $S$ now be any nonempty set of orthogonal reflections in hyperplanes through $0$ in $RR^d$, generating a group $W$. Let $K subset.eq RR^d$ be compact with $0$ in its interior. Define laws and mixtures on $K$ as on $Delta$. A report of size $n$ gives exactly the integrals of all $s$-invariant polynomials of degree at most $n$ for each $s in S$.

#block(width: 100%, breakable: false)[
#theorem[
  + Let $W$ be infinite, or finite with $h<abs(W) slash 2$. Reports of size $n$ tell any two different mixtures of at most $h$ points of $K$ apart if and only if $n>=2h-1$. They tell every mixture of at most $h$ points apart from every other law on $K$ if and only if $n>=2h$.
  + Let $W$ be finite. There are two different mixtures with $abs(W) slash 2$ points each that have the same reports for every $n$.
] <reflections>
]

Taking the hyperplane $p_1+dots.c+p_m=1$ with the simplex centre as origin, $K=Delta$ and $W$ the full permutation group recovers @main for lost labels at $b=2$. Exchanges along a connected graph suffice since they generate this group. If instead every report loses the whole finite group $W$, the sizes become $D(2h-1)$ and $2D h$ and only orbits are determined. Here $D$ is the largest basic invariant degree of $W$ #cited("RL")[Corollary 3.2]. Replacing $K$ by the union of its $W$-translates leaves the set of orbits unchanged.

A _root_ is a normal vector of the mirror of a reflection in $W$. For finite $W$, a finite set $Z subset RR^d$ and a subset $P$, we call $(Z,P)$ _good for_ $W$ if each line in the direction of a root that meets $Z$ contains at least two points of $Z$ and at least one point of $P$.

#lemma[
  Let $W$ be finite, let $(Z,P)$ be good for $W$, and let $Z$ be nonempty. Then $abs(Z)>=abs(W)$ and $abs(P)>=abs(W) slash 2$.
] <hull>
#proof[
  The mirrors cut $RR^d$ into $abs(W)$ chambers on which $W$ acts freely and transitively #cited("Hum")[Sections 1.8 and 1.12]. Let $Q$ be the convex hull of $Z$ and $Q_t$ its face maximising the scalar product with $t$. If $t$ lies on the mirror normal to a root $a$, take a point of $Z$ in $Q_t$. Its line in direction $a$ contains another point of $Z$, also in $Q_t$. Thus $Q_t$ cannot be a single point.

  For a vertex $v$ the vectors $t$ exposing it alone form an open convex cone avoiding all mirrors. It lies in a single chamber. Almost every $t$ in a chamber exposes a vertex, so distinct chambers give distinct vertices in $Z$. Hence $abs(Z)>=abs(W)$.

  For the second count, fix a chamber $C$ and the reflection $s$ in one of its walls. Pair $g C$ with its neighbour $g s C$ for $g in W$. This partitions the chambers into $abs(W) slash 2$ pairs.

  Take $t$ in the relative interior of a common wall with root $a$. Differences of points of $Z$ not parallel to $a$ exclude finitely many proper subspaces of the mirror. For all remaining $t$ the face $Q_t$ is a segment in direction $a$. Small perturbations $t plus.minus epsilon a$ lie in the two chambers and expose its opposite ends. The points of $Z$ on the segment are all those on its line, so include a point $p in P$. A vertex $p$ determines its chamber and thus the pair. An interior point of the edge determines both endpoints and thus the same pair. Hence $abs(P)>=abs(W) slash 2$.
]

#proof(of: [@reflections])[
  First we can use every reflection of $W$. Let $V_n$ be the polynomials of degree at most $n$ on $RR^d$ and $U_n$ the sum of the spaces fixed by each $s in S$. Use an inner product invariant under orthogonal maps. Then $f$ is orthogonal to $U_n$ precisely when $s f=-f$ for all $s in S$. This gives $g f=det(g) f$ for all $g in W$, hence $s f=-f$ for every reflection in $W$. Thus $U_n$ contains the fixed space of each reflection, including all polynomials in $V_n$ constant along its root direction.

  *$W$ infinite.* With only finitely many mirrors, $W$ would act faithfully on the finite set of unit normals, since it fixes their orthogonal complement pointwise. So there are infinitely many mirrors. A polynomial orthogonal to $U_n$ vanishes on all of them and must be zero. Hence $U_n=V_n$.

  Apply the argument of @covered to the identity projection. Its fibres are singletons, so cancellation forces equality for every $h$.

  *$W$ finite.* With a single mirror $abs(W) slash 2=1$ and Part 1 is empty. Otherwise use the orthogonal projections onto all mirrors. Two distinct root directions have trivial intersection as lines through zero, so the projections jointly distinguish points. By @covered a nonzero difference gives a finite nonempty $Z$ good for $W$ with its positive atoms $P$. This contradicts @hull since $abs(P)<=h<abs(W) slash 2$. In both cases the examples on a segment in @exact prove necessity, since $K$ has interior.

  For Part 2 take $p$ so near $0$ that its orbit lies in $K$, avoiding all mirrors. The chamber action gives $abs(W)$ distinct images. Every $s in S$ negates $sum_(g in W) det(g) delta_(g p)$, so all reports annihilate it.
]

= Approximate reports <approximate>
Even when types coalesce, a moment matrix detects how many are needed for cancellation. Its rank and number of positive eigenvalues play the roles of $abs(Z)$ and $abs(P)$ in @count.

#lemma[
  Let $A$ be a commutative $RR$-algebra of finite dimension with $1$, generated by $x_1,dots,x_m$, where $x_1+dots.c+x_m$ is a real multiple of $1$ and all eigenvalues of the multiplications by the $x_i$ are real. Let $2<=b<=m$, and let $lambda!=0$ be a linear functional on $A$ such that, for every set $B$ of $b$ slots, $lambda$ is zero on every polynomial in the $x_i$ with $i in.not B$, constants included. Then $dim A>=F(m,b)$.
] <algebra>

#lemma[
  Let $A$, $x_1,dots,x_m$, $b$ and $lambda$ be as in @algebra, and let $I$ be an ideal of $A$ with $lambda(a^2)<=0$ for all $a in I$. Then $dim A slash I>=F(m,b) slash 2$.
] <ideal>
For functions on $Z$ take the ideal vanishing on $P subset.eq Z$. Its codimension is $abs(P)$ and the sign condition says that the weights outside $P$ are nonpositive.

== Counting with a moment matrix <box-test>
Let $L$ act linearly on polynomials in $y_1,dots,y_m$ through degree $2r$, with $L(1)=0$. Write $M_a=L(y^a)$, $abs(a)=sum_i a_i$. Take $R=3r+1$, $0<tau<=1$ and $u=r$ or $1$. Put
$ w(j)=j+2 sum_(i=1)^u min(i,j), quad Phi(a)=sum_i w(a_i), quad c_a=tau^abs(a) R^(-Phi(a)). $
Choose $g$ attaining $W=max_(abs(a)<=2r) c_a abs(M_a)>0$. We will arrange that $l=abs(g)<=r$.

*The box.* For $u=r$ take all integer vectors $0<=a<=g$ as indices. For $u=1$ take only the corners $a_i in {0,g_i}$. Let $J$ be their number. We claim that the matrix $(M_(a+d))$ has rank $J$ and at least $floor(J slash 2)$ positive eigenvalues.

In the first case, at each active coordinate $j=g_i>0$ the successive increments of $w$ on either side of $j$ differ by two. Let $v_i$ be their average. For all integers $e>=0$,
$ w(e)-w(j)-v_i (e-j)<=-abs(e-j). $
In the corner case $w(j)=j+2$ for $j>0$. Take $v_i=1+1 slash j$. The same left side is $-1$ for $e=0,2j$ and zero at $e=j$. Set $v_i=0$ for inactive coordinates.

Scale rows and columns by positive factors to get the entries
$ frac(M_(a+d),abs(M_g)) tau^(abs(a+d)-l) R^(-v dot (a+d-g)). $
At $d=g-a$ these equal the sign of $M_g$. Elsewhere their magnitudes are at most $R^(Phi(a+d)-Phi(g)-v dot (a+d-g))$ by maximality.

#block(width: 100%, breakable: false)[
In any row the sum of these other magnitudes is at most
$ (1+2 sum_(j>=1) R^(-j))^r -1
   = (1+2 slash (R-1))^r -1 < e^(2 slash 3)-1 < 1, $
since at most $r$ coordinates vary. The symmetric error has operator norm at most its largest absolute row sum. Thus the scaled matrix differs in operator norm by less than one from the signed permutation $a arrow.r.bar g-a$. The eigenvalues therefore retain their signs. Each two-cycle contributes a positive one and there is at most one fixed point. The original matrix has the same inertia by congruence.
]

*Reading a tie.* For $u=r$, if $J=product_i (g_i+1)<F(m,b)$ some $b$ entries coincide. Otherwise in increasing order the $i$-th entry is at least $floor((i-1) slash (b-1))$, giving $J>=F(m,b)$ by multiplying over the nearly equal parts.

Fix such a tied block $B$. In $y^g$ replace the factors in $B$ by $(sum_(i in B) y_i)^(sum_(i in B) g_i)$ and divide by the multinomial coefficient of the equal split inside $B$. This gives a polynomial $P$ with coefficient one at $y^g$ and all other coefficients at most one. For any other split $a$, $v dot (a-g)=0$ since $v$ is constant in the block. Hence
$ abs(M_a) slash abs(M_g) <= R^(Phi(a)-Phi(g)) <= R^(-sum_i abs(a_i-g_i)). $
Any other split changes at least two active coordinates. Drop the linear term $2r slash (R-1)=2 slash 3$ from the same binomial bound. The ratios sum to less than $1 slash 3$, so $abs(L(P))>=2 abs(M_g) slash 3$.

#proof(of: [@algebra and @ideal])[
  Take $L(f)=lambda(f(x))$. Since the monomials span $A$, there is a least degree $r$ of a nonzero moment. Take $u=r$ and $tau$ sufficiently small that $l=r$, possible since only degrees through $2r$ compete. A tie would give $L(P)!=0$, although $sum_(i in B) x_i$ is a constant minus the outside sum. Thus $J>=F(m,b)$.

  The form $L(f^2)$ factors through $A$, so $dim A>=J$. Its positive subspace injects into $A slash I$ under evaluation followed by the quotient map. Since $F(m,b)$ is even this proves @ideal too.
]

For example, on $k<F(m,b)$ types, a signed measure annihilating pooled reports at size $k-1$ has zero outside projections by the interpolation in @exact. Applying @algebra to functions on these types forces the measure to vanish.

== Keeping the degree within the sample <degree-control>
#proof(of: [@approx])[
  Write $L$ for integration against $mu-nu$. Set $r=2h-1$ for two mixtures and $r=2h$ against an arbitrary law. First allow any measurable $y_i$ with values in $[0,1]$ and put $T=max_(abs(a)<=r) abs(M_a)$. Assume $T>0$ and take $tau=1$ in @box-test. We show $l<=r$ for either $u$.

  *Centring.* Suppose $l>r$. For two mixtures list $r+1$ types covering both supports, repeating if needed. In $y^g$ centre the first $r+1$ factors by subtracting their values at these successive types. The product now vanishes on both supports. With $j$ factors deleted in the expansion, the remaining monomial $y^a$ satisfies $c_g slash c_a<=R^(-j)$ because each increment of $w$ is at least one. The scalar coefficients per choice are at most one in magnitude. Thus
  $ W<=((1+1 slash R)^(r+1)-1)W<=(e^(1 slash 2)-1)W<W. $

  Against an arbitrary law split the first $r=2h$ factors into two lists of $h$ with exponent vectors $a,d$. Centre each list at the $h$ types of $mu$ padded by repetitions, obtaining $f,f'$ vanishing on its support. With $q$ the remaining monomial, Cauchy–Schwarz for $nu$ gives
  #eq[$ abs(L(f f' q))<=sup_Delta abs(q) sqrt(abs(L(f^2)) abs(L((f')^2))). $] <cs>
  By the same deletion bound, $c_(2a) abs(L(f^2))<=(1+1 slash R)^r W$, and likewise for $d,f'$. Concavity gives
  $ c_g <= c_(a+d) slash R <= sqrt(c_(2a)c_(2d)) slash R. $
  Thus the centred term costs at most $(1+1 slash R)^r W slash R$, and the lower terms at most $((1+1 slash R)^r-1) W$. Adding yields the same contradiction as before.

  *From a moment to a report.* The form $L(f^2)$ is nonpositive on polynomials vanishing on the types of $mu$, so its positive index is at most $h$. By @box-test we have
  #eq[$ J<=2h+1, quad T<=R^((2u+1)(r-1)) abs(M_g). $] <winning-moment>
  Indeed $w(j)<=(2u+1)j$ and $w(1)=2u+1$, so $R^(-(2u+1)r) T<=W<=R^(-(2u+1)) abs(M_g)$.

  Now use $y=p$, $u=r$. Since $2h+1<F(m,b)$ there is a tie. Its polynomial $P$ from @box-test is the probability of the corresponding pooled event in $l$ trials divided by $binom(l,g)>=1$. A uniform subsample of trials can be drawn from the pooled counts independently of the type. Thus the largest pooled distance $D_r$ at size $r$ is at least $2 abs(M_g) slash 3$. By the multinomial formula
  $ "TV"_r (mu,nu)<=m^r T slash 2<= frac(3,4) m^r (3r+1)^((2r+1)(r-1)) D_r. $
  This holds also when $T=0$.

  If $h<2^(m-b)$ take $u=1$. Now $J=2^s$ for $s$ active slots, so $s<=1+floor(log_2 h)<=m-b$. Leave these slots outside the block. Prescribing the first $l$ outcomes in a random ordering to have a given sequence with counts $g$ tests $p^g$ directly. Thus $abs(M_g)<=D_r$, giving the smaller factor $m^r (3r+1)^(3(r-1)) slash 2$.

  For any fixed $n>r$, the same centring bounds each moment at a new degree by $2^(r+1)$ times the largest magnitude at earlier degrees. Indeed all deletion terms have smaller degree and the squares in @cs have degree at most $r$. Induct and subsample the reports to obtain @approx. Lost labels reveal the pooled counts.
]

Centring also gives a division formula used below. In any subset of the coordinates use the products $f_s$ of $h$ factors centred one at each listed type of $mu$. For any monomial $f$ in that subset,
#eq[$ f=e+sum_s f_s e_s+sum_(s,t) f_s f_t q_(s t), $] <divide>
where $e,e_s$ have degree below $h$. Indeed subtract a centred product times the remaining monomial to lower the degree. Repeat to get a remainder and multiples of the $f_s$, then divide each multiplier once more. All terms use only the given coordinates, with degrees, counts and coefficients bounded in terms of $m,h,deg f$.

For unordered counts through one slot the averaging identity in @star gives @approx with an extra factor $2b+1$. We do not claim @approx for pooled blocks through one slot.

== Estimating the mixing law
For either report, fixed-size estimation uses @approx only at the identifying size. For growing sizes and trial budgets we join estimated outside laws by @finite-transfer. This uses the counts of @count and @star even when uniform comparison fails.

Use the maximum norm on $Delta$. For $1<=s<infinity$, $W_s$ is the infimum over couplings of $(EE norm(X-Y)_infinity^s)^(1 slash s)$.

#corollary[
  Let $2<=b<m$ and $1<=h<F(m,b) slash 2$. Put $epsilon=max_B "TV"_(n,B) (mu,nu)$ for either report. The constants $C$ and $c>0$ depend only on $m$, $b$, $h$ and, in Parts 3 and 4, on $n$.
  + If $n>=2h-1$ and $mu$ and $nu$ are mixtures of at most $h$ types, then $W_1 (mu,nu)<=C epsilon^(1 slash (2h-1))$.
  + If $n>=2h$, $mu$ is a mixture of at most $h$ types and $nu$ is any law, then $W_1 (mu,nu)<=C epsilon^(1 slash (2h))$.
  + For every $n$ neither exponent can be increased. Below the respective thresholds even exact agreement is possible for distinct laws.
  + Let $n>=2h-1$, and let $N>=1$ groups be observed for every block. There is an estimator $hat(mu)$ with $EE W_1 (hat(mu),mu)<=C N^(-1 slash (2(2h-1)))$ for all mixtures $mu$ of at most $h$ types. For every estimator there is such a $mu$ with $EE W_1 (hat(mu),mu)>=c N^(-1 slash (2(2h-1)))$.
] <rates>
For $d=2h-1$ in Part 1 and $d=2h$ in Part 2 the proof in @transfer[Appendix] gives the stronger estimate
#eq[$ W_1 (mu,nu)^d<=W_d (mu,nu)^d<=C epsilon. $] <transport-moment>
For any $1<=s<infinity$, @transport-moment gives $W_s<=C epsilon^(1 slash max(s,d))$ in Parts 1 and 2. Indeed $W_s<=W_d$ for $s<=d$ and $W_s^s<=W_d^d$ for $s>=d$ by the unit diameter. The $W_1$ examples prove sharpness for $s<=d$. For $s>d$ compare a point mass with the law moving mass $epsilon$ to a second site. Every report distance is at most $epsilon$, and $W_s$ equals the site separation times $epsilon^(1 slash s)$. Only in Part 1 with $h=1$ do we retain exponent one for all $s$, since both laws are point masses.

== Choosing the number of types <choose>
Part 4 of @rates allows a fit with known $h$. To adapt, stop at the first model that fits within sampling error, as in Heinrich and Kahn #cited("HK") (#link("https://arxiv.org/pdf/1507.04313v1#page=12")[preprint, (10)–(11)]) and Wei, Mukherjee and Nguyen #cited("WMN")[§4.1, (40)] for pointwise estimation. For a uniform rate we must control fits with too few types. Here we use the bound against _arbitrary_ laws.

#proposition[
  Fix $m,b,n$ with $2<=b<m$ and $n>=1$. Set $H=min(floor((n+1) slash 2),F(m,b) slash 2-1)$. Given $N>=1$ groups per block there is one estimator $hat(mu)$, for either kind of report, such that simultaneously for $1<=h<=H$
  $ sup_(mu " with at most " h " types") EE W_1 (hat(mu),mu) <= C_(m,b,n) N^(-1 slash (4h-2)). $
] <unknown>

For higher transport orders a logarithmic loss can be necessary. This extension has a written proof only.

#corollary[
  Under @unknown let $1<=s<infinity$ and $d=2h-1$. On mixtures of at most $h<=H$ types, the minimax expected $W_s$ error when $h$ is known has order $N^(-1 slash 2)$ for $h=1$ and $N^(-1 slash (2 max(s,d)))$ for $h>=2$.

  Require the estimator to satisfy $sup_(a in Delta) EE_(delta_a) W_s (hat(mu),delta_a)=O(N^(-1 slash 2))$. For $h>=2$ the best orders under this requirement are
  $ cases(
    N^(-1 slash (2d)) quad & s<d,
    (log(2N) slash N)^(1 slash (2s)) quad & s>=d.
  ) $
  The same rule of @unknown attains these orders for every fixed $s$ and all $h<=H$. The constants may depend on $s,m,b,n$.
] <higher-rates>

For $1<=k<=H$ fit at most $k$ types by minimising the worst total variation distance to empirical frequencies over blocks. With $L=binom(m,b)$ blocks and at most $K$ possible reports per block, take the smallest $k$ with residual at most $t_N=sqrt(log(L dot 2^K N) slash (2N))$ using natural logarithms, or $H$ if none qualifies. This need not recover the true order or be efficient (@transfer[Appendix]).

== A common size growing with the sample <joint>
Compare $N$ groups _per block_ with $N$ groups _in total_ under independent block draws. Constants may depend on $m,b,h$ and the fixed positive block probabilities.

#theorem[
  Suppose $2h<F(m,b)$ and $n>=2h-1$. For $N$ groups of size $n$ per block the least worst-case expected $W_1$ error over mixtures of at most $h$ types has order
  $ cases(
    (n N)^(-1 slash 2) & h=1,
    N^(-1 slash 2)+n^(-1 slash 2) N^(-1 slash (4h-2)) & h>=2.
  ) $
  With $N$ groups in total and independent random blocks the orders are the same, except that at $h=1$ the order is
  $ (n N)^(-1 slash 2)+rho^N, quad rho=max_(i!=j) PP(i in B " and " j in B). $
  For each design a deterministic algorithm attains these rates without knowing $h$. Its bit cost is polynomial in $m$, the total number of groups and $log(2n)$. It takes individually listed reports with binary counts and returns a finite law with rational points and masses.
] <variable-risk>

The algorithm pools each named block and needs no block probabilities. It estimates each scalar distribution function one cut at a time, then fits weights on products of short lists (@transfer[Appendix]). The polynomial degree is absolute, though risk constants may grow rapidly with $m,h$.

The extra term for one type comes from pairs hidden together in every group. Under uniform draws $rho=b(b-1) slash (m(m-1))$. In the dice example a specified pair stays hidden with probability $6^(-N)$ regardless of group length. The probability that _some_ pair lies in all $N$ independent uniform blocks is exactly
$ sum_(j=2)^b (-1)^j (j-1) binom(m,j) (binom(b,j) slash binom(m,j))^N. $
Indeed a given $j$-set is covered in one draw with probability $binom(b,j) slash binom(m,j)$. With $l>=2$ slots in the intersection the weights sum to $sum_(j=2)^l (-1)^j (j-1) binom(l,j)=1$ by the binomial theorem and its derivative. Estimation error can persist even with empty intersection.

== How to spend a trial budget <budgets>
Longer groups help resolve nearby types. Shorter ones give more independent observations of the type weights. Choose positive integer group lengths of total cost at most $T$ trials on every realisation. Starting a group is free. Choose its length before it starts, then draw a fresh independent type. Either use every length equally often for each block or draw the block independently for each group with fixed positive probabilities.

A _preassigned_ design fixes the list of lengths before sampling. A _sequential_ design may choose each length using earlier reports. In _two rounds_ we choose a second list after seeing the reports from the first.

#theorem[
  Fix $m,b,h$ with $2h<F(m,b)$. For either report and either assignment of blocks the following are the orders of the minimax expected $W_1$ error and the number of distinct lengths needed to attain it. With all labels kept they hold for every fixed $m>=2$ and $h>=1$.
  #block(width: 100%, breakable: false)[
    #align(center)[
      #table(
        columns: 5, align: center,
        tcell[Types], table.cell(colspan: 2)[#tcell[Preassigned]], table.cell(colspan: 2)[#tcell[Sequential]],
        tcell[at most], tcell[Error], tcell[Lengths], tcell[Error], tcell[Lengths],
        [$h=1$], [$T^(-1 slash 2)$], [one], [$T^(-1 slash 2)$], [one],
        [$h=2$], [$T^(-1 slash 2)$], [$log log T$], [$T^(-1 slash 2)$], [$log log T$],
        [$h>=3$], [$sqrt(log(2T) slash T)$], [$log T$], [$T^(-1 slash 2)$], [$log log T$],
      )
    ]
  ]
  The upper counts hold on every realisation. Two rounds suffice for the sequential column. The lower counts hold even in expectation under the single type $(1 slash 2,1 slash 2,0,dots,0)$, allowing randomisation. Their constants may depend on the constant in the risk guarantee.

  Without knowing $h$, one preassigned rule using $O(log T)$ lengths and one two-round rule using $O(log log T)$ lengths attain all the error rates in their respective columns. Both have bit cost polynomial in $m,T$.

  With one common length chosen for $h>=2$ the minimax error has order $T^(-(2h-1) slash (8h-6))$.
] <variable-budget>

The table allows known $h$. Pooled counts suffice for allocation. The lower bounds allow all labels. In particular a rule attaining the two-type rate must use at least order $log log T$ lengths in expectation even at the displayed single type. On two known sites the mean determines both weights. On three collinear sites the mean no longer suffices. The first round finds the scales at which to measure the missing weights. Before seeing the data, we must spread our budget over all these scales.

For two types and three slots, losing the labels of a fixed pair gives preassigned error of order $sqrt(log(2T) slash T)$ even for recovery up to exchange #cited("RL")[Theorem 5.6]. Changing and naming the pair gives order $T^(-1 slash 2)$ for the labelled law even with pooling. With a fixed pair, two rounds also give order $T^(-1 slash 2)$ for the orbit loss.

*Transfer of upper rates.* For each block the outside counts and pooled total form a labelled sample on $m-b+1$ symbols. The projected law has at most $h$ types. With singleton blocks, #cited("RL")[Theorem 5.5] gives the per-block upper rate in @variable-risk for $N>=1$ independent groups of size $n>=2h-1$, without knowing $h$. For known $h$, #cited("RL")[Theorem 5.6] gives the labelled error rates in @variable-budget for common, preassigned and sequential sizes, with two rounds sufficient.

Fit a law of at most $F(m,b) slash 2-1$ types minimising the sum of projected $W_1$ distances to the estimates over observed blocks. The truth is feasible, so the sum of projected errors against the truth is at most twice the original sum. With all blocks present this controls the full error by @main and Koide #cited("Koi")[Corollary 3.2 and Proposition 9.1], as in @previous. The fit may use more than $h$ types. Changing norms costs only a fixed factor.

For a common size with random names, condition on the names. For $h>=2$ all blocks have order $N$ observations except with exponentially small probability, absorbed by $N^(-1 slash 2)$. For $h=1$ a block observed $J>0$ times contributes $O((n J)^(-1 slash 2))$, hence $O((n N)^(-1 slash 2))$ on averaging by the binomial tail bound. If at most one slot is always hidden, the visible coordinates and subtraction bound the distance to the true point by a constant times the sum of projected distances. Integrate against the fit. The failure probability is at most $binom(m,2) rho^N$.

For balanced budgets run one design per block, repeating each request over all names at constant cost for fixed $m$. The direct proofs in @transfer[Appendix] and @budget-proof[Appendix] give the polynomial algorithms, handle random names and establish adaptation and the counts of distinct lengths.

== How many blocks must we name?
Consider a list of distinct blocks all containing slot $1$. Write $t=m-b$. Say the list _covers_ the $r$-sets if every $r$-set of the other $m-1$ slots lies outside some block in the list.

#corollary[
  Let $1<=r<=t$. If the list covers the $r$-sets then Part 1 of @main, @variable-risk and @variable-budget hold for $h<2^r$ with this list, for either report. At $2^(r-1)<=h<2^r$ this coverage is necessary for pooling through slot $1$ even for identification at unbounded group sizes.

  Thus for fixed $r$ the fewest names needed in that range for pooling through slot $1$ are of order $((m-1) slash t)^r$.
] <covering>
#proof[
  Each $r$-set supplies its labelled counts by restriction. Apply the proof of Part 2 of @star to these free coordinates with $r$ in place of $t$. This gives both identification thresholds. The estimation and design results follow in @transfer[Appendix] and @budget-proof[Appendix].

  If some $r$-set is missed, take a smallest missed set, of size $j<=r$. Use the cube of @star on these free coordinates. Each parity class has $2^(j-1)<=h$ vertices and every reported projection omits a coordinate of the cube. This is the missing face obstruction of #cited("Kah")[Lemma 7 and (16)].

  Counting $r$-sets requires at least $binom(m-1,r) slash binom(t,r)>=((m-1) slash t)^r$ names. Split the free slots into $u=ceil((m-1) slash floor(t slash r))$ parts of size at most $floor(t slash r)$. Take every union of $r$ parts as an outside set, padding to size $t$. Every $r$-set meets at most $r$ parts. Since $floor(t slash r)>=t slash (2r)$ this uses at most $binom(u,r)<=(3 e (m-1) slash t)^r$ names.
]

= Recovering labelled counts and bounding errors <constant>
At low degree every labelled moment is visible. For long groups near-cancellation can make the cost of recovering the _labelled count law_ large. Write $d(m,b)$ for the sum of $k(k-1) slash 2$ over the $b-1$ nearly equal part sizes $k$ of @main.

#proposition[
  + $U_n=V_n$ if and only if $n<d(m,b)$. So for $n<d(m,b)$ reports with labels lost in changing blocks and reports with all labels kept distinguish the same pairs of laws, whatever their number of types.
  + Let $h<F(m,b) slash 2$, and let $C_n$ be the least constant $C$ in Part 1 of @approx for groups of size $n$. Then $liminf_(n arrow.r infinity) C_n>=2h slash (F(m,b)-2h)$.
] <floor>
#proof[
  *Part 1.* $U_n$ is the sum over all $B$ of the $S_B$-invariant parts of $V_n$, so it is invariant under all permutations. For a partition $lambda$ of $m$ let $S^lambda$ be the irreducible representation of the symmetric group. By Young’s rule #cited("LTo")[Lemma 3.12, Corollary 3.19 and Lemma 3.20] it occurs in the permutation module of shape $(b,1^(m-b))$ if and only if $lambda_1>=b$. By Frobenius reciprocity this is equivalent to having a nonzero $S_B$-invariant vector. The sum of the spaces of these vectors over all $B$ is invariant, so it is $S^lambda$ or $0$. Hence $U_n$ is the sum of the isotypic parts of $V_n$ with $lambda_1>=b$.

  Put $n(lambda)=sum_i (i-1)lambda_i$. Each orbit of degree-$n$ monomials spans a permutation module $M^kappa$, where $kappa$ lists the exponent multiplicities in decreasing order. Assigning the most frequent exponents the smallest values gives $n>=n(kappa)$. By Young’s rule $S^lambda$ occurs only if $lambda$ dominates $kappa$, so $n(kappa)>=n(lambda)$. Conversely the Specht polynomials of shape $lambda$ realise $S^lambda$ at degree $n(lambda)$, and multiplication by powers of $sum_i p_i$ gives all higher degrees. When $lambda_1<b$ there are at most $b-1$ columns. Each column of length $k$ contributes $k(k-1) slash 2$ to $n(lambda)$, so balancing the lengths gives minimum $d(m,b)$.

  *Part 2.* Put $R=F(m,b) slash 2$. Take a transposition $tau in H$ in the construction of Part 2 of @main. Write $sigma$ as the sum of the $R$ differences $"sgn"(g)(delta_(g p)-delta_(g tau p))$, one per pair ${g,g tau}$. Sum just $h$ differences and divide by $h$ to obtain the difference of two mixtures of $h$ types.

  On each incomplete report this difference equals the negative contribution of the remaining $R-h$ terms divided by $h$, since $sigma$ is invisible. Thus $"TV"_(n,B)<=(R-h) slash h$ for every $B$. With all labels kept the types are distinct and $"TV"_n$ tends to $1$ as $n arrow.r infinity$.
]

For finite lattice sets at $b=2$, Ghiglione #cited("Ghi")[Theorem 4.3.20] proves a weaker sufficiency result, extending Alpers and Tijdeman’s plane theorem. Equal X-rays in $k+1$ directions give equal moments up to degree $k$. Here $d(m,2)=m(m-1) slash 2$ counts the directions. Equal X-rays require equal pooled reports at _all_ sizes. Ghiglione also treats hyperplanes, as for $b=m-1$, under a generic position condition on their normals #cited("Ghi")[Definition 4.3.3 and Theorem 4.3.17]. For intermediate dimensions, as for $3<=b<=m-2$, she asks what independence condition to impose #cited("Ghi")[discussion after Conjecture 4.3.22].

At $h=F(m,b) slash 2-1$ Part 2 gives the limiting lower bound $h$. At the least identifying size $n=2h-1$ see @bounds. For $h>=2$ the lower bounds came from a search. @witnesses gives short constructions proving them by integer arithmetic, without any claim of optimality.

For $h=1$ and $n=1$ the least constant is $max(1,floor(m slash 2) slash (m-b))$. To see this, let $v=p-q$ for distinct types and let $s$ be its positive mass, so $"TV"_1=s$. Outside $B$ take the positive and negative masses separately. With labels lost the distance is the larger of these masses, since the hit probability inside $B$ changes by their difference up to sign.

If $v$ has $k$ positive and $l$ negative entries, choosing up to $m-b$ largest positives captures at least $min(1,(m-b) slash k) s$. The same argument applies to the negative mass with $l$. Since $min(k,l)<=floor(m slash 2)$, this proves the upper bound. Equality holds with $floor(m slash 2)$ equal positive entries and as many equal negative ones.

#figure(
  table(columns: 3, align: (left, center, left),
    tcell[$m,b$], tcell[$F(m,b) slash 2$], tcell[$C$ is at least, for $h=1,2,3,dots$],
    [$3,2$], [$3$], [$1$, $9.9$],
    [$4,2$], [$12$], [$1$, $1.6$, $1.6$, $1.7$, $1.6$, $1.9$, $1.9$, $2.1$, $2.9$, $4.8$, $10.5$],
    [$4,3$], [$2$], [$2$],
    [$5,3$], [$6$], [$1$, $2.3$, $2.7$, $2.8$, $4.9$],
    [$6,4$], [$4$], [$1.5$, $6.1$, $4.1$],
  ),
  caption: [Lower bounds for the constant $C$ in Part 1 of @approx for $n=2h-1$. For $h=1$ the values are exact.],
) <bounds>

At $(m,b)=(4,2)$ and $(5,3)$ the factors found stay small until $h$ nears the bound. The true factors could be larger.

*Typical pairs.* For $m=3$, $b=2$ we drew $4000$ pairs of mixtures with independent types uniform on $Delta$ and an independent weight vector uniform on the $(h-1)$-simplex for each mixture. The reports give unordered counts inside the block. We compared inverse squared Hellinger distances of report laws, proportional up to constants to the number of groups needed to tell the laws apart. Each changing block has probability $1 slash 3$. @typical compares each pair to the same pair with labels kept.

#figure(
  table(columns: 6, align: center,
    tcell[$h$], tcell[$n$], tcell[Changing: median], tcell[95 % quantile], tcell[Fixed: median], tcell[95 % quantile],
    [$1$], [$2$], [$1.7$], [$2.0$], [$1.5$], [$16.9$],
    [$2$], [$3$], [$1.7$], [$2.0$], [$1.5$], [$10.1$],
    [$2$], [$6$], [$1.5$], [$1.9$], [$1.3$], [$6.2$],
  ),
  caption: [How many times as many groups are needed as with all labels kept, for random pairs of mixtures of $h$ types, $m=3$ and $b=2$, with a changing block and with a fixed one.],
) <typical>

The medians are similar. The 95% quantile is about two for changing blocks but exceeds six for a fixed block in all three rows. With a fixed block it is $3.2$ for $h=2$, $n=20$ and $158$ for $h=1$, $n=1$. Random draws miss exact coincidences such as a type and its image under exchange of the fixed pair.

== A linear reconstruction for both reports <decode>
Pooling substitutes one variable for all variables of $B$ in the generating polynomial of a signed count table. Thus the joint kernel in degree $n$ is that part of the $b$-equals ideal #cited("MOY")[Theorem 1.1]. Its Specht generators are products of Vandermondes in at most $b-1$ columns. Balancing the column lengths gives least degree $d(m,b)$. Every block contains a pair in one column, so the balanced product also vanishes on averaging for lost labels. Here is a direct inverse below this degree.

#block(width: 100%, breakable: false)[
#proposition[
  Let $2<=b<m$. For arbitrary laws the report probabilities determine all labelled count probabilities at size $n$ exactly when $n<d(m,b)$, for either kind of report. In this range a linear inverse exists. For unordered counts we may take
  $ C=frac(binom(m,b),min_(abs(a)=n) sum_(j>=0) binom(m_j (a),b)), quad m_j (a)=abs({i : a_i=j}), $
  in @compare. Here $a$ ranges over vectors of nonnegative integer counts. If $n<=m-b$, then $binom(m,b) slash binom(m-n,b)$ works even for pooling.
] <linear>
]
#proof[
  If no value occurs $b$ times, the $i$-th smallest count is at least $floor((i-1) slash (b-1))$. These lower bounds sum to $d(m,b)$, by reading the nearly equal parts as columns with entries $0,1,dots$ from the top. Thus below $d(m,b)$ each $a$ has a block $B$ of equal counts.

  For lost labels the event with this report consists of $a$ alone. Sum the absolute differences of the probabilities of these events over the blocks. Each $a$ is counted $sum_j binom(m_j (a),b)$ times, proving the bound. For $n<=m-b$ there are at least $m-n$ zeros, and a block of zeros works for either report.

  For pooling, process the vectors $a$ in order of _decreasing_ $sum_i a_i^2$. With the outside counts fixed, the report sums probabilities over all splits of the pooled total. Its equal split uniquely minimises the sum of squares. Thus every other split is already known and can be subtracted. This gives a linear procedure, with the option of averaging over tied blocks.

  For example, with four slots and three trials, pool the first pair. Outside counts $(1,0)$ and total two inside give
  $ P(1,1,1,0)=P_B (2,1,0)-P(2,0,1,0)-P(0,2,1,0). $
  Both subtractions use events with a named block of two zeros.

  Conversely take the two laws of Part 2 of @main. In each part of size $l$ assign exponents $0,dots,l-1$ to its slots. The signed average of the resulting monomial is, up to a nonzero factor, a product of Vandermonde determinants. Distinct entries in each part make it nonzero. The degree is $d(m,b)$, so labelled reports differ at that size and, by subsampling, at every larger size. Both incomplete reports always agree.
]

== An exact error factor for two trials <two-trials>
A tied block can be read directly with lost labels, but pooling may require subtraction. The cost of that subtraction is already visible with three slots and two trials.

#proposition[
  For $m=3$, $b=2$, $n=2$ the least constant in @compare over _all laws_ is $5 slash 3$ for lost labels and $5 slash 2$ for pooling.
] <sharp-three>
#proof[
  Denote the differences in the six labelled probabilities by $-x_i$ for two hits in slot $i$, and $y_i$ for one hit in each of the other two slots. Thus $sum x_i=sum y_i=s$, say, with $s>=0$ after exchanging the laws. Put $A=sum_i max(-x_i,0)$ and $B'=sum_i max(-y_i,0)$. The labelled distance is $s+A+B'$. By @linear we can assume the largest report distance is positive. Rescale the differences so that it is one.

  *Lost labels.* With slot $i$ outside, the differences are $-x_i,x_i-s,y_i,s-y_i$. Write $d(u)$ for distance to $[0,s]$. The report distance is $s+d(x_i)+d(y_i)$, so $s<=1$. The sum of the $d(x_i)$ is at least $2A-s$. Indeed the negative entries contribute $A$ and, if there is a negative entry, at most two positive entries share $s+A$, contributing at least $A-s$ in excess of $s$. With two negatives the bound improves to $2A$. Apply the same argument to $y$.

  Adding the three report bounds gives $s+A+B'<=3 slash 2+s slash 2$, improving to $3 slash 2$ if either list has two negatives. Otherwise each negative mass is at most $1-s$, so we also have $s+A+B'<=2-s$. The smaller upper bound is at most $5 slash 3$. Equality is attained at $x=(-2,1,2) slash 3$, $y=(1,-2,2) slash 3$.

  *Pooling.* Write $r_i=s-y_i$. The three differences with $i$ outside are $-x_i,r_i,x_i-r_i$, so each has absolute value at most one. Thus $2s=sum r_i<=3$. By taking signed sums of the three coordinates,
  $ norm(x)_1 <= min(3,2+s), quad norm(y)_1=max(s,max_i abs(s-2r_i)). $
  For $s<=1 slash 2$ both norms are at most $2+s$. For $s>=1 slash 2$ we have $2s-2<=r_i<=1$, so the second norm is at most $max(s,2-s,4-3s)$. In both ranges the sum of the norms is at most five. Equality holds for $x=(2,1,-2) slash 2$, $y=(-1,-1,3) slash 2$.

  *Realisation.* Each of the two signed tables comes from laws on types, up to scale. A pure type $e_i$ gives the point mass on two hits in $i$. Twice the count law of the type $(e_j+e_k) slash 2$ less half the sum of the two pure count laws gives the point mass on one hit in each of $j,k$. Use these expressions and split the resulting coefficients on types into positive and negative parts. They have equal mass because the signed table has sum zero. Normalising preserves the ratio.
]

#note[*Using the inverse on data.* For each block use its own table of relative frequencies. The linear inverse can produce negative entries on noisy data. A nearest probability vector in total variation has error at most twice the error of the linear answer, by the triangle inequality. This fits the labelled _count distribution_. It need not be the count distribution of a mixture. The program `count_decoder.py` builds the inverse in @linear and bounds the error directly from the columns of its matrix.]

== An explicit bound at every admissible size <numerical>
Beyond @linear we still have @approx under the type bound. The argument in @quant[Appendix] makes the bound polynomial in $n$ for fixed $m,b,h$. We separate the large prefactor at the identifying size from the cost of increasing $n$.

#theorem[
  Under the hypotheses of @approx let $r=2h-1$ in Part 1 and $r=2h$ in Part 2. At size $r$ one may take
  $ C_r=m^r (8r+1)^(7r^2). $
  Given _any_ valid constant $C_r$ at that size, at every $n>r$ one may take
  $ C_n=C_r (sum_(j=0)^(r-1) 2^j binom(n,j)+L binom(n,r)), quad
    L=cases(2^r & "in Part 1",(2m)^h & "in Part 2"). $
] <explicit>
The proof of @approx gives the smaller prefactor $3m^r (3r+1)^((2r+1)(r-1)) slash 4$, or $m^r (3r+1)^(3(r-1)) slash 2$ for $h<2^(m-b)$. In the formula for $C_n$ one may also subtract one from each $2^j$, including $2^r$ in Part 1 (@quant[Appendix]). At size $r$ one can attain $m^r (2r)^(O(r))$ throughout the admissible range (@small-critical). These improvements have written proofs only.

For two types and four slots with a pair pooled, the critical size in Part 1 is three. At this size @linear gives the much smaller bound $10$. Write $D$ for the largest pooled distance. Vectors with a pair of zeros contribute at most $12D$ in absolute error. For each permutation of $(1,1,1,0)$ average the three possible subtractions. Each permutation of $(2,1,0,0)$ occurs twice among them. Since a tied split is unique, all direct pooled events together contribute at most $12D$ before subtraction. The total absolute error is therefore at most $(1+2 slash 3)12D$. Halving gives the factor $10$, usable in place of the prefactor at every larger size.

#block(width: 100%, breakable: false)[
#theorem[
  Let $2<=b<m$, $2h<F(m,b)$, and $h>=1$. Let $mu$ have at most $h$ types and $nu$ be any law. Let $D=max_B "TV"_(n,B) (mu,nu)$ for either kind of report.
  + For _every_ $n>=1$,
    $ "TV"_n (mu,nu) <= frac(m^n,2) (8n+1)^(4n^2) (3D slash 2)^(1 slash n). $
    In particular, agreement of the incomplete reports implies agreement of the labelled reports of the same size.
  + For $n>=max(1,2h-2)$ we have $"TV"_n (mu,nu)<=C D$ with $C$ depending only on $m,b,h,n$.
] <boundary>
]
The written proof lowers $(8n+1)^(4n^2)$ in Part 1 to $(3n+1)^(n^2-1 slash n)$, or $(3n+1)^((2n+1)(n-1) slash n)$ for $h<2^(m-b)$ (@shorter[Appendix]). Thus for these competitors all labelled distinctions survive at every size. For $h>=2$ a limit argument gives a linear comparison without a numerical constant in general at $2h-2$ and $2h-1$. From $2h$ onwards @explicit supplies constants. With five slots, blocks of three and five types the linear comparison with any law holds from eight trials. Identification still takes ten.

A wider linear range follows from the middle degree of the moment matrix. Put $a_i=floor((i-1) slash (b-1))$. If $sum_i a_i$ is odd, decrease $a_m$ by one. Count the integer vectors
#eq[$ M=abs({v : 0<=v<=a, 2 sum_i v_i=sum_i a_i}). $] <middle-count>
Part 2 extends to every $n>=max(1,2h+2-M)$ by the argument in @shorter[Appendix]. This extension has a written proof only. For $m=5$, $b=2$, we have $a=(0,1,2,3,4)$ and $M=22$ by taking the coefficient of $z^5$ in $product_(i=1)^4 (1+z+dots.c+z^i)$. Thus for $h=15$ the bound is linear from ten trials, and by @linear below ten too.

== A factor independent of group size
To use the moment matrix of @explicit uniformly in $n$ we change each coordinate to magnify the differences that long groups can resolve. This preserves exchanges of slots but can destroy the constraint that the coordinates sum to one.

#theorem[
  Let $2<=b<m$, $t=m-b$ and $h>=1$. Compare two mixtures of at most $h$ types with $r=2h-1$, or one such mixture and an arbitrary law with $r=2h$. Take the maximum in @compare over the available blocks. For unordered reports consider the full family of blocks or all blocks containing a given slot. For pooling consider any nonempty list. Within each design the following conditions are necessary and sufficient for a single factor at every size $n>=r$.
  + For unordered reports the condition is $2h<F(m,b)$.
  + For pooling, $h<2^t$ and every set of $1+floor(log_2 h)$ slots lies outside some available block. With all blocks the first condition suffices.

  Under these conditions one may take
  $ C=(2b+1)(8r+1)^(7r^2) (2^13 m^2 h)^(4h). $
  The factor $2b+1$ may be dropped except for lost labels with only blocks through one slot. If $h<2^t$ we may replace the exponent $7r^2$ by $3r$.

  Let $q>=1$ be an integer with $(q+1)^t<=h$. For each sufficiently large $n$, two mixtures of at most $h$ types each can have labelled distance at least $1 slash 2$ and pooled distances $O_(m,q)(n^(-q slash (2t)))$ for every block.

  With all pairs pooled put $t=m-2$ and $h=2^t$. Restrict $mu$ to at most $h$ types with every entry at least $epsilon$, where $0<=epsilon<1 slash m$. Write $C_n^-$ for the least factor in @compare with both laws so restricted and $C_n^+$ for the least against any law. For every $n>=1$, with constants depending only on $m$,
  $ C_n^- asymp C_n^+ asymp (frac(n,1+n epsilon))^(1 slash (2t)). $
  For $m=3$ and $n>=3$ we have explicit bounds
  $ 2^(-17) sqrt(frac(n,1+n epsilon)) <= C_n^- <= C_n^+ <= 2^250 sqrt(frac(n,1+n epsilon)). $
] <uniform>
By @winning-moment one may lower the base $8r+1$ to $3r+1$ and the exponents $7r^2$, $3r$ to $(2r+1)(r-1)$, $3(r-1)$ respectively.

For the first failure with pairs see @pair-scales. With four slots and four types the growth is of order $n^(1 slash 4)$ until $n epsilon=1$, then of order $epsilon^(-1 slash 4)$. For three slots and two types the loss has order $sqrt(n)$ for $n epsilon<=1$ and $1 slash sqrt(epsilon)$ for $n epsilon>=1$. In @three-slots[Section] two binomial differences give the lower bound. For the upper bound, quadratics vanishing at both sites recover mixed products from separate moments at the cost of one ratio of scales. Three trials already control the count law against any competitor, though identifying the mixing law then takes four.

For pooling, @uniform requires coverage of sets containing slot $1$ too. With all blocks through slot $1$, seeing the free coordinates suffices to identify one type at size one, yet uniform comparison fails. For fixed $s=1+floor(log_2 h)<=t$, uniform comparison with pooling needs order $(m slash t)^s$ names by the proof of @covering applied to all slots.

#corollary[
  With $N$ groups per available block, estimate the fully labelled count law of size $n$ in total variation. Under the uniformity criterion of @uniform the minimax expected error for at most $h$ types has order $N^(-1 slash 2)$ uniformly in $n>=2h-1$. One estimator works for all such $h$. For these same designs, if the condition on $h$ or coverage fails, the supremum of this risk over these sizes stays bounded away from zero as $N$ grows.
] <count-risk>

The tests in @quant[Appendix] use a fixed number of batches. Unordered counts allow testing inside slots by averaging over names. Pooling requires all tested slots visible together. For short groups @linear and @explicit can give smaller factors than @uniform.

== The cost of seeing fewer slots
If at least a fraction $c>0$ of the slots stays visible, the comparison factor can depend on $h$ and $c$ alone.

#block(width: 100%, breakable: false)[
#proposition[
  Let $2<=b<m$, $t=m-b$, $1<=h<2^t$ and $r=2h-1$. With all blocks pooled let $C_n$ be the least factor in @compare valid for every pair of mixtures of at most $h$ types each. At every $n>=r$,
  $ max(1,frac(floor((m-1) slash 2),t))^r <= C_n <= K_h (m slash t)^r, $
  where $K_h$ depends only on $h$.

  For $t>=r$ a bound avoiding the moment matrix is
  $ C_n <= A(m,t) frac(EE A(X,n), PP(X>=n)), quad X tilde "Pois"(lambda), quad lambda>0. $
  For integers $x>=0$, $z>=r$, take $A(x,z)=1$ when $x<=z$. Otherwise put
  $ d=ceil(frac(x-z,floor(z slash r))), quad A(x,z)=sum_(j=0)^r (2^j-bold(1)_(j=r)) binom(d+j-1,j). $
] <visible-factor>
]
With all blocks the upper bounds also work for unordered counts by pooling. The lower construction uses pooling. For instance at $h=1$ take $lambda=n$ to get $C_n<=4 ceil(m slash t)$ for all $n$.

== When one visible slot separates the types
A separation condition gives a different way to estimate the count law, even outside the range of @uniform. We need a schedule exposing one separating slot and enough other slots alongside it. Here $M$ is the _total_ number of groups.

#proposition[
  Let $M,n,h>=1$, $b>=2$ and $t=m-b>=2$. Preassign a block to each of $M$ groups of $n$ trials. Use natural logarithms and set
  $ a=sqrt(log(2M) slash n), quad J=M (t-1) slash (m-1), quad R=min(1,sqrt(h m slash J)). $
  Consider mixtures of at most $h$ types whose probabilities of slot $1$ differ pairwise by at least $6a$. Suppose $12(h-1)a<=1$. For either report the worst expected total variation error in estimating the fully labelled count law of size $n$ is at least $R slash 4096$ for every schedule and estimator. A schedule keeping slot $1$ outside and an estimator independent of $h$ attain error at most $4R$.
] <visible-estimator>

Cycle through slots $2,dots,m$ taking the next $t-1$ outside each time alongside slot $1$. Sort groups by the observed proportion in slot $1$ and split at gaps exceeding $2a$. Use cluster frequencies for weights. Within each cluster average each slot’s proportions over groups showing it outside, using zero if absent. Normalise to sum one, using any fixed type at zero total. Return the count law of this mixture. For one type there is no restriction on $n$.

For $h=n=1$ the rate follows from Han, Mukherjee, Özgür and Weissman #cited("HMO")[Theorem 2 and §II.A]. Both reports give one of $t+1$ symbols, so their lower bound applies with $ceil(log_2(t+1))$ bits. Monotonicity in $M$ extends it to constant risk. For the upper bound take $k=floor(log_2 t)$ bits. They partition the slots into sets of size at most $2^k-1$ and estimate each probability by its frequency on trials assigned to that set. We can always keep slot $1$ outside, ignore extra slots and normalise.

For one type and any $n$ the pooled lower rate also follows from Acharya, Canonne and Tyagi #cited("ACT")[preprint, Theorem V.2]. One of $t+1$ symbols per trial suffices to simulate the pooled reports. Every estimator of $p$ then incurs total variation error at least $c min(1,m slash sqrt(M n t))$ with probability bounded below for some $p$. Fit a nearest multinomial in total variation to any estimate of the count law, at most doubling its error. If the fitted type has error $e$ in total variation, count hits on a set attaining $e$. By @cut-slope with $K=n$ the multinomial laws are at least $min(1,e sqrt(n)) slash 16$ apart.

Gordon et al. #cited("GJM")[proof of Corollary 12 in the proceedings] use $2h-1$ separating binary observations to recover the parameters of $h$ components, adding one variable at a time. For $n>=2h$ we can order trials at random and read $2h-1$ indicators of slot $1$ followed by one of any other visible slot. Their accuracy depends on the smallest weight. Sorting needs no lower bound on the weights.

= Limits and open questions <limits>
- *Other lost groups.* Suppose each report loses one of several subgroups of a finite reflection group $W$, each generated by reflections. Let $H$ be a reflection subgroup sharing a reflection with every lost subgroup. The alternating sum on an $H$-orbit off its mirrors is invisible. Thus $abs(H) slash 2$ types can defeat every group size. The smallest such $H$ gives the exact threshold in @main for lost labels and in @reflections.

  For a regular hexagon, let the reports lose the two order-six subgroups generated by reflections. Both contain the rotation by $120$ degrees, so a point and its image already agree. The smallest $H$ has order four and would predict two types. Does the rule hold when the lost subgroups are point stabilizers permuted by $W$?
- *Pooled reports for other groups.* There the rule fails even then. Let each report show two of the coordinates of a point in $RR^5$. This pools the group of all signed permutations of the other three coordinates with an even number of sign changes. Let $W$ be the same group for all five coordinates. The smallest $H$ has $12$ elements, because it must connect two of any three coordinates, and would give $6$. But the eight points $(plus.minus 1,plus.minus 1,plus.minus 1,0,0)$, split by the product of the signs, are four against four with the same reports.
- *The constant.* With all blocks pooled, $m>=4$ and $2^(m-b)<=h<F(m,b) slash 2$, what is the sharp growth in $n$ between @uniform and @explicit beyond the case $b=2$, $h=2^(m-2)$ settled in @uniform? For arbitrary competitors, is the comparison linear also at the sizes between @linear and the bounds of @boundary and @middle-count?
- *Reflections, approximately.* We have no counterpart of @approx for other reflection groups.
- *Exactness of the model.* All results assume that the trials of a group are independent given the type, and that the block is known and does not depend on the type or on the trials.

#show: appendices

= An effective comparison of report errors <quant>
The proof of @approx gives @explicit at the identifying size $r$. To increase the size we use interpolation. For @uniform we apply @winning-moment to functions of batches.

*Exact cancellation.* To see how the Specht basis of @previous enters, take $lambda$ as in @algebra. Choose the least $k$ with $G(t)=lambda((t dot x)^k)!=0$, possible by expansion since the $x_i$ generate $A$. When $b$ entries of $t$ agree, $t dot x$ uses only outside coordinates and a constant, so $G$ vanishes. Its lexicographic leading monomial $t^g$ is divisible by one with exponents $0,dots,l-1$ in each column of length $l$ of a Specht generator #cited("MOY")[Proposition 3.4 and proof]. Hence $J=product_i (g_i+1)$ is at least the product of the column factorials, thus at least $F(m,b)$.

Order the box $0<=a<=g$ by increasing degree, breaking ties by decreasing lexicographic order. In the symmetric matrix $(lambda(x^(a+c)))$ the entry is zero when $a$ precedes $g-c$, by minimality of $k$ or the leading term choice. Complement reverses the order, so the reflected diagonal is constant and nonzero. Scaling the entries beyond it continuously to zero preserves nonsingularity. Hence the matrix has rank $J$ and at least $floor(J slash 2)$ positive eigenvalues, one per two-cycle of the reversal. This proves @algebra and @ideal since the form factors through $A$ and its positive subspace injects into $A slash I$ in @ideal.

For the exact implication in @boundary take $lambda$ to integrate against $mu-nu$. Equal pooled reports but different labelled counts would give such a $k<=n$ by @reports. Higher moments exist and need no control here. The form is nonpositive on polynomials vanishing on the types of $mu$, so evaluation there embeds the positive subspace into $RR^h$, contradicting $2h<F(m,b)$. This also gives sufficiency in @main via the labelled thresholds. To bound the effect of errors we replace the leading term by a weighted maximum.

== A smaller factor at the identifying size

#proposition[
  In both parts of @explicit we may take $C_r=m^r (2r)^(A r)$ with $A$ absolute.
] <small-critical>
#proof[
  For $h<2^(m-b)$ use the second prefactor after @explicit. Otherwise $2b<m+2$ by @star, so $m<=2(m-b)+1<=2 log_2 h+1$. We can save on the weights in @box-test by using fewer indices at large exponents. Take the least positive odd $q$ with $(q+1)!>2h+1$. Keep $R=3r+1$, take $K=3m+1$ and use
  $ beta_i=min(1,(4q slash i)^2), quad w(j)=j+2(log_R K) sum_(i=1)^(2r) beta_i min(i,j). $
  The increments decrease weakly and are at least one, so centring in @approx still gives $abs(g)<=r$ for the maximiser with $tau=1$ and $T>0$.

  For $j=g_i>q$ put $d=floor(j slash q)$ and keep $0,d,dots,(q-1)d slash 2$ and their complements in $j$. For $j<=q$ keep all indices with $d=1$. The $1+min(q,j)$ indices have gaps at least $d$ and are closed under complementation. For $j>0$ let $v_i$ be the average of the adjacent increments of $w$ at $j$. For $0<=e<=2j$ we have
  $ w(e)-w(j)-v_i (e-j)<=-beta_(2j) (e-j)^2 log_R K. $
  Indeed the increments drop by at least $2 beta_(2j) log_R K$ at each step, giving the sum of the first $abs(e-j)$ odd integers. Since $d>=j slash (2q)$, we have $beta_(2j)d^2>=1$. Thus a displacement by $z$ positions from the complementary index costs at most $K^(-z^2)$ after scaling. The row estimate in @box-test now applies with $m,K$ in place of $r,R$.

  The positive index now gives $product_i (1+min(q,g_i))<=2h+1$. If no value below $q$ occurred $b$ times, the sorted entries would be at least $min(q,floor((i-1) slash (b-1)))$. Without truncation these lower bounds give product $F(m,b)$. With truncation they include $0,dots,q$, giving at least $(q+1)!$. Both exceed $2h+1$. Hence there is a tie below $q$. For a positive tie at $j$ we have $beta_j=1$. By concavity the same left side is at most $-abs(e-j) log_R K$ for every $e>=0$. We can therefore read the tie as in @box-test. A zero tie has only one split.

  By integral comparison $sum_i beta_i<=8q$, so $R^(w(1))<=R K^(16q)$. As in @winning-moment we obtain $T<=(R K^(16q))^(r-1) abs(M_g)$, giving factor $3 m^r (R K^(16q))^(r-1) slash 4$. Since $(q-1)!<=2h+1$ gives $q=O(log h slash log log h)$ as $h$ grows, this suffices.
]

== From short groups to long ones
For longer groups we express high moments in terms of lower ones. Write $L$ for integration against $mu-nu$, put $x=p dot z$ for a vector of indeterminates $z$ and write $U_j=L(x^j)$. Use the sum of absolute coefficients as polynomial norm $norm(.)_1$. It is submultiplicative, and the multinomial formula gives $norm(U_j)_1=2 "TV"_j$. Thus $norm(U_j)_1<=norm(U_r)_1$ for $j<=r$ by subsampling.

In Part 1 take $k=r+1$ types covering both supports. In Part 2 pad the list for $mu$ to $h$ types if necessary, then repeat each twice to get $k=r$ types. Denote their scalar products with $z$ by $a_i$, each of norm one. Put $P_j (x)=product_(i=1)^j (x-a_i)$, including $P_0=1$. Let $H_d$ sum all degree $d$ monomials in its listed arguments, allowing repeated arguments. For $n>r$,
$ x^n &= sum_(j=0)^(k-1) H_(n-j) (a_1,dots,a_(j+1)) P_j (x) \
      &quad + H_(n-k) (a_1,dots,a_k,x) P_k (x). $
Indeed substitute $1/(1-x t)=1/(1-a t)+(x-a)t/((1-a t)(1-x t))$ successively for $a=a_1,dots,a_k$ and take the coefficient of $t^n$.

Apply $L$ to this identity. In term $j$ the first factor has norm at most $binom(n,j)$ by counting monomials. Expanding the product gives $norm(L(P_j (x)))_1<=(2^j-1) norm(U_r)_1$, since the term with no $x$ integrates to zero. In Part 1 the last term vanishes on both supports, giving the assertion.

In Part 2 the last term vanishes on the types $u_1,dots,u_h$ of $mu$. At each $p$ its first factor has norm at most $binom(n,r)$. Its second has norm at most
$ product_(i=1)^h norm(p-u_i)_1^2 <= m^h product_(i=1)^h norm(p-u_i)_2^2 = m^h T(p), $
where the norms on vectors are the ordinary ones. To bound $integral T dif nu=-L(T)$, write
$ norm(p-u_i)_2^2 = sum_(a,b) p_a p_b ⟨e_a-u_i,e_b-u_i⟩. $
Each inner product has absolute value at most two. Hence the coefficient of $p^v$ in this homogeneous expansion of $T$ has absolute value at most $2^h binom(r,v)$. Summing gives $-L(T)<=2^h norm(U_r)_1$. This proves the claimed remainder bound. Subsampling the reports from $n$ to $r$ now gives the second assertion of @explicit.

== Checking the examples at the identifying size <witnesses>
For @bounds with $h>=2$ put $n=2h-1$, $b=max(2,m-2)$. Read a vector $a$ as $a dot x$. Let $L(Q)$ sum the absolute coefficients and form $Q_B$ by sorting exponents inside $B$ and collecting like terms. For $Q=integral (p dot x)^n dif (mu-nu)$ the multinomial formula gives the ratio in @compare as $R(Q)=L(Q) slash max_B L(Q_B)$.

*Using differences.* Sum $2h slash (r+1)$ terms with the same odd $r$ to form $Q$, each of the form
$ J(a_0,dots,a_r)=[t^r] A(t)^n, quad A(t)=a_0+t a_1+dots.c+t^r a_r. $
In our examples $a_0$ is nonnegative and nonzero, and $Q(1,dots,1)=0$. For each term take the types proportional to $A(j s^2)+s sum_i x_i$ for $j=0,dots,r$, positive for small $s>0$. Use weights $binom(r,j)$ times the $n$-th power of the coefficient sum. Normalise the odd and even lists separately, each with $h$ terms. With $s=10^(-6)$ the ratios strictly exceed the corresponding entries of @bounds.

To check with smaller integers, let $s$ decrease to zero. Before normalisation subtract the even list of weighted powers from the odd and divide by $r! s^(2r)$. These scaled forward differences converge to $Q$, by testing on powers of $t$. The scaled total weights differ by $o(1)$ by evaluation at all ones. Reducing the larger total proportionally to equality changes the form in $L$ by just this difference. Common scaling preserves the ratio. Thus $C>=R(Q)$ for positive denominator.

Each string of vectors supplies one $J$ in order. Multiply out discarding powers above $t^r$, then sort as above. The last column gives $floor(100 R(Q))$ for the limiting form.
#{
  set text(size: 9.7pt)
  table(columns: (auto, 1fr, auto), align: (center, left, right), inset: (x: 6pt, y: 3pt),
    tcell[$m,h$], tcell[Vectors for $Q$], tcell[Check],
    [$3,2$], [$(0,2,0)(-2,0,2)(1,-2,1)(-2,0,2)$], [$1000$],
    [$4,3$], [$(5,0,5,0)(3,3,-3,-3)+(3,5,1,1)(0,2,-6,4)+(1,1,3,5)(6,-4,0,-2)$], [$163$],
    [$4,4$], [$(1,1,19,17)(-16,18,0,-2)(-1,7,1,-7)(7,4,-12,1)$\
      $(-9,6,-1,4)(9,7,-10,-6)(-7,7,3,-3)(5,1,-6,0)$], [$170$],
    [$4,5$], [$(8,12,8,13)(13,51,-40,-44)+(7,8,15,11)(-22,30,-3,-6)$\
      $+(15,8,8,10)(-4,4,20,-40)+(11,14,8,8)(-11,-14,-8,-8)$\
      $+(11,7,9,14)(22,14,18,28)$], [$160$],
    [$5,2$], [$(46,8,1,0,6)(-4,28,-28,-9,13)(-21,5,8,-11,19)(-9,18,-10,5,-4)$], [$230$],
    [$5,3$], [$(34,0,56,0,20)(0,41,14,-20,-35)(15,23,-26,-28,16)$\
      $(-27,14,2,23,-12)(6,24,-29,3,-4)(-21,47,37,-39,-24)$], [$270$],
    [$5,4$], [$(1,0,1,0,0)(3,1,-3,0,-1)+(0,0,1,1,0)(0,-1,3,-3,1)$\
      $+(0,0,0,1,1)(0,1,-1,0,0)+(0,1,0,1,0)(0,0,1,0,-1)$], [$282$],
    [$6,2$], [Concatenate each vector in the first row with itself.], [$615$],
    [$6,3$], [$(0,37,24,0,22,0)(-29,-2,-17,33,12,3)(17,8,-34,16,-36,29)$\
      $(-8,-3,11,13,-21,8)(10,-7,-28,16,-32,41)(-26,0,-72,28,40,30)$], [$410$],
  )
}

*Permutations.* For $m=4,h=2$ divide the vectors $(0,2,5,4),(4,5,2,0)$ and $(5,0,4,2),(2,4,0,5)$ by eleven and compare the two equal-weight pairs. The ratio is $122 slash 75$.

For $m=4$, $6<=h<=11$, take the first $h$ ordered pairs $i j$ of distinct slots in lexicographic order. For $h=7$ replace $14,24$ by $34,43$. For $h=8$ replace $32$ by $42$. With $k<l$ the other slots sum $J(3x_i+x_j,"sgn"(i,j,k,l)(x_k-x_l))$, using the sign of the listed permutation. The checks are $191,213,253,292,481,1057$ in order.

For $m=h=5$ take $i in {1,2,3}$ and $j in {4,5}$, omitting $(3,5)$. Let $k<l$ be the other two in the first set. Sum $J(4x_i+3x_j,"sgn"(i,k,l,j,9-j)(x_k-x_l))$. The check is $490$.

== Uniform comparison by changing coordinates
Take $r$ as in @uniform and write $L$ again for integration against $mu-nu$. Put $k=2h$, $K=floor(n slash r)>=1$. For two mixtures list $k$ types covering both supports. Against an arbitrary law list $h$ types covering the first support and take each twice. Pad by repetitions as needed. Their $A=m k$ scalar entries form a list $S$.

*What a batch measures.* Set $D_x=sqrt(1+K x)$, $s_x=D_x slash K$. On every slot use
$ g(l)=frac(1,A) sum_(a in S) min(1,max(0,frac(1,2)+frac(l-K a slash 2,16 D_a))),
  quad f(x)=EE g("Bin"(K,x slash 2)). $
In $K$ trials count hits of the desired slot, independently keeping each hit with probability one half. This gives mean score $f(x)$ at slot probability $x$ and keeps the binomial parameter away from one.

*Which products are observable?* Write $y=f(p)$ coordinatewise and $M=max_(abs(a)<=r) abs(L(y^a))$. For $M>0$ and either $u=1$ or $u=r$, @winning-moment gives $v$ of degree at most $r$ with
$ M<=(3r+1)^((2u+1)(r-1)) abs(L(y^v)), quad J<=2h+1. $
In a uniform ordering take $abs(v)$ disjoint batches of size $K$, assigning $v_i$ to slot $i$. The product of the scores has mean $y^v$ given $p$ by independence. Average over orders and thinnings given the counts to get a test in $[0,1]$, common to both laws.

- For $h<2^t$ take $u=1$. With $s$ active slots the corner count $J=2^s$ gives $s<=1+floor(log_2 h)<=t$. For pooling, coverage puts these slots outside some available block. Their counts suffice to average the test. For lost labels take any block of $b$ inactive slots.
- Otherwise only lost labels remain. Take $u=r$. Now $J=product_i (v_i+1)<=2h+1<F(m,b)$ forces $b$ equal exponents. Permuting those slots permutes whole sets of equally many batches. Thus the averaged test is unchanged and the unordered report suffices.

In each case $abs(L(y^v))$ is at most the corresponding report distance. For unordered reports through one slot apply @star at additional cost $2b+1$. A positive tie need not suffice for pooling. The substitution in @box-test used $sum_(i in B) p_i=1-sum_(i in.not B) p_i$. After changing coordinates $sum_i f(p_i)$ need no longer be constant.

*Returning to counts.* We claim $"TV"_n (mu,nu) <= (2^13 m^2 h)^(4h) M$. Replace the counts by independent Poisson variables with means $2n p_i$. Their total has law $"Pois"(2n)$, reaching $n$ with probability at least $1-2n slash (n+1)^2>=1 slash 2$ by Chebyshev. Conditional on the total the counts are multinomial, so by subsampling the Poisson experiment has at least half the original distance. We can now interpolate a Poisson event probability $G(p)$ on the whole cube. Doubling the sites of $mu$ against an arbitrary law makes the error vanish quadratically there.

*Control near the listed entries.* The function $f$ increases strictly on $[0,1]$. Differentiation gives
$ f'(x)=frac(K,2) EE (g(Y+1)-g(Y)), quad Y tilde "Bin"(K-1,x slash 2). $
All increments are nonnegative, some positive. For $a in S$ and $abs(x-a)<=s_a$, the mean of $Y$ is within $D_a$ of $K a slash 2$ and its variance is at most $D_a^2$. With probability at least $3 slash 4$ it is within $3D_a$ of $K a slash 2$, so that ramp rises by $1 slash (16D_a)$ from $Y$ to $Y+1$. Hence $s_a f'(x)>=3rho$ for $rho=1 slash (128 A)$. If $abs(f(x)-f(a))<=rho$ then $abs(x-a)<=s_a$ by integration. Here $D_a<=2D_x$ since $abs(D_x-D_a)<=1$, so $s_x f'(x)>=rho$.

We give the derivative bounds including the endpoints. For complex $z$ with $abs(z-x)<=u s_x$, $0<u<=1$,
$ abs(z)-"Re" z <=3u slash K, quad abs(z slash 2)+abs(1-z slash 2)<=1+2u slash K. $
For $K x<=1$ use $abs(z)-"Re" z<=2 abs(z-x)$. Otherwise use
$ 2x (abs(z)-"Re" z)=abs(z-x)^2-(abs(z)-x)^2<=u^2 (1+K x) slash K^2. $
At $1-x slash 2>=1 slash 2$ the same identity gives $abs(1-z slash 2)-"Re"(1-z slash 2)<=u^2 (1+K) slash (4K^2)<=u slash (2K)$. Thus $abs(f(z))<=(1+2u slash K)^K<=e^2<8$ by binomial expansion. Cauchy’s estimate bounds each coefficient of $f(x+s_x w)$ by eight.

Take $eta=rho slash 32$ and $V=2^20 A^2$, so $1 slash V=rho eta slash 2$. If $s_x f'(x)>=rho$ and $abs(delta)<1 slash V$, on $abs(w)=eta$ we have
$ abs(f(x+s_x w)-f(x)-delta-s_x f'(x)w)
  <=abs(delta)+8 eta^2 slash (1-eta)<rho eta<=abs(s_x f'(x)w). $
By Rouché’s theorem $f(x+s_x w)=f(x)+delta$ has just one root inside, counting multiplicity. It is simple, so the local analytic inverses agree by uniqueness on this disc of values. They extend the real inverse near $f(x)$, also at endpoints.

Where each $y_i$ is within $rho$ of $f(S)$, compose $G$ with these inverses. On the product of the discs the inverse values $z_i$ satisfy $abs(z_i-p_i)<=eta s_(p_i)$. Summing the absolute Poisson series gives
$ abs(G(z))<=exp(2n sum_i (abs(z_i)-"Re" z_i))<=exp(6n m eta slash K)<=exp(12 A eta)<2 $
since $n slash K<=2r<=2k$. Cauchy’s estimate in each variable bounds the derivative of orders $j_1,dots,j_m$ at the centre by $2 V^j product_i j_i !<=2 j! V^j$, $j=sum_i j_i$.

On $f([0,1])^m$ form $H$ by multiplying $G(f^(-1)(y))$ by a cutoff in each coordinate equal to one within $rho slash 4$ of $f(S)$ and zero beyond $3rho slash 4$. Convolve the indicator of the $rho slash 2$ neighbourhood with $k+2$ uniform densities on $[-w,w]$, $w=rho slash (4(k+2))$. Each differentiation replaces one average by an endpoint difference divided by $2w$, leaving continuous derivatives through order $k$. Thus at order $j<=k$ the product of cutoffs has mixed derivatives bounded by $w^(-j)$, with $1 slash w=512 A(k+2)<=512 A^2<=V$. Outside the region of inversion $H$ vanishes locally. Inside, the product rule gives $2^j$ terms each bounded by $2 j! V^j$, hence the bound $2 j! U^j$ with $U=2V$.

*Interpolation.* Let $u_1,dots,u_k$ be the listed types after applying $f$. Use Kergin interpolation #cited("Ker") in the integral form of Micchelli #cited("Mic")[Theorems 1–3], as in #cited("RL")[proof of the Kergin interpolation lemma]. Write $[a_0,dots,a_j]H$ for the integral of $H(sum_i t_i a_i)$ over nonnegative weights of sum one in $dif t_1 dots.c dif t_j$.

#block(width: 100%, breakable: false)[
  Set $H_0=H$ and $H_j=partial_(y-u_j) H_(j-1)$ with the directions fixed. Then
  $ H(y)= P(y)+[u_1,dots,u_k,y]H_k,
    quad P(y)=sum_(j=0)^(k-1) [u_1,dots,u_(j+1)]H_j. $
  Indeed in the integral ending in $y$ at step $j$, replace that last point by $u_(j+1)$. The difference is the integral with both points and one more directional derivative, by splitting the last weight $t$ into $s,t-s$ and integrating over $0<=s<=t$.
]

The integration volume $1 slash j!$ cancels the factorial in the derivative bound. Expanding the $j$ directions gives $m^j$ terms with factors $y_i-(u_l)_i$ of absolute coefficient sum at most two. Thus $P$ has degree at most $k-1$ and absolute coefficient sum at most $2 sum_(j=0)^(k-1) (2m U)^j<=3(2m U)^(k-1)$. For the remainder bound each factor by $norm(y-u_l)_infinity$, giving $2(m U)^k product_l norm(y-u_l)_infinity$. The cutoff changes the value by at most one, and only where some coordinate differs by at least $rho slash 4$ from every entry of $f(S)$. Then every distance in the product is at least $rho slash 4>=1 slash (m U)$. Consequently
$ abs(G(p)-P(y))<=3(m U)^k product_i norm(y-u_i)_infinity. $
As $k-1<=r$, $abs(L(P))<=3(2m U)^(k-1) M$. For two mixtures $r=k-1$ and the remainder vanishes on both supports. Against an arbitrary law, order the list in equal pairs. The product is bounded by $Q(y)=product_(j=1)^h norm(y-u_(2j))_2^2$. Each factor has absolute coefficient sum at most $4m$. Since $Q$ has degree $k=r$ and vanishes under $mu$, its integral under $nu$ is $-L(Q)<=(4m)^h M$. In both cases
$ 2 abs(L(G))<=6 ((2m U)^(k-1)+(m U)^k (4m)^h) M<=12 (2^48 m^7 h^4)^h M. $
Indeed $2^(k-1)<=(4m)^h$ and $U=2^23 m^2 h^2$. Since $12<=(16m)^h$, taking the supremum over Poisson events proves the claimed bound $(2^13 m^2 h)^(4h) M$.

== Why pooling can lose a growing factor
For lost labels necessity follows from @main. For pooling choose slots $1,dots,d$ meeting every available block. We hide a parity on these slots. Each report hides at least one of their individual counts, and the pooled total will reveal little about the missing index. Take a missed set of size $d=1+floor(log_2 h)$ if coverage fails with $h<2^t$, or any $d=t+1$ slots if $h>=(q+1)^t$. Reserve one other slot for compensation since $d<=m-1$.

Use a rectangular grid with integer indices $0<=a_i<=q_i$, setting
$ (q_i,alpha_i)=cases(
  (1,i slash d) quad & d<=t,
  (1,0) quad & d=t+1 " and " i=1,
  (q,(i-1) slash t) quad & d=t+1 " and " i>=2.
) $
Take base probabilities $p_i=n^(-alpha_i) slash 4$ and share the remaining probability equally among the other slots. Increase slot $i$ by $a_i delta_i$ with $delta_i=D sqrt(p_i slash n)$, subtracting the sum of increases from the compensating slot. Here $D$ is a large fixed constant. For large $n$ the unchosen slots still have probabilities bounded below.

Weight the grid by $product_i binom(q_i,a_i)$ and normalise separately on even and odd index sums. Each class has $product_i (q_i+1) slash 2<=h$ sites because $q_1=1$. With labels, round each observed proportion to the nearest grid value. Since $n p_i>=1 slash 4$, the probability of a wrong rounding at slot $i$ is at most $4(1+2q_i D) slash D^2$ by the variance. Choose $D$ so these bounds sum to at most $1 slash 4$. The parity test gives distance at least $1 slash 2$.

On deleting any index $a_i$ the two classes have identical marginal laws, since each parity sum of binomial coefficients in this index is $2^(q_i-1)$. If a block contains the compensating slot, varying a chosen slot in it leaves the pooled distribution unchanged. The classes then give identical reports. Otherwise take the largest chosen index $i$ in the block. Put $e=min(d,t)$. The pooled probability is at least $c_m n^(1 slash e) p_i$ since the block contains a second slot, either unchosen or of earlier index. When $d=t+1$ the block must contain two chosen slots since it avoids the compensating slot, so $q_i=q$.

Fix all indices except $a_i$. Relative to one pooled trial at $a_i=0$ the density at $a_i$ is $1+a_i X$, where $X$ has mean zero and variance $v=delta_i^2 (1 slash P+1 slash Q)$ with $P,Q$ the baseline pooled and compensating probabilities. Thus $n v<=C n^(-1 slash e)$. In the product over $n$ trials, taking the difference of the two parity averages cancels all terms below degree $q_i$ in $a_i$, by the binomial difference formula. The products of $X$ on distinct subsets of trials are orthogonal by independence. Hence the second moment of the density difference under the baseline is at most
$ 4 sum_(j=q_i)^n binom(n,j) q_i^(2j) v^j <= C n^(-q_i slash e). $
Here the last bound uses $binom(n,j)<=n^j slash j!$. Cauchy–Schwarz and averaging over the other indices give pooled distance at most $C n^(-q_i slash (2e))$. This proves necessity and the grid lower bound in @uniform, taking $q=1$ for the first failure at $h=2^t$.

== Sharp growth for pooled pairs <pair-scales>

Take $b=2$, $t=m-2$ and $h=2^t$. Constants in this proof depend only on $m$. We prove the order in @uniform. The lower bound uses two mixtures satisfying the entry bound. The upper bound allows any second law. Its key step is to use all $h$ positive directions of a moment matrix to control a quadratic at _every_ site of the first law, even sites of very small mass.

*Lower bound.* Put $u=4 max(epsilon,1 slash n)$. For small $u$ use the preceding grid with $q=1$, $d=t+1$ and $p_i=u^((i-1) slash t) slash 4$. Then $n p_i>=1$, $p_i>=epsilon$ and the compensating probability stays at least $1 slash 2$ since the increments are $O(sqrt(u))$. Thus the same rounding test works. For a pair $i<j$ avoiding the compensating slot we have $p_j slash p_i<=u^(1 slash t)$. Write $A_0$ for the step multiplier in the grid. Varying index $j$ gives $n v<=A_0^2 p_j (1 slash p_i+2)=O(u^(1 slash t))$ as above, hence pooled distance $O(u^(1 slash (2t)))$. A pair containing the compensating slot gives identical reports. This suffices since $u$ is comparable to $epsilon+1 slash n$. For $u$ bounded below use the lower bound one on the factor, by contraction and the existence of distinct allowed point masses.

*Short groups.* For $1<=n<2h$ a linear bound for each size suffices. We have $2h<m!$. For $m=3,4$ use @linear and Part 2 of @boundary since $d(m,2)>=2h-2$. The three-trial argument in @three-slots also treats $m=n=3$ directly. For $m>=5$ the middle coefficient in @middle-count is at least $2h+2$, so the extension there applies. Indeed it is $22$ at $m=5$. The coefficients of $product_i (1+z+dots.c+z^(a_i))$ are symmetric and unimodal, since multiplication by a factor takes consecutive sums, whose entering coefficient is at least the leaving one up to the middle. The middle coefficient is thus at least the average, which is at least
$ frac((m-1) (m-1)!,1+binom(m,2)) >= 2^(m-1)+2 $
for $m>=6$, by induction starting at six.

*Localisation.* Take $r=k=2h$, $n>=r$, $K=floor(n slash r)$ and use the scores $y_i=f(p_i)$ of the uniform proof. List the sites of $mu$ as $v_1,dots,v_h$, padding by repetitions. With $L$ integration against $mu-nu$, put
$ D=max_B "TV"_(n,B) (mu,nu), quad M=max_(abs(a)<=r) abs(L(y^a)). $
The interpolation in the return to counts above gave $"TV"_n<=C M$ without any coverage condition. Take $M>0$ and put $delta=D slash M$. We can suppose $delta$ smaller than a fixed positive constant since otherwise we are done.

For a single probability $x=p_i$ take $u_x=y_i$. For $x=p_i+p_j$ take the batch score built with the list of its $h$ values at the sites, each twice. Keep the same $rho,eta,V$ as for the full list of length $m k$, since the derivative lower bound only improves. For each such $x$,
$ Q_x=product_(s=1)^h (u_x-u_x (v_s))^2 quad "satisfies" quad integral Q_x dif nu=-L(Q_x)<=C D $
by expansion and separate batches in one report. Keep points with every $u_x$ within $rho slash 4$ of some $u_x (v_s)$, allowing different sites. The discarded mass of $nu$ is $O(D)$ by these inequalities. Move it to $v_1$ to obtain $nu'$, and write $ell$ for integration against $(mu-nu') slash M$.

*Available tests.* For any product $H$ of a bounded number of scores $u_x$ we have $abs(ell(H))=O(1)$, or $O(delta)$ when a single report supplies them all. Through degree $r$, separate batches give this by the labelled or pooled distance and the bound on the moved mass. At higher degrees centre two lists of $h$ factors at the successive sites as in @degree-control[Section] and induct. The centred term is bounded by @cs using squares of degree $r$, and deletions preserve joint observability.

The same estimates hold if we replace any factors by real polynomials in the corresponding $x$ bounded by a constant on every complex disc of radius $s_a slash 2$ about a listed value $a=x(v_s)$. Indeed compose the polynomial with the inverse score and use the cutoff of the uniform proof around these listed scores. Within $rho$ of a listed score the real inverse lies within $s_a slash 3$ of $a$ by the derivative lower bound $3 rho slash s_a$. The complex inverse moves it by at most $2 eta s_a$ more. Thus Cauchy’s estimate and the cutoff bound all derivatives through order $r$. Interpolate at the $h$ scores each taken twice. On the kept set the replacement equals a polynomial in $u_x$ of degree below $r$ with bounded coefficients, up to error $O(Q_x)$ by the interpolation remainder. All factors are bounded there. Expanding the product costs only $O(delta)$ extra under $ell$, since $Q_x$ vanishes at the sites and its integral under $nu'$ is $O(D)$. We call these products and their bounded linear combinations _tests_. The number of factors, number of summands, coefficients in the combination and bounds on the discs are all bounded in terms of $m$ alone. There is no degree restriction on a replacing polynomial.

*The positive directions.* Apply @winning-moment to the original $L$ with $u=r$. The winning monomial has magnitude at least $c M$ under $L$, where $c>0$. It uses more than $t$ slots since any $t$ are visible together. The box size is at most $2h+1$, forcing $t+1$ active slots each with exponent one, since $2^(t+1)=2h$ and $3 dot 2^t>2h+1$. Write $I$ for this set and $Y_J=product_(i in J) y_i$ for $J subset.eq I$. Thus $abs(ell(Y_I))>=c slash 2$ by the bound on the moved mass.

On the span $E$ of the $2h$ products $Y_J$ use the symmetric form $(F,G) arrow.r ell(F G)$. Its matrix has bounded entries and bounded inverse. Indeed after complementing the row indices,
$ (ell(Y_(I without A) Y_J))_(A,J subset.eq I) $
has diagonal $ell(Y_I)$ and entries $O(delta)$ unless $A subset.eq J$. Ordering by size gives determinant $ell(Y_I)^(2h)+O(delta)$. The symmetric matrix before the row permutation therefore has eigenvalues uniformly away from zero. For a fixed $i in I$ its principal block on subsets omitting $i$ has all entries $O(delta)$ by visibility. Setting this block to zero preserves inertia for small $delta$. The resulting form vanishes on a subspace of dimension $h$, so neither sign can have more than $h$ eigenvalues. Hence there are exactly $h$ of each sign. The form on _all_ bounded Borel functions on the kept set has positive index at most $h$ since it is nonpositive on functions vanishing at the sites. Thus $E$ contains an $h$-dimensional space on which $ell(F^2)>=c_0 norm(F)^2$ for the Euclidean coefficient norm, with $c_0>0$. Its existence also forces $h$ distinct sites.

*Affine fits.* Let $U$ be a test using only slot $i in I$. There are bounded $alpha,beta$ such that for $R=U-alpha-beta y_i$,
$ ell(R H)=O(sqrt(delta)) " for every test " H, quad R(v_s)=O(delta^(1 slash 4)) " for every site." $
First make $ell(R Y_J)=0$ for $J=I,I without {i}$. In the order $I,I without {i}$, the matrix for the constant and linear coefficients has diagonal $ell(Y_I)$, lower left entry $O(delta)$ and bounded upper right entry. Its inverse is bounded. For every other $J$ the pairing is $O(delta)$ by visibility. Also $ell(R^2)=O(delta)$.

Let $Pi$ be orthogonal projection to $E$ for this form, defined by matching all pairings with $Y_J$. Then $Pi R$ has coefficients $O(delta)$ and $Pi H$ has bounded coefficients. On the orthogonal complement the form is nonpositive since $E$ already supplies $h$ positive directions. Apply Cauchy–Schwarz there to $R-Pi R$ and $H-Pi H$. Their squares cost $O(delta)$ and $O(1)$ under $ell$ respectively, proving the first estimate.

For the second choose $F$ of unit coefficient norm in the positive space vanishing at all sites except $v_s$, imposing only $h-1$ conditions. Then
$ 0>=ell((R-R(v_s))^2 F^2)=R(v_s)^2 ell(F^2)+O(sqrt(delta)), $
by the first estimate with $H=F^2,R F^2$, since $R(v_s)$ is bounded. Now use $ell(F^2)>=c_0$. This step needs no lower bound on site weights or separations.

*Scales at the sites.* For $i in I$ let $a_i,c_i$ be the smallest and largest site values of $p_i$. Put
$ d_i=sqrt(1+K c_i), quad x_i=K(p_i-a_i), quad b_i=K(c_i-a_i), quad w_i=max(d_i,b_i), quad z_i=x_i slash w_i. $
Both $z_i$ and $y_i^2$ are tests, since $abs(z_i)<=2$ on the required discs. For $U=z_i$ we claim that $abs(beta)$ is bounded below. If $w_i=b_i$, evaluate the fit at the sites giving zero and one. Otherwise $w_i=d_i$ and
$ H_i=frac(f(p_i)-f(a_i),z_i) $
with the removable value filled in is a test. Indeed on $[a_i,c_i]$ we have $d_i<=2 D_x$ since $K(c_i-a_i)<=d_i$. For $abs(z-a)<=s_a slash 2$ about a listed $a$, the segment from $a_i$ to $z$ stays within $s_x slash 2$ of the corresponding real segment points $x=a_i+theta(a-a_i)$, as $theta s_a<=s_x$ for $0<=theta<=1$. Cauchy’s estimate on the discs of radius $s_x$ where $abs(f)<=8$ bounds $abs(f')$ along the segment by $16 slash s_x<=32 K slash d_i$. Integration proves the test bound. At a site with $z_i=0$ the fit gives $abs(alpha)<=abs(beta)+O(delta^(1 slash 4))$. Apply the fit in $y_i=f(a_i)+z_i H_i$, multiplying by $Y_(I without {i})$ and applying $ell$. This gives $c slash 2<=abs(ell(Y_I))<=C(abs(beta)+delta^(1 slash 4))$, as claimed.

Also at every site $x_i$ is within $d_i$ of zero or $b_i$. This is immediate for $w_i=d_i$. Otherwise the two endpoint scores differ by at least $rho$ by the inverse bound. The fit to $y_i^2$ gives a monic quadratic which is $O(delta^(1 slash 4))$ at every site score. Subtract its affine interpolant at the endpoint scores. The resulting product of distances in magnitude is $O(delta^(1 slash 4))$ throughout the site list, so each site score lies within $rho$ of an endpoint score. Apply the inverse bound again.

*Comparing two scales.* Choose $i!=j$ in $I$ with $w_i<=w_j$ and put $Y=Y_(I without {i,j})$. The two fits to $z_i,z_j$ give
$ abs(ell(z_i z_j Y))>=c_1>0. $
Indeed the product of slopes times $ell(Y_I)$ is bounded away from zero, every proper subproduct costs $O(delta)$ and terms with a residual cost $O(sqrt(delta))$.

Put $P(X)=X(X-b_j)$. Each of $P(x_i+x_j),P(x_i),P(x_j)$ costs $O(delta w_j (w_i+d_j))$ under $ell$ after multiplication by $Y$. For the sum use the report pooling $i,j$. Each single term uses at most $t$ slots with $Y$. To see the test bound after division by $w_j (w_i+d_j)$, at each site the argument of $P$ is within $w_i+d_j$ of a root. On the required discs it moves by at most $d_i+d_j<=w_i+d_j$, and the other factor is $O(w_j)$.

Subtracting the two single terms from the first leaves $2 x_i x_j$. Thus
$ w_i w_j<=C delta w_j (w_i+d_j), quad w_i<=2 C delta d_j $
for sufficiently small $delta$. Order the $t+1$ active slots by increasing $w_i$ and apply this to consecutive slots, using $d_j<=w_j$ at intermediate steps. We obtain
$ sqrt(1+K epsilon)<=min_(i in I) w_i <=(2 C delta)^t sqrt(1+K). $
Only $c_i>=epsilon$ on the active slots is needed here. Now $(1+K) slash (1+K epsilon)<=2 n slash (1+n epsilon)$ since $K<=n$ and $epsilon<1$. Substituting $delta=D slash M$ and using $"TV"_n<=C M$ proves the upper bound.

== Estimating the labelled count law
#proof(of: [@count-risk])[
  For the upper bound let $H$ be the largest admissible order with $2H-1<=n$. For each $1<=r<=2H-1$ use $r$ batches as above. Assign lost labels uniformly. For every ordered list of $r$ slots, outside only for pooling, record joint upper tails of the thinned counts, one slot per batch, averaging over randomisations given the report. Since $g$ is nondecreasing with values in $[0,1]$, it is an average of threshold indicators. Independent thresholds give the products of scores, allowing thresholds zero for unused batches and $K+1$ for the zero test. In the identity of @star the translates of a test merely permute its slot list.

  The largest empirical error of these tails has expectation at most $C_m slash sqrt(N)$. Indeed Jensen allows actual randomisations for the bound. For one list replace true probabilities by independent empirical means using Jensen. Randomly exchanging each pair of observations gives a fair sign on each difference. Conditional on both samples the triangle inequality now charges each sample its largest absolute sum of these signs over upper orthants, divided by $N$. Its second moment is at most $4^r N$. To see this, order the points by decreasing first coordinate. Along prefixes the vector of signed sums for the remaining cuts has independent centred increments. For its largest and final maximum norms $M,V$, stopping at the first excess gives $s PP(M>s)<=EE[V bold(1)_(M>s)]$ by conditional Jensen. Integration and Cauchy–Schwarz give $EE M^2<=2 EE[M V]<=2 sqrt(EE M^2 EE V^2)$. Iterate over coordinates, ending with a sum of $N$ signs. The number of lists and blocks is bounded in terms of $m$.

  Fit a mixture of at most $H$ types minimising the largest discrepancy from these empirical tests, possible by compactness. Its test differences from the truth are at most twice the empirical error. For $h=H$ use the upper proof with $r=2h-1$ and for $h<H$ use $r=2h$ with the fit as the arbitrary competitor. This proves the upper rate for the fitted labelled count law.

  For the lower rate take one type on two slots, with first probability $1 slash 2$ or $1 slash 2+c slash sqrt(n N)$. For small fixed $c$ even all labelled trials have joint distance at most $1 slash 2$, since the second moment of the likelihood ratio for $M$ blocks is $(1+4c^2 slash (n N))^(M n N)$. Their labelled count laws at size $n$ are at distance at least $c' slash sqrt(N)$ by the derivative bound for the single ramp with $K=n$ and $a=1 slash 2$. Apply the two-point argument of @rates. Outside the ranges use @main for lost labels and the grid above for pooling. For any $N$ take $n$ so large that the joint report distance is at most $1 slash 2$ by summing over groups, while the labelled count distance is at least $1 slash 2$.
]

== The number of visible slots
To see the earlier product bound, take a deterministic path of $H>2h$ distinct states with one action in #cited("KMCE")[Definition 4.1 and Lemma 4.2]. The latent context selects one of $h$ product laws. The reward at each step encodes the observation there. All policies agree, so the coverage coefficient is one on the support. For two such mixtures let $D_j$ be the largest total variation on $j$ positions. Each set of $j$ steps occurs with $2^j$ choices of intervention, all giving the same marginal. Thus for $r=2h-1$,
$ D_H <= h sum_(j=1)^r 2^j binom(H,j) D_j. $
Use distinct bounded rewards for a finite alphabet and pass to the limit by truncation for countable alphabets.

For $x>z>=r$ put $L=floor(z slash r)$ and $H=max(2h+1,ceil(x slash L))$. Group the observations into $H$ parts of size at most $L$, padding with empty parts. Any $r$ parts fit in $z$ positions and $H<=3r x slash z$. Thus the factor relative to the largest distance on $z$ positions is $O_(h)((x slash z)^r)$. We prove the smaller bound $A(x,z)$ independently. Indeed $r+d<=H$, so $binom(d+j-1,j)<binom(H,j)$ for $1<=j<=r$, and the saving at $j=r$ covers the term $j=0$.

#proof(of: [@visible-factor])[
  *Products.* Suppose $x$ observations are independent given the type, with distributions allowed to vary by position. For two mixtures of at most $h$ types, their joint distance is at most $A(x,z)$ times the largest distance on at most $z$ positions. For $x>z$ split the positions into $r+d$ parts. Divide the first $z$ as equally as possible into $r$ parts and use parts of size at most $floor(z slash r)$ for the rest. Any $r$ parts contain at most $z$ positions.

  List $r+1$ types covering both supports. Expand the conditional product law one part at a time. After $j$ differences, write the next factor as its value at type $j+1$ plus the difference from that value. A term with $r+1$ differences vanishes at every listed type. Stop a term as soon as $d$ fixed factors have been taken. With $j$ differences there are $binom(d+j-1,j)$ such terms since the last choice was fixed. Multiply out the differences. Each of the $2^j$ terms now uses the original law on at most $r$ parts times fixed probability laws on the others. For $j=r$ one term is entirely fixed and cancels. Integration against the difference of the mixtures and the triangle inequality give the claim.

  *Poisson counts.* Write $D$ for the largest pooled distance. The constant $K_h$ may increase from line to line. Given the type take independent Poisson counts of means $lambda p_i$. Their total $X$ is independent of the type. The full distance is at least $PP(X>=n) "TV"_n$ by subsampling. If $t>=r$, apply the product bound to these $m$ slots with $z=t$. On any $t$ slots the distance is at most $EE A(X,n) D$. Indeed adjoining $X$ can only increase the distance. Conditional on $X$ apply the product bound to the $X$ trials with $z=n$, recording only hits on those slots and a single symbol for the rest. Random order recovers the ordered observations from counts. This proves the displayed bound.

  Take $lambda=n$. Pairing $n+j$ with $n-1-j$ for $0<=j<n$ gives $PP(X>=n)>=1 slash 2$ by the Poisson mass formula. For $x>z$ put $L=floor(z slash r)$. Then
  $ A(x,z)<=2^r binom(r+d,r)<=2^r L^(-r) binom(x+L-1,r), $
  since $(r+d)L<=x+L-1$ and we may choose one item from each of $r$ distinct parts of size $L$. Thus $A(m,t)<=K_h (m slash t)^r$ and $EE A(X,n)<=K_h$, using $L>=z slash (2r)$ and $EE binom(X,j)=n^j slash j!$. For $r=1$, $A(m,t)=ceil(m slash t)$ and $A(X,n)<=1+X slash n$.

  If $t<r$, apply the product bound with $z=r$ to the $m$ slots. For any set of at most $r$ slots the distance for independent Poisson counts of means $2n p_i$ is at most $K_h D$ by the proof of @uniform. Indeed use just these coordinates padded by zeros to dimension $r$ in the change of variables and interpolation. We need only the interpolation bound for Poisson event probabilities $G$ on the cube, which imposes no constraint on the coordinate sum. The winning moment uses at most $1+floor(log_2 h)<=t$ slots, so its batch test is available. Each batch for a padded slot contributes the known factor $f(0)$. Thin by half for means $n p_i$. This suffices since $A(m,r)<=K_h (m slash t)^r$.

  *Lower bound.* Put $l=floor((m-1) slash 2)$ and take $v$ with $l$ entries of each sign $plus.minus 1$ in the first $m-1$ slots and zeros elsewhere. At sites $p+j delta v$ for $0<=j<=r$ split the weights $binom(r,j)$ by parity and normalise. Take $p$ interior, then let $delta$ decrease to zero. By finite differences the difference of count generating functions divided by $delta^r$ tends to a nonzero multiple of $(p dot x)^(n-r)(v dot x)^r$. Now let $p$ tend to the last vertex. After dropping the common multiplier the absolute coefficient sum there is $(2l)^r$. Pooling replaces the entries of $v$ on the block by their sum, leaving absolute sum at most $2t$. Thus every pooled polynomial has norm at most $(2t)^r$, giving the lower bound since pooling also contracts distance.
]

== Estimation by sorting on one slot
#proof(of: [@visible-estimator])[
  *Upper bound.* Each slot is outside at least $floor(J)$ times. All first proportions are within $a$ of their type probabilities except with probability at most $2M exp(-2n a^2)=1 slash (2M)$ by the bound in @unknown. Then gaps within a type are at most $2a$ and gaps between types at least $4a$, so the clusters are exactly the sampled types. We can therefore analyse averages using the true type assignments and add $1 slash (2M)$.

  For a type $p$ of weight $w>0$ let $L_i$ count its groups showing slot $i$ outside. Write $P_p$ for its labelled count law and $q$ for the normalised estimate, also defining it for an unsampled type. Given the assignments, for $L_i>0$ the unnormalised estimate $z_i$ has mean $p_i$ and variance at most $p_i slash (n L_i)$. Thus $EE (sqrt(z_i)-sqrt(p_i))^2<=1 slash (n L_i)$, also at $p_i=0$. Taking square roots coordinatewise, $sqrt(q)$ is a nearest unit vector to $sqrt(z)$. By the Hellinger bound in @rates,
  $ "TV"(P_p,P_q)^2 <= min(1,4n norm(sqrt(z)-sqrt(p))_2^2). $
  Charge one for any missing coordinate. For $L_i>0$ use $1 slash L_i<=2 slash (1+L_i)$. This gives
  $ EE "TV"(P_p,P_q)^2 <= 8 sum_i EE[1 slash (1+L_i)] <= 8m slash (J w), $
  since $L_i$ is binomial with at least $floor(J)$ trials and probability $w$. The last inequality follows by integrating its generating function from zero to one. Weight by $w$ and use Cauchy–Schwarz. The frequency errors cost at most $sqrt(h slash M) slash 2$ by binomial variances. Thus the error is at most $sqrt(8h m slash J)+sqrt(h slash M) slash 2+1 slash (2M)$, sufficient since it is also at most one.

  *Lower bound.* Apply Paninski’s paired perturbations #cited("Pan")[proof of Theorem 4, p. 4753] within each type. Take $h$ equally weighted types with first probabilities $u_s=6(s-1)a<=1 slash 2$, $1<=s<=h$. In the other slots take $l=floor((m-1) slash 2)$ disjoint pairs. In type $s$ give each pair the probabilities
  $ frac(1-u_s,2l) (1+delta,1-delta), quad delta=frac(1,7 sqrt(n)) min(1,sqrt(h l slash J)), $
  in either order independently. Set unused entries to zero.

  Under uniform choices of these $h l$ bits, every decoder makes at least $h l slash 4$ errors in expectation. Indeed flipping one bit changes nothing in groups hiding its pair together. Otherwise even revealing the type index gives squared Hellinger distance at most $2n delta^2 slash (h l)$ per group by @rates and $(sqrt(1+delta)-sqrt(1-delta))^2<=2 delta^2$. Averaged over bits at most $M t slash l<=6J$ groups expose either member, even if slot $1$ is hidden. Thus the average joint squared Hellinger distance is at most $12J n delta^2 slash (h l)<=12 slash 49$. Average total variation is at most one half, giving the assertion by pairing choices differing in one bit.

  Compare two choices differing in $d_s$ pairs of type $s$. In this type count hits on the slots increased by the first choice. The success probabilities differ by $(1-u_s) delta d_s slash l$, so by @cut-slope with $K=n$ the count laws differ by at least $sqrt(n) delta d_s slash (32 l)$ in total variation. With the type index revealed these bounds average. From labelled counts alone the nearest first probability recovers the type except with probability at most $2 exp(-18n a^2)$, so hiding it costs at most $4(2M)^(-18)$ in the comparison.

  Decode the bits of a nearest candidate count law to the estimate. By the triangle inequality twice the worst risk is at least
  $ sqrt(n) delta slash 128 - 4(2M)^(-18) >= R slash 2048, $
  since $l>=m slash 4$ and $R>=1 slash sqrt(M)$.
]

== The pooled factor with three slots <three-slots>
*Lower bound in @uniform.* Start at $(1 slash 3,epsilon,2 slash 3-epsilon)$. Increase each of the first two entries by zero or $s$, subtracting the sum of the increases from the third. In the first two coordinates compare equal weights on one diagonal of the resulting rectangle with equal weights on the other. This is Koide’s symmetric pair #cited("Koi")[proof of Theorem 5.1, p. 10] with the two edge vectors and a common translation. Take $0<s<1 slash 3-epsilon$ to preserve the entry bound.

For $j>=1$ write $b_j (x)$ for the mass function of $"Bin"(j,x)$ and $A_j (x)=norm(b'_j (x))_1 slash 2$. Dividing the binomial distance estimate of Liu et al. #cited("LSYKR")[Theorem 5] by the parameter gap and letting it tend to zero gives
$ A_j (x) asymp j slash sqrt(1+j x(1-x)). $
See also Kontorovich #cited("KonH")[Theorems 1.1–1.2] for sums of independent Bernoulli variables with coordinatewise ordered parameters.

For direct bounds, differentiating the $j$-fold convolution gives $b'_j=j(delta_1-delta_0) ast b_(j-1)$, with $b_0=delta_0$. By unimodality $A_j$ is $j$ times the largest mass of $b_(j-1)$. Put $d=sqrt(1+j x(1-x))$. By Chebyshev at least $3 slash 4$ of the mass lies within $2d$ of the mean, on at most $5d$ integers. Hence $j slash (8d)<=A_j<=j$.
For $0<x<1$, the derivative divided by the mass at $l$ is $(l-j x) slash (x(1-x))$, so $2 A_j (x)<=sqrt(j slash (x(1-x)))$ by the variance.

#block(width: 100%, breakable: false)[
  For $n>=3$ split the randomly ordered trials into batches of sizes $k=floor(n slash 2)$ and $l=n-k$. Count hits of slot one in the first and slot two in the second. Up to sign, the signed difference is half the tensor product of the binomial differences. Thus the labelled distance is at least the product of the two binomial distances. Divided by $s^2$ this product tends to
  $ A_k (1 slash 3) A_l (epsilon)>=frac(n^2,576 sqrt(n) sqrt(1+n epsilon)), $
  since $k,l>=n slash 3$.
]

Only the third report changes. At $p=2 slash 3-epsilon$ its signed difference is half the second backward difference of $b_n$ with step $s$. The convolution identity gives $b''_n=n(n-1)(b'_k ast b'_l) slash (k l)$. Thus its distance divided by $s^2$ tends to
$ frac(norm(b''_n (p))_1,4)<=frac(n(n-1),4 sqrt(k l) p(1-p))<=4n. $
Taking the ratio proves the lower bound, including at $epsilon=0$.

*Three trials against any law.* Let $D$ be the largest binomial distance and $L$ integration against $mu-nu$. Among the three coordinates choose two whose changes between the sites of $mu$ have nonnegative product. Call them $X,Y$, the larger absolute change first. Then $g=Y-q X-c$ vanishes at both sites for some $0<=q<=1$, $abs(c)<=1$, even for coincident sites.

Subsampling bounds $L$ by $D$ in magnitude on powers through degree three of $X,Y$ and $X+Y$ (misses of the third slot). Expanding gives
$ abs(L(X Y))<=3D slash 2, quad abs(A+B)<=D, quad A=L(X^2 Y), quad B=L(X Y^2). $
The absolute coefficient sum of $g^2$ is at most nine, so
$ abs(L(X g^2))=integral X g^2 dif nu<=integral g^2 dif nu=-L(g^2)<=27D slash 2. $
Removing $X Y^2-2q X^2 Y$ from $X g^2$ leaves a pure cube term and terms of degree at most two. Together these cost at most $27D slash 2$ by the same coefficient bound. Thus $abs(B-2q A)<=27 D$. Subtracting from $A+B$ gives $(1+2q) abs(A)<=28 D$ and hence $abs(B)<=29D$. The probabilities of the ordered triples are products of three factors chosen from $X,Y,1-X-Y$. Their absolute coefficient sums total at most $(1+1+3)^3$. Thus $"TV"_3<=125 dot 29D slash 2<=2^11 D$.

*Localising each slot.* Now take $n>=4$, $K=floor(n slash 4)$ and $D$ again the largest binomial distance. List the sites $a,c$ of $mu$, repeating if necessary. Use $y_i=f(p_i)$ as in the uniform proof with $r=k=4$, $S$ the entries of $a,c$ each taken twice. Put
$ x_i=cases(p_i & a_i+c_i<=1, 1-p_i & a_i+c_i>1), quad
  d_i=sqrt(1+K(x_i (a)+x_i (c))), quad w_i=max(d_i,K abs(c_i-a_i)), $
$ z_i=K(p_i-a_i) slash w_i, quad beta_i=z_i (c), quad q_i=z_i (z_i-beta_i). $
Thus $abs(beta_i)<=1$. For distinct $i,j,l$ we have $w_l<=w_i+w_j$. Indeed at most one slot takes the complement. If one does, its $x$ is the sum of the other two. Otherwise each $a_l+c_l<=1$ is at most the sum for the other two slots. This gives the triangle bound for $d$, and the coordinate differences sum to zero.

Use another score $u_i$ on $x_i$ with the list of two entries $x_i (a),x_i (c)$. All moments in $u_i,y_i$ of total degree at most four differ by at most $D$ since the binomial report allows testing hits and misses in separate batches. Keep points with each $u_i$ within $rho slash 4$ of $u_i (a)$ or $u_i (c)$, using $rho=2^(-8)$ for this shorter list. Move the remaining mass of $nu$ to $a$, obtaining $nu'$ and write $L'$ for integration against $mu-nu'$. The discarded mass is at most $3 dot 16 (4 slash rho)^4 D<=2^46 D$, since each
$ (u_i-u_i (a))^2 (u_i-u_i (c))^2 $
has integral at most $16D$ under $nu$, and still does under $nu'$. On the kept set $abs(z_i)<=2$ by the local inverse estimate.

With $E=2^105 D$ we claim
$ abs(L'(z_i^j)) <= E, quad abs(L'(y_i^j)) <= E quad (j<=4), quad
  abs(L'(y_i z_i))<=E, quad abs(L'(q_i))<=d_i E slash w_i. $
View $z_i^j$ and $(w_i slash d_i) q_i$ as functions of $u_i$ with the cutoff used in the uniform proof around $u_i (a),u_i (c)$. On its support $K x_i$ is within $d_i$ of $K x_i (a)$ or $K x_i (c)$. On the complex inverse disc of radius $1 slash V$, $V=2^22$, this distance stays below $2d_i$ by the inverse bound $eta D_(x_i)<=2 eta d_i$. Thus $abs(z_i)<=3$ and either $abs(z_i)$ or $abs(z_i-beta_i)$ is at most $2d_i slash w_i$. Both functions before cutoff are bounded by $2^7$ on the disc. The six smoothing averages have reciprocal half-width $24 slash rho<=V$. Cauchy’s estimate and the product rule give derivatives bounded by $2^7 j! (2V)^j<=2^100 j!$ at order $j<=4$.

Interpolate at the two score values, each twice. The cubic has absolute coefficient sum at most $15 dot 2^100$ by the integral interpolation formula above. Its error is at most $2^100$ times the displayed product of squares. For $z_i$ we may also multiply by $y_i$ since the degree stays within four. Apply these bounds before moving the mass. Each score moment then costs at most $D$, so each function after cutoff, including the product with $y_i$, costs at most $(15+16)2^100 D$. The same bound covers $y_i^j$. These functions agree with the required functions on the kept set and are bounded by $2^7$ everywhere. Moving the mass therefore adds at most $2^8 dot 2^46 D$, proving the claim also for coincident values.

*Recovering products.* Put $R=1+max_i d_i slash min_i w_i$. Since $sum_i w_i z_i=sum_i w_i beta_i=0$,
$ w_i w_j (2 z_i z_j-beta_i z_j-beta_j z_i)=w_l^2 q_l-w_i^2 q_i-w_j^2 q_j. $
Centring at both sites gives $w_i^2 abs(L'(q_i))<=w_i d_i E$, and likewise for $j,l$. Thus $w_l<=w_i+w_j$ gives
$ abs(L'(z_i z_j))<=(1+(1 slash w_i+1 slash w_j) max_l d_l) E<=2 R E. $

Use the coordinates
$ Y_i=cases((z_i+2) slash 4 & abs(beta_i)<1, y_i & abs(beta_i)=1). $
Write $Y_i=P_i (z_i)+e_i$ with $P_i$ affine of absolute coefficient sum at most two. In the first case take $e_i=0$. In the second interpolate at $0,beta_i$. Then $e_i$ vanishes under $mu$ and the claim gives
$ integral e_i^2 dif nu' <= 9E, quad abs(L'(e_i)), abs(L'(e_i z_i))<=3E. $
*Reducing to one coordinate.* Choose $s$ maximising $abs(beta_s)$ and put $T=z_s$, $lambda_i=beta_i slash beta_s$ (zero if all $beta_i=0$). Then $abs(lambda_i)<=1$ and $r_i=z_i-lambda_i T$ vanishes under $mu$. The bounds for pure powers and pairs give
$ abs(L'(r_i))<=2E, quad abs(L'(r_i T))<=3 R E, quad integral r_i^2 dif nu'<=6 R E. $
Let $t_i$ be the slope of $P_i$. Write $Y_i=P_i (lambda_i T)+v_i$ with $v_i=e_i+t_i r_i$. When $abs(beta_i)=1$ we have $T=lambda_i (z_i-r_i)$, so Cauchy–Schwarz gives $abs(L'(e_i T))<=(3+sqrt(54 R)) E$. Since $abs(t_i)<=1$ in both cases,
$ abs(L'(v_i))<=5 E, quad abs(L'(v_i T))<=14 R E, quad integral v_i^2 dif nu'<=30 R E. $

The square of $q_s=T(T-beta_s)$ integrates to at most $4E$ under $nu'$ by the pure powers. For $j=2,3$ use $T^j=beta_s T^(j-1)+q_s T^(j-2)$. By Cauchy–Schwarz and $abs(T)<=2$ the second term multiplied by $v_i$ costs at most $2^(j-2) sqrt(120 R) E$. Thus $abs(L'(v_i T^j))<=48 R E$ for $0<=j<=3$.

Expand any product of at most four $Y_i$, allowing repetitions. Each $P_i (lambda_i T)$ has absolute coefficient sum at most two. For terms with at least two $v_i$ factors use Cauchy–Schwarz on two of them, both vanishing under $mu$, and bound the remaining factors by four since $abs(P_i (lambda_i T))<=3$ and $abs(v_i)<=4$. Counting terms with zero, one and at least two such factors gives a bound for every moment through degree four of
$ (2^4+4 dot 2^3 dot 48+11 dot 4^2 dot 30) R E <= 2^13 R E. $

*Returning to counts.* The interpolation for Poisson events in the uniform proof works unchanged on the $y_i$ coordinates. On each affine coordinate use the interval spanned by its kept values, with no cutoff. Here $w_i=d_i$ and throughout the interval
$ w_i^2<=1+K(a_i+c_i)<=1+2 K p_i+3 w_i, quad w_i<=4 D_(p_i), $
since kept probabilities lie within $w_i slash K$ of $a_i$ or $c_i$ and these differ by at most that much. On the inverse disc for the original list of length twelve the affine inverse moves $p_i$ by at most $16 s_(p_i) slash V <= eta s_(p_i)$. The cutoff error still requires a score separated from every listed score, so the polynomial and remainder bounds apply on this product of intervals. Use $12 (2^48 dot 3^7 dot 2^4)^2<2^130$ from the Poisson estimate in the uniform proof. Adding back the discarded mass gives
$ "TV"_n (mu,nu) <= 2^130 dot 2^13 R E + 2^46 D = (2^248 R + 2^46) D. $
Now $R<=1+sqrt((1+K) slash (1+2K epsilon))<=2 sqrt(n slash (1+n epsilon))$, giving @uniform.

= Comparing reports below the identification threshold <shorter>
For @boundary we need only recover the labelled moments through the observed degree. First we allow a fractional power of the error. For linearity we count how many independent monomials remain near half the first degree of disagreement.

== A bound for every size
Apply @box-test to integration against $mu-nu$ with $y=p$, $r=n$. Put $T=max_(abs(a)<=n) abs(M_a)<=1$ and suppose $T>0$. Take $u=1$ for $h<2^(m-b)$ and $u=n$ otherwise. To keep the maximum within degree $n$ even though higher moments are bounded only by one, take
$ R=3n+1, quad A=(2u+1)n-w(n+1)+1, quad tau=T R^(-A). $
Thus $A=2n-2$ for $u=1$ and $A=n^2-n$ for $u=n$. Write $B=A+2u+1$. Through degree $n$ we have $Phi(a)<=(2u+1)n$, so $W>=T^(n+1) R^(-n B)$. Above degree $n$, concavity gives $Phi(a)>=w(abs(a))>=w(n+1)$. Thus the weighted values there are at most
$ T^(n+1) R^(-(n+1)A-w(n+1))=T^(n+1) R^(-n B-1). $

For the maximiser $g$ we therefore have $1<=abs(g)<=n$. As in @approx its box size is at most $2h+1$, so either the active slots are visible or a tie can be read. Hence $abs(M_g)<=3D slash 2$. Since $W<=T R^(-B) abs(M_g)$, this gives $T^n<=R^((n-1)B) 3D slash 2$. Now $"TV"_n<=m^n T slash 2$, also when $T=0$. This proves Part 1 of @boundary and both improvements.

== The middle degree

Use @linear for $n<d(m,b)$ and @approx for $n>=2h$. In the remaining range $d(m,b)<=n<2h$ we have $h>=2$. If $m-b=1$ this forces $(m,b,h,n)=(3,2,2,3)$, settled in @three-slots. Suppose the linear bound fails for pooling with $m-b>=2$. Divide the differences of laws in a violating sequence by their labelled distances at size $n$, obtaining functionals $L_j$ in the $m$ ambient coordinates. Their moments through degree $n$ are bounded by subsampling and the multinomial formula. Take a subsequential limit $Lambda$ in these degrees. The same formula makes it nonzero. By @reports it vanishes on polynomials of degree at most $n$ outside any one block. Also $Lambda((sum p_i-1) f)=0$ for $deg f<n$.

Let $k$ be the first nonzero degree. Then $k>=3$ since any two slots are visible together.

*Which squares are observed?* Put $D=floor(n slash 2)<=h-1$. Pad the first support to $h$ distinct points. Let $E_j$ consist of polynomials through degree $D$ vanishing there. Take a subsequence on which their orthogonal projections in a fixed coefficient basis converge. The limiting projection has image $E$ of codimension at most $h$. Its elements are limits of polynomials from $E_j$. For $f,g in E$ and $2D+deg q<=n$, passage to the limit in @cs gives
$ Lambda(f^2)<=0, quad
  abs(Lambda(f g q))^2 <= max_Delta abs(q)^2 dot Lambda(f^2) Lambda(g^2). $
For $0<=s<=D$ let $A_s$ consist of the degree $s$ parts of elements of $E$ of degree at most $s$. Their codimensions $c_s$ in the spaces of homogeneous forms sum to at most $h$ by the degree filtration.

*If some $c_s=0$,* we can lift every degree $D$ monomial to a polynomial in $E_j$ with exactly that leading part and bounded lower coefficients for large $j$. To see this, take each monomial of degree between $D$ and $h-1$. Replace a degree $s$ factor by an element of $E$ with that leading part, then by its approximants in $E_j$. The product vanishes on the points and its coefficients of degrees $>=h$ tend to zero. Reduce these terms below degree $h$ by the first division in @divide, changing lower coefficients by $o(1)$. The matrix of coefficients in degrees $D,dots,h-1$ tends to a triangular matrix with diagonal one. Invert it to obtain the asserted lifts.

Now $L_j$ stays bounded through degree $2n$. Use @divide with the lifts as divisors of degree $D$. The first two terms and squares of the divisors have degree at most $2D<=n$ and bounded coefficients. This suffices by @cs. Take a further limit through degree $2n$. Its moment matrix through degree $n$ has at most $h$ positive eigenvalues by continuity. Apply @box-test with $u=r=n$ and $tau$ small enough to select degree $k$. The positive index forces a tie giving $Lambda(P)!=0$, impossible since the sum inside the block is one minus the outside sum.

*If all $c_s>=1$,* each is at most $H=h-D$. Choose $g$ maximising $sum_i g_i^2$ among nonzero moments of degree $k$. No $b$ entries coincide. Otherwise the polynomial $P$ of @box-test has value $Lambda(p^g)!=0$ under $Lambda$, since every other split increases the sum of squares. Relabel in increasing order, so $g_i>=floor((i-1) slash (b-1))>=a_i$ with $a$ as in @middle-count.

Put $d=floor(k slash 2)$. Normally take $q=1$ and $g'=g$. Only for $k=n$ odd take $q=p_i$ and $g'=g-e_i$, choosing $i$ with $g_i>a_i$ since $abs(a)$ is even. In either case $d'=abs(g')-d$ is $d$ or $d+1$, with $d'<=D$. On forms of degrees $d,d'$ consider
$ B(f,g_0)=Lambda(q f g_0). $
Lift forms in $A_d,A_(d')$ to $E$. Lower terms disappear by minimality of $k$.
- For even $k$ the form is nonpositive on $A_d$, so it has at most $H$ positive eigenvalues.
- For odd $k$ the first lift has square of degree below $k$. Thus $B$ vanishes on $A_d times A_(d')$ by Cauchy–Schwarz and has rank at most $c_d+c_(d')<=2H$.

Take the $J$ monomials $p^v$ with $0<=v<=g'$ and $abs(v)=d$ as rows and their complements $p^(g'-v)$ as columns. In decreasing order of $g dot v$ this matrix is triangular with diagonal $Lambda(p^g)$. Indeed for distinct $v,w$ with $g dot v>=g dot w$ the squared norm of $g+v-w$ exceeds that of $g$. Thus the rank is at least $J$. For even $k$ the row and column sets coincide. Scaling the entries off the complementary pairs to zero preserves nonsingularity and symmetry in a common ordering, giving at least $floor(J slash 2)$ positive eigenvalues as in @quant[Appendix].

Now $J>=M$ from @middle-count. Add to each counted vector a fixed vector bounded by $g'-a$ of degree $d-abs(a) slash 2$. Since $a$ has an entry one, complementation pairs the counted vectors without fixed points. Thus $M$ is even, and $n>=2h+2-M$ gives $2H<=M-2$, impossible for either parity.

*The last two sizes.* For the original range $n>=2h-2$ we have $H=1$. If $k>=4$ then $g$ has at least three active slots. The matrix argument works for any deleted factor, so if deleting one take it from a largest entry. This leaves at least three active slots and degree at least four. Thus $g'$ contains $(1,1,2)$ or $(1,1,1,1)$ up to permutation and padding. Each has at least four subvectors of degree two, so $J>=4$ by the same addition argument. For $k=3<n$, $J>=3$ since $m-b>=2$, again contradicting the rank bound.

Finally if $k=n=3$, then $h=2$ and $A_1$ consists of forms vanishing on some nonzero direction $u$. For every linear $q$ the odd case above gives $Lambda(q f g_0)=0$ on $A_1 times A_1$. Thus $Lambda((p dot z)^3)=(u dot z)^2 (w dot z)$ for some $w!=0$. Indeed split $p dot z$ into $(u dot z)$ times a fixed form taking value one on $u$, plus a form in $A_1$, and expand. This polynomial vanishes for $z$ supported outside any block. Take a slot each where $u,w$ are nonzero. Both are visible together, yet neither linear factor vanishes identically on their coordinate span, a contradiction. This proves Part 2 of @boundary and the extension.

= Estimation at a common group size <transfer>
#proof(of: [@rates, @unknown and @higher-rates])[
  *Inverse bounds.* Part numbers refer to @rates. Subsample $d=2h-1$ trials in Part 1 and $d=2h$ in Part 2. For pooling, subsample the visible counts and the pooled total jointly. For unordered counts first assign the missing labels uniformly, then forget them again after subsampling. Thus $"TV"_(d,B)<="TV"_(n,B)$. Applying @approx at $d$ gives $"TV"_d (mu,nu)<=C epsilon$. By @reports the integral against $mu-nu$ of each monomial through degree $d$ has magnitude at most $C epsilon$. We give a one-dimensional proof of the labelled bounds of #cited("RL")[Theorem 5.1 with blocks of size 1], including the $W_d^d$ bound of #cited("WMN")[Example 5.6, (55)] in Part 1. For the choice of a line and the lifting of couplings on finite supports see Doss et al. #cited("DWYZ")[preprint, proof of Lemma 3.1].

  Let $S$ be the union of the two supports in Part 1 and the support of $mu$ in Part 2. For any such set of at most $2h$ points there is a linear map $v(p)=v dot p$ with $v in [1 slash 4,3 slash 4]^m$ such that
  $ abs(v(p)-v(q))>=c norm(p-q)_infinity quad (p,q in S). $
  For uniform $v$ each distinct pair fails with probability at most $4c$ by conditioning on all but a largest coordinate of its difference. Take a union bound. A fixed fine grid suffices by rounding and halving $c$.

  Wu and Yang #cited("WY")[preprint, second proof of Proposition 10, (52)–(54)] use the following sign argument for two finite supports. It works here in both parts. Write $G$ for the difference of the distribution functions of the two image laws. It changes sign at most $d-1$ times. In Part 1 there are at most $2h-1$ intervals between successive atoms. In Part 2 an upward change requires an atom of the first law. There are at most $h$ such changes and at most $h-1$ downward changes, one between each pair of successive atoms at most. Take $q$ to be the product of the factors $x-a$ for one $a$ at each sign change, with overall sign chosen so $q G>=0$. Its primitive vanishing at zero has degree at most $d$ and uniformly bounded coefficients.

  Match equal quantiles $X,Y$ of the two image laws. Exactly $abs(G(x))$ mass crosses each cut $x$ in one direction, giving $W_1=integral abs(G)$ since every coupling must move at least this much. By integration by parts and the moment bounds,
  $ EE integral_(min(X,Y))^(max(X,Y)) abs(q(x)) dif x
       = integral_0^1 q G <= C epsilon. $
  On an interval of length $a>0$, removing a radius $a slash (4d)$ about each root leaves length at least $a slash 2$ with $abs(q)>=(a slash (4d))^(d-1)$. Thus $EE abs(X-Y)^d<=C epsilon$. This scalar bound needs only the two support conditions in their respective cases and moment errors through $d$.

  In Part 1 lift through $v$ on $S$. In Part 2 first move $nu$ to nearest points of $S$. In the maximum norm,
  $ integral "dist"(p,S)^d dif nu <= integral product_(u in S) norm(p-u)_2^2 dif nu <= C epsilon, $
  since $2 abs(S)<=d$ and the polynomial vanishes on $mu$. The move costs at most $m$ times as much in $W_d$ after projection. Apply the triangle inequality there, lift on $S$ and undo the move. This proves @transport-moment in both parts.

  *Sharpness.* We record a bound uniform in $n$ for later use. On the types
  $ p^x=(1 slash 2+r x slash 2,1 slash 2-r x slash 2,0,dots,0), quad x in [-1,1], $
  take $0<r<=1$ and let $sigma$ be the difference of two finitely supported laws of $x$. Suppose its absolute weights sum to $a$ and its moments below degree $d$ vanish. Relative to the labelled observations at $x=0$, the density $Lambda_x$ of $n$ trials satisfies $EE_0 Lambda_x Lambda_y=(1+r^2 x y)^n$ by independence. Thus for $n r^2<=1$,
  $ EE_0 (integral Lambda_x dif sigma(x))^2
    = sum_(j=d)^n binom(n,j) r^(2j) (integral x^j dif sigma(x))^2
    <= e a^2 (n r^2)^d. $
  If one law gives $x=0$ mass bounded below, the sum of the densities is bounded below too. Dividing their squared difference by the squared sum of their square roots shows that the squared Hellinger distance $H^2(P,Q)=sum_z (sqrt(P(z))-sqrt(Q(z)))^2$ is at most $C a^2 (n r^2)^d$.

  Take $d+1$ fixed distinct nodes including zero and the Lagrange weights from @main. The two mixtures have the required support sizes and distance $c_1 r>0$. Total variation is at most $H$ by Cauchy–Schwarz and cannot increase on dropping labels. Thus $r=c_2 n^(-1 slash 2) epsilon^(1 slash d)$ with $c_2$ small gives report error at most $epsilon$ for $0<epsilon<=1$ and $n>=1$, excluding every larger exponent. Below the respective thresholds @main even gives exact agreement.

  *Sampling lower bounds.* For $M$ groups keep all labels. Squared Hellinger distances add as upper bounds for independent products, since $1-H^2 slash 2$ multiplies. With $d=2h-1$ and $r=c_2 n^(-1 slash 2) M^(-1 slash (2d))$ the product laws above have total variation at most $1 slash 2$ for small $c_2$. Le Cam’s two-point argument gives expected error at least $c_1 r slash 4$ for one mixture by integrating the triangle inequality against the common part of the two data laws.

  For $h>=2$ change the weights on two fixed distinct sites from equal to $1 slash 2 plus.minus c slash sqrt(M)$. Even revealing the sampled sites gives squared Hellinger distance $O(c^2 slash M)$ per group by substitution, while $W_s$ equals the site separation times $(c slash sqrt(M))^(1 slash s)$. Take $c$ small and apply the same argument. With $M=N binom(m,b)$ the first pair gives the lower bound of Part 4 for every $s>=1$ since $W_s>=W_1$. For $h>=2$ and $s>d$ the second gives the sharper rate.

  *One fit for each order.* Use the minimisers defining the rule in @choose. Compactness ensures existence, and the empirical frequency tables take finitely many values, so a choice for each table suffices. Let $eta$ be the largest empirical total variation error over blocks. For any event in a block the empirical probability exceeds the true one by at least $t$ with probability at most $exp(-2N t^2)$. Indeed the log moment generating function of a centred Bernoulli variable has second derivative at most $1 slash 4$, the variance under a change of weights. Use parameter $4t$ in the exponential bound for the sum. Total variation is the largest one-sided difference over events. A union bound over at most $L dot 2^K$ events gives $PP(eta>t_N)<=1 slash N$. Integrating the tail gives $EE eta=O_(m,b,n) (N^(-1 slash 2))$.

  If the truth has at most $h$ types, the fit at $h$ has residual at most $eta$ and report distances from the truth at most $2 eta$. Apply @transport-moment and Jensen’s inequality with exponent $1 slash max(s,2h-1)$. For one type use $W_s=W_1$ between point masses. This gives Part 4 and all known-order upper rates.

  *Unknown order.* On $eta<=t_N$ we select $k<=h$. If $k=h$, the residual is at most $eta$, giving the same contribution as for known $h$. If $k<h$ then $n>=2k$ and the report distances are at most $2t_N$. Apply @transport-moment with the _fit_ as the mixture of $k$ types and the truth as its arbitrary competitor. Thus
  $ W_s (hat(mu),mu)<=C t_N^(1 slash max(s,2k)). $
  For $s<d$ we have $max(s,2k)<d$, leaving room for the logarithm. For $s>=d$ this gives the second rate. On the exceptional event the diameter bound costs at most $1 slash N$. In particular $s=1$ gives @unknown since there are only finitely many $h<=H$.

  *Cost of adaptation.* For $h>=2$, $s>=d$ and $N>=2$ fix distinct interior types $a,b'$ and compare $mu=delta_a$ to $nu=(1-u)delta_a+u delta_(b')$ with $u=c sqrt(log(N) slash N)$. The distance is $D=u^(1 slash s) norm(a-b')_infinity$. By hypothesis the event $W_s (hat(mu),mu)>=D slash 2$ has probability at most $C slash (D sqrt(N))$ under $mu$. For each block the likelihood ratio under $mu$ for one group has the form $1+u Z$ with $Z$ bounded and centred, since $n$ is fixed and $a$ interior. Thus the joint second moment is at most $exp(C' N u^2)$. By Cauchy–Schwarz the event has probability at most
  $ (C N^(C' c^2) slash (D sqrt(N)))^(1 slash 2) $
  under $nu$. This tends to zero if $C' c^2<1 slash 2-1 slash (2s)$, possible since $s>1$. On the complement the error at $nu$ is at least $D slash 2$.
]

*Growing group size.* We now prove @variable-risk, including its extension in @covering. Pool the named block in every report. For each block first estimate the joint law of the outside probabilities. We then have to match coordinates across blocks. Even perfect estimates of individual coordinates need not say how they go together.

Both steps use products of two short lists at a time, following the use of marginal supports by Doss et al. #cited("DWYZ")[preprint, §3.2, p. 12]. Within a block we distinguish the points of the product by a new projection on a line. Between blocks we use the counting lemmas to control fitted weights on the product. The line fit itself must work for arbitrarily long groups. We use batches to magnify small differences as in #cited("RL")[Appendix C], here estimating the distribution function one cut at a time.

== Estimating one distribution function <local-fit>

Let $x in [0,1]$ be a linear combination of the outside probabilities with coefficients in $[0,1]$, zero on the block. Its law $alpha$ has at most $h$ atoms. Use $N$ groups of $n>=2h-1$ trials. Independent conversion of each symbol to a success with its assigned probability gives Bernoulli trials. We average all such randomisations given the observed counts. Write $x_i$ for the latent parameters and $z_i$ for the same linear combination of observed proportions, so $z_i$ averages independent variables in $[0,1]$ given the type.

*Measurements.* For a cut $y in [0,1]$ and candidate order $k=1,dots,floor((n+1) slash 2)$ put
$ J=min(n,2k), quad K=floor(n slash J), quad D=ceil(sqrt(K)), quad a=floor(K y). $
Let $g(l)$ be $(l-a+3D) slash (6D)$ clipped to $[0,1]$ and $f(x)=EE g("Bin"(K,x))$. This ramp magnifies distances near $y$. The mean $f$ increases and
#eq[$ abs(f(x)-f(y)) >= frac(1,16) min(1,sqrt(K) abs(x-y)). $] <cut-slope>
Indeed $f'(x)=K slash (6D)$ times the probability that $"Bin"(K-1,x)$ belongs to $[a-3D,a+3D)$. For $abs(x-y)<=1 slash sqrt(K)$ its mean is within $2D$ of $a$. Chebyshev gives probability at least $3 slash 4$. Integrate on this part of the interval.

In a uniformly random order, split a group into $J$ batches of $K$ trials, discarding any remainder. For $1<=j<=J$ take the product of the scores $g$ of the success counts in the first $j$ batches. By conditional independence this estimates the $j$-th moment of the law $gamma$ of $f(x)$. Average over conversions and orders given the counts. Let $eta_k$ be the largest error of the empirical means over $j,y$ at this $k$. Each group contribution decreases weakly with $y$ and lies in $[0,1]$. We claim
$ EE eta_k<=4J slash sqrt(N), quad PP(eta_k> EE eta_k+u)<=exp(-2N u^2). $
For fixed $j$ compare each contribution with an independent uniform random number per group shared across $y$. The resulting events are nested. Jensen and the sign bound in the proof of @count-risk for one coordinate give expected supremum error at most $4 slash sqrt(N)$. Sum over $j$. For the tail, reveal the groups successively. Each conditional mean increment of $eta_k$ has conditional range of length at most $1 slash N$ since changing one group costs at most this much. The log moment generating function argument of @unknown applies conditionally since even under reweighting a variable in a unit interval has variance at most $1 slash 4$. This proves both bounds and gives $EE eta_k^2<=C k^2 slash N$.

*Two linear programs.* We use the moment projection idea of #cited("WY")[preprint, Algorithm 2] with a discrete version of quadrature. For precedents on grid fitting see Wood #cited("Wood")[pp. 1709–1711] and Tian, Kong and Valiant #cited("TKV")[p. 5].

On the uniform grid on $[0,1]$ of mesh $1 slash (2n N)$ minimise the largest discrepancy from the empirical moments through $2k-1$ over all grid laws. Holding the resulting moments fixed, minimise the moment of order $2k$, even if it was not observed.

The second answer is supported on at most $k$ pairs of adjacent grid points, allowing singletons. Otherwise, greedily taking the leftmost remaining atom and removing it and its immediate right grid neighbour gives $k+1$ atoms with a grid point strictly between each consecutive pair. Interleave one such point per gap. On these $2k+1$ ordered points the Lagrange weights of @main annihilate lower moments, have moment one at order $2k$, and are positive exactly on the chosen atoms. Subtract a small positive multiple, contradicting minimality.

Move each pair to its left member, obtaining $beta$ with at most $k$ atoms. Rounding the truth to the grid and moving these pairs each cost at most $1 slash N$ per moment through $2k-1$. Thus
#eq[$ max_(1<=j<=2k-1) abs(integral z^j dif (gamma-beta))<=2 eta_k+2 slash N. $] <round-mom>

*Selection.* Put $L=ceil(log_2 (2N))$, $u=ceil(sqrt(N L)) slash N$, $R=ceil(3 sqrt(n L)) slash n$. Use the first $k$ whose $beta$ fits the empirical moments through $J$ within $40 k 4^k u$. Estimate the distribution function at $y$ by $beta([0,f(y)])$, or zero if no fit passes.

Except on an event of probability at most $C N^(-8)$ we have
$ eta_k<=12 k u quad (1<=k<=h), quad max_i abs(z_i-x_i)<=R $
by the preceding bounds and a union bound. Indeed the excess probabilities sum to at most $sum_(k=1)^h exp(-32 k^2 L)+2N exp(-18L)$. Work first on this good event. Order $h$ passes every cut. Indeed the order $2h$ error between $gamma$ and $beta$ is at most $4^h$ times the bound in @round-mom at $k=h$. The monic polynomial with roots at both supports, padded to degree $2h$ by zero roots, has coefficient sum in absolute value at most $4^h$. Thus the selected $k$ is at most $h$. For $k=h$ we retain @round-mom. For $k<h$ the moments through $2k$ differ by at most $C_h u$, since $J=2k$.

*Error at the cut.* Let $s>0$ be the distance of $y$ from the support of $alpha$, $delta=n^(-1 slash 2)$ and $v=min(1,s slash delta)$. The distance of $f(y)$ from the support of $gamma$ is at least $c_h v$ by @cut-slope since $K>=n slash (4h)$. The absolute error before clipping is bounded by one and by
#eq[$ C_h cases(
  (eta_h+1 slash N) v^(-(2h-1)) quad & k=h,
  u v^(-2k) quad & k<h.
) $] <cut-error>
Indeed any coupling of $gamma$ and $beta$ must move at least the absolute error across $f(y)$, each time by at least $c_h v$ since one endpoint lies in the support of $gamma$. Apply the scalar argument of @transport-moment. For $k=h$ use order $2h-1$ and @round-mom. For $k<h$ take $beta$ first and use order $2k$ with $gamma$ as its arbitrary competitor.

*Clipping and sorting.* Use the $n N$ cuts $y=j slash (n N)$, $0<=j<n N$. Clip each estimate to $[F_Z (y-R),F_Z (y+R)]$, where $F_Z$ is the empirical distribution function of the $z_i$. Sort the clipped estimates in increasing order and use them as the distribution function on the corresponding grid intervals, putting the remaining mass at one. Sorting cannot increase the sum of absolute errors against the increasing true values, by exchanging inversions. Integrating adds at most one mesh to the average grid error by monotonicity of the truth.

Writing $F_X$ for the empirical distribution function of $x_i$, on the good event the clipping interval contains $F_X (y)$ and reduces to it for $s>2R$. Thus we pay at most $abs(F_X (y)-F_alpha (y))$ plus the error before clipping for $s<=2R$ only. The unconditional expectation of the first term is at most $1 slash sqrt(N)$, zero for $h=1$.

For $p>1$, the grid average on $s<=2R$ of $min(1,A v^(-p))$, taken as one at $s=0$, is at most
$ C_(h,p) (delta A^(1 slash p)+ R A +1 slash (n N)). $
Indeed sum around each atom, comparing the decreasing function with its integral and splitting at $delta A^(1 slash p)$. For $h>=2$ apply this to @cut-error with $p=2h-1$ and $2h-2$. Jensen gives the desired contribution $C_h delta N^(-1 slash (4h-2))$. Here $u^(1 slash (2h-2))<=C_h N^(-1 slash (4h-2))$ absorbs the logarithm, and $R u<=C delta log(2N) slash sqrt(N)$ is within the same order. The exceptional event costs at most its probability.

For $h=1$ the estimate before clipping and the true value are both zero or one on the good event. Square @cut-error and use $p=2$ and $EE eta_1^2<=C slash N$. This costs $C delta slash sqrt(N)$. Even on the exceptional event, clipping and sorting put all mass within $R+max_i abs(z_i-x_i)+1 slash (n N)$ of the one parameter. Cauchy–Schwarz and $EE max_i abs(z_i-x_i)^2<=N slash n$ suffice. This proves the balanced scalar rates in @variable-risk.

== Combining short lists <short-lists>

Use a cap $H>=h$ on list size. Constants in the next three arguments may depend on $H$.

*Compression.* Given a finite law on points $a_i$ with masses $w_i$, reduce it to at most $H$ of those points. This can be done so its distance from any law on at most $H$ points increases by a factor of at most $1+4(H+1)$.

#block(width: 100%, breakable: false)[
  Use the usual fractional facility assignment for the $H$-median problem #cited("Yng")[p. 86, Figure 1 and discussion]. Minimise $sum_i w_i d_i$ where
  $ d_i=sum_j z_(i j) norm(a_i-a_j)_infinity,
    quad 0<=z_(i j)<=y_j, quad sum_j z_(i j)=1, quad sum_j y_j<=H. $
]
For any comparison law at distance $e$ on at most $H$ points, opening the nearest sites to its atoms gives cost at most $2e$. The ball about $a_i$ of radius $(H+1)d_i$ contains $y$-mass strictly greater than $H slash (H+1)$ by the mean bound, including for $d_i=0$. Take disjoint balls greedily in increasing radius. There are at most $H$ since their total $y$-mass is at most $H$. Move rejected centres to the centre of an earlier intersecting ball, a distance at most $2(H+1)d_i$. This proves the claim.

*Choosing a line.* For $q>=2$ listed distinct vectors in a cube there is a computable linear map $v$ with nonnegative coefficients of sum at most one such that
$ abs(v(x)-v(y))>=frac(1,2q^3) norm(x-y)_infinity $
on the list. Use Bang’s sign argument as in Verreault #cited("Ver")[Lemma 2.5]. Keep one largest coordinate in absolute value of each of the $D=binom(q,2)$ pair differences, giving $d<=D$ coordinates. On these let $u_i$ be each difference divided by its maximum norm and put $b_i=u_i slash norm(u_i)_2^2$. With any initial signs form
$ w=sum_(i=1)^D (abs(b_i)+epsilon_i b_i), $
with coordinatewise absolute values. While $abs(w dot u_i)<1 slash 2$ flip that sign. The squared Euclidean norm increases by $4(1-epsilon_i w dot u_i) slash norm(u_i)_2^2>2 slash d$ and is at most $4D^2$ since $norm(b_i)_2<=1$. After at most $2d D^2$ flips use $w slash norm(w)_1$ on these coordinates and zero elsewhere. Indeed $w>=0$ and $2 norm(w)_1<=4 D sqrt(d)<=2 q^3$.

*One outside law.* For a block $B$ put $T$ equal to its outside slots. Estimate the law of the entries on $T$ by a balanced binary tree on those coordinates. Give each level a fresh equal share of the groups for $B$, discarding remainders. At the leaves apply @local-fit to individual coordinates and compress.

At each internal node form the Cartesian product $G$ of the two child lists, of size at most $H^2$. Moving the true law on this node to nearest points of $G$ costs at most the sum $e$ of the two child errors. Indeed the distance to each child list is bounded in expectation by its transport error. If $G$ has one point use it. Otherwise choose the line just described for $G$ and use @local-fit on the new groups for that line. Conditional on the child lists its expected error has the same scalar bound, since these groups are fresh.

Send the scalar estimate to nearest points of $v(G)$ and lift to $G$. If the scalar error is $a$, the scalar distance after nearest assignment to the image of the moved truth is at most $2(a+e)$ by the triangle inequality and nearest assignment. Lifting costs a factor at most $2 H^6$. Compress again. The new error is at most $C_H (a+e)$. Thus a logarithmic number of levels gives the rates of @variable-risk on each outside law, with a factor at most polynomial in $m$ for fixed $H$. If there are fewer groups than levels, use a single type from the mean proportions. For $h=1$ this has expected error at most $m slash sqrt(n N)$. For larger $h$ the diameter bound suffices in this case.

== From outside laws to all coordinates <join-lists>
We now compare the type laws directly, retaining the constant sum that the change of variables in @uniform can lose. The sign restriction in @count lets the fit use more sites than the truth. For the general comparison see Koide #cited("Koi")[Theorem 2.1 and Corollary 3.2] and @previous.

#block(width: 100%, breakable: false)[
#lemma[
  Let $mu,nu$ be laws on at most $s$ points between them and let $w$ be the largest $W_1$ distance between corresponding coordinate projections. Use the maximum norm throughout.
  + On the simplex, project onto all outside sets. If $mu$ has fewer than $F(m,b) slash 2$ atoms, or $s<F(m,b)$, then
    $ W_1 (mu,nu)<=6m s^2 s! 2^s w. $
  + On any subset of the free coordinates in @covering, project onto its intersections with the given outside sets. If $mu$ has fewer than $2^r$ atoms, then
    $ W_1 (mu,nu)<=3s^2 2^s w. $
    No constraint on the sum is needed here.
] <finite-transfer>
]
#proof[
  Take a minimum spanning tree of the combined support. On deleting an edge of length $l$, the two sides are separated by at least $l$. We bound the mass that must cross this cut by turning near coincidences into exact ones.

  In each coordinate merge values linked by gaps at most $a$, moving them to a representative by at most $s a$. In Part 2 take $a=l slash (3s)$. In Part 1 take $a=l slash (6m s s!)$. Restore the coordinate sums to one using a variable per merged class in each coordinate. This system has at most $s$ rows of zeros and ones with residuals at most $m s a$. It is consistent by setting every variable to $1 slash m$. Choose independent rows and a square nonsingular minor of their rank $k$, and correct only those columns. Its absolute determinant is at least one and its absolute cofactors at most $min((k-1)!,m^((k-1) slash 2))$ by expansion and by the product of row norms. Thus a further move of at most $s! m s a$ suffices. Nonnegativity after correction is unnecessary. In both parts no point moves by more than $l slash 3$.

  Combine signed masses at coincident points and delete zeros. For each projection, the absolute signed mass in every corrected fibre is at most $w slash a$. Indeed lift an optimal coupling of the original projections to a coupling on the original points by splitting each atom in the proportions in its fibre. At most $w slash a$ mass travels more than $a$ in projection, and the rest stays within corrected fibres.

  While points remain, some fibre has only one sign. Otherwise in Part 1 the support is paired and the positive points meet every fibre, contradicting @count. In Part 2 every projection on $r$ coordinates is available by restriction and its fibres would also have both signs, contradicting the slicing argument of @star. If there are fewer than $r$ coordinates, one projection already sees them all.

  Remove a point of a fibre of one sign. Its absolute mass is at most the largest absolute fibre sum, so this bound at most doubles at each removal. Thus the initial total absolute mass after combining is at most $2^s w slash a$. This bounds the cut imbalance since opposite sides did not merge. Moving mass on the tree by eliminating leaves carries just the absolute cut imbalance on each edge. Summing length times imbalance over at most $s-1$ edges proves both bounds. The cofactor estimate even allows $s!$ throughout Part 1 to be replaced by $min(s!,s m^((s-1) slash 2))$.
]

*Joining.* Let $H>=h$ bound the size of each outside estimate and $e_*$ be the largest of their $W_1$ errors. Recall $t=m-b$. With all blocks and $2t>=m-1$, two outside sets cover the $m-1$ free coordinates. Otherwise we join shorter lists recursively. The distinction matters because only a full vector lets us use the constant sum in Part 1 of @finite-transfer.

In both cases fit weights on at most $H^2$ candidate sites by minimising the largest projected $W_1$ distance to the corresponding outside estimates. The linear program uses one coupling per projection with common unknown weights. If moving the truth to nearest sites costs at most $e$, those weights give residual at most $e+e_*$. Thus each projected error of the fit against the truth is at most $e+2e_*$. Apply @finite-transfer with $s=H+H^2$, then compress to $H$ sites as in @short-lists. The atom bound in either part applies to the truth.

*Two outside sets.* Restrict their estimates to disjoint parts covering the free coordinates. As in @short-lists the product of the lists approximates the free coordinates at cost at most $2e_*$. Append the missing coordinate by subtraction, which costs a factor at most $m$, then move to a nearest simplex point, costing at most two by the triangle inequality. Use the fitting step with $e=4m e_*$ and all outside sets. Part 1 applies throughout $2h<F(m,b)$, including $h>=2^t$ where no uniform comparison of pooled count laws is possible.

*Recursive joins.* For all blocks with $2t<m-1$ we have $2b>=m+2$, so $F(m,b) slash 2=2^t$. Keep just the blocks through slot $1$ and take $r=t$ in @covering. For a list as in @covering use its given $r$. In either case $h<2^r$, so Part 2 applies on every subset of the free coordinates.

Build a balanced binary tree on those coordinates. Each leaf uses any outside estimate seeing it. At each node take the product of the two child lists and use the fitting step on this subset, restricting the outside estimates to it. We can take $e$ equal to the sum of the child errors. Thus the maximum error grows from at most $e_*$ by a factor bounded in terms of $H$ per level. The logarithmic depth gives a bound polynomial in $m$ for fixed $H$. Append the missing coordinate and project to the simplex as above.

== Bit complexity and random blocks

#proof(of: [@variable-risk for both block systems])[
  With $N$ groups per proposed block take $H=min(N,floor((n+1) slash 2),F(m,b) slash 2-1)$, using $2^t-1$ as the last cap for @covering. If $h>N$ the diameter bound already suffices with a factor $sqrt(h)$. Otherwise the preceding arguments apply, with the expectation of $e_*$ bounded by the sum of the individual expectations. For fixed $m,b$ the cap stays bounded as $n,N$ vary.

  One shortcut is needed for binary input counts. If $n>=N^2$, for each block simply take the empirical law of its outside proportion vectors, replacing this by a single atom at their average if their diameter is at most $2 ceil(sqrt(n N)) slash n$. Before replacement, sampling the latent types costs at most $C_h slash sqrt(N)$ by their empirical frequencies and observing the proportions costs at most $m slash sqrt(n)$. Replacement costs at most $4 slash sqrt(N)$. With one type, failure to replace has probability at most $2m N exp(-2N)$ by the coordinate tail bound. The expected squared error before replacement is at most $m slash n$ by Jensen, and the average itself has mean error at most $m slash sqrt(n N)$. Cauchy–Schwarz therefore gives the required one-type rate. Compress and join as before.

  In the remaining case $n<N^2$, all grids, lists and numbers of programs have polynomial size. For coefficients $v_i$ and observed counts $c_i$, the number of converted successes has generating polynomial $product_i (1-v_i+v_i z)^(c_i)$. Given $l$ successes, the conditional mean of a product of $j$ batch scores in a uniform ordering is
  $ frac([z^l] (1+z)^(n-j K) (sum_(a=0)^K binom(K,a) g(a) z^a)^j, binom(n,l)). $
  Weight by the success probabilities and sum over $l$. Polynomial multiplication computes these scores exactly. For instance, a common denominator for the success probabilities is the product of the denominators of $v_i$ raised to the respective $c_i$, of bit length at most $O(n)$ times the largest coefficient bit length. The integer binomials, powers of $6D$ and sums over $l$ also use polynomially many bits. Grid coordinates have polynomial bit length. Each line uses only products of lists of original coordinate values. Recompute its coefficients from the signed sum, so their rational bit lengths stay polynomial as well. The explicit inequalities give a separation oracle, so rational linear programming finds optimal vertices in polynomial time #cited("ODW")[Theorem 9.9]. Use deterministic tie breaking throughout. The two moment programs, sorting and compression have polynomial bit costs. Across levels only sites are needed from child fits, never their masses. Every joining program uses the original outside estimates for its target masses. Hence repeated fitting does not iterate a bit length bound on the weights.

  *Random blocks.* If every proposed block occurs, apply the balanced procedure with the smallest block count, retaining the first groups of each name. Conditional on the names these are independent samples of the required laws. Except with probability $C exp(-c N)$ the smallest count exceeds a fixed positive multiple of the total $N$. On the remaining event with all names present the one-type conditional bound is still at most $C slash sqrt(n)$.

  If a name is missing, return a single type regardless of the truth. For each slot seen outside some block, average its proportions over those appearances. Infer one missing slot by subtraction and take a nearest point of $Delta$ if necessary. With two or more missing slots return the centre of the simplex. To test for a missing name, compare the number of distinct names seen with the proposed number. With all blocks this is $binom(m,b)$. For an explicit list of distinct blocks in @covering stop reading once it exceeds $N$ names, when a missing name is certain.

  For $h>=2$ the diameter bound suffices on the exceptional event. For $h=1$ a slot seen outside $J>0$ times has conditional error at most $1 slash sqrt(n J)$ in expectation. Subtraction and projection cost at most twice the sum of these errors. For each slot that can appear outside, $J$ is binomial with a fixed positive success probability. Splitting at half its mean gives
  $ EE [bold(1)_(J>0) slash sqrt(max(1,J))]<=C slash sqrt(N). $
  Under @covering we apply this only to the free slots. The chance of two or more missing slots in either system is at most $binom(m,2) rho^N$. Conversely two pure types on a pair attaining $rho$ have distance one and identical reports whenever all blocks contain that pair. This event gives a lower bound $rho^N slash 2$ on one expected error.

  *Remaining lower bounds.* Use the two sampling pairs in the proof of @rates with $M$ the actual total group count. With all labels kept the Lagrange pair costs order $n^(-1 slash 2) M^(-1 slash (4h-2))$ and the weight perturbation costs order $M^(-1 slash 2)$ for $h>=2$.
]

= Group sizes under a trial budget <budget-proof>
We prove @variable-budget, including the extension in @covering. All lower bounds will allow the full labelled observations. For upper bounds we first estimate one outside law $alpha$, or the entire law with all labels kept. Each group requested is available independently with a fixed probability $p>0$. For random blocks we keep only groups with the intended name. For assigned blocks or full labels put $p=1$. Let $B$ denote the trial budget for this experiment. We charge every request. Constants can depend on $m,b,h,p$. Bounded budgets can always be handled by a fixed answer.

== Finding locations with few distinct lengths <pilot>
We adapt the multiscale search in #cited("RL")[Appendix D]. An error in locating a rare type costs only its weight times the error. This lets us skip most levels. For $J>=1$ put
$ epsilon=2^(-J), quad s_l=2^l epsilon, quad M_l=2^(ceil(3l slash 2)). $
Use levels $0,1$, then repeatedly go from $l>=1$ to $l'=min(J,ceil(5l slash 4))$ until reaching $J$. At each visited level request $M_l$ groups of length $s_l^(-2)$. The cost is at most $8 dot 4^J$ since $sum_l M_l 4^(-l)<=2 sum_(l>=0) 2^(-l slash 2)<8$. Choose the largest $J$ with $32 dot 4^J<=B$, so $4^J asymp B$ and the cost is at most a quarter of $B$. This takes $O(log log B)$ distinct lengths.

For an integer $lambda>=1$, process the available proportion vectors $z_i$ by increasing level, in fixed order within each level. With #box[$A_l (lambda)=4 s_l (ceil(sqrt(l+1))+lambda)$], keep a vector at level $l$ if its distance from all earlier retained vectors exceeds $2 A_l (lambda)$.
If none were available use the origin. Write $P_lambda$ for this list, $q_lambda$ for its size and $eta_lambda$ for the cost of moving $alpha$ to nearest sites of $P_lambda$.

There are random variables $Z,U$ on the same sample such that
#eq[$ q_lambda<=h+Z, quad PP(q_lambda>h)<=C exp(-32 lambda^2), quad eta_lambda<=lambda U, $] <pilot-bounds>
where $Z$ has bounded moments of every fixed order and $EE U^2<=C epsilon^2$. The first and third bounds hold simultaneously for all $lambda$ and the probability bound holds for each fixed $lambda$.

Indeed a vector differs from its latent site by more than $A_l (lambda)$ with probability at most $2m exp(-32(l+1+lambda^2))$ by the coordinate tails. At most one nonexceptional vector per site can be retained. The sum of exception probabilities over all requests is at most $C exp(-32 lambda^2)$. Take $Z$ to count exceptions at $lambda=1$. Independence bounds every factorial moment by the corresponding power of its mean.

For a site of weight $w$, charge $2 A_l (1)$ plus the observation error at its first available appearance, or one if absent. Let $U$ sum these charges weighted by the site masses. Even if a first appearance is rejected it lies within $2 A_l (lambda)$ of a retained vector. Since $A_l (lambda)<=lambda A_l (1)$ this proves the pointwise cost bound. Conditional on all identities and availabilities, the second moment of the charge at level $l$ is at most $C s_l^2 (l+1)$ by the slot variances. At the successor $l'$ of $l>=1$, the probability of reaching it without seeing the site, times $w^2$, is at most $w^2 exp(-p w M_l)<=4 slash (p M_l)^2<=C 2^(-3l)$. Thus the contribution to the squared weighted charge is at most $C epsilon^2 2^(-l slash 2)(l+1)$ since $l'<=5l slash 4+1$. Levels zero and one cost $O(epsilon^2)$ directly. Absence costs at most $C 2^(-3J)$ by the same probability bound. Sum the series and use Cauchy–Schwarz over at most $h$ sites.

For a cap $k>=1$, let $lambda_k$ be the first positive integer with $q_(lambda_k)<=k$, using the same sample throughout. The search ends by $1 slash epsilon$. When $k>=h$, $PP(lambda_k>j)<=C exp(-32 j^2)$ for integers $j>=1$, since the test at $j$ must have failed. No monotonicity of the list size is needed. Thus $lambda_k$ has bounded moments of all fixed orders. For $P=P_(lambda_k)$, $q=abs(P)$ and $eta=eta_(lambda_k)$, we obtain whenever $k>=h$ and $a>=0$ is a fixed integer
#eq[$ EE q^a<=C_a, quad EE (q^a eta)<=EE ((h+Z)^a lambda_k U)<=C_a epsilon $] <pilot-adapt>
by Cauchy–Schwarz, using the moments of $Z,lambda_k$ to bound the second moment of their product in this expression.

== Estimating the weights
*One or two sites.* Use $floor(B slash 4)$ fresh singleton groups to estimate the mean of $alpha$ by their average $z$, set to zero for an empty sample. Its mean error is at most $C slash sqrt(B)$ by conditioning on the binomial number available, splitting at half its expectation and using the slot variances above that count. Fit weights on $P_(lambda_2)$ by minimising the maximum norm distance from the fitted mean to $z$. For two laws on the same one or two points, $W_1$ equals the distance between their means. Moving the truth to the list gives feasible weights and changes its mean by at most $eta_(lambda_2)$. Hence the fit $G$ satisfies
$ W_1 (G,alpha)<=3 eta_(lambda_2)+2 norm(z-integral x dif alpha(x))_infinity. $
If $h<=2$, @pilot-adapt gives expected error $O(epsilon)$. Thus even the preassigned design for two types needs only $O(log log B)$ lengths. For one known type use just singletons.

*More sites.* For general $h$ take $L=ceil(log_2 (2B))$ and the cap $k=1+ceil(log_2 L)$. Since $h$ is fixed, $k>=h$ for all sufficiently large $B$. Use the list $P=P_(lambda_k)$ in @pilot-adapt and denote the truth moved to it by $alpha'$. For $q=1$ use the single site. Otherwise we measure cumulative weights across the gaps between sites on a line.

Choose the line $v$ of @short-lists separating $P$. Sort $v(P)$ and write its adjacent gaps as $[a_i,b_i]$ of lengths $d_i$. A fresh group with latent vector $y$ gives binary observations with success probability $x=v(y)$. As in @local-fit, average over conversions conditional on the counts.

Resolving a gap of width $d_i$ calls for order $d_i^(-2)$ trials per group. Choose the least power of four $n_i>=128 q slash d_i^2$. We will skip gaps if this costs too much. For every gap let $g_i$ be zero to the left of the middle half, one to the right and linear in between. Use the score $g_i$ of the success fraction. Its mean is
$ f_i (x)= EE g_i ("Bin"(n_i,x) slash n_i). $
We have $0<=f'_i<=2 slash d_i$, $f_i (b_i)-f_i (a_i)>=3 slash 4$, and $f'_i<=1 slash (4q d_i)$ outside this gap. The middle assertion follows by Chebyshev at the endpoints, where the probability of a deviation of $d_i slash 4$ or more is at most $4 slash (n_i d_i^2)$. For the derivative take $Y$ binomial with $n_i-1$ trials and parameter $x$. Differentiate to get $n_i$ times the expected increase in $g_i$ from $Y slash n_i$ to $(Y+1) slash n_i$. Off the gap a nonzero increase requires $abs(Y-EE Y)>=n_i d_i slash 4-1>=n_i d_i slash 8$. Its probability is at most $16 slash (n_i d_i^2)$.

On $P$ fit weights by linear programming, minimising the largest absolute discrepancy between predictions and observed mean scores multiplied by the corresponding $d_i$. Ignore skipped gaps, taking an empty maximum as zero. Use zero as a score estimate if a requested batch supplied no groups. Write $beta$ for the fit. Let $E$ be the largest weighted sampling error at the truth, including the lengths of skipped gaps in the maximum.

#block(width: 100%, breakable: false)[
  By the derivative bound the feasible $alpha'$ has residual at most $E+2 eta$. Thus every measured gap satisfies
  $ d_i abs(integral f_i dif (v beta-v alpha'))<=2E+4 eta. $
  For skipped gaps this left side is at most $E$.
]

Let $c_j$ be the cumulative mass difference of $v beta$ and $v alpha'$ across gap $j$, and put $U_*=max_j d_j abs(c_j)$. By summation by parts the integral above equals
$ -sum_j c_j (f_i (b_j)-f_i (a_j)). $
For an index $i$ attaining $U_*$ the diagonal term after multiplication by $d_i$ has magnitude at least $3U_* slash 4$. Each other gap $j$ contributes at most $abs(c_j) d_j slash (4q)$ by the derivative bound, so together they cost at most $U_* slash 4$. Hence $U_*<=4 E+8 eta$. The line distance is at most $q U_*$. Lifting to $P$ and paying the initial move gives
#eq[$ W_1 (beta,alpha)<=C q^4 (E+eta). $] <weights-cost>

*Paying for the measurements.* For any score, $M$ fresh requests give mean absolute sampling error at most $C slash sqrt(M)$ conditional on the pilot, by the same binomial argument as for the singleton mean.

+ In two rounds give each gap $B slash (2q)$ trials in the second round. Skip if $n_i>B slash (2q)$, in which case $d_i<=C q slash sqrt(B)$. Otherwise take $floor(B slash (2q n_i))$ groups. Since $n_i<512 q slash d_i^2$, expected weighted error per gap is at most $C q slash sqrt(B)$.
+ With preassigned lengths, take the largest integer $K$ with $(K+1)4^K<=B slash 2$. Request $4^(K-j)$ fresh groups of length $4^j$ for $j=0,dots,K$ before sampling. Use the batch at $n_i$, reusing it for several scores if necessary. Skip if $n_i>4^K$, so $d_i<=C sqrt(q) 2^(-K)$. The expected weighted error per measured gap is at most $C d_i sqrt(n_i) 2^(-K)<=C sqrt(q) 2^(-K)$.

Put $tau=B^(-1 slash 2)$ in two rounds and $tau=2^(-K) asymp sqrt(log(2B) slash B)$ for preassigned lengths. Conditional on the pilot the expected value of $E$ is at most $C q^2 tau$ by summation. With @weights-cost and @pilot-adapt, the general fit thus has expected error at most $C tau$. Two rounds use at most $k-1$ more lengths and the preassigned design uses $O(log B)$ lengths.

*One preassigned rule for all orders.* Include both the singleton and the general measurements. Return $G$ if $lambda_2<=ceil(sqrt(L))$, and the general fit otherwise. For $h<=2$ the latter event costs at most its probability $C exp(-32 L)$, so the rate stays $O(epsilon)$. For $h>=3$ we use $G$ only where $eta_(lambda_2)<=ceil(sqrt(L)) U$. Its contribution is at most $C epsilon sqrt(L)$ by @pilot-bounds and the singleton mean bound. This is within the general rate. The same pilot suffices throughout.

*Combining blocks.* With $M$ proposed blocks reserve $B=floor(T slash M^2)$ per block. In a balanced design duplicate each request over all $M$ names, using only the intended one. With random names make each request once. This preserves the number of rounds, and $M$ is fixed for the risk and length bounds. On each block the pilot and weight fit control the outside law in $W_1$, so $EE e_*$ is at most the sum of the expected errors. Compress and join as in @short-lists and @join-lists with cap $H=min(T,F(m,b) slash 2-1)$, using $2^t-1$ in place of $F(m,b) slash 2-1$ under @covering. For fixed $h$, $H>=h$ for large $T$. Even when $h>=2^t$, the two outside sets and Part 1 of @finite-transfer therefore suffice. With all labels kept take $B=T$ and use the single fit directly.

If $M^2>T$ there is no need to generate the list. As in @transfer we can stop reading an explicit list once it is too long. For $M^2<=T$ the list and all requested groups, lengths, scores and linear programs have size polynomial in $m,T$. Use the rational arithmetic of @transfer and integer comparisons for the ceilings. The powers of four for a gap need only be tested up to the budget. This proves the upper bounds for variable lengths.

== Lower bounds for equal and preassigned lengths

With sequential choices and one type, the data can be simulated from $T$ labelled trials and independent randomisation. By @rates with $d=1$, $n=T$, $M=1$ the error is at least of order $T^(-1 slash 2)$. The probability of taking no groups must tend to zero for any vanishing risk, since on that event any two types give identical data.

For equal lengths and $h>=2$ put $d=2h-1$. The terms of @variable-risk balance at
$ n_* = T^((d-1) slash (2d-1)), quad tau=sqrt(n_* slash T)=T^(-d slash (4d-2)). $
Rounding $n_*$ to whole trials and taking as many groups as possible, evenly over blocks in the balanced design, gives error $O(tau)$ for large $T$. With full labels use the one outside law construction of @short-lists with all coordinates and $H=h$, projecting back to the simplex at the end. The same rate bounds apply.

Fix the random tape, including block draws. This fixes $n$ before the first report. Put $n=1$ if no group starts. Even if the stopping rule uses the reports, $floor(T slash n)$ independent labelled groups suffice to simulate the transcript. One of $n>=n_*$ and $n<n_*$ holds on tapes of probability at least half. In the first case the weight perturbation of @rates by $c tau$ gives squared Hellinger distance at most $C c^2$ over at most $T slash n_*$ groups. In the second, the Lagrange pair there with $r=c tau$ has $n r^2<=1$ for small $c$ and squared Hellinger distance at most
$ C (T slash n)(n r^2)^d <= C c^(2d) T n_*^(d-1) tau^(2d)=C c^(2d). $
Thus for small $c$ the same pair gives data laws with common mass at least $1 slash 2$ on each such tape and $1 slash 4$ overall. By @rates the worst risk is at least one eighth of the separation, of order $tau$.

*A scale that receives too few trials.* We use the three-type example of #cited("RL")[Appendix D, singleton blocks]. For arbitrary preassigned lengths $n_i$ with $sum_i n_i<=T$, let $h>=3$. Use $p^x$ from @rates with $x=-1,0,1$ and perturb equal weights by $a(1,-2,1)$, $0<a<=1 slash 12$. The laws have distance $a r$. Their moments in $x$ agree through degree one, so the density calculation there gives squared Hellinger distance at most $C a^2 (n_i r^2)^2$ when $n_i r^2<=1$. Revealing the latent type gives the bound $C a^2$ at every size.

Let $J=floor(log_2 (T) slash 4)$, $r_j=2^(-j)$ for $1<=j<=J$. For a list of lengths $(n_i)$ put
$ I_j=r_j^(-2) sum_i min(1,(n_i r_j^2)^2)
     =sum_i n_i 4^(-abs(j-log_4 n_i)). $
Take $r=r_j$ and $a=A sqrt(J slash T) slash r_j$, admissible for all sufficiently large $T$ at any fixed $A$ since $r_j>=T^(-1 slash 4)$. For a list $L$ the labelled product laws $P_(j,L),Q_(j,L)$ have squared Hellinger distance at most $C A^2 J I_j slash T$. Including the list gives squared distance
$ H_j^2=sum_L PP(L) H^2(P_(j,L),Q_(j,L)) $
since preassignment gives the same factor $sqrt(PP(L))$ in both square roots.

By two geometric sums, $sum_j I_j<=C T$. Thus some index has $EE I_j<=C T slash J$. With $A$ small the squared Hellinger distance is at most $1 slash 4$, giving the required risk lower bound of order $sqrt(log(2T) slash T)$ by @rates.

*The number of lengths.* Fix an integer $D>=1$. Call $j$ hit if a length lies in $[4^(j-D),4^(j+D)]$. A list with $N$ distinct lengths hits at most $(2D+1) N$ indices. Over missed indices each $n_i$ contributes at most $2 n_i 4^(-D) slash (1-1 slash 4)$ to the sum of $I_j$ by the two geometric tails. Bound the conditional squared distances by two on hits and by $C A^2 J I_j slash T$ on misses. Summing first for each list gives
$ frac(1,J) sum_j H_j^2<=frac(2(2D+1) EE N,J)+C A^2 4^(-D). $
Choose $A$ so $A sqrt(J slash T) slash 4$ exceeds the promised risk for large $T$, then $D$ so the last term is at most $1 slash 8$. If $EE N<=J slash (16(2D+1))$ some $H_j^2<=1 slash 4$, forcing risk at least $A sqrt(J slash T) slash 4$ by @rates. This contradiction proves the count bound under every fixed type since the list law is common to all.

== A cost even with sequential choices

Even with all labels, an experiment attaining the sequential rate over two-type laws must use many distinct lengths. We compare two rare components with different locations and weights but equal contributions to the mean. Let $epsilon=T^(-1 slash 2)$ and suppose the risk over two-type laws is at most $C_0 epsilon$.

#block(width: 100%, breakable: false)[
  Fix $A>16 C_0$. Use the types $p^x$ of @rates with
  $ r=2^u epsilon <=1, quad a=A 2^(-u)<=1 slash 2. $
  On $x$ compare
  $ P=(1-a) delta_0 + a delta_(1 slash 2), quad Q=(1-a slash 2) delta_0 + (a slash 2) delta_1. $
  Their means agree. Since the cumulative differences have magnitude $a slash 2$ on both half intervals, the corresponding laws of types have $W_1$ distance $a r slash 4=A epsilon slash 4$. Use the type $p^0$ as reference, independent of $u$.
]

Consider the interval of lengths
#eq[$ [T 2^(-5u slash 2), T 2^(-u slash 2)]. $] <window>
We show that for every sufficiently large $u$ with $2^u<=sqrt(T)$, the reference experiment must choose a length in @window with probability at least $c_A>0$.

Write $P_n,Q_n,R_n$ for the two group laws and the reference group law at length $n$. Below @window we have $n r^2<=2^(-u slash 2)$. For $j>=1$ the moments of $x$ of order $j$ under $P,Q$ are $a 2^(-j),a slash 2$. Thus the squared density differences relative to $R_n$, integrated as in @rates, are bounded by $(a slash 2)^2 sum_(j>=d)(n r^2)^j slash j! <= a^2 (n r^2)^d$, with $d=2$ between $P_n,Q_n$ and $d=1$ against $R_n$. Both densities are at least $1 slash 2$, so
$ chi^2 (P_n,Q_n) &<= 2 A^2 2^(-u slash 2) n slash T, \
  chi^2 (P_n,R_n), chi^2 (Q_n,R_n) &<= A^2 n slash T. $
Here $chi^2 (P,R)=EE_R [((dif P slash dif R)-1)^2]$.

Modify both experiments to use reference data in or above @window, keeping the policy unchanged. For any of the three ordered comparisons let $c$ be the coefficient of $n slash T$ above. The one-group bound now holds at every length. Fix the common random tape. At any history with $b'$ trials left let $V$ be one plus $chi^2$ for the remaining transcripts. We prove $V<=exp(c b' slash T)$ by induction on $b'$. Stopping gives $V=1$, in particular at $b'=0$. Otherwise the history and tape fix a common next length $n$. Write $p_z,q_z$ for the next group probabilities on their common support and $V_z$ for the value after $z$. Factoring the density gives
$ V=sum_z frac(p_z^2,q_z) V_z <= (1+chi^2(p,q)) exp(c (b'-n) slash T) <= exp(c b' slash T). $

At $b'=T$ average over the common tape, including it in the transcript. Since $"TV"(p,q)<=sqrt(chi^2(p,q)) slash 2$ and $exp(c)-1<=2c$ for $0<=c<=1$, the two modifications have total variation at most $A 2^(-u slash 4)$ for sufficiently large $u$. If the reference hits @window with probability $p_u$, either modification hits it with probability at most $exp(A^2 slash 2) sqrt(p_u)$ by Cauchy–Schwarz.

Couple each original experiment to its modification until a disagreement or a hit of @window. Below the interval use identical data. Above it, use identical data whenever the original draws the reference type. There are at most $2^(u slash 2)$ such long groups, each with conditional chance at most $a$ of a nonreference draw. By the triangle inequality the total variation between the original transcript laws is at most
$ A 2^(-u slash 4) + 2 exp(A^2 slash 2) sqrt(p_u) + 2 A 2^(-u slash 2). $
For large $u$ and $p_u<=exp(-A^2) slash 64$ this is at most $1 slash 2$. The two-point risk would then be at least $A epsilon slash 16>C_0 epsilon$. This proves the claim.

Start at a fixed sufficiently large $u$ and replace it by $6u$ repeatedly while $2^u<=sqrt(T)$. Each next interval ends at $T 2^(-3u)$, below the current one. This gives order $log log T$ disjoint intervals. The same reference law must hit each with probability bounded below. Summing these probabilities proves the lower bound.

#verification[
  #lean-intro

  *Checked in Lean.* #comparison("ChangingBlocks", public: true) contains @main, for laws that are arbitrary Borel probability measures and for any positive probabilities of the blocks. `lost_threshold` and `pooled_threshold` say, for lost labels and for pooled blocks, that groups of size $n$ tell two mixtures of at most $h$ types apart if and only if $2h<F(m,b)$ and $n>=2h-1$, and such a mixture apart from every other law if and only if $2h<F(m,b)$ and $n>=2h$. `invisible_pair` is Part 2, with one pair of mixtures that serves both kinds of report. @star is contained in `lost_threshold_through`, `pooled_threshold_through`, `invisible_pair`, `invisible_pair_through` and `bound_compare`. For lost labels the pair of `invisible_pair` serves, because the blocks through one slot are among all blocks. `paired_card` is @count, and `paired_card_through` is the count in the proof of Part 2 of @star. `bound_parts` says that the numbers in the definition of $F(m,b)$ are nearly equal parts of $m$ and that $F(m,b)$ is even.

  #comparison("ChangingBlocksSpan", public: true) proves @reports, @values-lemma and Part 1 of @floor. #comparison("ChangingBlocksGrowth", public: true) proves Part 2 of @floor. #comparison("ChangingBlocksRandom", public: true) proves @generic, and #comparison("ChangingBlocksHull", public: true) proves @hull. #comparison("ChangingBlocksError", public: true) proves @approx, @explicit and Part 1 of @boundary. #comparison("ChangingBlocksLinear", public: true) proves @linear, and #comparison("ChangingBlocksThree", public: true) proves @sharp-three.

  #comparison("ChangingBlocksReflections", public: true) proves both parts of @reflections, #comparison("ChangingBlocksAlgebra", public: true) proves @algebra and @ideal, and #comparison("ChangingBlocksNear", public: true) proves Part 2 of @boundary. #comparison("ChangingBlocksRates", public: true) proves the two exponents and their sharpness in Parts 1 to 3 of @rates. The exact agreements below the thresholds follow from @main. #comparison("ChangingBlocksSampling", public: true) proves Part 4 of @rates and @unknown.

  *Common group size.* For all blocks of size $b$, #comparison("ChangingBlocksRisk", public: true) proves the minimax rates in @variable-risk, including $rho^N$ for one type with random names. It gives one estimator for all admissible $h$ for each design and report. The proof uses the labelled estimator of #cited("RL")[Theorem 5.5] on each projection. For random names it uses the least block probability to set a sample size. The algorithm in @transfer[Appendix] uses the observed block frequencies instead.

  #comparison("ChangingBlocksTransfer", public: true) proves a version of Part 1 of @finite-transfer for $s<F(m,b)$ with factor #box[$3s(s-1)s! (m s)!$]. Its projections include the pooled total alongside the outside coordinates. Including this total increases each projected distance by at most a factor $m-b$, by subtraction from one. The Lean proof cuts at the largest gap. The proof here uses a minimum spanning tree.

  *Trial budgets.* For both assignments of the full block family, #comparison("ChangingBlocksBudget", public: true) gives the risk orders for deterministic preassigned lists of several lengths in @variable-budget. #comparison("ChangingBlocksBudgetEqual", public: true) gives the orders for a deterministic common length and group count. The optimisations allow dependence on $h$ and $T$. With all labels kept, `LostBudget` in #cited("RL")[Theorem 5.6] proves the corresponding rates. Its statements are counted there.

  *Remarks in the text.* #comparison("ChangingBlocksRemarks", public: true) proves that $F(m,2)=m!$, @values, the remark after the proof of @approx on blocks through one slot, the factor $2b+1$ used in @quant[Appendix], the least constant for one type and one trial in @constant, and the formulas for uniform blocks in @joint. #comparison("ChangingBlocksFour", public: true) proves the factor $10$ given after @explicit. #comparison("ChangingBlocksThrough", public: true) proves the extension of @generic to lost labels in blocks through one slot and the remark after @main on pairs from a connected set. Some other remarks have written arguments only.

  *Proved only on paper.* This includes the higher transport bound @transport-moment, @higher-rates with its adaptation cost, the sharper general factors in the paragraphs immediately after @explicit and @boundary, @small-critical, the extension using @middle-count, @uniform including the sharp growth for pooled pairs, @count-risk, the dependence on the visible fraction in @visible-factor and estimation by sorting in @visible-estimator. It also includes the line-selection bound in @short-lists, the algorithms and bit bounds in @transfer[Appendix] and @budget-proof[Appendix], the constant for outside coordinates alone and the one-sided support condition in Part 1 of @finite-transfer, all of Part 2 and the extension to covering lists in @covering. For @variable-budget the written proofs cover lower bounds allowing randomised designs, including a random common length. They also cover the sequential results, adaptation to $h$ and the counts of distinct lengths.

  *Differences.* For "only if" in Part 1 of @main the Lean proof takes its two mixtures from the Lean proof of #cited("RL")[Theorem 1.1] with all labels kept. They are built as here, from points on a line with the weights of Lagrange interpolation. The $j$-th part of $m$ is $(m+j) slash (b-1)$ rounded down, for $j=0,dots,b-2$. The two mixtures of `invisible_pair` are given as two lists of types, and equal weights are expressed by equal sums of the probabilities over the two lists. The Lean proof of @values-lemma takes the point $y$ that maximises a sum of powers of $b+1$ in place of the lexicographically largest profile. The proof of Part 1 of @star uses sums over the exchanges of slot $1$ with other slots in place of the group algebra. Of @reports the Lean proof of @main uses only the direction from reports to integrals. The Lean proof of @algebra uses induction on the degree. The written proofs of @algebra and @ideal use @box-test and do not require the real-spectrum hypothesis. The proof of Part 2 of @boundary uses an ultrafilter in place of subsequences and does not use @linear. The estimator for @unknown in Lean uses a power of $N$ as its tolerance.

  *Computed.* For @bounds, `constant_bounds.py` evaluates the original search examples in exact arithmetic. @witnesses gives separate witnesses with their own calculation. @typical uses `typical_pairs.py` in floating point. To reproduce the figures use seed $20261225$ for each $(h,n)$ and slots $1,2$ for the fixed block. The program `invisible_pairs.py` tests @values, the pairs of Part 2 of @main and those of @star with exact fractions. The program `count_decoder.py` implements the linear inverse and checks examples in exact arithmetic. Its tests also enumerate the vertices for @sharp-three. No proof depends on these programs. The short steps in @previous that connect our results with earlier ones are not in Lean, and no proof depends on them.

  #lean-checks(statements: 59, "ChangingBlocks", "ChangingBlocksSpan", "ChangingBlocksGrowth", "ChangingBlocksRandom", "ChangingBlocksHull", "ChangingBlocksError", "ChangingBlocksLinear", "ChangingBlocksThree", "ChangingBlocksReflections", "ChangingBlocksAlgebra", "ChangingBlocksNear", "ChangingBlocksRates", "ChangingBlocksTransfer", "ChangingBlocksSampling", "ChangingBlocksRisk", "ChangingBlocksBudgetEqual", "ChangingBlocksBudget", "ChangingBlocksRemarks", "ChangingBlocksFour", "ChangingBlocksThrough")
]

#ai-disclosure(
  read: 10, of: 59,
  written: [The comparison uniform in group size in @uniform, the transport rates in @higher-rates, @count-risk, the dependence on the visible fraction in @visible-factor, @visible-estimator and the algorithms have written proofs only. So have the results on adaptive sizes and the lower bounds for randomised designs in @variable-budget.],
)

#references()

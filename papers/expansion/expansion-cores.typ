#import "expansion-common.typ": *

= Six types at half the leading mass <half>

The sixth corank-two base $1/8$ is half the leading mass $1/4$. For fixed row deficit $d$ we compute the term at this same fraction, the first omitted in #cited("RE")[Theorem A]. Let $j$ be the excess of columns over rows. Take
$
  j≥0, quad d≥1, quad d+j≥2, quad m=n-j, quad b_d=2^(-d-1),
  quad c=1+bold(1)_(j=0)
$
with $d,j$ fixed and target rank $t=m-d$. Excluding square singularity gives $B=2^(1-2d-j)≤b_d$ in @expansion. We can raise the cutoff to $b_d$ with error of strictly smaller base. The smaller listed masses are finite in number, and deleting them leaves all retained weights unchanged by monotonicity.

From the tail or point probability subtract the terms strictly above $b_d$,
$
      c sum_(dim H=d, h(H)>b_d) h_n (H)^n,
$
counting each distinct left space once in the sum. Call the remainder $R_n$. A proper rectangle needs at least $d+j$ column relations on the opposite side, so only on a square can that side contribute above $b_d$.

Above $b_d$ the accepted signs span $H^perp$, by the pivot bound on their span. At equality we first classify the spaces where they still span $H^perp$. @extra[Section] treats the rest.

== The core and the number of lifts

Group coordinates equal up to sign on $H^perp$. Keep the least label in each class, then drop representatives absent from all remaining equations. This leaves the core of #cited("RE")[§3]. Deleting signed copies preserves the dimension of the allowed space and the number of accepted signs. Dropping a free coordinate halves both the size of the input cube and the number of successes. Thus the success fraction stays $2^d b_d=1/2$ and the signs still span.

#proposition(number: "12")[
  There are just six rows in the table of cores at this fraction. Here $r$ is the core defect, $s$ its number of active representatives and $U$ the count on a fixed set of $s$ labels, including orientations.
] <six-cores>
#align(center)[
 #set text(size: 10.5pt)
 #table(columns: (222pt,43pt,43pt,76pt), align: (left,right,right,right),
   tcell[Core], tcell[$r$], tcell[$s$], tcell[$U$],
   [$21111$], [1], [5], [80],
   [One additional four-cube column], [2], [6], [1,440],
   [Two additional four-cube columns], [3], [7], [13,440],
   [Three additional four-cube columns], [4], [8], [26,880],
   [Equal signed sums on $(2,2,4)$], [2], [8], [26,880],
   [Four singletons and two doubled directions], [3], [8], [161,280],
 )
]
Write $S(m,k)$ for a Stirling number of the second kind. The total number of these sign-spanned spaces on $m$ labels at defect $d$ is
$
     B_d (m)=sum_((r,s,U), r≤d) 2^(d-r) S(m,m-d+r) binom(m-d+r,s) U.
$
To restore $d-r$ copies, partition the labels into $m-d+r$ classes, sign each copy relative to its representative and choose the $s$ active representatives. The space determines the partition and signs uniquely.

== Bounding the number of free inputs

#emph[Proof of @six-cores.] Write the core as a graph expressing the $r$ pivots in terms of $k=s-r$ free inputs. Exactly $2^(k-1)$ sign inputs give signs on every output. They span, so antipodality gives $k≥4$.

Once a subsystem succeeds on half its input cube, every success must extend for every choice of unused signs. An output using a new input would be a signed copy. Indeed flipping that input forces a unit coefficient and makes the rest of the form vanish on a spanning set. Since copies and inactive inputs are gone, such a subsystem uses all $k$ inputs.

*Four inputs.* The successful signs form four independent pairs. Using their representatives as rows gives $s$ distinct projective columns as in @sixth. The columns must contain all four members of one parity. Otherwise two omitted opposite-parity members give a further signed combination by the three-coordinate test there.

Conversely the four of one parity and any one of the other give the $21111$ equation. Orient the latter as a constant column. The first four can then be oriented and ordered as the columns of $J_4-2 I_4$, with $J_4$ the all-ones matrix. This circuit already permits just eight signs, so further columns cannot create another successful pair. No label is inactive since the first five form a circuit and each later column is a combination of them. The numbers of projective subsets at sizes $5,6,7,8$ are $8,12,8,1$. Multiplication by $s! 2^s/(4! 2^4)$ gives the first four rows.

*At least five inputs.* In any graph presentation, two unequal nonzero magnitudes in one equation give four distinct sums. The success fraction of this equation is then at most half. Equality forces at most five terms by the increasing chain of sums in @sixth (cf. #cited("RE")[Theorem F]). This would reach half on at most four free inputs. Thus every normalization has ternary entries. In the equation matrix with identity pivot columns, exchanging one basis column multiplies a nonzero basis determinant by $±1$. Basis exchange connects every basis to the identity. Padding a minor of the free block with complementary identity columns now proves total unimodularity.

== The possibilities on five and six inputs

Every pivot is a signed sum of three, five or seven inputs. Even lengths cannot give signs, length one gives a copy and nine or more succeed on less than half. The two-by-two minors force two outputs to have the same signs on shared inputs after reversing one output if necessary. Equal supports would give copies.

For lengths $u,v$ sharing $h$ inputs, condition on their aligned sum $z$ as in #cited("RE")[§4]. With $D_i$ from @sixth, the joint success fraction is
$
  4 sum_(z=-h)^h D_h (z) D_(u-h+1)(z) D_(v-h+1)(z).
$
Indeed each output must equal one of two signs, so its conditional probability is twice the chance of equality to an independent fair sign. The fraction is nondecreasing in $h$. Given the first $h$ common signs, sharing one more replaces two independent signs by one in the two conditional probabilities. Both favor the same choice, minimizing the absolute new sum by symmetry and unimodality of $D_i$ on its parity class. Thus their covariance is nonnegative.

A seven-term form succeeds on $35/64$ alone. With a form of length $3,5,7$ the maxima at overlaps $3,5,6$ are $15/32,15/32,55/128$. Two five-term forms give $7/16,1/2$ at overlaps three and four. A triple and a five-term form give $15/32,15/32,1/2,9/16$ at overlaps $0,1,2,3$. A contained triple excludes two of the twenty successful words. Each excluded word has a unique majority triple, so the pairs are disjoint. If all triples are contained we need exactly two.

With triples alone some pair shares two inputs. Two triples give at least $(3/4)^2$ by the same calculation. For three with pairwise overlaps at most one, the failures of probability $1/4$ are pairwise independent by conditioning on any shared input. Inclusion–exclusion gives joint success at most $7/16$.

Write the overlapping pair as $123,124$, using strings for sums of the indicated inputs. If all $r$ triples shared $1,2$, the fraction would be $1/2+2^(-r-1)$ since cancellation suffices and otherwise each of $r$ distinct signs is prescribed. A third missing at least one of $1,2$ succeeds with conditional probability $3/4$ when $x_1≠x_2$. Hence it must succeed throughout the other successful case, $x_1=x_2=-x_3=-x_4$, of probability $1/8$.

This requires two old inputs that cancel on that case. Three old inputs would give $134$ or $234$ with aligned signs and a minor of magnitude two on the three inputs each used twice. With one new input the possibilities up to symmetry are $135$ or $3,-4,5$, the latter denoting $x_3-x_4+x_5$. The resulting list of subsystems already attaining half is
$
  &12345,12346 quad "or" quad 12345,126, \
  &12345,123,345 quad "or" quad 12345,123,234, \
  &123,124,135 quad "or" quad 123,124,(3,-4,5).
$
The first line uses six inputs, the others five. We need only rule out further outputs on the same inputs.

== The six-input case

Both presentations give the common signed sum on classes of sizes $2,2,4$ in @sixth. Move the inputs outside the overlap to their respective output sides to obtain three equal sums. At sum zero the three classes vary independently and each spans its zero-sum hyperplane. A further sign-valued form is nonzero on just one factor. By central symmetry two nonzero contributions could be reversed independently, giving at least three values.

On a two-set the restriction is a signed coordinate. On the four-set the six balanced signs give three independent pairs, so the eight signed coordinates exhaust the choices. After orientation the form is a coordinate plus a multiple of the common sum. At sum two a four-set coordinate can have either sign, forcing this multiple to vanish. A two-set coordinate is one, allowing only itself or the negative of its partner. Thus no new output occurs. The count is the $26880$ of @sixth.

== The five-input case

In the four remaining presentations, adjoining the three pivot columns gives four singleton directions $u_i$ and two doubled directions $u_1+u_2,u_1+u_3$, up to sign. The displayed $u_i$ sum to zero and span three dimensions. Write $e_(i j)=e_i+e_j$ and $e_123=e_1+e_2+e_3$.

#align(center)[
 #set text(size: 10pt)
 #table(columns: (155pt,57pt,53pt,61pt,63pt), align: (left,center,center,center,center),
   tcell[Outputs], tcell[$u_1$], tcell[$u_2$], tcell[$u_3$], tcell[$u_4$],
   [$12345,123,345$], [$e_1$], [$e_2$], [$e_3$], [$-e_123$],
   [$12345,123,234$], [$e_12$], [$-e_2$], [$e_3$], [$-e_13$],
   [$123,124,135$], [$e_1$], [$-e_13$], [$-e_12$], [$e_123$],
   [$123,124,(3,-4,5)$], [$e_1$], [$e_2$], [$-e_13$], [$e_3-e_2$],
 )
]

Equating the four coefficients of $u_i$ in the zero relation and changing signs gives the following form, with $z_(i j)$ the four singleton variables and $(a,b),(c,d')$ the two pairs,
$
  sum_(i,j=1)^2 z_(i j) = 0, quad
  a+b=z_11+z_12, quad c+d'=z_11+z_21 .
$
Indeed if the initial singleton variables are $w_i$ and the doubled directions carry the minus sign, take $(z_11,z_12,z_21,z_22)=(w_1,-w_3,-w_2,w_4)$. These are the incidence equations of a complete graph on four vertices with two opposite edges doubled.

Take the independent coordinates
$
 R=(z_11+z_12)/2, quad C=(z_11+z_21)/2, quad
 D=(z_11-z_12-z_21+z_22)/4, \
 A=(a-b)/2, quad G=(c-d')/2.
$
By the six balanced choices of the $z$ signs, the successful inputs form three cubes. On each of $(D,A,G)$, $(R,G)$ and $(C,A)$ the listed variables are independent signs and all others vanish. These $8+4+4$ points span five dimensions. A further output must pick one signed coordinate on each cube. With nonzero $D$ coefficient it is $±D±R±C$, one of the four signed singleton coordinates up to reversal. Otherwise it is $±A±R$ or $±G±C$, a member of a doubled pair up to reversal.

Choose the two unordered doubled pairs in $210$ ways. Each doubled direction identifies one partition of the four singleton columns into two pairs whose spans contain it. The partitions must differ, giving $3 dot 2$ assignments to the two actual doubled pairs. After orienting the singleton columns to sum to zero, each doubled line is determined by the partition. A linear transformation fixing all four singleton lines is scalar, by their unique full dependence. Thus only simultaneous reversal is redundant. The count is $210 dot 6 dot 2^7=161280$. This finishes the classification.#qed

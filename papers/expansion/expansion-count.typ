#import "expansion-common.typ": *

= The sixth term at corank two <sixth>

At $a=b=2$ the cutoff in @expansion is $1/8$. On the sign grid each plane of relations has weight one. By the pivot bound only spaces of dimension three can correct the plane count, and only at equality. This is where tail and point probabilities first differ. Count on the row side, then double for columns. Write $C_i=binom(n,i)$.

== Counting the planes on one side

On the $s$ active labels choose two pivot columns and normalize them to the identity. Either equation has at most eight nonzero coefficients. Indeed the other pivot costs $1/2$ after the first test, and $mu_9=63/256<1/4$ in the notation of @expansion. Nine or more coefficients would bring the mass below $1/8$. We may use this bound for every choice of pivots.

*Equal magnitudes in every normalization.* Since the pivots are one, every nonzero entry is a sign. The two diagonal directions $(1,1)$ and $(1,-1)$ cannot both occur. Using them as pivots would give entries of magnitude $1/2$ in the old pivot columns. Group the active coordinates by the lines of their equation columns. With two lines we have two signed sums that must vanish separately. With three lines we can orient the signs so that the three sums agree.

To compute the masses, including the first five scales of #cited("RE")[§2], write $D_i (u)=2^(-i) binom(i,(i+u)/2)$ with an invalid binomial set to zero. For two class sizes $i≤j$ use $D_i (0)D_j (0)$ with $j≤8$. For three sizes $i≤j≤k$ use $sum_(u=-i)^i D_i (u)D_j (u)D_k (u)$ with $j+k≤8$, since we can normalize so that those two classes occur in one equation. Two classes require even sizes, three require the same parity. The table retains masses at least $1/8$ and counts on one fixed set of $s$ labels.

#align(center)[
  #table(columns: (60pt, 176pt, 174pt), align: (center, left, left),
    tcell[Mass], tcell[Two lines, count], tcell[Three lines, count],
    [$1/4$], [$(2,2)$, 12], [$(1,1,1)$, 4],
    [$3/16$], [$(2,4)$, 240], [$(1,1,3)$, 160],
    [$5/32$], [$(2,6)$, 1,792], [$(1,1,5)$, 1,344 #linebreak() $(2,2,2)$, 480],
    [$9/64$], [$(4,4)$, 2,240], [$(1,3,3)$, 4,480],
    [$35/256$], [$(2,8)$, 11,520], [$(1,1,7)$, 9,216],
    [$1/8$], [—], [$(2,2,4)$, 26,880],
  )
]
Partition the labels into unordered classes of the given sizes and multiply by $2^(s-2)$ for two lines or $2^(s-1)$ for three. The classes are recovered from proportionality of the columns. With two lines we can reverse each class separately. A change of basis fixing three distinct lines is scalar, so with three only simultaneous reversal is redundant. For example $(2,2,2)$ gives $6!/(2^3 3!)=15$ partitions with 32 orientations each. Multiplying by $2 C_6$ gives the $960 C_6$ in @gap.

Above $1/8$ closure is automatic. Any new relation would lower the mass to at most $1/8$. For $(2,2,4)$ we must check spanning. The choices with common sum zero span the product of the three zero-sum hyperplanes. Indeed the choices in each class are independent and centrally symmetric, and swapping two opposite entries gives twice a coordinate difference. These hyperplanes have total dimension five. A common sum of two gives a sixth independent vector. Thus this plane is closed too.

*Unequal magnitudes in some normalization.* The following argument specializes #cited("RE")[Theorem F]. In the equation in question include the pivot among its $l$ terms. Fix the signs off a pair of unequal magnitudes. At most one of their four distinct sums works. The other pivot still costs $1/2$, forcing equality at $1/8$. Thus every assignment of the other $l-2$ signs must work with some choice of the pair. Flip those $l-2$ signs one at a time to increase the sum. This gives $l-1$ distinct values, so $l≤5$.

Closure also requires the successful words of this equation to span its hyperplane. Equality lets every success extend to the second pivot, and projecting the full sign span gives that hyperplane. For $l≤4$ the $2^(l-2)$ successful sign words give fewer than $l-1$ antipodal pairs. Thus $l=5$. The other three magnitudes coincide, since two distinct ones already give four sums and adding a third nonzero term gives at least five. If their common value is $w$, the unequal pair has sum $3w$ and difference $w$. This is the type $21111$, with $5 dot 2^4=80$ choices on a fixed five-set.

Only one further free coordinate is possible. If the second pivot uses any new input, flip it while holding the other free signs fixed. Its coefficient must be a sign and the remaining linear form must vanish on every successful input. Those inputs span the free space, so the pivot is just a signed copy. This gives $s≤7$. On the other hand, putting $k=s-2$, the $2^(k-1)$ permitted signs must span $k$ dimensions. Antipodality forces $k≥4$. It remains to count supports six and seven.

#statement("Six coordinates", number: none)[
  On six fixed labels the count is $2400+1440=3840$.
]

If two coordinates agree up to sign, identify them. The remaining single relation has mass $1/4$ on five coordinates. Equal magnitudes cannot give this mass on five or fewer terms, and the preceding spanning argument forces the type $21111$. Its allowed signs span because, on fixing the doubled coordinate, the other four have a single exceptional sign whose position can vary. There is no further copy. Choose the identified pair and its relative sign, giving $binom(6,2) dot 2 dot 80=2400$ choices.

Otherwise there are four independent antipodal sign pairs in the permitted space. Choose an ordered, oriented basis of one point from each pair, and write these vectors as the rows of a four-by-six sign array. The six columns belong to six distinct pairs of opposite vertices of the four-cube. Each pair has a well-defined parity, the product of its four signs. There are four pairs of each parity.

Any six pairs span four dimensions, since a hyperplane holds at most eight vertices. Which selections give exactly four sign pairs in the row span? An extra pair would be a linear combination of the rows taking sign values on all six columns.

The combination would send at least three quarters of the four-cube to signs. For each coordinate, two successful inputs differ only there. Hence all nonzero coefficients have magnitude one. Their number is odd, so an extra combination uses three. A signed sum of three coordinates fails on precisely two antipodal pairs. They agree after orientation on the three specified coordinates and differ on the fourth. These omitted pairs have opposite parity.

Conversely two opposite-parity pairs have representatives differing in just one coordinate, since the Hamming distance is one or three. A signed sum aligning the other three therefore gives an extra combination. This proves that exactly the choices omitting *two pairs of the same parity* work. The count is
$
  frac(2 binom(4,2) dot 6! dot 2^6, 4! dot 2^4) = 1440.
$
The denominator counts ordered, signed bases of the four allowed pairs. There is no inactive coordinate. Flipping an inactive coordinate of each accepted vector would put a coordinate vector in the row space. The other five column pairs would then lie in a hyperplane, contradicting the same eight-vertex bound.

#statement("Seven coordinates", number: none)[
  On seven fixed labels the count is $binom(7,5) dot 80 dot 2=3360$.
]

Here a new input is necessary, so its signed copy is forced. Choose the five labels of the $21111$ relation and orient it and the remaining copy pair. The unique pair distinguishes the components. This finishes the plane count. In particular the only eight-coordinate contribution at equality is the $(2,2,4)$ system above.

== Intersections carried by dimension three

Equality in the pivot bound forces a signed copy system. After orienting, variables are constant on each block of a partition. For a given dimension-three system $K$ with nonsingleton block sizes $l_i$, we need the number $r(K)$ of closed two-planes in it with mass at least $1/8$.

Extend $K^perp$ by one dimension. Both $K^perp$ and the desired extensions are sign-spanned, so the choices are exactly the lines in the quotient generated by signs outside $K^perp$.

To count these lines, consider one block at a time. On a block of size $l$ the two constant patterns have image zero. All other patterns have distinct images, by subtracting coordinates in pairs. Thus there are $2^l-1$ images. For two nonzero images to be proportional the ratio must be $±1$, by a nonzero difference of coordinates. It follows that
$
  r(K)=frac(product_i (2^(l_i)-1)-1,2).
$
Every such two-plane has strictly larger mass than $1/8$, since an extra sign has been added. The correction is $1-r(K)$ for the tail and $-r(K)$ for exact corank two.

#align(center)[
  #table(columns: (115pt,110pt,64pt,94pt), align: (left,right,right,right),
    tcell[Blocks],tcell[Signed systems],tcell[$r(K)$],tcell[Tail weight],
    [$(4)$],[$8 C_4$],[$7$],[$-6$],
    [$(3,2)$],[$80 C_5$],[$10$],[$-9$],
    [$(2,2,2)$],[$120 C_6$],[$13$],[$-12$],
  )
]

For instance, on six labels the tail coefficient on one side is $3840-12 dot 120=2400$, while the point coefficient is $3840-13 dot 120=2280$. Doubling gives $4560+240e$ in @gap. On four and five labels only the negative corrections remain. The eight-label planes give the leading factor $2 dot 26880/8! = 4/3$ after five terms. This completes @gap.#qed

#note[*A check by subtraction.* The polynomial for the tail minus that for exact corank two at $1/8$ is $16 C_4+160 C_5+240 C_6$. Dividing by 16 leaves the number of partitions of $n$ labels into $n-3$ blocks. The three shapes above contribute respectively $C_4$, $10 C_5$ and $15 C_6$. Each has eight choices of relative signs and two choices of side. Thus the difference is exactly the leading coefficient for corank at least three, as required by subtracting the rank events.]

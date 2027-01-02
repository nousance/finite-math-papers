# Marked profiles and the overlap at rank five

Write $U$ for the $2^{r-1}$ projective sign points in $r=d+1$ coordinates. For a spanning $P\subseteq U$ let $Q$ be the projective linear forms taking signs on $P$. Let $N_j(R)$ count spanning $j$-subsets of $R$ in the ambient space.

## Two ways of recording a support

Mark one point of $P$ and one coordinate test $x$. Orient each point to evaluate positively at $x$ and use coordinate sign changes to make the marked point positive in all coordinates. Delete coordinate $x$, sending the remaining signs $z$ to $(1-z)/2$. The marked point becomes zero. The remaining $i=|P|-1$ points are distinct, nonzero and span $\mathbb R^d$, by the rank of the bordered matrix. Call this support $S$.

With the unmarked axes in their original order, each $S$ has exactly $r2^d$ preimages. Choose the axis $x$ and undo the $d$ sign changes. The mark is then fixed. This counts marked triples even when unmarked sets coincide. Thus a sum over $P$ and $x$ of quantities invariant under the choice of the marked point gets a factor $|P|/(r2^d)$.

The nonzero linear forms taking binary values on $S$ are precisely the contraction of $Q$ at $x$. Indeed orient each sign form positively on the marked point. Subtract it from the marked coordinate and divide by two. Modulo $x$ the resulting vectors are the linear forms on the remaining binary coordinates. They take values zero and one and every such form lifts uniquely. The form $x$ gives zero. Independence after contraction is independence after adjoining $x$ on the sign side.

Write $n_j(S)$ for the number of spanning $j$-subsets of those nonzero binary forms. It is
$$
 n_j(S)=N_{j+1}(Q)-N_{j+1}(Q\setminus\{x\}).
$$
In particular $B(S)=n_d(S)$ counts unordered bases. The signed sum $\mu(S)=\sum_j(-1)^{j-d}n_j(S)$ is the absolute Möbius weight.

## Recovering the counts

Choose a spanning $S$, order its points in $i!$ ways, and choose a spanning $j$-subset of forms in $n_j(S)$ ways, ordered in $j!$ ways. A particular resulting matrix is counted once per ordered basis chosen in its entire column space from the compatible nonzero binary vectors. The number of choices is $d! B(S)$. Hence
$$
 \frac{C_d(i,j)}{i!\,j!}=\frac1{d!}\sum_{|S|=i}\frac{n_j(S)}{B(S)}.
$$
Summing over $j$ with weights $(-1)^{j-d}/j!$ gives the earlier Stirling coefficient. The [checker](checks/whitney.py) compares the full matrix counts and the two forms of this sum.

## Orbit calculation

The [enumerator](checks/grig_pointed.cpp) deletes points from the full cube, merging by signed coordinate permutations. To canonize a set, take each possible origin maximizing the first two projective shell counts in lexicographic order, move it to the positive point and sort axes by shell incidences. Ignore orientation ties. Try all permutations of axes of equal colour and take the least mask. These choices are equivariant and every candidate comes from an actual symmetry.

An $i$-set has exactly $2^{r-1}-i$ immediate supersets. Accumulate the weights of parents over all deletion edges, retaining repeated edges. Divide by this number to obtain each orbit weight. In reverse order, use the spanning indicator at $i$ and
$$
 (i-j)N_j(P)=\sum_{p\in P}N_j(P\setminus\{p\})\quad(j<i).
$$
Identify $Q$ by its values on any row basis. Its spanning counts and those after deletion of $x$ come from the same table. Real rank and bordered sign tests here involve determinants through order seven. Dividing an order-$k$ sign determinant by $2^{k-1}$ gives an integer of absolute value at most 14, by row subtraction and Hadamard. Reduction modulo 31 therefore detects vanishing exactly. This separate calculation covers $d=4,5$.

## What the earlier certificate remembers

The data in Vardan Grigoryants, [*The Resonance Arrangement in Dimensions Ten and Eleven*, §4](https://arxiv.org/pdf/2612.20979v1#page=12), include histograms grouped by $(\mu,B)$ at each size. His [earlier repository snapshot](https://github.com/vardang/resonance-counts/tree/1c3c1276262efee4c952b62c29334bb5a8560df8) also uses basis correction, compatible-form closures and greedy bases. Here is the comparison to its direct certificate and to the Stirling coefficients from both certificates.

| Real rank $d$ | Spanning supports | Distinct $(\mu,B)$ | Occupied size and weight cells | Stirling coefficients matched |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 31,462 | 19 | 50 | 12 |
| 5 | 2,146,917,161 | 128 | 509 | 27 |

At rank five, 127 of the 128 classes have a single vector of spanning counts. One class combines two vectors. It occurs only for $i=11$ with $(\mu,B)=(25,69)$.

| Number of supports | $n_5$ | $n_6$ | $n_7$ | $n_8$ | $n_9$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3,105 | 69 | 70 | 34 | 9 | 1 |
| 8,280 | 69 | 71 | 35 | 9 | 1 |

All further entries vanish. The two differences cancel in the alternating sum. Once a dictionary of the other profiles and these two possible vectors has been computed, even this split follows from $C_5(11,6)=C_5(6,11)$. The histogram alone does not supply that dictionary. Our [profile data](checks/pointed.txt) give the rank, size, frequency and the vector starting at $n_d$ on each line.

This comparison concerns exactly what the tables retain. The rank-five scalar specialization, the greedy idea, the closure principle and the act of marking a coordinate all have clear precedents.

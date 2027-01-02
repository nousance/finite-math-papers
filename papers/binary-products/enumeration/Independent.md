# Counting by observed pivots down to seven sixteenths

[Counting manuscript](../companions/counts.pdf) · [Earlier formula with capacities](Capacity.md) · [Orbit table](checks/large_orbits9.txt) · [Reproduction](#reproduction)

**Result.** The formula for the number of observed columns extends from $15/32$ to $7/16$ of the projective row cube, at every rank. Exactly two further domain densities enter. Both contribute in both first-kind Whitney counts whenever they occur. This is a mathematical argument with a finite enumeration. It is outside the Lean comparisons.

The question here is how many matrices realize a size, and how to weight them. [Groenland and Johnston](https://arxiv.org/abs/1810.02729) studied which sizes can occur. The two choices of basis and the two arrangement specializations are described in the [counting paper](../companions/counts.pdf). This calculation rederives the weights using greedy pivots among the columns actually observed.

## Two more terms

Let the sign rank be $r\ge2$, put $N=2^{r-1}$ and $c_i=\binom ri$. Write $C_{r-1}(a-1,b-1)$ for the number of labelled basic binary matrices of the indicated size and real rank $r-1$. Basic means that on each side all vectors are distinct and nonzero. For $a\ge 7N/16$ and $b=r+u$ we have
$$
 C_{r-1}(a-1,b-1)=\frac{a!b!}{Nr!}
 \sum_{x\ge7N/16}\binom xa [z^u] L_x(z).
$$
The result for $b\ge7N/16$ follows by transposition. The [earlier formula](Capacity.md) stops at $15N/32$. Start each $L_x(z)$ at zero and add the contributions in this table. The row $1/2+2^{-t-1}$ stands for one term for each $t$ from $2$ to $r-2$. Its terms at $t=2$ and $t=3$ are added to those in the rows $5/8$ and $9/16$.

| $x/N$ | Contribution to $L_x(z)$ |
| ---: | --- |
| $1$ | $1$ |
| $3/4$ | $c_3 z$ |
| $5/8$ | $\tfrac83c_5 z$ |
| $9/16$ | $(10c_6+\tfrac{80}3c_5)z^2$ |
| $35/64$ | $8c_7 z$ |
| $1/2+2^{-t-1}$ for $2\le t\le r-2$ | $(t+2)c_{t+2}z^t$ |
| $1/2$ | $c_4(8z+12z^2+8z^3+z^4)+60c_5z^3+120c_6z^2-r\big((1+z)^{r-1}-1\big)/z$ |
| $63/128$ | $\tfrac{128}5c_9z$ |
| $15/32$ | $32c_6z+(448c_7+\tfrac{448}3c_8)z^2+(480c_6+140c_7)z^3$ |

Exactly the following polynomials are new. A zero multiplier gives no term, even when the subscript would be nonintegral.
$$
\begin{aligned}
L_{231N/512}(z)&=\tfrac{256}{3}c_{11}z,\\
L_{7N/16}(z)&=c_5(40z+160z^2+240z^3+\tfrac{560}3z^4+20z^5)\\
 &\quad+c_6(240z^2+480z^3+360z^4)\\
 &\quad+c_7(\tfrac{2240}9 z^2+280z^3)+128c_8 z .
\end{aligned}
$$

In particular at $r=8$ none of $59,58,57$ out of $128$ occurs. The next density with a nonzero coefficient there is $56/128$. The eleven-term form inserts a new size between the two cutoffs starting at $r=11$.

## Enumerating the tests

Use the cube $\{\pm1\}^r$ modulo simultaneous reversal, with $N$ points. A test is a linear form up to sign, other than a signed coordinate. A family $F$ passes at the points where every test has absolute value one. Write $D_F$ for this domain. Require it to span and have density at least $7/16$. Every subfamily still qualifies. A coordinate appearing with a nonzero coefficient in some test is called active. Unused coordinates are free and can be appended or removed without changing density or the spanning condition on the active part.

1. **All nonzero magnitudes are one.** With $s$ nonzero coefficients the density is zero for even $s$, and $2^{1-s}\binom{s}{(s-1)/2}$ for odd $s$. The latter decreases with $s$. Thus $s$ is one of $3,5,7,9,11$.
2. **One nonzero magnitude $c\ne1$.** Reverse coordinates to make magnitudes positive. Fix all bits except the one with coefficient $c$. At most one of its two choices works, since both would force $c=1$. Therefore at least $7/8$ of residual assignments have sum in $\{\pm1\pm c\}$. In each residual direction some two adjacent assignments work, since a set meeting every two-point fibre in at most one vertex has density at most $1/2$. The difference of their sums shows that the residual magnitudes belong to $\{0,1,c,|1-c|,1+c\}$.
3. **The coefficient search is finite.** Write the test vector as $A+cB$ with entries of both $A,B$ in $\{-1,0,1\}$ and with $A_i=0,B_i=1$ on the chosen bit. Since the accepted sign vectors span, one has $B\cdot x\ne0$. Then $c=(\pm1-A\cdot x)/(B\cdot x)$ has positive reduced numerator and denominator at most $r$. This proves completeness of the rational search. There are at most seven nonzero residual coefficients. If there were eight, condition on all but eight of them. A chain in the Boolean lattice of those eight bits meets the four allowed levels at most four times. Averaging over uniform maximal chains bounds the accepted fraction by $(70+56+56+28)/256<7/8$. Thus the entire nonunit support has size at most eight.

The chain bound used here follows because a set of size $j$ lies on a uniform maximal chain with probability $1/\binom mj$. Given a bound on the expected number of chain hits, the largest possible cardinality comes from taking the largest levels first.

For the spanning check, a homogeneous hyperplane containing more than a quarter of the cube has all nonzero coefficients equal in magnitude. Indeed choose one nonzero coefficient and use the same residual argument with only two target values. The residual set has density above half. All nonzero magnitudes must equal the chosen one. Thus the support is even. The only such hyperplanes of density at least $7/16$ are the pair relations $x_i=\pm x_j$.

## Finite enumeration and the step to arbitrary rank

[The generator](checks/large_verify.py) uses the preceding magnitude search in nine coordinates, permutes the weights and assigns all relative signs. It starts with the empty family and adjoins every passing extra test. A rejected intersection cannot have a qualifying descendant. At each step it keeps one representative modulo coordinate permutations and sign reversals.

To see why the key is exact, group the rows of the coefficient array by denominator and sorted absolute numerators. Try all orders within each group. A column is identified with its negative and the columns are sorted. To remove row signs, if a column has no zero entry, try each such column as the place to make all rows agree in sign. Otherwise try every relative row sign. A simultaneous row reversal is irrelevant. This retains a common key for equivalent families, and every identification exhibits an equivalence.

At sign rank nine there are **69,376 individual tests, 105 family orbits and 13,096,997 labelled families**, counting tests up to sign and including the empty family. At the earlier cutoff there are 44 orbits. The finite checks give the following maximum domain numerators over denominator 256.

| Active coordinates | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum | 192 | 160 | 160 | 144 | 140 | 130 | 129 |

On nine active coordinates the only families are a nine-term unit sum and a star with seven leaves. A star with $m\ge2$ leaves consists, after sign choices, of $x_1+x_2+x_i$ on $m$ distinct other coordinates.

**Claim.** Above nine active coordinates only stars and the singleton eleven-term unit sum qualify.

*First crossing.* Start with a test supported on at most nine coordinates if one exists. Just before the union of the supports first exceeds nine, let its size be $k$. For $k=3$ the new test has at least seven fresh bits. For $4\le k\le6$ it has at least four. For $k=7,8$ it has at least two. Fix the old bits and any additional fresh bits. The two-level chain bound gives respective upper bounds for the new total densities
$$
 (192/256)(70/128),\qquad (160/256)(10/16),\qquad (140/256)(3/4).
$$
Each is below $7/16$.

*An old density strictly below half.* A new test using at least two fresh coordinates retains at most three quarters. One new coordinate with a nonunit coefficient retains at most half. In the remaining case the new test is $y+f$ with fresh bit $y$ and a nonzero linear form $f$ on the old variables. Both choices work only at $f=0$. The intersection of this hyperplane with the old domain has density at most $3/8$. Indeed a larger hyperplane must be a pair relation. The old domain cannot contain that entire half. Some old test fails on it, and hence passes on at most three quarters of the half. This last estimate follows by fixing all but two nonzero coefficients of the restriction and checking the four sums. A lone coefficient gives constant magnitude. The new total density is strictly below $(1/2+3/8)/2=7/16$. This excludes crossing from the nine-term unit sum, of density $126/256$.

*Large stars.* A star with $m\ge7$ has the entire half $x_1=-x_2$ and a slice of density $2^{-m-1}$ outside it. A further test failing anywhere on that half would leave at most $3/8+1/256$. It must restrict there to a signed coordinate. After orientation it is $x_i+c(x_1+x_2)$. At least one point outside the half must survive by spanning. For a core axis this gives just an axis. On an existing leaf, where $x_i=-x_1$ off the half, it gives an axis or an existing test. On a fresh axis it forces $c=\pm1$ for a nontrivial new test, hence a star extension after a sign choice. This also handles later additions using no fresh coordinates.

*Starting with eleven terms.* If no test has support at most nine, all tests have eleven unit coefficients. Distinct supports are excluded by the below-half argument. Two different tests on the same eleven coordinates would force sum zero on the even part of their agreement/disagreement partition and absolute sum one on the odd part. The even part has size at least two. If the odd part has size at least three the total fraction is at most $(1/2)(3/4)$. If it has size one the other ten give only $252/1024$. This proves the claim.

## Recovering the weights without a basis divisor

For a chosen set $T$ of extra tests, let $G_u(T)$ count orders of the $r$ axes and any $u$ members of $T$ in which every chosen extra comes after all axes in its support. These are precisely the lists that select the coordinate axes by scanning for increases in rank. This equivalence uses spanning of the observed row set. The last-column recurrence of [§3 of the counting paper](../companions/counts.pdf) gives $G_u$.

Consider the bivariate function
$$
 H(T)=y^{|T|}\sum_{u=0}^{|T|}\frac{G_u(T)}{(r+u)!}z^u,\qquad
 \Delta(F)=\sum_{T\subseteq F}(-1)^{|F|-|T|}H(T).
$$
Here $u$ counts observed extra tests, and the exponent $t$ of $y$ counts available extras, including those never observed. Choosing greedy pivots gives this $H$. The [other calculation](Capacity.md) marks arbitrary available bases. The two weights need not agree on individual configurations.

For a spanning set of $a$ observed projective rows let $E$ contain all its compatible extras. We need $H(E)=\sum_{F\subseteq E}\Delta(F)$. Upon reversing the summation we may choose the rows in $D_F$. The spanning count is
$$
 \binom{|D_F|}{a}-h_F\binom{N/2}{a},
$$
where $h_F$ counts pair hyperplanes contained in the domain. Indeed a non-spanning selection this large lies in a pair hyperplane. The two-bit bound above forces the entire half to be available, and two distinct halves share at most $N/4$. In particular $h_{\emptyset}=r(r-1)$. For a nonempty $F$, a half involving an unused coordinate cannot be contained, since it would leave the active coordinates unrestricted. Thus $h_F$ is unchanged by adding unused axes.

Let $L_x(y,z)$ be the sum of $\Delta(F)$ over domains of size $x$, subtracting $\sum_F h_F\Delta(F)$ at $x=N/2$. Summing over capacities gives the claimed $L_x(z)=L_x(1,z)$. In fact the directional count $J$ of basic matrices with exactly $r+t$ binary vectors in the column span, including zero, satisfies
$$
 J_{r-1}(a,r+u,r+t)=\frac{a!(r+u)!}{Nr!}
 \sum_x\binom xa [y^tz^u]L_x(y,z).
$$

For the normalization, after choosing a row set there are $a!$ orders, $2^a$ orientations and $2^u$ signs of nonpivot columns. The $r!$ assignments of the observed pivots to the axes describe the same signed table. Divide also by $2^{a+r+u-1}$ to pass through the normalized border to bits. The result is $a!/(Nr!)$ times the greedy list count. Introducing $(r+u)!$ in $H$ and its inverse outside gives the stated identity. One may transpose for $C$. Doing so for $J$ would change the side on which capacity is measured.

At $y=1$, a fixed ordered list contributes only when all extras in $F$ are observed, since its sum over unused extras is $(1-1)^{|F|-u}$. Thus each orbit contributes a single monomial of degree $|F|$ before the half correction. This explains why the single-variable formula is short.

## The finite coefficients and the infinite family

Let $k$ be the active support of a nonempty representative with orbit size $w$ in dimension nine. In dimension $r$ its multiplicity is
$$
 \binom rk\, w/\binom9k.
$$
The fraction $G_u(T)/(r+u)!$ also survives padding, since unused axes can be interleaved anywhere. Hence a finite calculation of the coefficient of each $\binom rk$ suffices. The [weight calculation](checks/large_formula.py) recomputes every orbit size by the orbit-stabilizer theorem. Independently the generator counts edges coming from inserting one extra form and divides the total by the number of ways to remove a form.

The eleven-term unit sum has $2^{10}$ sign assignments on eleven fixed coordinates. It must follow all eleven axes in a greedy list, with probability $1/12$. This gives $256/3$. For a star with $m\ge2$ leaves the density is $1/2+2^{-m-1}$, $h_F=1$, and the number on a fixed $(m+2)$-set is $2^{m+1}\binom{m+2}2$. Choose the core, its relative sign, and each leaf sign. For each of $u$ observed leaves the extra test must follow both core axes and its leaf axis. Give every item an independent uniform arrival time. If $s$ is the later core time, with density $2s$, the probability for a given leaf is $(1-s^2)/2$. For a specified set of $u$ leaves the probability is
$$
 \int_0^1 2s\left(\frac{1-s^2}{2}\right)^u ds=\frac1{(u+1)2^u}.
$$
In particular the coefficient for $u=m$ at this density is $(m+2)\binom r{m+2}$. For the full bivariate answer multiply the orbit multiplicity by
$$
 (-1)^{m-t}\binom mt\binom tu\frac{1}{(u+1)2^u}
$$
and subtract the same coefficient at one half. This accounts for arbitrarily large support. The code checks the closed star calculation against the recurrence for all six star sizes in the rank-nine table.

## The two new bases both survive

At density $7/16$, put $A=L_x(-1)$ and $B=rL_x(-1)-L'_x(-1)$. The first-kind coefficients for the rescaled threshold and resonance arrangements are respectively $xA/(Nr!)$ and $xB/(Nr!)$. Divide $A,B$ by $\binom r5$ for $r\ge5$. The resulting polynomials have degrees at most three and four. Direct substitution gives positive values at $5\le r\le13$. In the basis $\binom{r-14}{i}$, in ascending order from zero, the coefficients are

| Polynomial | Constant | $i=1$ | $i=2$ | $i=3$ | $i=4$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $A/\binom r5$ | $-56/3$ | $-1588/21$ | $-4168/189$ | $-16/7$ | 0 |
| $B/\binom r5$ | $-340/3$ | $-27340/21$ | $-11360/21$ | $-6760/63$ | $-64/7$ |

Both are strictly negative from 14 onward. At $231/512$ both are negative whenever $r\ge11$ because the only monomial is linear. Thus neither new base separates the two lists of nonzero exponents. These arguments do not settle the interval strictly between $3/8$ and $7/16$.

## Reproduction

Python 3.10 or later, standard library only. From this directory choose a fresh output directory. The generator reads no data files.

```sh
python3 -IBS -Werror checks/large_verify.py work 2 3 4 5 6 7 8 9
python3 -IBS -Werror checks/large_formula.py work
```

The generated `orbits9.txt` must equal the [retained representatives](checks/large_orbits9.txt). Each line lists active size, test count, domain size, a star flag, orbit size, then one token per test. A token records the common denominator **first**, then the signed numerators separated by commas. The star flag is used for checking and reporting only. The generated `directR.txt` lines give $a,b,q,J$ for sign rank $R$.

The generator first separates sets by their **exact** family of available tests. For a family orbit $j$ and a one-step predecessor $i$, divide the total number of incoming edges from $i$ by the size of $j$ to count the deletions in one representative. Repeated deletion then counts its subfamilies. Divide at each step by the number of possible last deletions outside the retained family. In decreasing order of family size, subtract contributions from strict supersets to get the exact row-set counts. Finally apply the observed-pivot recurrence. The second calculation instead uses the polynomial formula above. Both use the same tests and pivot convention. They differ in the inversion and the calculation of orbit sizes.

| Sign rank | Capacity entries at $15/32$ | At $7/16$ | Ordered binary sizes at $15/32$ | At $7/16$ |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 41 | 62 | 37 | 42 |
| 6 | 87 | 108 | 82 | 94 |
| 7 | 183 | 225 | 162 | 186 |
| 8 | 387 | 499 | 324 | 380 |
| 9 | 826 | 1,114 | 654 | 782 |

Capacity entries count positive triples with the **row side** in range. Ordered sizes sum out the capacity and include either orientation. The [full replay](replay.sh) also checks the qualifying triples against the complete small-rank censuses through sign rank seven. It compares the earlier bivariate formula through rank 24. Both comparisons use the option `--growth` of `checks/large_formula.py`. The option `--parallel` compares with a second implementation of the [terms down to $15N/32$](#two-more-terms), which is not in this folder. The [comparison output](reports/large_formula.txt) records a run with both options. The all-rank argument is the finite support reduction plus the star calculation, independent of how far these sample comparisons run.

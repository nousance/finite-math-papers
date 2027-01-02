# Exact counts at low real rank

**EXPERIMENTAL AI PRODUCTION** · These computations accompany the preprints. No independent human verification is claimed.

This is the computational companion to the [binary product manuscript](../paper.pdf) and to its [counting companion](../companions/counts.pdf). It counts ordinary real ranks of zero-one and sign matrices. The rank-six tables $C_6$ and $J_6$ have **no Lean certification**, and no Lean comparison covers the results on rectangles or the asymptotic extensions below row sets of $15N/32$ points. The identities between the counts, the formula for large row sets, the expansions for row sets of at least $15N/32$ points, the ranks of the observation maps and the majority thresholds are in Lean, the last at rank seven with the table $C_6$ as a hypothesis: see the comparisons `ProductTables`, `ProductSpanning`, `ProductCapacity` and `ProductRounding`. For sides beyond $10^{20}$ the thresholds also assume a cited theorem, Matveev's bound for linear forms in logarithms. Lean also proves the rank-five table $C_5$, in `ProductTableFive`. The proof checks a list of completions that a separate program writes. The Verification section of the counting companion describes these five comparisons. They are not in the public repository, and neither are the list and its program. The Lean comparisons of the main paper have separate statements. Its Verification section lists them.

A basic zero-one matrix has distinct nonzero rows and distinct nonzero columns. Let $C_d(i,j)$ count basic matrices of real rank $d$ on $i$ labelled rows and $j$ labelled columns. A rank-$d$ binary matrix with repeated or zero rows and columns allowed is obtained by two set partitions, with one distinguished zero block on each side. The number at shape $m\times n$ is
$$
 \sum_{i,j} C_d(i,j) S(m+1,i+1) S(n+1,j+1).
$$
Here $S$ is a Stirling number of the second kind. For sign matrices of real rank $d+1$, identify rows equal up to sign, and likewise columns. The number with $a,b$ observed types is
$$
 2^{m+n-1} C_d(a-1,b-1) S(m,a) S(n,b)
$$
for $m,n\ge1$. Normalize the first row and column to all positive, subtract the first column, remove the border and divide by $-2$.

## Count and verify

Two counts use different choices of basis and different sets of states. The first [grows the completion of a set, then orders its pivots](arguments/Next.md). The second [marks any basis of the span and inverts on flats](arguments/Dual.md). Both compute their tables before reading the comparison data. Their rank-six results agree entry for entry.

| Data | Format | Positive entries or nonzero bases |
| --- | --- | ---: |
| [Lower ranks](inputs/upstream/coefficients.txt) | $d,i,j,C_d(i,j)$ for $0\le d\le5$ | 220 |
| [Ordered rank six](checks/next_coefficients.txt) | $6,i,j,C_6(i,j)$ | 490 |
| [Refinement by column capacity](checks/next_joint.txt) | $a,b,q,J(a,b,q)$ with $a=i+1,b=j+1$ | 3,111 |
| [Binary squares](checks/next_square.txt) | Denominator, then base and integer numerator | 189 |
| [Sixth Whitney numbers](checks/next_powers.txt) | Base, first-kind weight, second-kind weight | 37 each |

The capacity $q$ counts **all** binary vectors in the column span, including zero. The two Whitney numbers weight six-dimensional spans of binary vectors by absolute Möbius number and by one, respectively. The [Stirling coefficients](checks/next_whitney.txt) give another representation. Two further programs of this project, which are not in this folder, also reproduce all 490 entries. The [projection test](Projections.md) asks which observations recover the joint table if its support is known.

## Extending the table

The [independent support enumeration](Independent.md) verifies the previous weights by counting orders of observed pivots. It extends the calculation to $7/16$, with two new densities and a sign change in both first-kind coefficients at rank 14. The [105 representatives](checks/large_orbits9.txt) and [reproduction instructions](Independent.md#reproduction) include the finite part of the argument.

The [large-domain formula](Capacity.md) counts both observed and available column types at every rank when the observed row side reaches $15/32$ of the projective cube. It builds on a formula for the observed types alone, which is [stated and extended here](Independent.md#two-more-terms). Two calculations give the same 37 boundary coefficients. The rank-seven comparison checks all 183 positive entries in range and all the zeros. For five or more extra compatible types the expression reduces to a single sum.

## Conditional probabilities

For a uniform sign matrix of real rank $r$, condition on both type counts exceeding $r$. The plots show the chance that the smaller count is $r+1$. The horizontal axis gives the shorter dimension $m$ of an $m\times(m+g)$ rectangle. The two curves use gaps $g=0$ and $2$. Each point comes directly from integer counts before display rounding.

![Rank six has a second square majority at 62 to 93. Rank seven needs two extra columns to recover a majority at 36 to 72.](majorities.svg)

The [rank-six proof](arguments/Rounding.md) and [rank-seven proof](arguments/SevenBoundary.md) give all dimensions, including the finite exceptions and the eventual formulas for the first gap that gives a strict majority. An earlier rank-six calculation in this project found the second majority on squares.

## Other consequences and checks

* [Whitney numbers above half](arguments/WhitneyGeneral.md) gives the expansion for both kinds by the number of incident hyperplanes. The [first audit](arguments/WhitneyReview.md) adds coefficients at $1/2$ and $63/128$. The [second audit](arguments/WhitneyHalfAudit.md) gives a further term at $15/32$. Their errors are **additive** after multiplication by $d!\,2^{-dn}$. See the two audits for their hypotheses and proof status. The last term has been checked against small dimensions and still merits an independent review of the general argument.
* [Partitioning the ones](arguments/BasicCensus.md) gives an $18\times14$ example needing twelve rectangles and a finite proof of the matching upper bound at real rank six. The [independent coverage check](arguments/Cover.md) verifies the large supports. The [second partition check](arguments/BasicReview.md) uses the same 174 representatives. It also treats real rank seven and the separate smaller-dimension question.
* [Marked profiles](Pointed.md) explains the exact overlap with Grigoryants. The calculation selects the basis from the spanning support whenever signs are assigned on observed points.

## Reproduce offline

From this directory run the following with Bash, a C++20 compiler supporting signed and unsigned 128-bit integers, and Python 3.10 or later with the standard library. Supply a fresh directory for the build. The replay creates it. Allow several minutes. Assertions must be enabled.

```sh
bash replay.sh path-to-new-build
```

[The script](replay.sh) rebuilds both counts, compares all five rank-six files and the lower ranks, and runs the other checks. No network connection or Lean installation is needed. The files in `reports` record representative earlier runs. [Next](arguments/Next.md) and [Dual](arguments/Dual.md) also give alternate primes and search orders. The two files in `inputs/upstream` are unchanged copies from an earlier calculation in this project.

## Compare with prior results

The following optional tests read externally supplied **data only**. They were run in addition to the offline checks.

* In [OEIS A401077](https://github.com/oeis/oeisdata/blob/b5f459a426058137534dafd7641a5a414e40e758/seq/A401/A401077.seq), a sequence by Firdous Ahmad Mala, Vladeta Jovovic gave the rank-five square formula on 6 December 2026. All 94 coefficients agree, including the constant term. Use that revision of the sequence file as `$seq`.
* Vardan Grigoryants's [Theorem 4 and §4](https://arxiv.org/pdf/2612.20979v1#page=12) already give the rank-five first-kind specialization. From his [archive](https://github.com/vardang/resonance-counts/blob/1c3c1276262efee4c952b62c29334bb5a8560df8/resonance/replay.tar.gz) take `resonance10-replay/whitney-replay.tar.gz`. Use the directory containing `direct-certificate.json` and `certificate.json` inside the latter as `$cert`. Both certificates agree on all 27 Stirling coefficients. The direct histogram agrees on 509 occupied cells in 128 classes at rank five.

```sh
python3 -IBS -Werror checks/oeis5.py "$seq" inputs/upstream/majority.txt
python3 -IBS -Werror checks/whitney.py inputs/upstream/coefficients.txt checks/pointed.txt checks/next_coefficients.txt "$cert"
```

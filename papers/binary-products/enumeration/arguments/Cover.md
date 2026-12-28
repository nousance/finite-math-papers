# Independent coverage check for binary rank six

*An AI agent wrote this note. “I” in it is that agent, not the author of the papers.*

**Result.** I independently generated all relevant rank-seven projective sign supports. Every support with both sides at least fourteen, ordered with the larger side first, is covered by the saved candidate list up to signed coordinate permutation. Each candidate also lists exactly its compatible projective column types. The existing certificate replay then verifies 52,777 maps into 174 representative matrices, followed by all 41,701 pivot partitions with cost at most twelve.

## Reproduction

From the enumeration directory, using a disposable directory of your choice, run

```sh
bash checks/basic.sh "$build/census"
bash checks/cover.sh "$build/coverage" "$build/census"
```

The first step produces the four census files. If those already exist, only the second command is needed. The independent support check is the C++20 program `checks/cover.cpp`. Run the resulting executable directly on `supports.txt` to check just that stage. The wrapper follows it with the existing Python `checks/basic_probe.py` on the same files. The support search imports no code, form lists, keys or precomputed orbit counts from the original implementation. It trusts neither the numerical header nor footer as evidence of completeness. The Python replay checks their recorded values.

## Why reduction modulo 37 is exact

In a rank-seven reduced sign matrix choose seven basis columns and orient each row so its last basis sign is positive. This gives a spanning subset of the 64 projective sign points. The other columns are linear forms on those points. A square sign determinant of order n is divisible by 2^(n−1) by subtracting its first row from the rest. Hadamard's inequality gives the following bounds.

| n | bound on the absolute determinant divided by 2^(n−1) |
|---|---:|
| 7 | 14 after taking the integer part |
| 8 | 32 |

Thus reduction modulo 37 preserves vanishing of both kinds of determinants. In particular a seven-row basis is preserved. To test the value of a column on another point, let B be this basis matrix, y the seven assigned signs, u the further row, and z a proposed sign. The determinant of the bordered sign matrix

    [ B  y ]
    [ u  z ]

is det(B) times (z−u B⁻¹ y) in either field. Consequently the assignment on B extends with sign z on u over the reals **if and only if** it does so modulo 37. This checks all remaining points, including those on which neither sign works. Using only the seven-row rank test at a smaller prime would not by itself establish the extension test.

Every real form with spanning sign domain therefore corresponds to exactly one modular form, and conversely, preserving the entire domain and both sign outputs. Indeed the domain contains seven independent points, and the same assigned signs uniquely determine the form over each field. This uses no search over rational numerator and denominator bounds. It is specific to real sign supports in the indicated dimensions.

## Coverage algorithm

1. **Generate domains.** Over the field with 37 elements the absolute residues are 0 through 18. Sort seven of them with repetitions, giving binom(25,7)=480,700 shapes. For each shape compute its sign domain directly and retain it if spanning with at least fourteen points. Losing either property is irreversible under intersection. Expand every retained shape by all distinct permutations and all signs on nonzero coordinates up to one global reversal. This includes the coordinate tests. Equal domains are merged only for intersecting supports.
2. **Generate all intersections.** Start at the whole cube. Each state keeps the distinct proper restrictions of the original domains to the parent, of size at least fourteen. Intersect each with the current mask, dropping full and small restrictions, and merge equal results before recursion. If a parent restriction was full, it is full on every descendant. If small, it remains small. Equal restrictions stay equal. Nonspanning masks cannot acquire a spanning descendant. These observations justify the entire recursion even when the same orbit can be reached by different paths.
3. **Check orbits.** The key uses a point first, unlike the column-pair sorting used in the original search. For each possible origin in the support count the points at projective distances one and two, retaining all origins with maximal ordered score. Translate such an origin to the all-positive point by sign changes. The relative projective points have unique representatives with at most three negatives since seven is odd. Color each axis by its incidence counts among the one-, two- and three-negative points. Try every ordering sorting these colors, including every order within ties. Normalize the last coordinate positive and take the smallest mask over these choices. Every image is an actual signed coordinate transformation. The scores and axis colors are equivariant, so equivalent masks have the same key. Identical keys cannot conflate inequivalent masks. The domain family is invariant under these transformations, so processing one orbit representative suffices for all subsequent intersections.
4. **Recover column families without using the domain multiplicities.** In each spanning section, invertible column operations over the field put seven selected rows in identity form. Loop over the 64 choices of their signs up to reversal and retain the assignments extending to signs on every row. The determinant argument proves these are precisely the real compatible tests. This determines the full smaller-side count even when many forms had identical domains. For each line of the candidate file solve the same problem in its supplied coordinates and compare the entire sorted list of projective sign columns with the supplied columns. This check links the alleged columns to the point mask, beyond checking the rank of the displayed matrix.
5. **Compare sets.** Require a distinct key for each supplied support and erase the matching key for each generated spanning section with a≥b≥14. Reject a missing key immediately and reject any extra key at the end. This enforces exact coverage independently of the recorded totals. A signed coordinate transformation permutes rows and may reverse their signs, and induces a bijection of the complete projective test families. Hence a map checked on a supplied representative of the key covers every generated support with that key.

For completeness, each maximal rank-seven sign system with both sides at least fourteen is among these intersections. It has every compatible column, and its row set is exactly the intersection of those columns' sign domains. Otherwise it could be extended without changing rank. Conversely every spanning intersection includes the coordinate tests and is unchanged by taking all compatible tests and intersecting again. Chronology of maximal completion and the pivot matter only in the separate reduction to the bordered problem. Adding types preserves the original pivot, and the verified partitions restrict to submatrices.

## Observed checks

I obtained 90 spanning shapes meeting the cutoff, 841,899 projective columns and 805,395 distinct domains. There were 5,790,416 transitions before orbit reduction and 164,781 spanning support orbits including the full cube.

| Smaller side exactly | Candidate orbits | At least this side |
|---:|---:|---:|
| 14 | 32,728 | 52,777 |
| 15 | 17,937 | 20,049 |
| 16 | 1,976 | 2,112 |
| 17 | 109 | 136 |
| 18 | 27 | 27 |
| 19 | 0 | 0 |

Regenerating all four census files reproduced them byte for byte. Both GCC and Clang gave the same output, recorded in `reports/cover.txt`. One serial run took about seven seconds for the independent traversal and eleven seconds including compilation and the maps and rectangles. I also removed a candidate while retaining the old header and footer, which failed with an uncovered support. Replacing a column by another listed column failed the column-family test. Applying a nontrivial signed coordinate permutation to all masks with the corresponding row reversals passed the support check. These are computational checks, not a Lean formalization of exhaustiveness. The independent search still uses the same mathematical reduction to maximal systems. Counts of coordinate orbits should not be interpreted as counts up to arbitrary basis changes.

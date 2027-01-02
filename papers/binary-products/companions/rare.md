# Removing a scarce letter

**EXPERIMENTAL AI PRODUCTION.** [RareLetter.lean](../../../FiniteMath/Extensions/RareLetter.lean) proves the deletion step in [the constant-rectangle argument](grid-products.pdf) for matrices of arbitrary finite shape over a field. It includes the rank bound for the polynomial used to detect the scarce letter.

## Main statement

Open the theorem `GridProduct.remove_letter`. Take a matrix $A$ whose entries lie in $S\cup\{b\}$, with $b\notin S$. Put $r=\operatorname{rank}A$ and $d=|S|$. If
$$
   4(r+1)^d\,\#\{(i,j):A_{ij}=b\}
     \ \le\ (\#\text{rows})(\#\text{columns}),
$$
then there is a rectangle retaining at least half of each list and taking values only in $S$. This is a statement about labelled positions, so repeated rows and columns present no problem. The paper first uses a real projection separating the letters. The result in Lean starts with the matrix on which the deletion is performed.

## Reading the proof

| Declaration in `GridProduct` | Step |
| --- | --- |
| `light` | At least half the rows have support size at most the column count divided by twice the rank bound. |
| `common_zero` | Choose a spanning subfamily of these rows. Delete the union of their supports and use linearity on the columns left. |
| `sparse_rectangle` | Combine the two counts for a general sparse matrix. |
| `pointwise_rank` | The row space of the entrywise product lies in the span of pairwise products of basis rows. |
| `rank_shifted` | Subtracting the same scalar from all entries adds at most one dimension. |
| `avoid_rank` | Multiply the shifts by all letters in $S$ to obtain rank at most $(r+1)^d$. |
| `remove_letter` | The polynomial product is nonzero exactly at occurrences of $b$. |

A convenient proof-reading order is `remove_letter`, then `avoid_rank` and `sparse_rectangle`. Each uses a different property of the same detecting polynomial. No division by its nonzero value at $b$ is needed.

This file does not formalise the mean-increment bound, the potential integral, the product or classification theorem, or the finite enumerations. The earlier [ternary bound](polar.md) and [mixed differences](../../../FiniteMath/Extensions/MixedDifferences.lean) have separate scopes.

## Replay

Use the root Lean project and its pinned Mathlib. From the repository root, run

~~~sh
lake build FiniteMath.Extensions.RareLetter
~~~

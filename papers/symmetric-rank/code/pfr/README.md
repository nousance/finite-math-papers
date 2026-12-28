# Paper 11 with the covering theorem supplied

This optional Lake package proves the two estimates of Theorems 1.1 and 8.1 with the additive covering hypothesis discharged. It uses the same Lean and Mathlib revisions as the root project. Its extra dependency is the [PFR project at the pinned revision](https://github.com/teorth/pfr/tree/9a7368ad4550d2c5c2b7a0d4ee256571c24aa553). It leaves the root build and the comparisons under explicit hypotheses available.

## Read the statements first

* [Challenge.lean](Paper11/SharpRate/Challenge.lean) states the count and probability estimates using only Mathlib. The two Boolean arguments choose the diagonal convention and exact or cumulative rank. In the probability statement the cost is the negative base-two logarithm. The bound on its two sides can differ.
* [Solution.lean](Paper11/SharpRate/Solution.lean) proves `Paper11.covering` for every prime. It uses [`torsion_PFR`](https://github.com/teorth/pfr/blob/9a7368ad4550d2c5c2b7a0d4ee256571c24aa553/PFR/TorsionEndgame.lean#L974) with the additive group of a vector space over the prime field. Its exponent divides the prime. Every additive subgroup is a linear subspace here. Converting the coset count to the required form gives the covering exponent $256p^3+1$. The proof specializes to three for `binary_count_unconditional` and `biased_rate_unconditional`.
* [Inputs.lean](Paper11/Inputs.lean) supplies the same input to the rectangle, sample recovery and naming results. Only the two final estimates are targets in this package’s [Comparator configuration](Paper11/SharpRate/comparator.json). The coordinate choices in the earlier [root comparison](../../../../Review/SymmSharpRate/Challenge.lean) are unchanged.

## Reproduce from the repository

Run the following from this directory. The relative dependency points at the root of the checkout. Use the committed manifest and the matching toolchain. The first build downloads external dependencies.

~~~sh
lake exe cache get
lake build
lake env lean Check.lean
lake env leanchecker --fresh Paper11
lake comparator --config Paper11/SharpRate/comparator.json --json
~~~

[Check.lean](Check.lean) prints the axioms of all six declarations. Expect only `propext`, `Classical.choice` and `Quot.sound`. Fresh replay and statement comparison are separate checks. The last command requires Comparator and its sandbox to work on the host. The configuration itself does not request additional kernels.

The 28 December 2026 run built the package and replayed `Paper11` with `--fresh`. Both targets also passed local comparisons with Lean, NanoDa and con-ron using a diagnostic configuration. The container could not create the inner sandbox. A sandboxed comparison and a human statement check remain open.

The rank-conditioned structure and tail theorems in Section 9 require further arguments. The separate [principal nullity](../../../../Review/SymmNullity/Challenge.lean) and [separation](../../../../Review/SymmSeparation/Challenge.lean) comparisons cover individual steps there.

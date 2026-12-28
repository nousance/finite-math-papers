module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Deleting a dependent row keeps the kernel and the rank

Deterministic linear algebra used in
`docs/review-deliverables/2026-12-17/uniform-corank-target/proof.md`:

* Section 5, Proposition 4, Case 1: "Take i with y_i ≠ 0 for some y ∈ ℒ. Then
  r_i is in the span of the other rows, so ker W_i = 𝒦", and the first bullet
  "W_i is (n−1) × n of rank at most n − k".
* Section 6, the reduced matrix M′, first bullet: "rank M′ = rank M, because
  the removed rows and columns are zero or copies up to sign."
* Section 8, Step 1, Case 1: "W_i has ... the same kernel as M".

Nothing here is probabilistic. The matrices have entries in an arbitrary
field `K`, rows indexed by a finite type `m` and columns by a finite type
`n`. The matrix with row `i` removed is
`A.submatrix (Subtype.val : {j // j ≠ i} → m) id`, and the matrix with column
`k` removed is `A.submatrix id (Subtype.val : {l // l ≠ k} → n)`.
-/

namespace UniformCorank

open Matrix Module

variable {K : Type*} [Field K]
variable {m n : Type*} [Fintype n]

/-- Two matrices with the same column index type and the same right kernel
have the same rank (rank–nullity). Auxiliary to T1(b), T2. -/
theorem rank_eq_of_ker_mulVecLin_eq {m' : Type*} (A : Matrix m n K) (A' : Matrix m' n K)
    (h : LinearMap.ker A'.mulVecLin = LinearMap.ker A.mulVecLin) :
    A'.rank = A.rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker A'.mulVecLin
  rw [finrank_range_mulVecLin] at h1 h2
  rw [h] at h2
  omega

section DeletedRow

variable [Fintype m]

/-- **T1(a), pointwise form.** If `y` is a left kernel vector of `A` with
`y i ≠ 0`, then every `x` orthogonal to all rows of `A` other than row `i`
is orthogonal to row `i` as well.

Supports proof.md §5, Proposition 4, Case 1: "Take i with y_i ≠ 0 for some
y ∈ ℒ. Then r_i is in the span of the other rows, so ker W_i = 𝒦", and the
fourth bullet there, "⟨r_i, Y(W_i)⟩ = 0". -/
theorem deleted_row_dotProduct_eq_zero (A : Matrix m n K) (y : m → K)
    (hy : y ᵥ* A = 0) {i : m} (hi : y i ≠ 0) (x : n → K)
    (hx : ∀ j, j ≠ i → A j ⬝ᵥ x = 0) : A i ⬝ᵥ x = 0 := by
  classical
  have h0 : y ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, hy, zero_dotProduct]
  have h1 : y ⬝ᵥ (A *ᵥ x) = y i * (A i ⬝ᵥ x) := by
    rw [dotProduct, Finset.sum_eq_single i]
    · rfl
    · intro j _ hj
      have : (A *ᵥ x) j = 0 := hx j hj
      rw [this, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h1] at h0
  exact (mul_eq_zero.mp h0).resolve_left hi

variable [DecidableEq m]

/-- **T1(a), `mulVec` form.** With `y ᵥ* A = 0` and `y i ≠ 0`, the matrix
with row `i` removed kills exactly the vectors that `A` kills.

Supports proof.md §5, Proposition 4, Case 1: "so ker W_i = 𝒦". -/
theorem deleted_row_mulVec_eq_zero_iff (A : Matrix m n K) (y : m → K)
    (hy : y ᵥ* A = 0) {i : m} (hi : y i ≠ 0) (x : n → K) :
    (A.submatrix (Subtype.val : {j // j ≠ i} → m) id) *ᵥ x = 0 ↔ A *ᵥ x = 0 := by
  constructor
  · intro h
    have hx : ∀ j, j ≠ i → A j ⬝ᵥ x = 0 := fun j hj => congrFun h ⟨j, hj⟩
    funext j
    by_cases hj : j = i
    · subst hj
      exact deleted_row_dotProduct_eq_zero A y hy hi x hx
    · exact hx j hj
  · intro h
    funext j
    exact congrFun h j.1

/-- **T1(a), kernel form.** With `y ᵥ* A = 0` and `y i ≠ 0`, the matrix with
row `i` removed has the same right kernel as `A`.

Supports proof.md §5, Proposition 4, Case 1: "so ker W_i = 𝒦", used for the
third bullet "W_i has no column-elementary event, since ker W_i = ker M", and
§8, Step 1, Case 1: "W_i has ... the same kernel as M". -/
theorem deleted_row_ker_eq (A : Matrix m n K) (y : m → K)
    (hy : y ᵥ* A = 0) {i : m} (hi : y i ≠ 0) :
    LinearMap.ker (A.submatrix (Subtype.val : {j // j ≠ i} → m) id).mulVecLin =
      LinearMap.ker A.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  exact deleted_row_mulVec_eq_zero_iff A y hy hi x

/-- **T1(b).** With `y ᵥ* A = 0` and `y i ≠ 0`, removing row `i` does not
change the rank.

Supports proof.md §5, Proposition 4, Case 1, first bullet: "W_i is
(n−1) × n of rank at most n − k = (n−1) − (k−1)", and Lemma 3: "Delete from B
one row in the support of y; the remaining (m−1) × n′ matrix B′ has the same
rank as B". -/
theorem deleted_row_rank_eq (A : Matrix m n K) (y : m → K)
    (hy : y ᵥ* A = 0) {i : m} (hi : y i ≠ 0) :
    (A.submatrix (Subtype.val : {j // j ≠ i} → m) id).rank = A.rank :=
  rank_eq_of_ker_mulVecLin_eq A _ (deleted_row_ker_eq A y hy hi)

omit [Fintype n] in
/-- The left kernel vector `e_{i'} − c e_i` witnessing that row `i'` is `c`
times row `i`. Auxiliary to T2. -/
theorem proportional_row_vecMul_eq_zero (A : Matrix m n K) {i i' : m} (c : K)
    (hrow : A i' = c • A i) :
    (Pi.single i' (1 : K) - c • Pi.single i (1 : K)) ᵥ* A = 0 := by
  rw [sub_vecMul, smul_vecMul, single_one_vecMul, single_one_vecMul]
  funext k
  have h : A i' k = c • A i k := congrFun hrow k
  change A i' k - c • A i k = 0
  rw [h, sub_self]

/-- **T2, kernel form.** If `i ≠ i'` and row `i'` is `c` times row `i`, then
removing row `i'` does not change the right kernel.

This is the kernel statement behind proof.md §6, the reduced matrix M′, first
bullet: "rank M′ = rank M, because the removed rows and columns are zero or
copies up to sign" (`c = 1`, `c = −1`). proof.md uses only the rank form,
`proportional_row_rank_eq`, which follows from this one. -/
theorem proportional_row_ker_eq (A : Matrix m n K) {i i' : m} (hne : i ≠ i')
    (c : K) (hrow : A i' = c • A i) :
    LinearMap.ker (A.submatrix (Subtype.val : {j // j ≠ i'} → m) id).mulVecLin =
      LinearMap.ker A.mulVecLin := by
  refine deleted_row_ker_eq A _ (proportional_row_vecMul_eq_zero A c hrow) ?_
  simp [hne]

/-- **T2, `mulVec` form.** If `i ≠ i'` and row `i'` is `c` times row `i`,
then the matrix with row `i'` removed kills exactly the vectors that `A`
kills. Same role as `proportional_row_ker_eq` (proof.md §6, first bullet on
M′). -/
theorem proportional_row_mulVec_eq_zero_iff (A : Matrix m n K) {i i' : m}
    (hne : i ≠ i') (c : K) (hrow : A i' = c • A i) (x : n → K) :
    (A.submatrix (Subtype.val : {j // j ≠ i'} → m) id) *ᵥ x = 0 ↔ A *ᵥ x = 0 := by
  refine deleted_row_mulVec_eq_zero_iff A _ (proportional_row_vecMul_eq_zero A c hrow) ?_ x
  simp [hne]

/-- **T2, rank form.** If `i ≠ i'` and row `i'` is `c` times row `i`, then
removing row `i'` does not change the rank.

Supports proof.md §6, the reduced matrix M′, first bullet: "rank M′ = rank M,
because the removed rows and columns are zero or copies up to sign." -/
theorem proportional_row_rank_eq (A : Matrix m n K) {i i' : m} (hne : i ≠ i')
    (c : K) (hrow : A i' = c • A i) :
    (A.submatrix (Subtype.val : {j // j ≠ i'} → m) id).rank = A.rank :=
  rank_eq_of_ker_mulVecLin_eq A _ (proportional_row_ker_eq A hne c hrow)

/-- **T2, equal rows (`c = 1`).** Removing a row equal to another row does
not change the rank. Supports proof.md §6, first bullet on M′. -/
theorem equal_row_rank_eq (A : Matrix m n K) {i i' : m} (hne : i ≠ i')
    (hrow : A i' = A i) :
    (A.submatrix (Subtype.val : {j // j ≠ i'} → m) id).rank = A.rank :=
  proportional_row_rank_eq A hne 1 (by rw [one_smul]; exact hrow)

/-- **T2, opposite rows (`c = −1`).** Removing a row opposite to another row
does not change the rank. Supports proof.md §6, first bullet on M′. -/
theorem opposite_row_rank_eq (A : Matrix m n K) {i i' : m} (hne : i ≠ i')
    (hrow : A i' = -A i) :
    (A.submatrix (Subtype.val : {j // j ≠ i'} → m) id).rank = A.rank :=
  proportional_row_rank_eq A hne (-1) (by rw [neg_one_smul]; exact hrow)

/-- **Zero row.** Removing a zero row changes neither the right kernel nor
the rank. This is the case "zero" of proof.md §6, first bullet on M′: "the
removed rows and columns are zero or copies up to sign." It is T1 with
`y = e_{i'}`. -/
theorem zero_row_ker_eq (A : Matrix m n K) {i' : m} (hrow : A i' = 0) :
    LinearMap.ker (A.submatrix (Subtype.val : {j // j ≠ i'} → m) id).mulVecLin =
      LinearMap.ker A.mulVecLin := by
  refine deleted_row_ker_eq A (Pi.single i' (1 : K)) ?_ ?_
  · rw [single_one_vecMul]
    exact hrow
  · simp

/-- **Zero row, rank form.** See `zero_row_ker_eq`. -/
theorem zero_row_rank_eq (A : Matrix m n K) {i' : m} (hrow : A i' = 0) :
    (A.submatrix (Subtype.val : {j // j ≠ i'} → m) id).rank = A.rank :=
  rank_eq_of_ker_mulVecLin_eq A _ (zero_row_ker_eq A hrow)

end DeletedRow

section DeletedColumn

variable [Fintype m] [DecidableEq n]

/-- **T2, column version of the rank statement.** If `k ≠ k'` and column
`k'` is `c` times column `k`, then removing column `k'` does not change the
rank.

Supports proof.md §6, the reduced matrix M′, first bullet: "rank M′ = rank M,
because the removed rows and columns are zero or copies up to sign." -/
theorem proportional_col_rank_eq (A : Matrix m n K) {k k' : n} (hne : k ≠ k')
    (c : K) (hcol : ∀ j, A j k' = c * A j k) :
    (A.submatrix id (Subtype.val : {l // l ≠ k'} → n)).rank = A.rank := by
  have hrow : Aᵀ k' = c • Aᵀ k := by
    funext j
    simpa using hcol j
  have h := proportional_row_rank_eq Aᵀ hne c hrow
  rw [← transpose_submatrix, rank_transpose, rank_transpose] at h
  exact h

/-- **T2, equal columns.** Removing a column equal to another column does not
change the rank. Supports proof.md §6, first bullet on M′. -/
theorem equal_col_rank_eq (A : Matrix m n K) {k k' : n} (hne : k ≠ k')
    (hcol : ∀ j, A j k' = A j k) :
    (A.submatrix id (Subtype.val : {l // l ≠ k'} → n)).rank = A.rank :=
  proportional_col_rank_eq A hne 1 (fun j => by rw [one_mul]; exact hcol j)

/-- **T2, opposite columns.** Removing a column opposite to another column
does not change the rank. Supports proof.md §6, first bullet on M′. -/
theorem opposite_col_rank_eq (A : Matrix m n K) {k k' : n} (hne : k ≠ k')
    (hcol : ∀ j, A j k' = -A j k) :
    (A.submatrix id (Subtype.val : {l // l ≠ k'} → n)).rank = A.rank :=
  proportional_col_rank_eq A hne (-1) (fun j => by rw [neg_one_mul]; exact hcol j)

/-- **Zero column.** Removing a zero column does not change the rank.
Supports proof.md §6, first bullet on M′ (the case "zero"). -/
theorem zero_col_rank_eq (A : Matrix m n K) {k' : n} (hcol : ∀ j, A j k' = 0) :
    (A.submatrix id (Subtype.val : {l // l ≠ k'} → n)).rank = A.rank := by
  have hrow : Aᵀ k' = 0 := by
    funext j
    simpa using hcol j
  have h := zero_row_rank_eq Aᵀ hrow
  rw [← transpose_submatrix, rank_transpose, rank_transpose] at h
  exact h

end DeletedColumn

end UniformCorank

module

public import Review.Tikhomirov.Levy
public import Review.Tikhomirov.Reduction.Distance
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Formula (3.1) for the Bernoulli matrix `B_n(p) + s 1 1ᵀ`

What the proof of Theorem A uses together with formula (3.1) (TeX 1926-1975).

(a) Symmetries of the law `bernMat`: invariance under permutations of the
columns (`prob_bernMat_permCols`), of the rows (`prob_bernMat_permRows`) and
under transposition (`prob_bernMat_swap`); the same for the shifted real matrix
(`prob_shiftMat_permCols`, `prob_shiftMat_permRows`, `prob_shiftMat_transpose`).
`bernMat_eq_prod_cols`: the weight is also the product over the columns, so
the columns are independent Bernoulli vectors.

(b) Unit normals: `exists_unit_normal_of_ne` (a unit vector orthogonal to all
columns but one of a square matrix), `exists_unit_normal_rect` (to the `n`
columns of an `(n+1) × n` matrix), and the selection `unitNormal s W`, a
function of the first `n` columns `W` of the outcome.

(c) The specialization of formula (3.1): `prob_smin_shiftMat_le` (any selection
`Y(M)` of unit normals), `prob_smin_shiftMat_le_firstCols` (a selection that
is a function of the first `n` columns, as in TeX 1939-1940),
`prob_smin_shiftMat_le_unitNormal`.

(d) Independence of the last column from the others, in the form of an exact
conditional identity: `prob_bernMat_split` (Fubini for an event
`G(first n columns, last column)`), the marginal `prob_bernMat_firstCols`, the
conditional bound `prob_bernMat_and_le`, and for the inner product with the
last column of the shifted matrix `prob_lastCol_inner_eq` and
`prob_lastCol_inner_le`. The last one is the step of TeX 1960-1970 in one
application: if `L(∑ b_i Y_i, u) ≤ c` whenever the first `n` columns satisfy
`H`, then `P{H and |⟨col_last, Y⟩| ≤ u} ≤ c P{H}`.

`bernMat` is a product over rows of products over columns; the last column is
split off inside each row (`bernMat_split`), so no transposition is needed for
(d).
-/

namespace Tikhomirov.Reduction

open Finset

noncomputable section

/-! ## Change of variables in a finite law -/

/-- Change of variables: if `e` carries the weight `μ` to the weight `μ'`, the
probability of `E ∘ e` under `μ` is the probability of `E` under `μ'`. -/
theorem prob_comp_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') {μ : Ω → ℝ}
    {μ' : Ω' → ℝ} (h : ∀ ω, μ' (e ω) = μ ω) (E : Ω' → Prop) :
    prob μ (fun ω => E (e ω)) = prob μ' E := by
  calc prob μ (fun ω => E (e ω)) = ∑ ω, μ' (e ω) * ind (E (e ω)) :=
        sum_congr rfl fun ω _ => by rw [h]
    _ = prob μ' E := e.sum_comp fun ω' => μ' ω' * ind (E ω')

/-- The probability of an event that does not depend on the outcome. -/
theorem prob_const_event {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (P : Prop) :
    prob μ (fun _ => P) = (∑ ω, μ ω) * ind P := by
  unfold prob
  rw [sum_mul]

/-! ## (a) Symmetries of the Bernoulli matrix law -/

section Symmetry

variable {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem bernVec_comp_equiv (p : ℝ) (σ : κ ≃ κ') (v : κ' → Bool) :
    bernVec p κ (fun j => v (σ j)) = bernVec p κ' v := by
  simp only [bernVec, piW]
  exact σ.prod_comp fun j => bern p (v j)

/-- The weight of a Bernoulli matrix is invariant under reindexing of the
columns. -/
theorem bernMat_comp_cols (p : ℝ) (σ : κ ≃ κ') (M : ι → κ' → Bool) :
    bernMat p ι κ (fun i j => M i (σ j)) = bernMat p ι κ' M := by
  simp only [bernMat, piW]
  exact prod_congr rfl fun i _ => bernVec_comp_equiv p σ (M i)

/-- The weight of a Bernoulli matrix is invariant under reindexing of the
rows. -/
theorem bernMat_comp_rows (p : ℝ) (τ : ι ≃ ι') (M : ι' → κ → Bool) :
    bernMat p ι κ (fun i => M (τ i)) = bernMat p ι' κ M := by
  simp only [bernMat, piW]
  exact τ.prod_comp fun i => bernVec p κ (M i)

/-- The weight of a Bernoulli matrix is invariant under transposition. -/
theorem bernMat_swap (p : ℝ) (M : ι → κ → Bool) :
    bernMat p κ ι (fun j i => M i j) = bernMat p ι κ M := by
  simp only [bernMat, bernVec, piW]
  exact prod_comm

/-- The weight of a Bernoulli matrix is the product over the columns of the
weights of Bernoulli vectors: the columns are independent Bernoulli vectors
(the definition of `bernMat` is the product over the rows). -/
theorem bernMat_eq_prod_cols (p : ℝ) (M : ι → κ → Bool) :
    bernMat p ι κ M = ∏ j, bernVec p ι (fun i => M i j) :=
  (bernMat_swap p M).symm

/-- Permutation of the columns of an outcome. -/
def permCols (ι : Type*) {κ : Type*} (σ : Equiv.Perm κ) : (ι → κ → Bool) ≃ (ι → κ → Bool) where
  toFun M := fun i j => M i (σ j)
  invFun M := fun i j => M i (σ.symm j)
  left_inv M := by funext i j; simp
  right_inv M := by funext i j; simp

/-- Permutation of the rows of an outcome. -/
def permRows {ι : Type*} (κ : Type*) (τ : Equiv.Perm ι) : (ι → κ → Bool) ≃ (ι → κ → Bool) where
  toFun M := fun i => M (τ i)
  invFun M := fun i => M (τ.symm i)
  left_inv M := by funext i; simp
  right_inv M := by funext i; simp

/-- Transposition of an outcome. -/
def swapEquiv (ι κ : Type*) : (ι → κ → Bool) ≃ (κ → ι → Bool) where
  toFun M := fun j i => M i j
  invFun M := fun i j => M j i
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq ι] [DecidableEq κ]

/-- The law of a Bernoulli matrix is invariant under permutations of the
columns. -/
theorem prob_bernMat_permCols (p : ℝ) (σ : Equiv.Perm κ) (E : (ι → κ → Bool) → Prop) :
    prob (bernMat p ι κ) (fun M => E fun i j => M i (σ j)) = prob (bernMat p ι κ) E :=
  prob_comp_equiv (permCols ι σ) (fun M => bernMat_comp_cols p σ M) E

/-- The law of a Bernoulli matrix is invariant under permutations of the
rows. -/
theorem prob_bernMat_permRows (p : ℝ) (τ : Equiv.Perm ι) (E : (ι → κ → Bool) → Prop) :
    prob (bernMat p ι κ) (fun M => E fun i => M (τ i)) = prob (bernMat p ι κ) E :=
  prob_comp_equiv (permRows κ τ) (fun M => bernMat_comp_rows p τ M) E

/-- The law of a Bernoulli matrix is invariant under transposition. -/
theorem prob_bernMat_swap (p : ℝ) (E : (κ → ι → Bool) → Prop) :
    prob (bernMat p ι κ) (fun M => E fun j i => M i j) = prob (bernMat p κ ι) E :=
  prob_comp_equiv (swapEquiv ι κ) (fun M => bernMat_swap p M) E

end Symmetry

/-! ### The shifted real matrix -/

theorem shiftMat_submatrix {m n m' n' : ℕ} (s : ℝ) (M : Fin m → Fin n → Bool)
    (r : Fin m' → Fin m) (c : Fin n' → Fin n) :
    (shiftMat s M).submatrix r c = shiftMat s (fun i j => M (r i) (c j)) := by
  ext i j
  simp only [shiftMat, Matrix.submatrix_apply, Matrix.of_apply]

theorem shiftMat_transpose {m n : ℕ} (s : ℝ) (M : Fin m → Fin n → Bool) :
    (shiftMat s M).transpose = shiftMat s (fun j i => M i j) := by
  ext i j
  simp only [shiftMat, Matrix.transpose_apply, Matrix.of_apply]

/-- `B + s 1 1ᵀ` has a law invariant under permutations of the columns. -/
theorem prob_shiftMat_permCols (p s : ℝ) {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (E : Matrix (Fin m) (Fin n) ℝ → Prop) :
    prob (bernMat p (Fin m) (Fin n)) (fun M => E ((shiftMat s M).submatrix id σ))
      = prob (bernMat p (Fin m) (Fin n)) (fun M => E (shiftMat s M)) := by
  have key : ∀ M : Fin m → Fin n → Bool,
      (shiftMat s M).submatrix id σ = shiftMat s (fun i j => M i (σ j)) :=
    fun M => shiftMat_submatrix s M id σ
  simp only [key]
  exact prob_bernMat_permCols p σ fun M => E (shiftMat s M)

/-- `B + s 1 1ᵀ` has a law invariant under permutations of the rows. -/
theorem prob_shiftMat_permRows (p s : ℝ) {m n : ℕ} (τ : Equiv.Perm (Fin m))
    (E : Matrix (Fin m) (Fin n) ℝ → Prop) :
    prob (bernMat p (Fin m) (Fin n)) (fun M => E ((shiftMat s M).submatrix τ id))
      = prob (bernMat p (Fin m) (Fin n)) (fun M => E (shiftMat s M)) := by
  have key : ∀ M : Fin m → Fin n → Bool,
      (shiftMat s M).submatrix τ id = shiftMat s (fun i => M (τ i)) :=
    fun M => shiftMat_submatrix s M τ id
  simp only [key]
  exact prob_bernMat_permRows p τ fun M => E (shiftMat s M)

/-- The transpose of `B + s 1 1ᵀ` has the law of `B' + s 1 1ᵀ` for a Bernoulli
matrix `B'` of the transposed shape. -/
theorem prob_shiftMat_transpose (p s : ℝ) {m n : ℕ} (E : Matrix (Fin n) (Fin m) ℝ → Prop) :
    prob (bernMat p (Fin m) (Fin n)) (fun M => E (shiftMat s M).transpose)
      = prob (bernMat p (Fin n) (Fin m)) (fun M => E (shiftMat s M)) := by
  simp only [shiftMat_transpose]
  exact prob_bernMat_swap p fun M => E (shiftMat s M)

/-! ## (b) Unit normals -/

/-- A nonzero vector divided by its Euclidean norm is a unit vector. -/
theorem normalize_mem_sphere {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) :
    (fun i => v i / l2norm v) ∈ sphere N := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hv
  have hi0' : v i0 ≠ 0 := hi0
  have h1 : 0 < v i0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hi0').symm
  have hs : 0 < ∑ i, v i ^ 2 :=
    lt_of_lt_of_le h1
      (single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg (v i)) (mem_univ i0))
  have h : ∑ i, (v i / l2norm v) ^ 2 = 1 := by
    unfold l2norm
    simp only [div_pow, Real.sq_sqrt hs.le]
    rw [← sum_div, div_self hs.ne']
  exact h

theorem sum_mul_div {N : ℕ} (a v : Fin N → ℝ) (c : ℝ) :
    ∑ i, a i * (v i / c) = (∑ i, a i * v i) / c := by
  rw [sum_div]
  exact sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm

/-- For a square real matrix and a column index `k` there is a unit vector
orthogonal to all columns other than the `k`-th (the matrix whose rows are
those columns, with a zero row in place `k`, is singular). -/
theorem exists_unit_normal_of_ne {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) :
    ∃ Z ∈ sphere N, ∀ j, j ≠ k → ∑ i, A i j * Z i = 0 := by
  have hdet : (Matrix.of fun j i => if j = k then 0 else A i j :
      Matrix (Fin N) (Fin N) ℝ).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero k fun i => by simp
  obtain ⟨v, hv, hCv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨fun i => v i / l2norm v, normalize_mem_sphere hv, fun j hj => ?_⟩
  have h := congrFun hCv j
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_eq_right hj, Pi.zero_apply] at h
  show ∑ i, A i j * (v i / l2norm v) = 0
  rw [sum_mul_div, h, zero_div]

/-- For every real `(n+1) × (n+1)` matrix there is a unit vector orthogonal to
its first `n` columns. -/
theorem exists_unit_normal_last {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∃ Y ∈ sphere (n + 1), ∀ j, j ≠ Fin.last n → ∑ i, A i j * Y i = 0 :=
  exists_unit_normal_of_ne A (Fin.last n)

/-- For every real `(n+1) × n` matrix there is a unit vector orthogonal to its
columns. -/
theorem exists_unit_normal_rect {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    ∃ Y ∈ sphere (n + 1), ∀ j, ∑ i, B i j * Y i = 0 := by
  obtain ⟨Y, hY, h⟩ := exists_unit_normal_of_ne
    (Matrix.of fun i => Fin.snoc (α := fun _ => ℝ) (B i) 0) (Fin.last n)
  refine ⟨Y, hY, fun j => ?_⟩
  have h2 := h (Fin.castSucc j) (Fin.castSucc_lt_last j).ne
  simp only [Matrix.of_apply, Fin.snoc_castSucc] at h2
  exact h2

/-- The first `n` columns of an outcome with `n + 1` columns. -/
def firstCols {ι : Type*} {n : ℕ} (M : ι → Fin (n + 1) → Bool) : ι → Fin n → Bool :=
  fun i j => M i (Fin.castSucc j)

/-- The last column of an outcome with `n + 1` columns. -/
def lastCol {ι : Type*} {n : ℕ} (M : ι → Fin (n + 1) → Bool) : ι → Bool :=
  fun i => M i (Fin.last n)

theorem shiftMat_castSucc {m n : ℕ} (s : ℝ) (M : Fin m → Fin (n + 1) → Bool) (i : Fin m)
    (j : Fin n) : shiftMat s M i (Fin.castSucc j) = shiftMat s (firstCols M) i j := by
  simp only [shiftMat, Matrix.of_apply, firstCols]

/-- A selection of unit normals: for the first `n` columns `W` of an outcome,
a unit vector orthogonal to the `n` columns of `W + s 1 1ᵀ`. It is a function
of `W` alone, as the vector `Y_n` of TeX 1939-1940. -/
def unitNormal (s : ℝ) {n : ℕ} (W : Fin (n + 1) → Fin n → Bool) : Fin (n + 1) → ℝ :=
  Classical.choose (exists_unit_normal_rect (shiftMat s W))

theorem unitNormal_mem_sphere (s : ℝ) {n : ℕ} (W : Fin (n + 1) → Fin n → Bool) :
    unitNormal s W ∈ sphere (n + 1) :=
  (Classical.choose_spec (exists_unit_normal_rect (shiftMat s W))).1

theorem unitNormal_orth (s : ℝ) {n : ℕ} (W : Fin (n + 1) → Fin n → Bool) (j : Fin n) :
    ∑ i, shiftMat s W i j * unitNormal s W i = 0 :=
  (Classical.choose_spec (exists_unit_normal_rect (shiftMat s W))).2 j

/-! ## (c) Formula (3.1) for `B_{n+1}(p) + s 1 1ᵀ` -/

/-- Formula (3.1) for `B_{n+1}(p) + s 1 1ᵀ` (first display of TeX 1934-1938,
before Proposition 3.6 is applied), for any selection `Y(M)` of unit vectors
orthogonal to the first `n` columns. -/
theorem prob_smin_shiftMat_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) {n : ℕ}
    (Y : (Fin (n + 1) → Fin (n + 1) → Bool) → Fin (n + 1) → ℝ)
    (hY : ∀ M, Y M ∈ sphere (n + 1))
    (horth : ∀ M, ∀ j : Fin (n + 1), j ≠ Fin.last n → ∑ i, shiftMat s M i j * Y M i = 0)
    {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) (t : ℝ) :
    prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => smin (shiftMat s M) ≤ t / Real.sqrt ((n : ℝ) + 1))
      ≤ prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
          (fun M => ∃ x ∈ Comp (n + 1) δ ν,
            l2norm ((shiftMat s M).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
        + δ⁻¹ * prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
            (fun M => |∑ i, shiftMat s M i (Fin.last n) * Y M i| ≤ t / ν) :=
  prob_smin_le (isLaw_bernMat hp0 hp1 (Fin (n + 1)) (Fin (n + 1))).nonneg
    (fun M => shiftMat s M) (fun σ E => prob_shiftMat_permCols p s σ E) Y hY horth hδ hν t

/-- Formula (3.1) for `B_{n+1}(p) + s 1 1ᵀ` with a normal vector that is a
function of the first `n` columns (TeX 1934-1940). -/
theorem prob_smin_shiftMat_le_firstCols {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) {n : ℕ}
    (Y : (Fin (n + 1) → Fin n → Bool) → Fin (n + 1) → ℝ)
    (hY : ∀ W, Y W ∈ sphere (n + 1))
    (horth : ∀ W, ∀ j : Fin n, ∑ i, shiftMat s W i j * Y W i = 0)
    {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) (t : ℝ) :
    prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => smin (shiftMat s M) ≤ t / Real.sqrt ((n : ℝ) + 1))
      ≤ prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
          (fun M => ∃ x ∈ Comp (n + 1) δ ν,
            l2norm ((shiftMat s M).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
        + δ⁻¹ * prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
            (fun M => |∑ i, shiftMat s M i (Fin.last n) * Y (firstCols M) i| ≤ t / ν) := by
  refine prob_smin_shiftMat_le hp0 hp1 s (fun M => Y (firstCols M)) (fun M => hY (firstCols M))
    (fun M j hj => ?_) hδ hν t
  obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
  simp only [shiftMat_castSucc]
  exact horth (firstCols M) j'

/-- Formula (3.1) for `B_{n+1}(p) + s 1 1ᵀ` with the selection `unitNormal`. -/
theorem prob_smin_shiftMat_le_unitNormal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) {n : ℕ}
    {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) (t : ℝ) :
    prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => smin (shiftMat s M) ≤ t / Real.sqrt ((n : ℝ) + 1))
      ≤ prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
          (fun M => ∃ x ∈ Comp (n + 1) δ ν,
            l2norm ((shiftMat s M).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
        + δ⁻¹ * prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
            (fun M => |∑ i, shiftMat s M i (Fin.last n) * unitNormal s (firstCols M) i|
              ≤ t / ν) :=
  prob_smin_shiftMat_le_firstCols hp0 hp1 s (unitNormal s) (unitNormal_mem_sphere s)
    (unitNormal_orth s) hδ hν t

/-! ## (d) The last column is independent of the others -/

section LastColumn

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- An outcome with `n + 1` columns is its first `n` columns and its last
column. -/
def splitLast (ι : Type*) (n : ℕ) :
    (ι → Fin (n + 1) → Bool) ≃ (ι → Fin n → Bool) × (ι → Bool) where
  toFun M := (firstCols M, lastCol M)
  invFun z := fun i => Fin.snoc (α := fun _ => Bool) (z.1 i) (z.2 i)
  left_inv M := by
    funext i j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp [firstCols]
    · simp [lastCol]
  right_inv z := by
    refine Prod.ext ?_ ?_
    · funext i j
      simp [firstCols]
    · funext i
      simp [lastCol]

/-- The weight of a Bernoulli matrix with `n + 1` columns is the weight of its
first `n` columns times the weight of its last column. -/
theorem bernMat_split (p : ℝ) (M : ι → Fin (n + 1) → Bool) :
    bernMat p ι (Fin (n + 1)) M
      = bernMat p ι (Fin n) (firstCols M) * bernVec p ι (lastCol M) := by
  simp only [bernMat, bernVec, piW]
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => Fin.prod_univ_castSucc fun j => bern p (M i j)

variable [DecidableEq ι]

/-- The Bernoulli vector weight has total mass one, for every real `p`. -/
theorem sum_bernVec (p : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∑ v, bernVec p ι v = 1 :=
  (sum_piW (ι := ι) (α := fun _ => Bool) fun _ => bern p).trans
    (prod_eq_one fun _ _ => sum_bern p)

/-- **Fubini for the last column.** Under `bernMat p ι (Fin (n+1))` the last
column is a Bernoulli vector independent of the first `n` columns: the
probability of an event `G(first n columns, last column)` is the average over
the first `n` columns `W` of the probability of `G(W, ·)` under the law of the
last column. -/
theorem prob_bernMat_split (p : ℝ) (G : (ι → Fin n → Bool) → (ι → Bool) → Prop) :
    prob (bernMat p ι (Fin (n + 1))) (fun M => G (firstCols M) (lastCol M))
      = ∑ W, bernMat p ι (Fin n) W * prob (bernVec p ι) (fun v => G W v) := by
  calc prob (bernMat p ι (Fin (n + 1))) (fun M => G (firstCols M) (lastCol M))
      = ∑ M, (fun z : (ι → Fin n → Bool) × (ι → Bool) =>
          bernMat p ι (Fin n) z.1 * bernVec p ι z.2 * ind (G z.1 z.2)) (splitLast ι n M) :=
        sum_congr rfl fun M _ => by
          show bernMat p ι (Fin (n + 1)) M * ind (G (firstCols M) (lastCol M))
            = bernMat p ι (Fin n) (firstCols M) * bernVec p ι (lastCol M)
              * ind (G (firstCols M) (lastCol M))
          rw [bernMat_split]
    _ = ∑ z : (ι → Fin n → Bool) × (ι → Bool),
          bernMat p ι (Fin n) z.1 * bernVec p ι z.2 * ind (G z.1 z.2) :=
        (splitLast ι n).sum_comp fun z : (ι → Fin n → Bool) × (ι → Bool) =>
          bernMat p ι (Fin n) z.1 * bernVec p ι z.2 * ind (G z.1 z.2)
    _ = ∑ W, ∑ v, bernMat p ι (Fin n) W * bernVec p ι v * ind (G W v) :=
        Fintype.sum_prod_type _
    _ = ∑ W, bernMat p ι (Fin n) W * prob (bernVec p ι) (fun v => G W v) :=
        sum_congr rfl fun W _ => by
          unfold prob
          rw [mul_sum]
          exact sum_congr rfl fun v _ => mul_assoc _ _ _

/-- The first `n` columns of a Bernoulli matrix with `n + 1` columns form a
Bernoulli matrix with `n` columns. -/
theorem prob_bernMat_firstCols (p : ℝ) (H : (ι → Fin n → Bool) → Prop) :
    prob (bernMat p ι (Fin (n + 1))) (fun M => H (firstCols M))
      = prob (bernMat p ι (Fin n)) H := by
  have h : prob (bernMat p ι (Fin (n + 1))) (fun M => H (firstCols M))
      = ∑ W, bernMat p ι (Fin n) W * prob (bernVec p ι) (fun _ => H W) :=
    prob_bernMat_split p fun W _ => H W
  rw [h]
  refine sum_congr rfl fun W _ => ?_
  rw [prob_const_event, sum_bernVec, one_mul]

/-- **Conditioning on the first `n` columns.** If, for every value `W` of the
first `n` columns with the property `H`, the event `G(W, ·)` has probability at
most `c` under the law of the last column, then
`P{H(first columns) and G(first columns, last column)} ≤ c P{H(first columns)}`. -/
theorem prob_bernMat_and_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (H : (ι → Fin n → Bool) → Prop) (G : (ι → Fin n → Bool) → (ι → Bool) → Prop) {c : ℝ}
    (hc : ∀ W, H W → prob (bernVec p ι) (fun v => G W v) ≤ c) :
    prob (bernMat p ι (Fin (n + 1))) (fun M => H (firstCols M) ∧ G (firstCols M) (lastCol M))
      ≤ c * prob (bernMat p ι (Fin (n + 1))) (fun M => H (firstCols M)) := by
  have h1 : prob (bernMat p ι (Fin (n + 1)))
        (fun M => H (firstCols M) ∧ G (firstCols M) (lastCol M))
      = ∑ W, bernMat p ι (Fin n) W * prob (bernVec p ι) (fun v => H W ∧ G W v) :=
    prob_bernMat_split p fun W v => H W ∧ G W v
  have h2 : ∀ W, prob (bernVec p ι) (fun v => H W ∧ G W v) ≤ c * ind (H W) := by
    intro W
    by_cases hH : H W
    · rw [ind_of hH, mul_one]
      have hm : prob (bernVec p ι) (fun v => H W ∧ G W v)
          ≤ prob (bernVec p ι) (fun v => G W v) :=
        prob_mono (isLaw_bernVec hp0 hp1 ι).nonneg fun v h => h.2
      exact hm.trans (hc W hH)
    · have hz : prob (bernVec p ι) (fun v => H W ∧ G W v) = 0 :=
        sum_eq_zero fun v _ => by
          have h0 : ind (H W ∧ G W v) = 0 := ind_of_not fun h => hH h.1
          show bernVec p ι v * ind (H W ∧ G W v) = 0
          rw [h0, mul_zero]
      exact le_of_eq (hz.trans (by rw [ind_of_not hH, mul_zero]))
  have h3 : c * prob (bernMat p ι (Fin n)) H
      = ∑ W, c * (bernMat p ι (Fin n) W * ind (H W)) := by
    unfold prob
    rw [mul_sum]
  rw [h1, prob_bernMat_firstCols p H, h3]
  refine sum_le_sum fun W _ => ?_
  calc bernMat p ι (Fin n) W * prob (bernVec p ι) (fun v => H W ∧ G W v)
      ≤ bernMat p ι (Fin n) W * (c * ind (H W)) :=
        mul_le_mul_of_nonneg_left (h2 W) ((isLaw_bernMat hp0 hp1 ι (Fin n)).nonneg W)
    _ = c * (bernMat p ι (Fin n) W * ind (H W)) := mul_left_comm _ _ _

end LastColumn

/-- The inner product of the last column of `B + s 1 1ᵀ` with `y` is
`∑ b_i y_i + s ∑ y_i`, where `b` is the last column of `B`. -/
theorem sum_shiftMat_last_mul {m n : ℕ} (s : ℝ) (M : Fin m → Fin (n + 1) → Bool)
    (y : Fin m → ℝ) :
    ∑ i, shiftMat s M i (Fin.last n) * y i = bsum y (lastCol M) + s * ∑ i, y i := by
  simp only [shiftMat, Matrix.of_apply, bsum, lastCol]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The second term of formula (3.1) for `B_{n+1}(p) + s 1 1ᵀ`, conditioned on
the first `n` columns: an exact identity (the independence of `Y_n` and the
last column, TeX 1961). -/
theorem prob_lastCol_inner_eq (p s : ℝ) {n : ℕ}
    (Y : (Fin (n + 1) → Fin n → Bool) → Fin (n + 1) → ℝ) (u : ℝ) :
    prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => |∑ i, shiftMat s M i (Fin.last n) * Y (firstCols M) i| ≤ u)
      = ∑ W, bernMat p (Fin (n + 1)) (Fin n) W
          * prob (bernVec p (Fin (n + 1))) (fun v => |bsum (Y W) v + s * ∑ i, Y W i| ≤ u) := by
  have h : prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => |∑ i, shiftMat s M i (Fin.last n) * Y (firstCols M) i| ≤ u)
      = prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => |bsum (Y (firstCols M)) (lastCol M) + s * ∑ i, Y (firstCols M) i| ≤ u) :=
    prob_congr _ fun M => by rw [sum_shiftMat_last_mul]
  rw [h]
  exact prob_bernMat_split p fun W v => |bsum (Y W) v + s * ∑ i, Y W i| ≤ u

/-- **The step of TeX 1960-1970.** Let `Y` be a function of the first `n`
columns and `H` a property of the first `n` columns such that
`L(∑ b_i Y_i, u) ≤ c` whenever `H` holds. Then
`P{H and |⟨col_{n+1}(B + s 1 1ᵀ), Y⟩| ≤ u} ≤ c P{H}`. -/
theorem prob_lastCol_inner_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) {n : ℕ}
    (Y : (Fin (n + 1) → Fin n → Bool) → Fin (n + 1) → ℝ)
    (H : (Fin (n + 1) → Fin n → Bool) → Prop) {u c : ℝ}
    (hc : ∀ W, H W → bernLevy p (Y W) u ≤ c) :
    prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => H (firstCols M)
          ∧ |∑ i, shiftMat s M i (Fin.last n) * Y (firstCols M) i| ≤ u)
      ≤ c * prob (bernMat p (Fin (n + 1)) (Fin (n + 1))) (fun M => H (firstCols M)) := by
  have h : prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => H (firstCols M)
          ∧ |∑ i, shiftMat s M i (Fin.last n) * Y (firstCols M) i| ≤ u)
      = prob (bernMat p (Fin (n + 1)) (Fin (n + 1)))
        (fun M => H (firstCols M)
          ∧ |bsum (Y (firstCols M)) (lastCol M) - -(s * ∑ i, Y (firstCols M) i)| ≤ u) :=
    prob_congr _ fun M => by rw [sum_shiftMat_last_mul, sub_neg_eq_add]
  rw [h]
  exact prob_bernMat_and_le hp0 hp1 H
    (fun W v => |bsum (Y W) v - -(s * ∑ i, Y W i)| ≤ u)
    fun W hW => (prob_le_levy _ _ _ _).trans (hc W hW)

end

end Tikhomirov.Reduction

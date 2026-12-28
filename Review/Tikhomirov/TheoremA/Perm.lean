module

public import Review.Tikhomirov.Levy
public import Review.Tikhomirov.SingleVector
public import Review.Tikhomirov.Reduction.BernMat

@[expose] public section

/-!
# Proof of Theorem A: symmetries used implicitly

* `prob_bernVec_perm`, `bernLevy_perm`: the law of a Bernoulli vector is
  invariant under permutations of the coordinates, hence
  `L(∑ b_i x_{σ(i)}, t) = L(∑ b_i x_i, t)`. The proof of Theorem A uses this
  when it passes from the vector `Y(p, x, L, s)` to the permuted vector
  `(Y_{σ(i)})_i ∈ 𝒜` (TeX 2001-2003 against 2015-2016, 2023-2026) without
  comment.
* `prob_bernMat_firstRows`: the first `n` rows of a Bernoulli matrix with
  `n + 1` rows form a Bernoulli matrix (the matrix `B_n^1(p)` of TeX 319-320
  as a function of `B_n(p)`).
* `l2norm_firstRows_le`: removing the last row does not increase `‖A x‖₂`.
* `mulVec_transpose_unitNormal`: the unit normal to the columns of `W` is in
  the kernel of the transposed matrix.
* `comp_mono`: `Comp_n(δ, ν)` is increasing in `δ`.
-/

namespace Tikhomirov.TheoremA

open Finset

noncomputable section

/-! ## Permutations of the coordinates of a Bernoulli vector -/

/-- Permutation of the coordinates of an outcome of a Bernoulli vector. -/
def permVec {ι : Type*} (σ : Equiv.Perm ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun v := fun i => v (σ i)
  invFun v := fun i => v (σ.symm i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

/-- The law of a Bernoulli vector is invariant under permutations of the
coordinates. -/
theorem prob_bernVec_perm (p : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (E : (ι → Bool) → Prop) :
    prob (bernVec p ι) (fun v => E fun i => v (σ i)) = prob (bernVec p ι) E :=
  Reduction.prob_comp_equiv (permVec σ) (fun v => Reduction.bernVec_comp_equiv p σ v) E

theorem bsum_perm {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (x : ι → ℝ) (v : ι → Bool) :
    bsum (fun i => x (σ i)) (fun i => v (σ i)) = bsum x v := by
  unfold bsum
  exact Equiv.sum_comp σ fun j => bit (v j) * x j

/-- `L(∑ b_i x_{σ(i)}, t) = L(∑ b_i x_i, t)`. -/
theorem bernLevy_perm (p : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (x : ι → ℝ) (t : ℝ) : bernLevy p (fun i => x (σ i)) t = bernLevy p x t := by
  unfold bernLevy levy
  congr 1
  funext lam
  rw [← prob_bernVec_perm p σ (fun v => |bsum (fun i => x (σ i)) v - lam| ≤ t)]
  exact prob_congr _ fun v => by rw [bsum_perm]

/-! ## Rows -/

/-- The first `n` rows of a Bernoulli matrix with `n + 1` rows form a Bernoulli
matrix with `n` rows. -/
theorem prob_bernMat_firstRows (p : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (E : (Fin n → κ → Bool) → Prop) :
    prob (bernMat p (Fin (n + 1)) κ) (fun M => E fun i => M (Fin.castSucc i))
      = prob (bernMat p (Fin n) κ) E := by
  have h1 := Reduction.prob_bernMat_swap (ι := κ) (κ := Fin (n + 1)) p
    (fun M : Fin (n + 1) → κ → Bool => E fun i => M (Fin.castSucc i))
  have h2 := Reduction.prob_bernMat_firstCols (ι := κ) (n := n) p
    (fun W : κ → Fin n → Bool => E fun i k => W k i)
  have h3 := Reduction.prob_bernMat_swap (ι := κ) (κ := Fin n) p E
  calc prob (bernMat p (Fin (n + 1)) κ) (fun M => E fun i => M (Fin.castSucc i))
      = prob (bernMat p κ (Fin (n + 1))) (fun M => E fun i k => M k (Fin.castSucc i)) :=
        h1.symm
    _ = prob (bernMat p κ (Fin n)) (fun W => E fun i k => W k i) := h2
    _ = prob (bernMat p (Fin n) κ) E := h3

/-- Removing the last row does not increase `‖(B + s 1 1ᵀ) x‖₂`. -/
theorem l2norm_firstRows_le {n k : ℕ} (s : ℝ) (M : Fin (n + 1) → Fin k → Bool) (x : Fin k → ℝ) :
    l2norm ((shiftMat s fun i => M (Fin.castSucc i)).mulVec x)
      ≤ l2norm ((shiftMat s M).mulVec x) := by
  unfold l2norm
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_castSucc (fun i => (shiftMat s M).mulVec x i ^ 2)]
  have e : ∀ i : Fin n, (shiftMat s fun i => M (Fin.castSucc i)).mulVec x i
      = (shiftMat s M).mulVec x (Fin.castSucc i) := fun i => by
    rw [shiftMat_mulVec, shiftMat_mulVec]
  simp only [e]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-! ## The unit normal and the transposed matrix -/

/-- The unit normal to the columns of `W + s 1 1ᵀ` is in the kernel of the
transposed matrix `Wᵀ + s 1 1ᵀ`. -/
theorem mulVec_transpose_unitNormal (s : ℝ) {n : ℕ} (W : Fin (n + 1) → Fin n → Bool) :
    (shiftMat s fun j i => W i j).mulVec (Reduction.unitNormal s W) = 0 := by
  funext j
  have h := Reduction.unitNormal_orth s W j
  simp only [shiftMat, Matrix.of_apply] at h
  simp only [Matrix.mulVec, dotProduct, shiftMat, Matrix.of_apply, Pi.zero_apply]
  exact h

theorem l2norm_zero {ι : Type*} [Fintype ι] : l2norm (0 : ι → ℝ) = 0 := by
  simp [l2norm]

/-! ## Compressible vectors -/

/-- `Comp_n(δ, ν)` is increasing in `δ`. -/
theorem comp_mono {n : ℕ} {δ δ' ν : ℝ} (h : δ ≤ δ') : Comp n δ ν ⊆ Comp n δ' ν := by
  rintro x ⟨hx, y, hy, hxy⟩
  exact ⟨hx, y, hy.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)), hxy⟩

end

end Tikhomirov.TheoremA

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! # Joint variation of the order and the relation -/

noncomputable section
namespace FiniteMath.SymmQuadratic
open Module
open scoped Classical InnerProductSpace

/-- `(tr B)² ≤ rank B · ‖B‖_F²`. -/
theorem trace_sq_le {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i, B i i)^2 ≤ B.rank * ∑ i, ∑ j, (B i j)^2 := by
  let col : Fin m → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 fun i => B i j
  let S := Submodule.span ℝ (Set.range col)
  let u := stdOrthonormalBasis ℝ S
  have hr : finrank ℝ S = B.rank := by
    rw [← Matrix.finrank_span_range_col]
    have : S = (Submodule.span ℝ (Set.range B.col)).map
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [this]
    exact LinearEquiv.finrank_map_eq _ _
  let c : Fin m → S := fun j => ⟨col j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hdiag : ∀ j, B j j = ∑ k, ⟪u k, c j⟫_ℝ * (u k : EuclideanSpace ℝ (Fin m)) j := by
    intro j
    have h := congrArg (fun v : S => (v : EuclideanSpace ℝ (Fin m)) j) (u.sum_repr' (c j))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [show B j j = (c j : EuclideanSpace ℝ (Fin m)) j from rfl, ← h]
    simp [WithLp.ofLp_sum, Finset.sum_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin (finrank ℝ S)))
    (fun p => (u p.2 : EuclideanSpace ℝ (Fin m)) p.1) (fun p => ⟪u p.2, c p.1⟫_ℝ)
  have h1 : ∑ p : Fin m × Fin (finrank ℝ S), (u p.2 : EuclideanSpace ℝ (Fin m)) p.1 * ⟪u p.2, c p.1⟫_ℝ =
      ∑ i, B i i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdiag j]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h2 : ∑ p : Fin m × Fin (finrank ℝ S), (u p.2 : EuclideanSpace ℝ (Fin m)) p.1 ^ 2 = B.rank := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ k, ∑ j, (u k : EuclideanSpace ℝ (Fin m)) j ^ 2 = 1 := by
      intro k
      have h := u.orthonormal.1 k
      have h' : ‖(u k : EuclideanSpace ℝ (Fin m))‖ = 1 := h
      have := EuclideanSpace.norm_sq_eq (u k : EuclideanSpace ℝ (Fin m))
      rw [h'] at this
      simpa using this.symm
    simp [this, hr]
  have h3 : ∑ p : Fin m × Fin (finrank ℝ S), ⟪u p.2, c p.1⟫_ℝ ^ 2 = ∑ i, ∑ j, (B i j)^2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun i j => (B i j)^2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := u.sum_sq_norm_inner_right (c j)
    have h' : ‖c j‖ = ‖col j‖ := rfl
    rw [h', EuclideanSpace.norm_sq_eq] at h
    simpa [col] using h
  rw [h1, h2, h3] at hcs
  exact hcs

theorem joint (w : ℕ) (hw : 1 ≤ w) (m : ℕ) (skew : Bool)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (hd : ∀ i, A i i = 0)
    (hu : ∀ i j, i < j → A i j = w ∨ A i j = w + 1)
    (hs : ∀ i j, A j i = if skew then -A i j else A i j) :
    (m:ℝ) * w^2 ≤ A.rank * (w^2 + m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul, add_zero]
    have : (1:ℝ) ≤ w := by exact_mod_cast hw
    exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast hw
  let a : Fin m → Fin (2*m) := fun i => ⟨2*i, by omega⟩
  let b : Fin m → Fin (2*m) := fun i => ⟨2*i+1, by omega⟩
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => A (a i) (b j) - A (b i) (b j)
  have hDd : ∀ i, (w:ℝ) ≤ D i i := by
    intro i
    simp only [D, Matrix.of_apply, hd, sub_zero]
    rcases hu (a i) (b i) (by simp only [a, b, Fin.lt_def]; omega) with h | h <;> rw [h] <;> linarith
  have hDo : ∀ i j, i ≠ j → |D i j| ≤ 1 := by
    intro i j hij
    simp only [D, Matrix.of_apply]
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with h | h
    · rcases hu (a i) (b j) (by simp only [a, b, Fin.lt_def]; omega) with h1 | h1 <;>
      rcases hu (b i) (b j) (by simp only [b, Fin.lt_def]; omega) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
    · rw [hs (b j) (a i), hs (b j) (b i)]
      rcases hu (b j) (a i) (by simp only [a, b, Fin.lt_def]; omega) with h1 | h1 <;>
      rcases hu (b j) (b i) (by simp only [b, Fin.lt_def]; omega) with h2 | h2 <;>
      rw [h1, h2] <;> cases skew <;> norm_num
  have hDr : D.rank ≤ A.rank := by
    have : D = (Matrix.of fun (i : Fin m) (k : Fin (2*m)) =>
        (if k = a i then (1:ℝ) else 0) - if k = b i then 1 else 0) * A.submatrix id b := by
      ext i j
      simp [D, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib]
    rw [this]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_submatrix_le _ _ _)
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i => (w:ℝ) / D i i) * D
  have hB : ∀ i j, B i j = w / D i i * D i j := fun i j => Matrix.diagonal_mul _ _ _ _
  have hBr : (B.rank : ℝ) ≤ A.rank := by
    exact_mod_cast (Matrix.rank_mul_le_right _ _).trans hDr
  have hBd : ∀ i, B i i = w := by
    intro i
    have := hDd i
    rw [hB, div_mul_cancel₀]; linarith
  have hBo : ∀ i j, i ≠ j → (B i j)^2 ≤ 1 := by
    intro i j h
    have h1 := hDd i
    have h2 : |(w:ℝ) / D i i| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_one (by linarith)]
      exact h1
    rw [sq_le_one_iff_abs_le_one, hB, abs_mul]
    exact mul_le_one₀ h2 (abs_nonneg _) (hDo i j h)
  have hF : ∑ i, ∑ j, (B i j)^2 ≤ m * (w^2 + m - 1) := by
    have : ∀ i, ∑ j, (B i j)^2 ≤ w^2 + (m-1) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hBd]
      have h1 : ∑ j ∈ Finset.univ.erase i, (B i j)^2 ≤ ∑ _j ∈ Finset.univ.erase i, (1:ℝ) :=
        Finset.sum_le_sum fun j hj => hBo i j (Finset.ne_of_mem_erase hj).symm
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hm, Nat.cast_one] at h1
      linarith
    calc _ ≤ ∑ _i : Fin m, ((w:ℝ)^2 + (m-1)) := Finset.sum_le_sum fun i _ => this i
      _ = _ := by simp; ring
  have h := trace_sq_le B
  simp only [hBd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 ≤ (m:ℝ) * (w^2 + m - 1) := by nlinarith
  have h2 : ((m:ℝ)*w)^2 ≤ A.rank * (m * (w^2 + m - 1)) :=
    h.trans ((mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hBr h0))
  have h3 : (m:ℝ) * (m * w^2) ≤ m * (A.rank * (w^2 + m - 1)) := by nlinarith
  exact le_of_mul_le_mul_left h3 hmp

theorem coefficient (w : ℕ) (hw : 1 ≤ w) (skew : Bool) (C : ℝ)
    (h : ∀ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i, A i i = 0) ∧
      (∀ i j, i < j → A i j = w ∨ A i j = w + 1) ∧
      (∀ i j, A j i = if skew then -A i j else A i j) ∧ (A.rank : ℝ) ≤ C * Real.sqrt n) :
    (w:ℝ) ≤ 2 * Real.sqrt 2 * C := by
  obtain ⟨A, hd, hu, hs, hr⟩ := h (2*w^2)
  have h1 := joint w hw (w^2) skew A hd hu hs
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hsq : Real.sqrt ((2*w^2 : ℕ):ℝ) = Real.sqrt 2 * w := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
  rw [hsq] at hr
  push_cast at h1
  have hr0 : (0:ℝ) ≤ A.rank := Nat.cast_nonneg _
  have h2 : (w:ℝ)^2 * w^2 ≤ 2 * A.rank * w^2 := by nlinarith
  have h3 : (w:ℝ)^2 ≤ 2 * A.rank := le_of_mul_le_mul_right h2 (by positivity)
  have h4 : (w:ℝ) * w ≤ (2 * Real.sqrt 2 * C) * w := by nlinarith
  exact le_of_mul_le_mul_right h4 (by linarith)

end FiniteMath.SymmQuadratic

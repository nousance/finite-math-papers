module

public import Review.NearFair.ThetaRelations

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

theorem thetaEmbedding_mem {n : ℕ} (l : ThetaLabel n) (i : Fin 6) :
    thetaEmbedding l i ∈ l.1.val := selectedRows_mem l.1 (matchingEmbedding l.2.1 i)

theorem exists_thetaEmbedding {n : ℕ} (l : ThetaLabel n) {j : Fin n}
    (hj : j ∈ l.1.val) : ∃ i, thetaEmbedding l i = j := by
  obtain ⟨k, hk⟩ := exists_selectedRows l.1 hj
  obtain ⟨i, hi⟩ := (matchingOrder_bijective l.2.1).2 k
  refine ⟨i, ?_⟩
  change selectedRows l.1 (matchingOrder l.2.1 i) = j
  rw [hi, hk]

theorem thetaSpace_apply_eq_zero {n : ℕ} (l : ThetaLabel n) (j : Fin n)
    (hj : j ∉ l.1.val) (w : Fin n → ℝ) (hw : w ∈ thetaSpace l) : w j = 0 := by
  have he (i : Fin 6) : thetaEmbedding l i ≠ j := by
    intro h
    exact hj (h ▸ thetaEmbedding_mem l i)
  have hu : thetaU l j = 0 := embeddedRelation_apply_off _ _ _ he
  have hv : thetaV l j = 0 := embeddedRelation_apply_off _ _ _ he
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hw
  rw [← hab]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu, hv, mul_zero, add_zero]

theorem theta_support_iff {n : ℕ} (l : ThetaLabel n) (j : Fin n) :
    j ∈ l.1.val ↔ ∃ w : Fin n → ℝ, w ∈ thetaSpace l ∧ w j ≠ 0 := by
  constructor
  · intro hj
    obtain ⟨i, rfl⟩ := exists_thetaEmbedding l hj
    have hactive : thetaU l (thetaEmbedding l i) ≠ 0 ∨ thetaV l (thetaEmbedding l i) ≠ 0 := by
      rw [thetaU_apply, thetaV_apply]
      fin_cases i <;> simp [thetaCoefficients₁, thetaCoefficients₂, copySign_ne_zero]
    rcases hactive with hU | hV
    · exact ⟨thetaU l, Submodule.subset_span (by simp), hU⟩
    · exact ⟨thetaV l, Submodule.subset_span (by simp), hV⟩
  · rintro ⟨w, hw, hj⟩
    by_contra h
    exact hj (thetaSpace_apply_eq_zero l j h w hw)

theorem theta_support_eq_of_space_eq {n : ℕ} (l t : ThetaLabel n)
    (he : thetaSpace l = thetaSpace t) : l.1 = t.1 := by
  apply Subtype.ext
  apply Finset.ext
  intro j
  rw [theta_support_iff, theta_support_iff, he]

end

end FiniteMath.NearFair.Analytic

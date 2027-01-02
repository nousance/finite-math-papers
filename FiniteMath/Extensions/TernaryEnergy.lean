module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
An elementary real Frobenius bound from a bound on every test vector.
The induction removes one direction of the row span at a time.
-/

namespace TernaryProduct

open Matrix Module

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

private def proj (u v : J → ℝ) : J → ℝ :=
  v - (v ⬝ᵥ u / (u ⬝ᵥ u)) • u

private theorem test_proj (u v w : J → ℝ) :
    proj u v ⬝ᵥ w = v ⬝ᵥ proj u w := by
  rw [proj, proj, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm w u]
  ring

private theorem proj_sq (u v : J → ℝ) (hu : u ⬝ᵥ u ≠ 0) :
    proj u v ⬝ᵥ proj u v = v ⬝ᵥ v - (v ⬝ᵥ u) ^ 2 / (u ⬝ᵥ u) := by
  simp only [proj, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [dotProduct_comm u v]
  field_simp
  ring

omit [Fintype I] in
private theorem drop_dim (w : I → J → ℝ) (i : I) (hi : w i ⬝ᵥ w i ≠ 0) :
    finrank ℝ (Submodule.span ℝ (Set.range fun k => proj (w i) (w k))) <
      finrank ℝ (Submodule.span ℝ (Set.range w)) := by
  let V := Submodule.span ℝ (Set.range w)
  have mem (k : I) : w k ∈ V := Submodule.subset_span (Set.mem_range_self k)
  let f : (J → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v ⬝ᵥ w i
      map_add' := fun a b => add_dotProduct a b (w i)
      map_smul' := fun a b => smul_dotProduct a b (w i) }
  have cut : Submodule.span ℝ (Set.range fun k => proj (w i) (w k)) ≤ f.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change proj (w i) (w k) ⬝ᵥ w i = 0
    rw [proj, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hi, sub_self]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩
    exact V.sub_mem (mem k) (V.smul_mem _ (mem i))
  · intro he
    rw [he] at cut
    exact hi (cut (mem i))

/-- A squared operator norm bound times the row rank bounds the squared Frobenius norm. -/
theorem energy (w : I → J → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (test : ∀ v : J → ℝ, ∑ i, (w i ⬝ᵥ v)^2 ≤ C * (v ⬝ᵥ v)) :
    ∑ i, w i ⬝ᵥ w i ≤ (finrank ℝ (Submodule.span ℝ (Set.range w)) : ℝ) * C := by
  by_cases h : ∀ i, w i = 0
  · simp only [h, zero_dotProduct, Finset.sum_const_zero]
    positivity
  rw [not_forall] at h
  obtain ⟨i, hi⟩ := h
  have hu : 0 < w i ⬝ᵥ w i := by
    refine lt_of_le_of_ne ?_ (Ne.symm (mt dotProduct_self_eq_zero.mp hi))
    exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _)
  let z := fun k => proj (w i) (w k)
  have htest (v : J → ℝ) : ∑ k, (z k ⬝ᵥ v)^2 ≤ C * (v ⬝ᵥ v) := by
    simp only [z, test_proj]
    apply (test _).trans
    rw [proj_sq _ _ hu.ne']
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hc
  have cut : finrank ℝ (Submodule.span ℝ (Set.range z)) <
      finrank ℝ (Submodule.span ℝ (Set.range w)) := drop_dim w i hu.ne'
  have lower : (finrank ℝ (Submodule.span ℝ (Set.range z)) : ℝ) + 1 ≤
      (finrank ℝ (Submodule.span ℝ (Set.range w)) : ℝ) := by
    exact_mod_cast cut
  have part := energy z C hc htest
  have lost : (∑ k, (w k ⬝ᵥ w i)^2) / (w i ⬝ᵥ w i) ≤ C := by
    exact (div_le_iff₀ hu).mpr (test _)
  have split : ∑ k, z k ⬝ᵥ z k =
      (∑ k, w k ⬝ᵥ w k) - (∑ k, (w k ⬝ᵥ w i)^2) / (w i ⬝ᵥ w i) := by
    simp only [z, proj_sq _ _ hu.ne', Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  linarith only [split, part, lost, mul_le_mul_of_nonneg_right lower hc]
termination_by finrank ℝ (Submodule.span ℝ (Set.range w))
decreasing_by exact cut

end
end TernaryProduct

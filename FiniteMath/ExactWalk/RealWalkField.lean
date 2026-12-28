module

public import FiniteMath.ExactWalk.RealWalkVectors

@[expose] public section

/-!
# Strictness when extending scalars

The base of the comparison power exceeds one. A loss in the exponent
therefore gives strict inequality for every affine target, even one with
zero sign mass, since the lazy return mass is positive.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I : Type} [Fintype I] {V : Type*} [AddCommGroup V] [Module ℚ V] {p : ℝ}

/-- Every exponent below the rational dimension gives strict inequality.
This also holds at p = 0. -/
theorem vector_comparison_strict_of_lt (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (a : I → V) (b : V) {r : ℕ}
    (hr : r < Module.finrank ℚ (Submodule.span ℚ (Set.range a))) :
    (2 * (1 - 4*p + 6*p^2)) ^ r * vectorSignMass a b < vectorLazyMass p a := by
  have hbase : 1 < 2 * (1 - 4*p + 6*p^2) := by linarith [sq_nonneg p]
  rcases lt_or_ge 0 (vectorSignMass a b) with hs | hs
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hbase hr) hs)
      (vector_comparison hp hle a b)
  · obtain ⟨_, A, _, _, _, hl, _⟩ := exists_walk_coordinates a b
    rw [← hl]
    exact lt_of_le_of_lt
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) r) hs)
      (positive_lazy_return hp (by linarith) A)

variable (K : Type*) [Field K] [Algebra ℚ K] [Module K V] [IsScalarTower ℚ K V]

/-- The comparison over an extension of the rational numbers. -/
theorem field_comparison (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (a : I → V) (b : V) :
    (2 * (1 - 4*p + 6*p^2)) ^ Module.finrank K (Submodule.span K (Set.range a)) *
      vectorSignMass a b ≤ vectorLazyMass p a := by
  rcases (span_finrank_le_rat K a).eq_or_lt with hr | hr
  · rw [hr]
    exact vector_comparison hp hle a b
  · exact (vector_comparison_strict_of_lt hp hle a b hr).le

/-- The equality criterion uses independence over the same field as
the dimension in the exponent. -/
theorem field_comparison_eq_iff (hp : 0 < p) (hle : p ≤ 1 / 32) (a : I → V) (b : V) :
    (2 * (1 - 4*p + 6*p^2)) ^ Module.finrank K (Submodule.span K (Set.range a)) *
      vectorSignMass a b = vectorLazyMass p a ↔ b = 0 ∧ SignedPairs K a := by
  rw [signedPairs_iff_rat K a]
  rcases (span_finrank_le_rat K a).eq_or_lt with hr | hr
  · rw [hr, vector_comparison_eq_iff hp hle]
    simp
  · simp [hr.ne, (vector_comparison_strict_of_lt hp.le hle a b hr).ne]

end LazyWalk.Exact

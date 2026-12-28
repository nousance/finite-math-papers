module

public import FiniteMath.ExactWalk.StrictShift

@[expose] public section

/-!
# Strict cost of merging a nonzero column

When the merged direction is nonzero, one of the shifted residual
probabilities is strictly smaller than the probability of returning
to zero. The coefficient of this deficit is positive for positive
parameters up to one quarter.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I N R : Type} [Fintype I] {p : ℝ}

/-- The all-zero word has positive lazy mass. -/
theorem positive_lazy_return (hp : 0 ≤ p) (hle : p ≤ 1 / 4) (A : Matrix N I ℚ) :
    0 < lazyMass p A := by
  have hq : 0 < 1 - 2*p := by linarith
  unfold lazyMass
  apply sum_pos'
  · intro x _
    exact mul_nonneg (prod_nonneg fun _ _ => Merge.step_nonneg hp hle _) (by split <;> norm_num)
  · refine ⟨fun _ => none, mem_univ _, ?_⟩
    have hz : A.mulVec (fun _ => 0) = 0 := Matrix.mulVec_zero A
    simp [weight, jump, hz]
    exact pow_pos hq _

theorem positive_equality_hit (hp : 0 ≤ p) (hle : p ≤ 1 / 4)
    (A : Matrix N I ℚ) (b : N → ℚ)
    (he : (2 * mergeAlpha p)^A.rank * signMass A b = lazyMass p A) :
    0 < signMass A b := by
  have ha := mergeAlpha_pos p
  exact pos_of_mul_pos_right ((positive_lazy_return hp hle A).trans_eq he.symm) (by positivity)

private theorem equality_bit_sum (f : Bit → ℝ) : ∑ b, f b = f 0 + f 1 :=
  Fin.sum_univ_two f

private theorem square_cost_strict (hp : 0 < p) (hle : p ≤ 1 / 4)
    (f : Step → ℝ) (h₀ : f (some 0) ≤ f none) (h₁ : f (some 1) < f none) :
    mergeAlpha p * (∑ t, weight p t * f t) < ∑ t, (weight p t)^2 * f t := by
  have h : 0 < p * (1 - 2*p) * (1 - 3*p) :=
    mul_pos (mul_pos hp (by linarith)) (by linarith)
  have hd : 0 < 2 * f none - (f (some 0) + f (some 1)) := by linarith
  simp only [Step, Fintype.sum_option, equality_bit_sum, weight, mergeAlpha]
  linarith only [mul_pos h hd]

private theorem merge_shifted_strict [Fintype N] (hp : 0 ≤ p) (hle : p ≤ 1 / 4)
    (C : Matrix N I ℚ) (b : N → ℚ) (hb : b ≠ 0) :
    Merge.shifted p C b < lazyMass p C := by
  refine lt_of_eq_of_lt ?_ (strict_shift hp hle C b hb)
  apply sum_congr rfl
  intro x _
  split <;> simp_all

/-- A merge giving a nonzero new column has strictly positive slack
in the lazy probability comparison. -/
theorem lazy_merge_strict [Fintype N] [Fintype R] (hp : 0 < p) (hle : p ≤ 1 / 4)
    (A : Matrix N I ℚ) (q : Merge.Order I R) (same : Bool)
    (hne : (Merge.combine A q (Merge.direction same)).col none ≠ 0) :
    mergeAlpha p * lazyMass p (Merge.combine A q (Merge.direction same)) < lazyMass p A := by
  refine lt_of_lt_of_le ?_ (Merge.tilted_square_le hp.le hle A q same)
  rw [← Merge.tilted_weight, Merge.tilted_expand, Merge.tilted_expand]
  let B := Merge.combine A q (Merge.direction same)
  let F (t : Step) := Merge.shifted p (Merge.residual A q) (-((jump t : ℚ) • B.col none))
  have hnone : F none = lazyMass p (Merge.residual A q) := by
    simp only [F, jump, Int.cast_zero, zero_smul, neg_zero]
    rfl
  apply square_cost_strict hp hle F
  · rw [hnone]
    exact Merge.shifted_le hle _ _
  · rw [hnone]
    apply merge_shifted_strict hp.le hle
    have hj : jump (some 1) = 1 := by decide
    rw [hj, Int.cast_one, one_smul]
    exact neg_ne_zero.mpr hne

end LazyWalk.Exact

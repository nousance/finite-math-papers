module
public import Review.NearFair.General.UniformRates
@[expose] public section
namespace NearFair.General
open Finset Tikhomirov
noncomputable section

/-- A finite initial range can be absorbed without changing the geometric
base, provided each actual finite-dimensional quantity has a uniform bound. -/
theorem all_dimensions_of_uniformExp {F : ℕ → ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (B : ℕ → ℝ)
    (hB : ∀ n p, 0 ≤ p → p ≤ 1 → F n p ≤ B n) (hF : UniformExp F r) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w → F n p ≤ C * r ^ n := by
  obtain ⟨w, C, hw, hwc, hC, N, hN⟩ := hF
  let A : ℝ := 1 + ∑ j ∈ range N, max (B j) 0
  have hA : 0 < A := by
    have hs : 0 ≤ ∑ j ∈ range N, max (B j) 0 := sum_nonneg (fun _ _ => le_max_right _ _)
    dsimp [A]
    linarith
  let D : ℝ := A * (r ^ N)⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨w, C + D, hw, hwc, add_pos hC hD, ?_⟩
  intro n p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  by_cases hn : N ≤ n
  · exact (hN n hn p hp).trans
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + D) (pow_nonneg hr.le n))
  · have hnN : n ∈ range N := mem_range.mpr (by omega)
    have hs : max (B n) 0 ≤ ∑ j ∈ range N, max (B j) 0 :=
      single_le_sum (fun _ _ => le_max_right _ _) hnN
    have hFA : F n p ≤ A := by
      have hb := (hB n p hp0 hp1).trans ((le_max_left _ _).trans hs)
      dsimp [A]
      linarith
    have hpw : r ^ N ≤ r ^ n := pow_le_pow_of_le_one hr.le hr1 (by omega)
    calc
      F n p ≤ A := hFA
      _ = D * r ^ N := by dsimp [D]; rw [mul_assoc, inv_mul_cancel₀ (pow_pos hr N).ne', mul_one]
      _ ≤ D * r ^ n := mul_le_mul_of_nonneg_left hpw hD.le
      _ ≤ (C + D) * r ^ n := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr.le n)

end
end NearFair.General

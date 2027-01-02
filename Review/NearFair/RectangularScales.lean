module

public import Review.NearFair.RefinedCompressible.Rectangular
public import Review.NearFair.ExclusionIncompressible

@[expose] public section

namespace NearFair
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

theorem rectangular_second_bound : RectangularCircuitBound {4} ((17 : ℝ) / 50) := by
  obtain ⟨w, C, hw, hwcap, hC, h⟩ := RefinedCompressible.theoremR2
  refine ⟨w, C, hw, by linarith, hC, ?_⟩
  intro n p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  apply (prob_mono (isLaw_bernMat hp0 hp1 (Fin (n - 1)) (Fin n)).nonneg ?_).trans (h n p hp)
  intro W hW
  exact ⟨by have hr := hW.1; omega, hW.2⟩

theorem rectangular_third_bound : RectangularCircuitBound {4, 6} ((7 : ℝ) / 25) := by
  obtain ⟨w, C, hw, hwcap, hC, h⟩ := RefinedCompressible.theoremR3
  refine ⟨w, C, hw, by linarith, hC, ?_⟩
  intro n p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  apply (prob_mono (isLaw_bernMat hp0 hp1 (Fin (n - 1)) (Fin n)).nonneg ?_).trans (h n p hp)
  intro W hW
  exact ⟨by have hr := hW.1; omega, hW.2⟩

end
end NearFair

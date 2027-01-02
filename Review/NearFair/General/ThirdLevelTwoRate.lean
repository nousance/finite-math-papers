module

public import Review.NearFair.General.LevelTwoCompat
public import Review.NearFair.General.HigherEvents
public import Review.NearFair.General.UniformRates

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

/-- The completed corank-two remainder also excludes the canonical general labels. -/
theorem uniformExp_third_outside_two :
    UniformExp (fun n p => HigherOutsideProbability p 2 n
      (fun n => higherThirdStructuredEvent n 2)) ((289 : ℝ) / 2000) := by
  obtain ⟨w, hw, hwcap, N, _, hN⟩ :=
    exists_third_remainder_of_pair_bounds thirdPairProbabilityBounds
  refine ⟨w, 1, hw, hwcap.trans (by norm_num), by norm_num, N, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hm := prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    (fun (W : Fin n → Fin n → Bool)
      (hW : HigherRemainder 2 (fun n => higherThirdStructuredEvent n 2) W) =>
      show (signMatrixRect W).rank + 2 ≤ n ∧ ¬thirdStructuredEvent n W from
        ⟨hW.1, fun h => hW.2 (thirdStructured_implies_higherThird W h)⟩)
  change prob (bernMat p (Fin n) (Fin n))
    (HigherRemainder 2 (fun n => higherThirdStructuredEvent n 2)) ≤ 1 * ((289 : ℝ) / 2000) ^ n
  rw [one_mul]
  exact hm.trans (hN n hn p hp)

theorem strictRate_third_outside_two :
    StrictRate (fun n p => HigherOutsideProbability p 2 n
      (fun n => higherThirdStructuredEvent n 2)) ((121 / 200 : ℝ) * (1 / 2) ^ 2) :=
  ⟨289 / 2000, by norm_num, by norm_num, uniformExp_third_outside_two⟩

#print axioms uniformExp_third_outside_two
#print axioms strictRate_third_outside_two

end
end NearFair.General

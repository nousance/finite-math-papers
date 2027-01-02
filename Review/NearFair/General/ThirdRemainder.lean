module
public import Review.NearFair.General.SecondRemainder
public import Review.NearFair.General.ThirdBase
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem strictRate_pairless_third_all {k : ℕ} (hk : 3 ≤ k) :
    StrictRate (fun n p => U p k n) ((121 / 200 : ℝ) * (1 / 2) ^ k) := by
  apply strictRate_pairless_scaled_all (by norm_num : (3 / 5 : ℝ) < 121 / 200)
    (by norm_num : (121 / 200 : ℝ) ≤ 1) (j := 3) (by omega) ?_ k hk
  exact ⟨73 / 1000, by norm_num, by norm_num, uniformExp_pairless_rankThree⟩

/-- Actual third-scale remainder, with a fixed normalized 0.605 gap. -/
theorem strictRate_third_outside_ge_three {k : ℕ} (hk : 3 ≤ k) :
    StrictRate (fun n p => HigherOutsideProbability p k n
      (fun n => higherThirdStructuredEvent n k)) ((121 / 200 : ℝ) * (1 / 2) ^ k) := by
  apply strictRate_higherOutside_of_ordered_strata (by positivity)
    (fun n => higherThirdStructuredEvent n k)
    (fun _ W => copyLevel_implies_higherThird W)
    (fun _ W => twoSidedUnion_transpose _ W)
  intro a b ha _ hba
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by omega
    subst a
    subst b
    exact strictRate_higherStratum_zero _ (strictRate_pairless_third_all hk)
  · have ha1 : 1 ≤ a := by omega
    by_cases hb0 : b = 0
    · subst b
      by_cases hd1 : k - a = 1
      · have he : a = k - 1 := by omega
        rw [he]
        exact strictRate_higherThird_stratum_one (by omega)
      · by_cases hd2 : k - a = 2
        · have he : a = k - 2 := by omega
          rw [he]
          exact strictRate_higherThird_stratum_two_of_wide hk
            (uniformExp_wide_noTheta (k - 2) (by omega))
        · have hd3 : 3 ≤ k - a := by omega
          apply strictRate_higherStratum_of_plain
          apply strictRate_stratum_colzero_scaled ha.le
          exact strictRate_D_scaled_missing_rows (by omega) (by norm_num) (by norm_num)
            (strictRate_pairless_third_all hd3) (upperRate_R_all_k (by omega)) a
    · have hb1 : 1 ≤ b := by omega
      apply strictRate_higherStratum_of_plain
      by_cases hd : k - a = 1
      · exact strictRate_stratum_residual_one_scaled ha hb1 hba hd (by norm_num)
      · exact strictRate_stratum_positive_scaled ha hb1 hba (by norm_num)
          (upperRate_R_all_k (by omega))

end
end NearFair.General

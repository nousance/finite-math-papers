module
public import Review.NearFair.General.SecondBase
public import Review.NearFair.General.HigherRemainderRate
public import Review.NearFair.General.HigherCoreRates
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

/-- Actual unstructured second-scale remainder, with a fixed normalized
0.73 gap at every corank. There are no analytic hypotheses. -/
theorem strictRate_second_outside_all {k : ℕ} (hk : 2 ≤ k) :
    StrictRate (fun n p => HigherOutsideProbability p k n
      (fun n => higherSecondStructuredEvent n k)) ((73 / 100 : ℝ) * (1 / 2) ^ k) := by
  apply strictRate_higherOutside_of_ordered_strata (by positivity)
    (fun n => higherSecondStructuredEvent n k)
    (fun _ W => copyLevel_implies_higherSecond W)
    (fun _ W => twoSidedUnion_transpose _ W)
  intro a b ha _ hba
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by omega
    subst a
    subst b
    exact strictRate_higherStratum_zero _ (strictRate_pairless_second_all hk)
  · have ha1 : 1 ≤ a := by omega
    by_cases hb0 : b = 0
    · subst b
      by_cases hd : k - a = 1
      · have he : a = k - 1 := by omega
        rw [he]
        exact strictRate_higherSecond_stratum_one hk
      · have hd2 : 2 ≤ k - a := by omega
        apply strictRate_higherStratum_of_plain
        apply strictRate_stratum_colzero_scaled ha.le
        exact strictRate_D_scaled_missing_rows (by omega) (by norm_num) (by norm_num)
          (strictRate_pairless_second_all hd2) (upperRate_R_all_k hd2) a
    · have hb1 : 1 ≤ b := by omega
      apply strictRate_higherStratum_of_plain
      by_cases hd : k - a = 1
      · exact strictRate_stratum_residual_one_scaled ha hb1 hba hd (by norm_num)
      · exact strictRate_stratum_positive_scaled ha hb1 hba (by norm_num)
          (upperRate_R_all_k (by omega))

end
end NearFair.General

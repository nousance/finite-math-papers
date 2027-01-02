module
public import Review.NearFair.General.StratumRates
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem strictRate_outside_of_previous {k : ℕ} (_hk : 2 ≤ k)
    (hU : StrictRate (fun n p => U p k n) ((1 / 2 : ℝ) ^ k))
    (ih : ∀ d : ℕ, 2 ≤ d → d < k →
      StrictRate (fun n p => U p d n) ((1 / 2 : ℝ) ^ d) ∧
      UpperRate (fun n p => R p d n) ((1 / 2 : ℝ) ^ d)) :
    StrictRate (fun n p => OutsideProbability p k n) ((1 / 2 : ℝ) ^ k) := by
  have hordered (a b : ℕ) (ha : a < k) (hb : b < k) (hba : b ≤ a) :
      StrictRate (fun n p => StratumProbability p k a b n) ((1 / 2 : ℝ) ^ k) := by
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := by omega
      subst a
      subst b
      apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hU
      intro n _ p hp
      have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
      have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
      exact stratum_zero_le_U hp0 hp1 k n
    · have ha1 : 1 ≤ a := by omega
      have hd1 : 1 ≤ k - a := by omega
      have hdk : k - a < k := by omega
      by_cases hb0 : b = 0
      · subst b
        apply strictRate_stratum_colzero ha.le
        by_cases hd : k - a = 1
        · simpa only [hd, pow_one] using strictRate_D_one_missing_rows a ha1
        · obtain ⟨hUd, hRd⟩ := ih (k - a) (by omega) hdk
          exact strictRate_D_missing_rows hd1 hUd hRd a
      · have hb1 : 1 ≤ b := by omega
        by_cases hd : k - a = 1
        · exact strictRate_stratum_residual_one ha hb1 hba hd
        · exact strictRate_stratum_positive ha hb1 hba (ih (k - a) (by omega) hdk).2
  have hall (a b : ℕ) (ha : a < k) (hb : b < k) :
      StrictRate (fun n p => StratumProbability p k a b n) ((1 / 2 : ℝ) ^ k) := by
    rcases le_total b a with hba | hab
    · exact hordered a b ha hb hba
    · apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ (hordered b a hb ha hab)
      intro n _ p _
      exact (stratumProbability_transpose p k a b n).le
  have hsum := strictRate_finset_sum (range k)
    (fun a n p => ∑ b ∈ range k, StratumProbability p k a b n)
    (show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity)
    (fun a ha => strictRate_finset_sum (range k) (fun b n p => StratumProbability p k a b n)
      (by positivity) (fun b hb => hall a b (mem_range.mp ha) (mem_range.mp hb)))
  apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hsum
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  exact outsideProbability_le_strata hp0 hp1 k n

end
end NearFair.General

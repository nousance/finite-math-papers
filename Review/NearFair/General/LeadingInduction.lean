module
public import Review.NearFair.General.OutsideRate
public import Review.NearFair.General.StructuredRates
public import Review.NearFair.General.PairlessTransfer
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

/-- The simultaneous all-corank induction. Every quantity is the probability
of an actual matrix event; no remainder estimate is an input. -/
theorem all_k_leading_rates (k : ℕ) : 2 ≤ k →
    StrictRate (fun n p => U p k n) ((1 / 2 : ℝ) ^ k) ∧
    StrictRate (fun n p => OutsideProbability p k n) ((1 / 2 : ℝ) ^ k) ∧
    UpperRate (fun n p => R p k n) ((1 / 2 : ℝ) ^ k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hD : StrictRate (fun n p => D p (k - 1) (n - 1) n) ((1 / 2 : ℝ) ^ (k - 1)) := by
      by_cases hk2 : k = 2
      · subst k
        simpa only [Nat.reduceSub, pow_one] using strictRate_D_one_missing_rows 1 (by omega)
      · have hd : 2 ≤ k - 1 := by omega
        obtain ⟨hU, _, hR⟩ := ih (k - 1) (by omega) hd
        exact strictRate_D_missing_rows (by omega) hU hR 1
    have hU := strictRate_pairless_square hk hD
    have hO := strictRate_outside_of_previous hk hU (fun d hd hdk =>
      ⟨(ih d hdk hd).1, (ih d hdk hd).2.2⟩)
    refine ⟨hU, hO, ?_⟩
    have hsum := upperRate_add (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity)
      (upperRate_structured k) (upperRate_of_strictRate hO)
    apply upperRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hsum
    intro n _ p hp
    have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
    have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
    exact R_le_structured_add_outside hp0 hp1 k n

theorem strictRate_pairless_all_k {k : ℕ} (hk : 2 ≤ k) :
    StrictRate (fun n p => U p k n) ((1 / 2 : ℝ) ^ k) := (all_k_leading_rates k hk).1

theorem strictRate_outside_all_k {k : ℕ} (hk : 2 ≤ k) :
    StrictRate (fun n p => OutsideProbability p k n) ((1 / 2 : ℝ) ^ k) := (all_k_leading_rates k hk).2.1

theorem upperRate_R_all_k {k : ℕ} (hk : 2 ≤ k) :
    UpperRate (fun n p => R p k n) ((1 / 2 : ℝ) ^ k) := (all_k_leading_rates k hk).2.2

end
end NearFair.General

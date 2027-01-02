module
public import Review.NearFair.General.HigherEvents
public import Review.NearFair.General.ScaledStratumRates
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem strictRate_higherStratum_of_plain {k a b : ℕ} {s : ℝ}
    (Q : ∀ n : ℕ, (Fin n → Fin n → Bool) → Prop)
    (hplain : StrictRate (fun n p => StratumProbability p k a b n) s) :
    StrictRate (fun n p => HigherStratumProbability p k a b n Q) s := by
  apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hplain
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  exact higherStratum_le_plain hp0 hp1 k a b n Q

theorem strictRate_higherStratum_zero {k : ℕ} {s : ℝ}
    (Q : ∀ n : ℕ, (Fin n → Fin n → Bool) → Prop)
    (hU : StrictRate (fun n p => U p k n) s) :
    StrictRate (fun n p => HigherStratumProbability p k 0 0 n Q) s := by
  apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hU
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  exact (higherStratum_le_plain hp0 hp1 k 0 0 n Q).trans (stratum_zero_le_U hp0 hp1 k n)

theorem strictRate_higherOutside_of_ordered_strata {k : ℕ} {s : ℝ} (hs : 0 < s)
    (Q : ∀ n : ℕ, (Fin n → Fin n → Bool) → Prop)
    (hcopy : ∀ n (W : Fin n → Fin n → Bool), copyLevelStructuredEvent n k W → Q n W)
    (htrans : ∀ n (W : Fin n → Fin n → Bool), Q n W ↔ Q n (fun j i => W i j))
    (hordered : ∀ a b : ℕ, a < k → b < k → b ≤ a →
      StrictRate (fun n p => HigherStratumProbability p k a b n Q) s) :
    StrictRate (fun n p => HigherOutsideProbability p k n Q) s := by
  have hall (a b : ℕ) (ha : a < k) (hb : b < k) :
      StrictRate (fun n p => HigherStratumProbability p k a b n Q) s := by
    rcases le_total b a with hba | hab
    · exact hordered a b ha hb hba
    · apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ (hordered b a hb ha hab)
      intro n _ p _
      exact (higherStratum_transpose p k a b n Q (htrans n)).le
  have hsum := strictRate_finset_sum (range k)
    (fun a n p => ∑ b ∈ range k, HigherStratumProbability p k a b n Q) hs
    (fun a ha => strictRate_finset_sum (range k)
      (fun b n p => HigherStratumProbability p k a b n Q) hs
      (fun b hb => hall a b (mem_range.mp ha) (mem_range.mp hb)))
  apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hsum
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  exact higherOutside_le_strata hp0 hp1 k n Q (hcopy n)

end
end NearFair.General

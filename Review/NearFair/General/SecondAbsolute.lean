module
public import Review.NearFair.General.SecondRemainder
public import Review.NearFair.General.HigherFiniteBounds
public import Review.NearFair.General.GlobalRates
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

theorem strictRate_second_error_all {k : ℕ} (hk : 2 ≤ k) :
    StrictRate (fun n p => |R p k n -
      (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k)|)
      ((73 / 100 : ℝ) * (1 / 2) ^ k) := by
  apply strictRate_rank_error_of_remainder (fun n => higherSecondStructuredEvent n k)
    (fun n p => copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k)
    (fun _ W => higherSecondStructuredEvent_forces_rank_defect (by omega) W)
    (by positivity) ?_ (uniformExp_higherSecond_structured_error hk) (strictRate_second_outside_all hk)
  rw [pow_succ]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

/-- Closed all-dimension absolute second-scale formula. The normalized
error base 0.735 is independent of the fixed corank. -/
theorem theoremS_all_k_absolute {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |R p k n - (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k)| ≤
          C * ((147 / 200 : ℝ) * (1 / 2) ^ k) ^ n := by
  have hbase : (73 / 100 : ℝ) * (1 / 2) ^ k ≤ (147 / 200 : ℝ) * (1 / 2) ^ k := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hU := uniformExp_mono (by positivity) hbase
    (uniformExp_of_strictRate (strictRate_second_error_all hk))
  apply all_dimensions_of_uniformExp (by positivity) ?_
    (fun n => 1 + 2 * (Fintype.card (HigherSecondLabel n k) : ℝ))
    (fun n p hp0 hp1 => higherSecond_error_finite hp0 hp1 n k) hU
  have hpw : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

end
end NearFair.General

module
public import Review.NearFair.General.ThirdRemainder
public import Review.NearFair.General.ThirdLevelTwoRate
public import Review.NearFair.General.SecondAbsolute
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

theorem strictRate_third_error_of_outside {k : ℕ} (hk : 2 ≤ k)
    (hO : StrictRate (fun n p => HigherOutsideProbability p k n
      (fun n => higherThirdStructuredEvent n k)) ((121 / 200 : ℝ) * (1 / 2) ^ k)) :
    StrictRate (fun n p => |R p k n -
      (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
        higherThirdSquareFirstMoment p n k)|) ((121 / 200 : ℝ) * (1 / 2) ^ k) := by
  apply strictRate_rank_error_of_remainder (fun n => higherThirdStructuredEvent n k)
    (fun n p => copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
      higherThirdSquareFirstMoment p n k)
    (fun _ W => higherThirdStructuredEvent_forces_rank_defect hk W)
    (by positivity) ?_ (uniformExp_higherThird_structured_error hk) hO
  rw [pow_succ]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

theorem theoremT_absolute_of_outside {k : ℕ} (hk : 2 ≤ k)
    (hO : StrictRate (fun n p => HigherOutsideProbability p k n
      (fun n => higherThirdStructuredEvent n k)) ((121 / 200 : ℝ) * (1 / 2) ^ k)) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |R p k n - (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
          higherThirdSquareFirstMoment p n k)| ≤ C * ((153 / 250 : ℝ) * (1 / 2) ^ k) ^ n := by
  have hbase : (121 / 200 : ℝ) * (1 / 2) ^ k ≤ (153 / 250 : ℝ) * (1 / 2) ^ k := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hU := uniformExp_mono (by positivity) hbase
    (uniformExp_of_strictRate (strictRate_third_error_of_outside hk hO))
  apply all_dimensions_of_uniformExp (by positivity) ?_
    (fun n => 1 + 2 * (Fintype.card (HigherThirdLabel n k) : ℝ))
    (fun n p hp0 hp1 => higherThird_error_finite hp0 hp1 n k) hU
  have hpw : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

theorem theoremT_ge_three_absolute {k : ℕ} (hk : 3 ≤ k) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |R p k n - (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
          higherThirdSquareFirstMoment p n k)| ≤ C * ((153 / 250 : ℝ) * (1 / 2) ^ k) ^ n :=
  theoremT_absolute_of_outside (by omega) (strictRate_third_outside_ge_three hk)

/-- The actual higher-label third-scale remainder, for every fixed corank at least two. -/
theorem strictRate_third_outside_all {k : ℕ} (hk : 2 ≤ k) :
    StrictRate (fun n p => HigherOutsideProbability p k n
      (fun n => higherThirdStructuredEvent n k)) ((121 / 200 : ℝ) * (1 / 2) ^ k) := by
  by_cases hk2 : k = 2
  · subst k
    exact strictRate_third_outside_two
  · exact strictRate_third_outside_ge_three (by omega)

theorem strictRate_third_error_all {k : ℕ} (hk : 2 ≤ k) :
    StrictRate (fun n p => |R p k n -
      (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
        higherThirdSquareFirstMoment p n k)|) ((121 / 200 : ℝ) * (1 / 2) ^ k) :=
  strictRate_third_error_of_outside hk (strictRate_third_outside_all hk)

/-- Closed third scale, including every dimension and every fixed corank at least two. -/
theorem theoremT_all_k_absolute {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |R p k n - (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
          higherThirdSquareFirstMoment p n k)| ≤ C * ((153 / 250 : ℝ) * (1 / 2) ^ k) ^ n :=
  theoremT_absolute_of_outside hk (strictRate_third_outside_all hk)

end
end NearFair.General

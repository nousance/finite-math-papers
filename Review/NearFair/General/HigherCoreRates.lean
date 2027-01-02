module
public import Review.NearFair.General.HigherCoreBounds
public import Review.NearFair.Analytic.RectangularMissing
public import Review.NearFair.General.ThirdWideNumeric
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem strictRate_higherSecond_stratum_one {k : ℕ} (hk : 2 ≤ k) :
    StrictRate (fun n p => HigherStratumProbability p k (k - 1) 0 n
      (fun n => higherSecondStructuredEvent n k)) ((73 / 100 : ℝ) * (1 / 2) ^ k) := by
  have he : (1 / 2 : ℝ) ^ k = (1 / 2) ^ (k - 1) * (1 / 2) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hgap : (1 / 2 : ℝ) ^ (k - 1) * (17 / 50) < (73 / 100 : ℝ) * (1 / 2) ^ k := by
    rw [he]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k - 1)]
  have hw := strictRate_bias_mul_uniform (k - 1) (by norm_num : (0 : ℝ) < 17 / 50)
    hgap (uniformExp_rectangular_second_missing (k - 1) (by omega))
    (fun n p hp0 hp1 => (isLaw_bernMat hp0 hp1 (Fin (n - (k - 1))) (Fin n)).prob_nonneg _)
  have hpoly := strictRate_poly (show (0 : ℝ) ≤ 2 ^ (k - 1) by positivity) (2 * (k - 1)) hw
  apply strictRate_of_le (N := k) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hpoly
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  exact (prob_higherSecond_stratum_one_le hk (by omega) hp0 hp1
    (hp0.trans (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _)).trans_eq (by ring)

theorem strictRate_higherThird_stratum_one {k : ℕ} (hk : 2 ≤ k) :
    StrictRate (fun n p => HigherStratumProbability p k (k - 1) 0 n
      (fun n => higherThirdStructuredEvent n k)) ((121 / 200 : ℝ) * (1 / 2) ^ k) := by
  have he : (1 / 2 : ℝ) ^ k = (1 / 2) ^ (k - 1) * (1 / 2) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hgap : (1 / 2 : ℝ) ^ (k - 1) * (7 / 25) < (121 / 200 : ℝ) * (1 / 2) ^ k := by
    rw [he]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k - 1)]
  have hw := strictRate_bias_mul_uniform (k - 1) (by norm_num : (0 : ℝ) < 7 / 25)
    hgap (uniformExp_rectangular_third_missing (k - 1) (by omega))
    (fun n p hp0 hp1 => (isLaw_bernMat hp0 hp1 (Fin (n - (k - 1))) (Fin n)).prob_nonneg _)
  have hpoly := strictRate_poly (show (0 : ℝ) ≤ 2 ^ (k - 1) by positivity) (2 * (k - 1)) hw
  apply strictRate_of_le (N := k) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hpoly
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  exact (prob_higherThird_stratum_one_le hk (by omega) hp0 hp1
    (hp0.trans (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _)).trans_eq (by ring)

theorem strictRate_higherThird_stratum_two_of_wide {k : ℕ} (hk : 3 ≤ k)
    (hwide : UniformExp (fun n p => prob (bernMat p (Fin (n - (k - 2))) (Fin n))
      WideNoThetaDefect) (29 / 200)) :
    StrictRate (fun n p => HigherStratumProbability p k (k - 2) 0 n
      (fun n => higherThirdStructuredEvent n k)) ((121 / 200 : ℝ) * (1 / 2) ^ k) := by
  have he : (1 / 2 : ℝ) ^ k = (1 / 2) ^ (k - 2) * (1 / 2) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k)]
  have hgap : (1 / 2 : ℝ) ^ (k - 2) * (29 / 200) < (121 / 200 : ℝ) * (1 / 2) ^ k := by
    rw [he]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k - 2)]
  have hw := strictRate_bias_mul_uniform (k - 2) (by norm_num : (0 : ℝ) < 29 / 200)
    hgap hwide
    (fun n p hp0 hp1 => (isLaw_bernMat hp0 hp1 (Fin (n - (k - 2))) (Fin n)).prob_nonneg _)
  have hpoly := strictRate_poly (show (0 : ℝ) ≤ 2 ^ (k - 2) by positivity) (2 * (k - 2)) hw
  apply strictRate_of_le (N := k) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hpoly
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  exact (prob_higherThird_stratum_two_le hk (by omega) hp0 hp1
    (hp0.trans (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _)).trans_eq (by ring)

end
end NearFair.General

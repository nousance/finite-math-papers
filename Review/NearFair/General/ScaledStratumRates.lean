module
public import Review.NearFair.General.StratumRates
public import Review.NearFair.General.ScaledInduction
public import Review.NearFair.General.RefinedSingularity
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem strictRate_stratum_colzero_scaled {k a : ℕ} {s : ℝ} (ha : a ≤ k)
    (hcore : StrictRate (fun n p => D p (k - a) (n - a) n)
      (s * (1 / 2 : ℝ) ^ (k - a))) :
    StrictRate (fun n p => StratumProbability p k a 0 n) (s * (1 / 2 : ℝ) ^ k) := by
  have hw := strictRate_bias_mul a hcore
    (fun n p hp0 hp1 => D_nonneg hp0 hp1 (k - a) (n - a) n)
  have he : (1 / 2 : ℝ) ^ a * (s * (1 / 2 : ℝ) ^ (k - a)) = s * (1 / 2 : ℝ) ^ k := by
    calc _ = s * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (k - a)) := by ring
         _ = _ := by rw [← pow_add, Nat.add_sub_of_le ha]
  rw [he] at hw
  apply strictRate_stratum_of_weighted ha
  simpa only [Nat.add_zero, Nat.sub_zero] using hw

theorem strictRate_stratum_positive_scaled {k a b : ℕ} {s : ℝ}
    (ha : a < k) (hb : 1 ≤ b) (hba : b ≤ a) (hs : (1 / 2 : ℝ) < s)
    (hR : UpperRate (fun n p => R p (k - a) n) ((1 / 2 : ℝ) ^ (k - a))) :
    StrictRate (fun n p => StratumProbability p k a b n) (s * (1 / 2 : ℝ) ^ k) := by
  have hd : 1 ≤ k - a := by omega
  have ht0 : 0 < (1 / 2 : ℝ) ^ (k - a) := pow_pos (by norm_num) _
  have ht1 : (1 / 2 : ℝ) ^ (k - a) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hRs := upperRate_shift ht0.le ht1 a hR
  have hgap : (1 / 2 : ℝ) ^ (a + b) * (1 / 2 : ℝ) ^ (k - a) < s * (1 / 2 : ℝ) ^ k := by
    have he : (1 / 2 : ℝ) ^ (a + b) * (1 / 2 : ℝ) ^ (k - a) ≤
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [← pow_add, ← pow_succ']
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      omega
    exact he.trans_lt (mul_lt_mul_of_pos_right hs (pow_pos (by norm_num) k))
  have hw := strictRate_bias_mul_upper (a + b) ht0.le hgap hRs
    (fun n p hp0 hp1 => R_nonneg hp0 hp1 (k - a) (n - a))
  apply strictRate_stratum_of_weighted ha.le
  apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hw
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  exact mul_le_mul_of_nonneg_left
    (rectangular_le_unrestricted_square hp0 hp1 (k - a) (n - a) (n - b) (by omega))
    (pow_nonneg (hp0.trans (le_max_left _ _)) _)

theorem strictRate_stratum_residual_one_scaled {k a b : ℕ} {s : ℝ}
    (ha : a < k) (hb : 1 ≤ b) (hba : b ≤ a) (hd : k - a = 1) (hs : (103 / 200 : ℝ) < s) :
    StrictRate (fun n p => StratumProbability p k a b n) (s * (1 / 2 : ℝ) ^ k) := by
  have hRs := uniformExp_shift (by norm_num : (0 : ℝ) < 103 / 200)
    (by norm_num : (103 : ℝ) / 200 ≤ 1) a uniformExp_R_one_refined
  have hbase : (1 / 2 : ℝ) ^ (a + b) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : k ≤ a + b)
  have hgap : (1 / 2 : ℝ) ^ (a + b) * (103 / 200) < s * (1 / 2 : ℝ) ^ k := by
    calc _ ≤ (103 / 200 : ℝ) * (1 / 2 : ℝ) ^ k := by nlinarith only [hbase]
         _ < _ := mul_lt_mul_of_pos_right hs (pow_pos (by norm_num) k)
  have hw := strictRate_bias_mul_uniform (a + b) (by norm_num : (0 : ℝ) < 103 / 200)
    hgap hRs (fun n p hp0 hp1 => R_nonneg hp0 hp1 1 (n - a))
  apply strictRate_stratum_of_weighted ha.le
  apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hw
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  rw [hd]
  exact mul_le_mul_of_nonneg_left
    (rectangular_le_unrestricted_square hp0 hp1 1 (n - a) (n - b) (by omega))
    (pow_nonneg (hp0.trans (le_max_left _ _)) _)

end
end NearFair.General

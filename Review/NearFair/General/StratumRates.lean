module
public import Review.NearFair.General.StratumEvents
public import Review.NearFair.General.RectangularRates
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem offCore_exponent {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    n * n - (n - a) * (n - b) = (a + b) * n - a * b := by
  have hna := Nat.sub_add_cancel ha
  have hnb := Nat.sub_add_cancel hb
  have he : n * n + a * b = (n - a) * (n - b) + (a + b) * n := by nlinarith
  omega

theorem stratumProbability_le_weighted {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k a b n : ℕ} (hak : a ≤ k) (han : a ≤ n) (hbn : b ≤ n) :
    StratumProbability p k a b n ≤
      (2 : ℝ) ^ (a + b + a * b) * (n : ℝ) ^ (2 * (a + b)) *
        ((max p (1 - p)) ^ ((a + b) * n) * D p (k - a) (n - a) (n - b)) := by
  have hh0 : 0 ≤ max p (1 - p) := hp0.trans (le_max_left _ _)
  have ht := prob_copyDefectStratum_rank_le (n := n) (b := b) hp0 hp1 hh0 (le_max_left _ _) (le_max_right _ _) hak
  rw [offCore_exponent han hbn] at ht
  have hpow := bias_pow_sub_le hp0 hp1 ((a + b) * n) (a * b)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (2 : ℝ) ^ (a + b) * (n : ℝ) ^ (2 * (a + b)) by positivity))
    (D_nonneg hp0 hp1 (k - a) (n - a) (n - b))
  exact ht.trans (hm.trans_eq (by rw [pow_add]; ring))

theorem strictRate_stratum_of_weighted {k a b : ℕ} {s : ℝ} (ha : a ≤ k)
    (hcore : StrictRate (fun n p => (max p (1 - p)) ^ ((a + b) * n) *
      D p (k - a) (n - a) (n - b)) s) :
    StrictRate (fun n p => StratumProbability p k a b n) s := by
  have ht := strictRate_poly (show (0 : ℝ) ≤ 2 ^ (a + b + a * b) by positivity)
    (2 * (a + b)) hcore
  apply strictRate_of_le (N := a + b) (by norm_num : (0 : ℝ) < 1 / 200) ?_ ht
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  exact stratumProbability_le_weighted hp0 hp1 ha (by omega) (by omega)

theorem strictRate_stratum_colzero {k a : ℕ} (ha : a ≤ k)
    (hcore : StrictRate (fun n p => D p (k - a) (n - a) n) ((1 / 2 : ℝ) ^ (k - a))) :
    StrictRate (fun n p => StratumProbability p k a 0 n) ((1 / 2 : ℝ) ^ k) := by
  have hw := strictRate_bias_mul a hcore
    (fun n p hp0 hp1 => D_nonneg hp0 hp1 (k - a) (n - a) n)
  have he : (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (k - a) = (1 / 2 : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  rw [he] at hw
  apply strictRate_stratum_of_weighted ha
  simpa only [Nat.add_zero, Nat.sub_zero] using hw

theorem strictRate_stratum_positive {k a b : ℕ} (ha : a < k) (hb : 1 ≤ b) (hba : b ≤ a)
    (hR : UpperRate (fun n p => R p (k - a) n) ((1 / 2 : ℝ) ^ (k - a))) :
    StrictRate (fun n p => StratumProbability p k a b n) ((1 / 2 : ℝ) ^ k) := by
  have hd : 1 ≤ k - a := by omega
  have ht0 : 0 < (1 / 2 : ℝ) ^ (k - a) := pow_pos (by norm_num) _
  have ht1 : (1 / 2 : ℝ) ^ (k - a) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hRs := upperRate_shift ht0.le ht1 a hR
  have hgap : (1 / 2 : ℝ) ^ (a + b) * (1 / 2 : ℝ) ^ (k - a) < (1 / 2 : ℝ) ^ k := by
    rw [← pow_add]
    apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
    omega
  have hw := strictRate_bias_mul_upper (a + b) ht0.le hgap hRs
    (fun n p hp0 hp1 => R_nonneg hp0 hp1 (k - a) (n - a))
  apply strictRate_stratum_of_weighted ha.le
  apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hw
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hh0 : 0 ≤ max p (1 - p) := hp0.trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left
    (rectangular_le_unrestricted_square hp0 hp1 (k - a) (n - a) (n - b) (by omega))
    (pow_nonneg hh0 _)

theorem strictRate_stratum_residual_one {k a b : ℕ} (ha : a < k) (hb : 1 ≤ b)
    (hba : b ≤ a) (hd : k - a = 1) :
    StrictRate (fun n p => StratumProbability p k a b n) ((1 / 2 : ℝ) ^ k) := by
  have hRs := uniformExp_shift (by norm_num : (0 : ℝ) < 63 / 100)
    (by norm_num : (63 : ℝ) / 100 ≤ 1) a uniformExp_R_one
  have hbase : (1 / 2 : ℝ) ^ (a + b) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : k ≤ a + b)
  have hgap : (1 / 2 : ℝ) ^ (a + b) * (63 / 100) < (1 / 2 : ℝ) ^ k := by
    have ht0 : 0 < (1 / 2 : ℝ) ^ (a + b) := pow_pos (by norm_num) _
    nlinarith
  have hw := strictRate_bias_mul_uniform (a + b) (by norm_num : (0 : ℝ) < 63 / 100)
    hgap hRs (fun n p hp0 hp1 => R_nonneg hp0 hp1 1 (n - a))
  apply strictRate_stratum_of_weighted ha.le
  apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hw
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hh0 : 0 ≤ max p (1 - p) := hp0.trans (le_max_left _ _)
  rw [hd]
  exact mul_le_mul_of_nonneg_left
    (rectangular_le_unrestricted_square hp0 hp1 1 (n - a) (n - b) (by omega))
    (pow_nonneg hh0 _)

end
end NearFair.General

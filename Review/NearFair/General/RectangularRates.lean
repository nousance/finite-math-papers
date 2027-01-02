module
public import Review.NearFair.General.RectangularBase
public import Review.NearFair.General.WeightedRates
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem D_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d m n : ℕ) : 0 ≤ D p d m n :=
  (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).prob_nonneg _

theorem strictRate_D_missing_rows {d : ℕ} (hd : 1 ≤ d)
    (hU : StrictRate (fun n p => U p d n) ((1 / 2 : ℝ) ^ d))
    (hR : UpperRate (fun n p => R p d n) ((1 / 2 : ℝ) ^ d)) (a : ℕ) :
    StrictRate (fun n p => D p d (n - a) n) ((1 / 2 : ℝ) ^ d) := by
  have ht0 : 0 < (1 / 2 : ℝ) ^ d := pow_pos (by norm_num) d
  have ht1 : (1 / 2 : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hUs := strictRate_shift ht1.le a hU
  have hRs := upperRate_shift ht0.le ht1 (a + 1) hR
  have hweighted := strictRate_bias_mul_upper 1 ht0.le
    (show (1 / 2 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ d < (1 / 2 : ℝ) ^ d by norm_num)
    hRs (fun n p hp0 hp1 => R_nonneg hp0 hp1 d (n - (a + 1)))
  have hpoly := strictRate_poly (show (0 : ℝ) ≤ 2 ^ (a + 1) by positivity) 2 hweighted
  apply strictRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_
    (strictRate_add hUs hpoly)
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hh0 : 0 ≤ max p (1 - p) := hp0.trans (le_max_left _ _)
  have hc := rectangular_to_square_le hp0 hp1 hh0 (le_max_left _ _) (le_max_right _ _)
    d (n - a) n (Nat.sub_le n a)
  have hpow := bias_pow_sub_le hp0 hp1 n a
  have hdim : ((n - a : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le n a) 2
  have hterm : 2 * ((n - a : ℕ) : ℝ) ^ 2 * (max p (1 - p)) ^ (n - a) * R p d (n - a - 1) ≤
      2 ^ (a + 1) * (n : ℝ) ^ 2 * ((max p (1 - p)) ^ (1 * n) * R p d (n - (a + 1))) := by
    rw [Nat.sub_sub, one_mul]
    calc _ ≤ 2 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ a * (max p (1 - p)) ^ n) * R p d (n - (a + 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hdim (by norm_num)) hpow
            (pow_nonneg hh0 _) (by positivity)) (R_nonneg hp0 hp1 _ _)
      _ = _ := by rw [pow_succ]; ring
  exact hc.trans (add_le_add (le_refl _) hterm)

theorem uniformExp_R_one : UniformExp (fun n p => R p 1 n) (63 / 100) := by
  obtain ⟨w, C, hw, hwc, hC, hN⟩ := exists_R_one_bound
  exact ⟨w, C, hw, hwc, hC, 0, fun n _ p hp => hN n p hp⟩

end
end NearFair.General

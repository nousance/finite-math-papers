module

public import Review.NearFair.General.ThirdWide

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

theorem prob_third_row_obstruction_numeric {m n : ℕ} (hm : 12 ≤ m + 1) (hmn : m + 1 ≤ n)
    {p C : ℝ} (hp : |p - 1 / 2| ≤ 1 / 1000) (hC : 0 ≤ C)
    (hR : prob (bernMat p (Fin m) (Fin n)) ThirdRectangularEvent ≤ C * ((7 : ℝ) / 25) ^ n) :
    prob (bernMat p (Fin (m + 1)) (Fin n)) ThirdRowObstruction ≤
      (5376 + 80 * C) * (n : ℝ) ^ 12 * ((18 : ℝ) / 125) ^ n := by
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hph : p ≤ (501 : ℝ) / 1000 := by linarith [(abs_le.mp hp).2]
  have hqh : 1 - p ≤ (501 : ℝ) / 1000 := by linarith [(abs_le.mp hp).1]
  have hx : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hco (s : ℕ) (hs : s ≤ 12) :
      (2 * ((m + 1 : ℕ) : ℝ)) ^ s ≤ 2 ^ s * (n : ℝ) ^ 12 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) hx s).trans (pow_le_pow_right₀ hn hs)) (by positivity)
  let q := ((18 : ℝ) / 125) ^ n
  have hq : 0 ≤ q := by dsimp [q]; positivity
  obtain ⟨h44, h46, h66⟩ := thirdPairProbabilityBounds (m + 1) n hm p hp
  have h44' := h44.trans (mul_le_mul_of_nonneg_right (hco 8 (by decide)) hq)
  have h46' := h46.trans (mul_le_mul_of_nonneg_right (hco 10 (by decide)) hq)
  have h66' := h66.trans (mul_le_mul_of_nonneg_right (hco 12 (by decide)) hq)
  have hprod : (((501 : ℝ) / 1000) * (7 / 25)) ^ n ≤ q :=
    pow_le_pow_left₀ (by positivity) (by norm_num) n
  have hCR' (r : ℕ) (hr : r + 1 ≤ 12) :
      prob (bernMat p (Fin (m + 1)) (Fin n)) (CircuitReduction r ThirdRectangularEvent) ≤
        2 ^ (r + 1) * C * (n : ℝ) ^ 12 * q := by
    have hCR := prob_circuitReduction_le (r := r) (m := m) (n := n)
      hp0 hp1 (by norm_num : (0 : ℝ) ≤ 501 / 1000) hph hqh ThirdRectangularEvent
    calc _ ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ (r + 1) * ((501 : ℝ) / 1000) ^ n *
          (C * ((7 : ℝ) / 25) ^ n) := by
            have ht := hCR.trans (mul_le_mul_of_nonneg_left hR
              (show 0 ≤ (2 * ((m : ℝ) + 1)) ^ (r + 1) * ((501 : ℝ) / 1000) ^ n by positivity))
            simpa only [Nat.cast_add, Nat.cast_one] using ht
         _ = (2 * ((m + 1 : ℕ) : ℝ)) ^ (r + 1) * C *
           (((501 : ℝ) / 1000) * (7 / 25)) ^ n := by
           rw [mul_pow ((501 : ℝ) / 1000) ((7 : ℝ) / 25) n]
           ring
         _ ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ (r + 1) * C * q :=
           mul_le_mul_of_nonneg_left hprod (by positivity)
         _ ≤ (2 ^ (r + 1) * (n : ℝ) ^ 12) * C * q :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hco (r + 1) hr) hC) hq
         _ = _ := by ring
  have h3 := hCR' 3 (by decide)
  have h5 := hCR' 5 (by decide)
  norm_num at h44' h46' h66' h3 h5
  have hsplit := prob_third_row_obstruction_le (m := m) (n := n) hp0 hp1
  change _ ≤ (5376 + 80 * C) * (n : ℝ) ^ 12 * q
  nlinarith only [h44', h46', h66', h3, h5, hsplit]

theorem uniformExp_wide_noTheta_of_rectangular {a : ℕ} (ha : 1 ≤ a)
    (hR : CircuitRowRate {4, 6} (a + 1) (7 / 25)) :
    UniformExp (fun n p => prob (bernMat p (Fin (n - a)) (Fin n)) WideNoThetaDefect)
      (29 / 200) := by
  obtain ⟨wF, CF, hwF, _, hCF, NF, hF⟩ := uniformExp_wide_noCircuits ha hR
  obtain ⟨wR, CR, hwR, _, hCR, NR, hR⟩ := hR
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := (18 : ℝ) / 125) (b := (29 : ℝ) / 200) (B := CF + 5376 + 80 * CR)
    (by norm_num) (by norm_num) (by positivity) 12
  let w := min (min wF wR) (1 / 1000)
  have hw : 0 < w := lt_min (lt_min hwF hwR) (by norm_num)
  have hwcap : w ≤ 1 / 1000 := min_le_right _ _
  refine ⟨w, 1, hw, hwcap.trans (by norm_num), by norm_num,
    NF + NR + NP + a + 12, ?_⟩
  intro n hn p hp
  have hpF : |p - 1 / 2| ≤ wF := hp.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hpR : |p - 1 / 2| ≤ wR := hp.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - a ≠ 0)
  have hdim : n - (a + 1) = m := by omega
  have hF' := hF n (by omega) p hpF
  have hR' := hR n (by omega) p hpR
  dsimp only at hF' hR' ⊢
  rw [hm] at hF'
  rw [hdim] at hR'
  change prob (bernMat p (Fin m) (Fin n)) ThirdRectangularEvent ≤
    CR * ((7 : ℝ) / 25) ^ n at hR'
  have hOb := prob_third_row_obstruction_numeric (m := m) (n := n)
    (by omega) (by omega) (hp.trans hwcap) hCR.le hR'
  have hFree : prob (bernMat p (Fin (m + 1)) (Fin n))
      (RankDefectWith 2 (NoShortRows {4, 6})) ≤
        CF * (n : ℝ) ^ 12 * ((18 : ℝ) / 125) ^ n := by
    apply hF'.trans
    calc _ ≤ CF * ((18 : ℝ) / 125) ^ n :=
           mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) hCF.le
         _ ≤ _ := by
           have hpw := one_le_pow₀ hn1 (n := 12)
           have hc : CF ≤ CF * (n : ℝ) ^ 12 := by
             simpa only [mul_one] using mul_le_mul_of_nonneg_left hpw hCF.le
           exact mul_le_mul_of_nonneg_right hc (pow_nonneg (by norm_num) n)
  have hsplit := prob_wide_noTheta_decomposition (m := m) (n := n) hp0 hp1
  have hP := hpoly n (by omega)
  rw [hm]
  simp only [one_mul]
  calc _ ≤ _ := hsplit
       _ ≤ CF * (n : ℝ) ^ 12 * ((18 : ℝ) / 125) ^ n +
          (5376 + 80 * CR) * (n : ℝ) ^ 12 * ((18 : ℝ) / 125) ^ n := add_le_add hFree hOb
       _ = (CF + 5376 + 80 * CR) * (n : ℝ) ^ 12 * ((18 : ℝ) / 125) ^ n := by ring
       _ ≤ _ := hP

end
end NearFair.General

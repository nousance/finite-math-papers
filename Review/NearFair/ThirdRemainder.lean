module

public import Review.NearFair.ThirdRemainderFinite
public import Review.NearFair.RectangularScales

@[expose] public section

namespace NearFair
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

def ThirdPairProbabilityBounds : Prop :=
  ∀ m n : ℕ, 12 ≤ m → ∀ p : ℝ, |p - 1 / 2| ≤ 1 / 1000 →
    prob (bernMat p (Fin m) (Fin n)) FourFourOffTheta ≤
      (2 * (m : ℝ)) ^ 8 * ((18 : ℝ) / 125) ^ n ∧
    prob (bernMat p (Fin m) (Fin n)) FourSixPairless ≤
      (2 * (m : ℝ)) ^ 10 * ((18 : ℝ) / 125) ^ n ∧
    prob (bernMat p (Fin m) (Fin n)) SixSixNoFour ≤
      (2 * (m : ℝ)) ^ 12 * ((18 : ℝ) / 125) ^ n

theorem exists_third_remainder_of_pair_bounds (hPairs : ThirdPairProbabilityBounds) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ ∃ N : ℕ, 12 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        prob (bernMat p (Fin n) (Fin n))
          (fun W => (signMatrixRect W).rank + 2 ≤ n ∧ ¬thirdStructuredEvent n W) ≤
            ((289 : ℝ) / 2000) ^ n := by
  obtain ⟨wF, hwF, _, NF, _, hfree⟩ := exists_circuitFree_square_bound
    (b := (7 : ℝ) / 25) (a := (143 : ℝ) / 1000) (c := (18 : ℝ) / 125)
    rectangular_third_bound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨wR, C, hwR, _, hC, hR⟩ := rectangular_third_bound
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := (18 : ℝ) / 125) (b := (289 : ℝ) / 2000) (B := 10753 + 164 * C)
    (by norm_num) (by norm_num) (by positivity) 12
  let w := min (min wF wR) (1 / 1000)
  have hw : 0 < w := lt_min (lt_min hwF hwR) (by norm_num)
  have hwcap : w ≤ 1 / 1000 := min_le_right _ _
  refine ⟨w, hw, hwcap, NF + NP + 12, by omega, ?_⟩
  intro n hn p hp
  have hpF : |p - 1 / 2| ≤ wF := hp.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hpR : |p - 1 / 2| ≤ wR := hp.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hph : p ≤ (501 : ℝ) / 1000 := by linarith [(abs_le.mp hp).2]
  have hqh : 1 - p ≤ (501 : ℝ) / 1000 := by linarith [(abs_le.mp hp).1]
  have hn12 : 12 ≤ n := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let x : ℝ := (m : ℝ) + 1
  let q : ℝ := ((18 : ℝ) / 125) ^ (m + 1)
  have hx : 1 ≤ x := by dsimp [x]; have hm := Nat.cast_nonneg (α := ℝ) m; linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h12 : 1 ≤ x ^ 12 := one_le_pow₀ hx
  have hF := hfree (m + 1) (by omega) p hpF
  have hF' : prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
      (CircuitFreeRankDefect 2 {4, 6}) ≤ x ^ 12 * q := hF.trans (by nlinarith)
  obtain ⟨h44, h46, h66⟩ := hPairs (m + 1) (m + 1) hn12 p (hp.trans hwcap)
  simp only [Nat.cast_succ] at h44 h46 h66
  have h44' : prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) FourFourOffTheta ≤
      256 * x ^ 12 * q := by
    have hx8 := pow_le_pow_right₀ hx (by decide : 8 ≤ 12)
    apply h44.trans
    change (2 * x) ^ 8 * q ≤ _
    calc _ = 256 * x ^ 8 * q := by ring
         _ ≤ _ := by gcongr
  have h46' : prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) FourSixPairless ≤
      1024 * x ^ 12 * q := by
    have hx10 := pow_le_pow_right₀ hx (by decide : 10 ≤ 12)
    apply h46.trans
    change (2 * x) ^ 10 * q ≤ _
    calc _ = 1024 * x ^ 10 * q := by ring
         _ ≤ _ := by gcongr
  have h66' : prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) SixSixNoFour ≤
      4096 * x ^ 12 * q := by
    apply h66.trans
    change (2 * x) ^ 12 * q ≤ _
    exact le_of_eq (by ring)
  have hR' := hR (m + 1) p hpR
  have hdim : m + 1 - 1 = m := by omega
  rw [hdim] at hR'
  change prob (bernMat p (Fin m) (Fin (m + 1))) ThirdRectangularEvent ≤
    C * ((7 : ℝ) / 25) ^ (m + 1) at hR'
  have hprod : (((501 : ℝ) / 1000) * (7 / 25)) ^ (m + 1) ≤ q :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hCR' (r : ℕ) (hr : r + 1 ≤ 12) :
      prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
        (CircuitReduction r ThirdRectangularEvent) ≤ 2 ^ (r + 1) * C * x ^ 12 * q := by
    have hCR := prob_circuitReduction_le (r := r) (m := m) (n := m + 1)
      hp0 hp1 (by norm_num : (0 : ℝ) ≤ 501 / 1000) hph hqh ThirdRectangularEvent
    have hxpow := pow_le_pow_right₀ hx hr
    calc _ ≤ (2 * x) ^ (r + 1) * ((501 : ℝ) / 1000) ^ (m + 1) *
          (C * ((7 : ℝ) / 25) ^ (m + 1)) := hCR.trans
            (mul_le_mul_of_nonneg_left hR' (by positivity))
         _ = 2 ^ (r + 1) * C * x ^ (r + 1) *
           (((501 : ℝ) / 1000) * (7 / 25)) ^ (m + 1) := by
           rw [mul_pow ((501 : ℝ) / 1000) ((7 : ℝ) / 25) (m + 1), mul_pow]
           ring
         _ ≤ 2 ^ (r + 1) * C * x ^ (r + 1) * q :=
           mul_le_mul_of_nonneg_left hprod (by positivity)
         _ ≤ _ := by gcongr
  have hPR := prob_pairReduction_le (m := m) (n := m + 1) ThirdRectangularEvent
    hp0 hp1 (by norm_num : (0 : ℝ) ≤ 501 / 1000) hph hqh
  have hPR' : prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
      (PairReduction ThirdRectangularEvent) ≤ 2 * C * x ^ 12 * q := by
    have hm : (m : ℝ) ≤ x := by dsimp [x]; linarith
    have hx2 := pow_le_pow_right₀ hx (by decide : 2 ≤ 12)
    calc _ ≤ 2 * x * m * ((501 : ℝ) / 1000) ^ (m + 1) *
          (C * ((7 : ℝ) / 25) ^ (m + 1)) := hPR.trans
            (mul_le_mul_of_nonneg_left hR' (by positivity))
         _ ≤ 2 * x ^ 2 * ((501 : ℝ) / 1000) ^ (m + 1) *
          (C * ((7 : ℝ) / 25) ^ (m + 1)) := by
            have hf : 2 * x * (m : ℝ) ≤ 2 * x ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)
         _ = 2 * C * x ^ 2 * (((501 : ℝ) / 1000) * (7 / 25)) ^ (m + 1) := by
           rw [mul_pow ((501 : ℝ) / 1000) ((7 : ℝ) / 25) (m + 1)]
           ring
         _ ≤ 2 * C * x ^ 2 * q := mul_le_mul_of_nonneg_left hprod (by positivity)
         _ ≤ _ := by gcongr
  have hCR3 := hCR' 3 (by decide)
  have hCR5 := hCR' 5 (by decide)
  norm_num at hCR3 hCR5
  have hsplit := prob_third_remainder_decomposition (m := m) hp0 hp1
  have hP := hpoly (m + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hP
  change (10753 + 164 * C) * x ^ 12 * q ≤ _ at hP
  calc _ ≤ _ := hsplit
       _ ≤ x ^ 12 * q + 2 * (256 * x ^ 12 * q) + 2 * (1024 * x ^ 12 * q) +
          2 * (4096 * x ^ 12 * q) + 2 * (16 * C * x ^ 12 * q) +
          2 * (64 * C * x ^ 12 * q) + 2 * (2 * C * x ^ 12 * q) := by linarith
       _ = (10753 + 164 * C) * x ^ 12 * q := by ring
       _ ≤ _ := hP

end
end NearFair

module

public import Review.NearFair.SecondRemainderFinite

@[expose] public section

/-! # Numerical assembly of the second-scale corank-two remainder -/

namespace NearFair
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

theorem exists_second_remainder_of_rectangular
    (hRect : RectangularCircuitBound {4} ((17 : ℝ) / 50)) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ, 8 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        prob (bernMat p (Fin n) (Fin n))
          (fun W => (signMatrixRect W).rank + 2 ≤ n ∧ ¬secondStructuredEvent n W) ≤
            ((89 : ℝ) / 500) ^ n := by
  obtain ⟨wF, hwF, hwFcap, NF, _, hfree⟩ := exists_circuitFree_square_bound
    (b := (17 : ℝ) / 50) (a := (7 : ℝ) / 40) (c := (22 : ℝ) / 125)
    hRect (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨wR, C, hwR, _, hC, hR⟩ := hRect
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := (22 : ℝ) / 125) (b := (89 : ℝ) / 500) (B := 513 + 36 * C)
    (by norm_num) (by norm_num) (by positivity) 8
  let w := min wF wR
  have hw : 0 < w := lt_min hwF hwR
  have hwcap : w ≤ 1 / 200 := (min_le_left _ _).trans hwFcap
  refine ⟨w, hw, hwcap, NF + NP + 8, by omega, ?_⟩
  intro n hn p hp
  have hpF : |p - 1 / 2| ≤ wF := hp.trans (min_le_left _ _)
  have hpR : |p - 1 / 2| ≤ wR := hp.trans (min_le_right _ _)
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hph : p ≤ (101 : ℝ) / 200 := by linarith [(abs_le.mp hp).2]
  have hqh : 1 - p ≤ (101 : ℝ) / 200 := by linarith [(abs_le.mp hp).1]
  have hn8 : 8 ≤ n := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let x : ℝ := (m : ℝ) + 1
  let q : ℝ := ((22 : ℝ) / 125) ^ (m + 1)
  have hx : 1 ≤ x := by dsimp [x]; have hm := Nat.cast_nonneg (α := ℝ) m; linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h8 : 1 ≤ x ^ 8 := one_le_pow₀ hx
  have h48 : x ^ 4 ≤ x ^ 8 := pow_le_pow_right₀ hx (by decide)
  have h28 : x ^ 2 ≤ x ^ 8 := pow_le_pow_right₀ hx (by decide)
  have hF := hfree (m + 1) (by omega) p hpF
  have hF' : prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
      (CircuitFreeRankDefect 2 {4}) ≤ x ^ 8 * q :=
    hF.trans (by nlinarith)
  have hB := two_circuits_pairless_union (n := m + 1) hn8 hp0 hp1 hph hqh
  simp only [Nat.cast_succ] at hB
  have hB' : prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) TwoFourPairless ≤
      256 * x ^ 8 * q := by
    have hb : (((5 : ℝ) / 32) * (2 * (101 / 200)) ^ 8) ^ (m + 1) ≤ q :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _
    calc _ ≤ _ := hB
         _ ≤ (2 * x) ^ 8 * q := mul_le_mul_of_nonneg_left hb (by positivity)
         _ = _ := by ring
  have hR' := hR (m + 1) p hpR
  have hdim : m + 1 - 1 = m := by omega
  rw [hdim] at hR'
  change prob (bernMat p (Fin m) (Fin (m + 1))) SecondRectangularEvent ≤
    C * ((17 : ℝ) / 50) ^ (m + 1) at hR'
  have hprod : (((101 : ℝ) / 200) * (17 / 50)) ^ (m + 1) ≤ q :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hCR := prob_circuitReduction_le (r := 3) (m := m) (n := m + 1)
    hp0 hp1 (by norm_num : (0 : ℝ) ≤ 101 / 200) hph hqh SecondRectangularEvent
  have hCR' : prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
      (CircuitReduction 3 SecondRectangularEvent) ≤ 16 * C * x ^ 8 * q := by
    calc _ ≤ (2 * x) ^ 4 * ((101 : ℝ) / 200) ^ (m + 1) *
          (C * ((17 : ℝ) / 50) ^ (m + 1)) := hCR.trans
            (mul_le_mul_of_nonneg_left hR' (by positivity))
         _ = 16 * C * x ^ 4 * (((101 : ℝ) / 200) * (17 / 50)) ^ (m + 1) := by
           rw [mul_pow ((101 : ℝ) / 200) ((17 : ℝ) / 50) (m + 1)]
           ring
         _ ≤ 16 * C * x ^ 4 * q := mul_le_mul_of_nonneg_left hprod (by positivity)
         _ ≤ _ := by gcongr
  have hPR := prob_pairReduction_le (m := m) (n := m + 1) SecondRectangularEvent
    hp0 hp1 (by norm_num : (0 : ℝ) ≤ 101 / 200) hph hqh
  have hPR' : prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
      (PairReduction SecondRectangularEvent) ≤ 2 * C * x ^ 8 * q := by
    have hm : (m : ℝ) ≤ x := by dsimp [x]; linarith
    calc _ ≤ 2 * x * m * ((101 : ℝ) / 200) ^ (m + 1) *
          (C * ((17 : ℝ) / 50) ^ (m + 1)) := hPR.trans
            (mul_le_mul_of_nonneg_left hR' (by positivity))
         _ ≤ 2 * x ^ 2 * ((101 : ℝ) / 200) ^ (m + 1) *
          (C * ((17 : ℝ) / 50) ^ (m + 1)) := by
            have hf : 2 * x * (m : ℝ) ≤ 2 * x ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)
         _ = 2 * C * x ^ 2 * (((101 : ℝ) / 200) * (17 / 50)) ^ (m + 1) := by
           rw [mul_pow ((101 : ℝ) / 200) ((17 : ℝ) / 50) (m + 1)]
           ring
         _ ≤ 2 * C * x ^ 2 * q := mul_le_mul_of_nonneg_left hprod (by positivity)
         _ ≤ _ := by gcongr
  have hsplit := prob_second_remainder_decomposition (m := m) hp0 hp1
  have hP := hpoly (m + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hP
  change (513 + 36 * C) * x ^ 8 * q ≤ _ at hP
  calc _ ≤ _ := hsplit
       _ ≤ x ^ 8 * q + 2 * (256 * x ^ 8 * q) + 2 * (16 * C * x ^ 8 * q) +
          2 * (2 * C * x ^ 8 * q) := by linarith
       _ = (513 + 36 * C) * x ^ 8 * q := by ring
       _ ≤ _ := hP

end
end NearFair

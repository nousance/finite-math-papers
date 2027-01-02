module
public import Review.NearFair.General.RectangularIntermediate
public import Review.NearFair.General.Reflection
public import Review.NearFair.General.UniformRates
public import Review.NearFair.Pairless.Main
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

/-- The corank-one rectangular base for every fixed positive number of
missing rows. Its exponent is in the ambient column dimension. -/
theorem strictRate_D_one_missing_rows (a : ℕ) (ha : 1 ≤ a) :
    StrictRate (fun n p => D p 1 (n - a) n) (1 / 2) := by
  obtain ⟨wR, CR, hwR, hwRc, hCR, hR⟩ := Pairless.theoremR
  obtain ⟨wS, CS, hwS, _, hCS, hS⟩ := exists_R_one_bound
  let w := min wR wS
  let C := (CR + 2 * CS) * (((9 : ℝ) / 20) ^ (a + 1))⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨NP, hP⟩ := Tikhomirov.TheoremA.exists_poly_mul_pow_le
    (by norm_num : (0 : ℝ) < 9 / 20) (by norm_num : (9 : ℝ) / 20 < 23 / 50) C
  refine ⟨23 / 50, by norm_num, by norm_num, w, 1,
    lt_min hwR hwS, (min_le_left _ _).trans hwRc, by norm_num, NP + a + 2, ?_⟩
  intro n hn p hp
  have hpR := hp.trans (min_le_left wR wS)
  have hpS := hp.trans (min_le_right wR wS)
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hpR).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hpR).2]
  have hph : p ≤ (101 : ℝ) / 200 := by linarith [(abs_le.mp hpR).2]
  have hqh : 1 - p ≤ (101 : ℝ) / 200 := by linarith [(abs_le.mp hpR).1]
  let m := n - a - 1
  have hm : m + 1 = n - a := by dsimp [m]; omega
  have hmn : m ≤ n := by dsimp [m]; omega
  have hm2 : m + 2 ≤ n := by dsimp [m]; omega
  have hcmp := rectangular_successor_to_intermediate_le hp0 hp1
    (by norm_num : (0 : ℝ) ≤ 101 / 200) hph hqh 1 m (m + 2) n (by omega) hm2
  have hr0 : D p 1 (m + 1) (m + 2) ≤ CR * ((9 : ℝ) / 20) ^ (m + 2) := by
    have hh := hR (m + 2) p hpR
    have he : m + 2 - 1 = m + 1 := by omega
    rw [he] at hh
    exact (prob_mono (isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin (m + 2))).nonneg
      (fun W (hW : PairlessRankDefect 1 W) =>
        show Pairless.RowDependence W from ⟨by have hh := hW.1; omega, hW.2.1⟩)).trans hh
  have hs0 := hS m p hpS
  have hr : D p 1 (m + 1) (m + 2) ≤ CR * ((9 : ℝ) / 20) ^ m :=
    hr0.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : m ≤ m + 2)) hCR.le)
  have hprod : ((101 : ℝ) / 200) ^ (m + 2) * ((63 : ℝ) / 100) ^ m ≤ ((9 : ℝ) / 20) ^ m := by
    have h₁ : ((101 : ℝ) / 200) ^ 2 ≤ 1 := by norm_num
    have h₂ : (((101 : ℝ) / 200) * (63 / 100)) ^ m ≤ ((9 : ℝ) / 20) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    calc
      _ = ((101 : ℝ) / 200) ^ 2 * (((101 : ℝ) / 200) * (63 / 100)) ^ m := by
        rw [pow_add, mul_pow]
        ring
      _ ≤ 1 * ((9 : ℝ) / 20) ^ m := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
      _ = _ := one_mul _
  have hdim : ((m : ℝ) + 1) * m ≤ ((n : ℝ) + 1) ^ 2 := by
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hterm : 2 * ((m : ℝ) + 1) * m * ((101 : ℝ) / 200) ^ (m + 2) * R p 1 m ≤
      2 * CS * ((n : ℝ) + 1) ^ 2 * ((9 : ℝ) / 20) ^ m := by
    calc _ ≤ 2 * ((m : ℝ) + 1) * m * ((101 : ℝ) / 200) ^ (m + 2) *
          (CS * ((63 : ℝ) / 100) ^ m) := mul_le_mul_of_nonneg_left hs0 (by positivity)
      _ = (2 * CS * (((m : ℝ) + 1) * m)) *
          (((101 : ℝ) / 200) ^ (m + 2) * ((63 : ℝ) / 100) ^ m) := by ring
      _ ≤ (2 * CS * (((n : ℝ) + 1) ^ 2)) * ((9 : ℝ) / 20) ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdim (by positivity)) hprod (by positivity) (by positivity)
      _ = _ := by ring
  have hdim1 : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hfull : D p 1 (m + 1) n ≤ (CR + 2 * CS) * ((n : ℝ) + 1) ^ 2 * ((9 : ℝ) / 20) ^ m := by
    have hc := hcmp.trans (add_le_add hr hterm)
    have hcr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdim1 hCR.le)
      (by positivity : (0 : ℝ) ≤ ((9 : ℝ) / 20) ^ m)
    nlinarith only [hc, hcr]
  have hshift := pow_missing_rows_le (by norm_num : (0 : ℝ) < 9 / 20)
    (by norm_num : (9 : ℝ) / 20 ≤ 1) hmn (by dsimp [m]; omega : n - m ≤ a + 1)
  have hbound := hfull.trans (mul_le_mul_of_nonneg_left hshift
    (show 0 ≤ (CR + 2 * CS) * ((n : ℝ) + 1) ^ 2 by positivity))
  have hfinal : D p 1 (m + 1) n ≤ C * ((n : ℝ) + 1) ^ 2 * ((9 : ℝ) / 20) ^ n := by
    exact hbound.trans_eq (by dsimp [C]; ring)
  rw [hm] at hfinal
  exact hfinal.trans ((hP n (by omega)).trans_eq (by ring))

end
end NearFair.General

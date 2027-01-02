module

public import Review.NearFair.Coarse
public import Review.NearFair.RefinedCompressible.Estimate

@[expose] public section

/-!
# A refined closed fixed-span estimate for the third scale

The bias window is chosen before the number of missing rows. Every fixed
number of fixed vectors is permitted when the dimension inequality leaves
a nonzero normal. The conclusion concerns the actual finite matrix law.
-/

namespace NearFair.RefinedCompressible

open Tikhomirov Tikhomirov.TheoremA

noncomputable section

/-- Uniform fixed-span / augmented-relation bound, including any fixed
number of prescribed independent vectors. The constant may depend on the
fixed row deficit; the bias window does not. -/
theorem exists_fixed_span_bound_515 :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ ∀ d : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ n m i : ℕ, m + i < n → n - m ≤ d →
        ∀ p : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 →
        ∀ g : Fin i → Fin n → ℝ, LinearIndependent ℝ g →
          prob (bernMat p (Fin (m + 1)) (Fin n))
            (fun W => AugmentedRelation (signMatrixRect W) g) ≤ C * ((103 : ℝ) / 200) ^ n := by
  let ν : ℝ := 1 / (10000 * 64)
  have hν : 0 < ν := by norm_num [ν]
  have hν1 : ν ≤ 1 := by norm_num [ν]
  let δ : ℝ := min (Compressible.sparsity ν) (1 / 4)
  have hδ : 0 < δ := lt_min (Compressible.sparsity_pos hν) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hδs : δ ≤ Compressible.sparsity ν := min_le_left _ _
  obtain ⟨w₀, L, hw₀, _, hL, hkernel⟩ := FiniteMath.NearFair.Analytic.kernel_threshold
    hδ hδ1 hν hν1 (by norm_num : (0 : ℝ) < 1 / 100)
  let w := min w₀ (1 / 1000)
  have hw : 0 < w := lt_min hw₀ (by norm_num)
  have hw1000 : w ≤ 1 / 1000 := min_le_right _ _
  refine ⟨w, hw, hw1000, ?_⟩
  intro d
  obtain ⟨m₀, hcomp⟩ := exists_refined_compressible_bound d
  obtain ⟨n₁, _, hbad⟩ := hkernel d (1 / 2) (by norm_num)
  let A : ℝ := (((51 : ℝ) / 100) ^ d)⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨n₂, hpoly⟩ := exists_poly_mul_pow_le
    (by norm_num : (0 : ℝ) < 51 / 100) (by norm_num : (51 : ℝ) / 100 < 103 / 200) (A + 1 + L)
  let n₀ := max n₁ (max (m₀ + d) n₂)
  let C : ℝ := ((((103 : ℝ) / 200) ^ n₀))⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := (one_le_inv₀ (by positivity)).mpr
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 103 / 200) (by norm_num))
  refine ⟨C, hC, ?_⟩
  intro n m i hsize hdef p hpw hp1 g hg
  have hp499 : (499 : ℝ) / 1000 ≤ p := by linarith only [hpw, hw1000]
  have hp0 : 0 ≤ p := by linarith only [hp499]
  have hpone : p ≤ 1 := by linarith only [hp1]
  have hpw₀ : 1 / 2 - w₀ ≤ p := by
    have h : w ≤ w₀ := min_le_left _ _
    linarith only [hpw, h]
  by_cases hn : n₀ ≤ n
  · have hn₁ : n₁ ≤ n := (le_max_left _ _).trans hn
    have hnmd : m₀ + d ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn₂ : n₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hmn : m ≤ n := by omega
    have hm₀ : m₀ ≤ m := by omega
    have hnm : n ≤ m + d := by omega
    have hc := (hcomp m n hm₀ hnm p 64 ν δ hp499 (by linarith only [hp1])
      (by norm_num) hν (by norm_num [ν]) hδs)
    change prob (bernMat p (Fin m) (Fin n)) (NearFair.HasCompressibleKernel δ ν) ≤
      ((51 : ℝ) / 100) ^ m at hc
    have hb := hbad n m hn₁ hmn hdef p hpw₀ hp1 (-1 / 2) (by norm_num) (by norm_num)
    norm_num only [show (1 / 2 : ℝ) + 1 / 100 = 51 / 100 by norm_num] at hb
    have hf := prob_augmentedRelation_le (δ := δ) (ν := ν) hp0 hpone hL
      (by norm_num : (0 : ℝ) ≤ 51 / 100) hsize g hg
    have hpow := pow_missing_rows_le (by norm_num : (0 : ℝ) < 51 / 100)
      (by norm_num : (51 : ℝ) / 100 ≤ 1) hmn hdef
    change ((51 : ℝ) / 100) ^ m ≤ A * ((51 : ℝ) / 100) ^ n at hpow
    have h57 : ((51 : ℝ) / 100) ^ n ≤ ((51 : ℝ) / 100) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h50 : ((1 : ℝ) / 2) ^ n ≤ ((51 : ℝ) / 100) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hsum : prob (bernMat p (Fin m) (Fin n)) (NearFair.HasCompressibleKernel δ ν) +
        prob (bernMat p (Fin m) (Fin n)) (Rectangular.BadThreshold p (-1 / 2) L δ ν (51 / 100)) +
        L * ((51 : ℝ) / 100) ^ n ≤ (A + 1 + L) * ((51 : ℝ) / 100) ^ n := by
      have h57' := mul_le_mul_of_nonneg_left h57 hA.le
      nlinarith only [hc, hpow, h57', hb, h50]
    have hmR : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hpolyn : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hfinal : ((m : ℝ) + 1) * ((A + 1 + L) * ((51 : ℝ) / 100) ^ n) ≤
        (A + 1 + L) * ((n : ℝ) + 1) ^ 2 * ((51 : ℝ) / 100) ^ n := by
      have h := mul_le_mul_of_nonneg_right (hmR.trans hpolyn)
        (show 0 ≤ (A + 1 + L) * ((51 : ℝ) / 100) ^ n by positivity)
      nlinarith only [h]
    calc
      prob (bernMat p (Fin (m + 1)) (Fin n))
        (fun W => AugmentedRelation (signMatrixRect W) g)
        ≤ ((m : ℝ) + 1) * ((A + 1 + L) * ((51 : ℝ) / 100) ^ n) :=
          hf.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ (A + 1 + L) * ((n : ℝ) + 1) ^ 2 * ((51 : ℝ) / 100) ^ n := hfinal
      _ ≤ ((103 : ℝ) / 200) ^ n := hpoly n hn₂
      _ ≤ C * ((103 : ℝ) / 200) ^ n := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 103 / 200) n)
  · have hn' : n ≤ n₀ := by omega
    have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 103 / 200)
      (by norm_num : (103 : ℝ) / 200 ≤ 1) hn'
    have h := mul_le_mul_of_nonneg_left hp hC.le
    have he : C * ((103 : ℝ) / 200) ^ n₀ = 1 := by
      dsimp [C]
      exact inv_mul_cancel₀ (by positivity)
    rw [he] at h
    exact ((isLaw_bernMat hp0 hpone _ _).prob_le_one _).trans h

end

end NearFair.RefinedCompressible

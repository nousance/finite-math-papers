module

public import Review.NearFair.Analytic.RectangularExtensionProbability
public import Review.NearFair.CopyRelative

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair
open scoped Classical

noncomputable section

theorem extension_cost_le {m n : ℕ} (hn : 1 ≤ n) (hm : m + 1 ≤ n)
    (K : Finset ℕ) (hK : K ⊆ {4, 6}) {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 3 / 4) :
    (∑ r ∈ insert 2 K, (2 * ((m : ℝ) + 1)) ^ r) * h ^ n ≤
      192 * (n : ℝ) ^ 6 * ((3 : ℝ) / 4) ^ n := by
  have hQ : insert 2 K ⊆ ({2, 4, 6} : Finset ℕ) := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · simp
    · exact mem_insert_of_mem (hK hr)
  have hc : ((insert 2 K).card : ℝ) ≤ 3 := by
    exact_mod_cast (card_le_card hQ).trans (by norm_num : ({2, 4, 6} : Finset ℕ).card ≤ 3)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hsum : (∑ r ∈ insert 2 K, (2 * ((m : ℝ) + 1)) ^ r) ≤ 3 * (2 * (n : ℝ)) ^ 6 := by
    calc _ ≤ ∑ _r ∈ insert 2 K, (2 * (n : ℝ)) ^ 6 := by
           apply sum_le_sum
           intro r hr
           have hr6 : r ≤ 6 := by
             have hmem := hQ hr
             simp only [mem_insert, mem_singleton] at hmem
             omega
           exact (pow_le_pow_left₀ (by positivity) (by linarith : 2 * ((m : ℝ) + 1) ≤ 2 * n) r).trans
             (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 * n) hr6)
      _ = ((insert 2 K).card : ℝ) * (2 * (n : ℝ)) ^ 6 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  have he : 3 * (2 * (n : ℝ)) ^ 6 = 192 * (n : ℝ) ^ 6 := by ring
  rw [he] at hsum
  exact mul_le_mul hsum (pow_le_pow_left₀ hh hh1 n) (pow_nonneg hh n) (by positivity)

theorem exists_extension_cost_small :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      192 * (n : ℝ) ^ 6 * ((3 : ℝ) / 4) ^ n ≤ 1 / 2 := by
  obtain ⟨N₁, hN₁⟩ := exists_polynomial_geometric_bound
    (a := (3 : ℝ) / 4) (b := (7 : ℝ) / 8) (B := (192 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 6
  obtain ⟨N₂, hN₂⟩ := exists_polynomial_geometric_bound
    (a := (7 : ℝ) / 8) (b := (15 : ℝ) / 16) (B := (2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 0
  refine ⟨N₁ + N₂ + 1, by omega, ?_⟩
  intro n hn
  have h1 := hN₁ n (by omega)
  have h2 := hN₂ n (by omega)
  simp only [pow_zero, mul_one] at h2
  have h3 : ((15 : ℝ) / 16) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith only [h1, h2, h3]

theorem exists_row_extension_le_two :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ m : ℕ, m + 1 ≤ n →
      ∀ K : Finset ℕ, K ⊆ {4, 6} → ∀ p : ℝ, |p - 1 / 2| ≤ 1 / 4 →
        prob (bernMat p (Fin m) (Fin n)) (RankDefectWith 1 (NoShortRows K)) ≤
          2 * prob (bernMat p (Fin (m + 1)) (Fin n))
            (RankDefectWith 1 (NoShortRows K)) := by
  obtain ⟨N, hN1, hN⟩ := exists_extension_cost_small
  refine ⟨N, hN1, ?_⟩
  intro n hn m hm K hK p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  let h := max p (1 - p)
  have hh : 0 ≤ h := hp0.trans (le_max_left _ _)
  have hh1 : h ≤ 3 / 4 := max_le
    (by linarith [(abs_le.mp hp).2]) (by linarith [(abs_le.mp hp).1])
  have hc := (extension_cost_le (hN1.trans hn) hm K hK hh hh1).trans (hN n hn)
  have he := row_extension_finite (m := m) (by omega : 0 < n) K hp0 hp1 hh
    (le_max_left p (1 - p)) (le_max_right p (1 - p))
  have hprob := (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).prob_nonneg
    (RankDefectWith 1 (NoShortRows K))
  have hm := mul_le_mul_of_nonneg_right hc hprob
  dsimp only [h] at hc
  linarith

theorem row_extension_iterate {P : ℕ → ℝ} {n : ℕ}
    (hstep : ∀ m : ℕ, m + 1 ≤ n → P m ≤ 2 * P (m + 1))
    (m r : ℕ) (hr : m + r ≤ n) :
    P m ≤ (2 : ℝ) ^ r * P (m + r) := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    have hfirst := hstep m (by omega)
    have hnext := mul_le_mul_of_nonneg_left (ih (m + 1) (by omega)) (by norm_num : (0 : ℝ) ≤ 2)
    calc P m ≤ 2 * P (m + 1) := hfirst
      _ ≤ 2 * ((2 : ℝ) ^ r * P (m + 1 + r)) := hnext
      _ = (2 : ℝ) ^ (r + 1) * P (m + (r + 1)) := by
        rw [show m + 1 + r = m + (r + 1) by omega, pow_succ]
        ring

end

end FiniteMath.NearFair.Analytic

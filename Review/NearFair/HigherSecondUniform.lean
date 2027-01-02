module

public import Review.NearFair.HigherSecondBounds

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem exists_higherMotif_bias_window (k : ℕ) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧
      (1 / 2 + w) ^ (k + 1) ≤ (17 / 16 : ℝ) * (1 / 2) ^ (k + 1) := by
  have hc : ContinuousAt (fun h : ℝ => h ^ (k + 1)) (1 / 2) := by fun_prop
  have ht : 0 < (1 / 16 : ℝ) * (1 / 2) ^ (k + 1) := by positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc _ ht
  let w : ℝ := min (δ / 2) (1 / 200)
  have hw : 0 < w := lt_min (by positivity) (by norm_num)
  have hwδ : w < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdist : dist (1 / 2 + w) (1 / 2 : ℝ) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hw]
    exact hwδ
  have hb := hclose hdist
  rw [Real.dist_eq] at hb
  refine ⟨w, hw, min_le_right _ _, ?_⟩
  linarith [(abs_lt.mp hb).2]

theorem higherSecondStructured_uniform_exponential_error {k : ℕ} (hk : 2 ≤ k) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n)) (higherSecondStructuredEvent n k) -
          (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k)| ≤
          ((9 / 8 : ℝ) * (1 / 2) ^ (k + 1)) ^ n := by
  obtain ⟨w, hw, hwmax, hbase⟩ := exists_higherMotif_bias_window k
  have hpos : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  obtain ⟨N, hN⟩ := exists_polynomial_geometric_bound
    (a := (17 / 16 : ℝ) * (1 / 2) ^ (k + 1))
    (b := (9 / 8 : ℝ) * (1 / 2) ^ (k + 1))
    (B := (2 : ℝ) ^ (2 * k + 8))
    (by positivity) (by nlinarith) (by positivity) (4 * k + 4)
  refine ⟨w, hw, hwmax, max (2 * k) N, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hh : (0 : ℝ) ≤ 1 / 2 + w := by linarith
  have hh1 : (1 / 2 : ℝ) + w ≤ 1 := by linarith
  have hph : p ≤ (1 / 2 : ℝ) + w := by linarith [(abs_le.mp hp).2]
  have hqh : 1 - p ≤ (1 / 2 : ℝ) + w := by linarith [(abs_le.mp hp).1]
  have hb := higherSecondStructured_probability_error hk (le_of_max_le_left hn)
    hp0 hp1 hh hh1 hph hqh
  rw [pow_mul] at hb
  have hpow := pow_le_pow_left₀ (pow_nonneg hh _) hbase n
  exact hb.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans
    (hN n (le_of_max_le_right hn)))

end

end NearFair

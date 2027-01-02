module

public import Review.NearFair.CopyPartitionFirstMoment

@[expose] public section

/-!
# A closed near-fair structured theorem at every fixed corank

The positive bias window is obtained from continuity of its explicit
monomial. Both this parameter choice and the polynomial absorption are
proved here, so the final statement has no analytic premise.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem exists_copyLevel_bias_window (k : ℕ) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ (2 : ℝ) ^ k * (1 / 2 + w) ^ (k + 1) ≤ 5 / 8 := by
  have hc : ContinuousAt (fun h : ℝ => (2 : ℝ) ^ k * h ^ (k + 1)) (1 / 2) := by fun_prop
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc (1 / 8) (by norm_num)
  let w : ℝ := min (δ / 2) (1 / 200)
  have hw : 0 < w := lt_min (by positivity) (by norm_num)
  have hwδ : w < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdist : dist (1 / 2 + w) (1 / 2 : ℝ) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hw]
    exact hwδ
  have he : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) = 1 / 2 := by
    rw [pow_succ (1 / 2 : ℝ) k, ← mul_assoc, ← mul_pow]
    norm_num
  have hb := hclose hdist
  rw [Real.dist_eq, he] at hb
  refine ⟨w, hw, min_le_right _ _, ?_⟩
  linarith [(abs_lt.mp hb).2]

theorem copyLevelStructured_uniform_exponential_error {k : ℕ} (hk : 2 ≤ k) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) -
          copyLevelSquareFirstMoment p n k| ≤
          (3 / 4 : ℝ) ^ n * copyLevelSquareFirstMoment p n k := by
  obtain ⟨w, hw, hwmax, hbase⟩ := exists_copyLevel_bias_window k
  obtain ⟨N, hN⟩ := exists_polynomial_geometric_bound
    (a := (5 / 8 : ℝ)) (b := (3 / 4 : ℝ)) (B := (2 : ℝ) ^ (k + 1))
    (by norm_num) (by norm_num) (by positivity) (2 * k)
  refine ⟨w, hw, hwmax, max (2 * k) N, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hh : (0 : ℝ) ≤ 1 / 2 + w := by linarith
  have hh1 : (1 / 2 : ℝ) + w ≤ 1 := by linarith
  have hph : p ≤ (1 / 2 : ℝ) + w := by linarith [(abs_le.mp hp).2]
  have hqh : 1 - p ≤ (1 / 2 : ℝ) + w := by linarith [(abs_le.mp hp).1]
  have hb := copyLevelStructured_relative_error hk (le_of_max_le_left hn)
    hp0 hp1 hh hh1 hph hqh
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k * (1 / 2 + w) ^ (k + 1)) hbase n
  have hcoef : (2 : ℝ) ^ (k + 1) * (n : ℝ) ^ (2 * k) *
      ((2 : ℝ) ^ k * (1 / 2 + w) ^ (k + 1)) ^ n ≤ (3 / 4 : ℝ) ^ n := by
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
      (hN n (le_of_max_le_right hn))
  exact hb.trans (mul_le_mul_of_nonneg_right hcoef (copyLevelSquareFirstMoment_nonneg hp0 hp1))

end

end NearFair

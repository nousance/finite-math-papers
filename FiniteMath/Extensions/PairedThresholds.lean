module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
A pointwise comparison of two intervals of thresholds in the pivot
argument of How a dense random graph loses rank. The manuscript uses
the original interval length m = 2l. The bound here holds for every
natural m, at any nonnegative real height k.
-/

namespace PairedThresholds

open Finset

noncomputable section

def cost (k j : ℝ) := max (k - j) 0

theorem pair {b δ k j m : ℝ} (hδ : 0 ≤ δ) (hb : δ ≤ b)
    (hk : 0 ≤ k) (hj : 0 < j) (hm : 0 ≤ m) :
    (b + δ) * cost k j - b * (cost k j + cost k (j + m)) ≤
      δ * k * m * (1 / (j + m)) := by
  have hd := add_pos_of_pos_of_nonneg hj hm
  have cap : cost k j - cost k (j + m) ≤ k * m / (j + m) := by
    rw [le_div_iff₀ hd]
    unfold cost
    by_cases h : k ≤ j
    · rw [max_eq_right (by linarith : k - j ≤ 0),
          max_eq_right (by linarith : k - (j + m) ≤ 0)]
      simpa using mul_nonneg hk hm
    · rw [max_eq_left (by linarith : 0 ≤ k - j)]
      by_cases h' : k ≤ j + m
      · rw [max_eq_right (by linarith : k - (j + m) ≤ 0)]
        nlinarith only [mul_nonneg hj.le (sub_nonneg.mpr h')]
      · rw [max_eq_left (by linarith : 0 ≤ k - (j + m))]
        nlinarith only [mul_nonneg hm (sub_nonneg.mpr (le_of_not_ge h'))]
  have tail := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ cost k (j + m) from le_max_right _ _)
  calc
    _ ≤ δ * (cost k j - cost k (j + m)) := by linarith
    _ ≤ δ * (k * m / (j + m)) := mul_le_mul_of_nonneg_left cap hδ
    _ = _ := by ring

private theorem reciprocal {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have hy : 0 < x + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have he : x / (x + 1) + 1 / (x + 1) = 1 := by
    rw [← add_div, div_self hy.ne']
  linarith

theorem harmonic (m : ℕ) :
    (∑ i ∈ range m, 1 / ((i : ℝ) + 2 + m)) ≤ Real.log 2 := by
  let f (i : ℕ) := Real.log ((i : ℝ) + 1 + m)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  calc
    _ ≤ ∑ i ∈ range m, (f (i+1) - f i) := by
      refine sum_le_sum fun i _ => ?_
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      dsimp [f]
      rw [Nat.cast_add, Nat.cast_one,
        show (i : ℝ) + 1 + 1 + m = i + 1 + m + 1 by ring,
        show (i : ℝ) + 2 + m = i + 1 + m + 1 by ring]
      exact reciprocal (by linarith)
    _ = f m - f 0 := sum_range_sub f _
    _ ≤ _ := by
      simp only [f, Nat.cast_zero, zero_add]
      have h : (0 : ℝ) < 1 + m := by linarith
      rw [← Real.log_div (by linarith) h.ne']
      exact Real.log_le_log (div_pos (by linarith) h) ((div_le_iff₀ h).mpr (by linarith))

def interval (k : ℝ) (m : ℕ) := ∑ i ∈ range m, cost k (i + 2)

theorem compare {b δ k : ℝ} (hδ : 0 ≤ δ) (hb : δ ≤ b)
    (hk : 0 ≤ k) (m : ℕ) :
    (b + δ) * interval k m - b * interval k (m + m) ≤
      δ * k * m * Real.log 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic m)
    (mul_nonneg (mul_nonneg hδ hk) hm))
  unfold interval
  rw [sum_range_add, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.cast_add, show (m : ℝ) + i + 2 = i + 2 + m by ring]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  exact pair hδ hb hk (by linarith) hm

end

end PairedThresholds

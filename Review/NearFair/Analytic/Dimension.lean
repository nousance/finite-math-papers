module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Canonical dimension in the near-fair lattice restriction

The paper uses the least nonnegative solution of `m = floor(d*(m+l))`.
For formalization the explicit choice `m = floor(d*l/(1-d))` is simpler:
it is also a solution, and obeys all size bounds the argument needs.
No assertion of minimality is made or needed.
-/

namespace FiniteMath.NearFair.Analytic

noncomputable section

def splitCount (d : ℝ) (l : ℕ) : ℕ := ⌊d * l / (1 - d)⌋₊

def restrictedDim (d : ℝ) (l : ℕ) : ℕ := splitCount d l + l

/-- The explicit split count has the required exact floor relation. -/
theorem splitCount_fixed {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (l : ℕ) :
    ⌊d * restrictedDim d l⌋₊ = splitCount d l := by
  have hden : 0 < 1 - d := by linarith
  have hx : 0 ≤ d * l / (1 - d) := div_nonneg (mul_nonneg hd0 (Nat.cast_nonneg _)) hden.le
  have hlo := (le_div_iff₀ hden).1 (Nat.floor_le hx)
  have hhi := (div_lt_iff₀ hden).1 (Nat.lt_floor_add_one (d * l / (1 - d)))
  apply (Nat.floor_eq_iff (mul_nonneg hd0 (Nat.cast_nonneg _))).2
  dsimp [restrictedDim, splitCount]
  push_cast
  constructor <;> nlinarith

/-- The retained dimension lies just below `l/(1-d)`. This form avoids
division in the later estimate of the loss of dimension. -/
theorem restrictedDim_lower_mul {d : ℝ} (hd1 : d < 1) (l : ℕ) :
    (l : ℝ) - (1 - d) < (restrictedDim d l : ℝ) * (1 - d) := by
  have hden : 0 < 1 - d := by linarith
  have hhi := (div_lt_iff₀ hden).1 (Nat.lt_floor_add_one (d * l / (1 - d)))
  dsimp [restrictedDim, splitCount]
  push_cast
  nlinarith

/-- The retained dimension is at most the original one once enough interval
coordinates remain for the new split ratio. -/
theorem restrictedDim_le {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) {l n : ℕ}
    (hl : (l : ℝ) ≤ (1 - d) * n) : restrictedDim d l ≤ n := by
  have hden : 0 < 1 - d := by linarith
  have hx : 0 ≤ d * l / (1 - d) := div_nonneg (mul_nonneg hd0 (Nat.cast_nonneg _)) hden.le
  have hlo := (le_div_iff₀ hden).1 (Nat.floor_le hx)
  have hbound : (restrictedDim d l : ℝ) ≤ n := by
    dsimp [restrictedDim, splitCount]
    push_cast
    nlinarith
  exact_mod_cast hbound

/-- Quantitative lower dimension bound `(1-6*ε)*n`, with the rounding loss
in `l` included. The size hypothesis is the note's `n ≥ 1/(6*ε²)` in a
division-free equivalent form. -/
theorem restrictedDim_near_full {δ ε : ℝ} {l n : ℕ}
    (hδ : δ ≤ 1 / 2) (hε : 0 < ε) (hεδ : 2 * ε ≤ δ)
    (hsize : 1 ≤ 6 * ε ^ 2 * n)
    (hl : (1 - δ - ε) * n - 1 ≤ (l : ℝ)) :
    (1 - 6 * ε) * n ≤ (restrictedDim (δ - 2 * ε) l : ℝ) := by
  have hd0 : 0 ≤ δ - 2 * ε := by linarith
  have hd1 : δ - 2 * ε < 1 := by linarith
  have hden : 0 < 1 - (δ - 2 * ε) := by linarith
  have hcross : 0 ≤ ε * (n : ℝ) * (1 / 2 - δ) :=
    mul_nonneg (mul_nonneg hε.le (Nat.cast_nonneg _)) (by linarith)
  have htarget : ((1 - 6 * ε) * n) * (1 - (δ - 2 * ε)) ≤
      (l : ℝ) - (1 - (δ - 2 * ε)) := by nlinarith
  have hprod := lt_of_le_of_lt htarget (restrictedDim_lower_mul hd1 l)
  exact le_of_lt ((mul_lt_mul_iff_left₀ hden).1 hprod)

/-- The reduced dimension remains strictly greater than half the original
dimension, so that both the product and strict maximum conditions apply. -/
theorem restrictedDim_more_than_half {δ ε : ℝ} {l n : ℕ}
    (hδ : δ ≤ 1 / 2) (hε : 0 < ε) (hεsmall : ε < 1 / 12)
    (hεδ : 2 * ε ≤ δ) (hsize : 1 ≤ 6 * ε ^ 2 * n)
    (hl : (1 - δ - ε) * n - 1 ≤ (l : ℝ)) :
    n < 2 * restrictedDim (δ - 2 * ε) l := by
  have hn : (0 : ℝ) < n := by
    by_contra h
    have hn0 : (n : ℝ) = 0 := le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    rw [hn0, mul_zero] at hsize
    norm_num at hsize
  have hdim := restrictedDim_near_full hδ hε hεδ hsize hl
  have hs : (1 / 2 : ℝ) < 1 - 6 * ε := by linarith
  have hm := mul_lt_mul_of_pos_right hs hn
  have hbound : (n : ℝ) < 2 * (restrictedDim (δ - 2 * ε) l : ℝ) := by linarith
  exact_mod_cast hbound

end

end FiniteMath.NearFair.Analytic

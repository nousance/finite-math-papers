module

public import FiniteMath.ExactWalk.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Scalar estimates for the exact comparison

The Fourier estimate forces the second basis to cover almost the full
rank after accounting for the residual parity rank. Thus the two-copy
rank lower bound exceeds the upper bound paid for by the loss factor.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {p κ : ℝ} {k r l d : ℕ}

theorem loss_pos (_hp : 0 < p) (hle : p ≤ 1 / 32) (k d : ℕ) :
    0 < loss p k d := by
  have hq : 0 < 1 - 2*p := by linarith
  exact div_pos (pow_pos (div_pos (mergeAlpha_pos p) (pow_pos hq _)) _) (pow_pos hq _)

/-- The logarithmic cost of the excess return is a small fraction
of the logarithmic cost of requiring one lazy step to stay put. -/
private theorem log_excess (hp : 0 < p) (hle : p ≤ 1 / 32) :
    Real.log (mergeAlpha p / (1 - 2*p)^2) ≤ -Real.log (1 - 2*p) / 24 := by
  have hq : 0 < 1 - 2*p := by linarith
  have hs : 24*p ≤ (1 - 2*p)^2 := by nlinarith [sq_nonneg p]
  have hratio : mergeAlpha p / (1 - 2*p)^2 - 1 ≤ p / 12 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (pow_pos hq 2)]
    unfold mergeAlpha
    linarith only [mul_le_mul_of_nonneg_left hs hp.le]
  exact (Real.log_le_sub_one_of_pos
    (div_pos (mergeAlpha_pos p) (pow_pos hq _))).trans
    (hratio.trans (by linarith only [Real.log_le_sub_one_of_pos hq]))

private theorem log_stay_bound (hle : p ≤ 1 / 32) :
    -Real.log (1 - 2*p) ≤ 1 / 15 := by
  have hq : 0 < 1 - 2*p := by linarith
  have hi : (1 - 2*p)⁻¹ ≤ 16 / 15 := by
    rw [← one_div, div_le_iff₀ hq]
    linarith
  linarith only [hi, Real.one_sub_inv_le_log_of_pos hq]

/-- A reverse comparison forces the rank loss from the two bases to
be small. The subtraction in the exponent is natural subtraction. -/
theorem small_rank_loss (hp : 0 < p) (hle : p ≤ 1 / 32) (hl : l ≤ r)
    (hpow : (1 - 2*p)^(k+r-l) ≤ (mergeAlpha p)^k) :
    (k : ℝ) - r + l ≤ (k : ℝ) / 24 := by
  have hq : 0 < 1 - 2*p := by linarith
  have hβ : 0 < -Real.log (1 - 2*p) := by
    linarith only [Real.log_le_sub_one_of_pos hq, hp]
  have hlog := Real.log_le_log (pow_pos hq _) hpow
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub (hl.trans (Nat.le_add_left r k)),
    Nat.cast_add] at hlog
  have hex := log_excess hp hle
  rw [Real.log_div (mergeAlpha_pos p).ne' (pow_pos hq 2).ne',
    Real.log_pow, Nat.cast_ofNat] at hex
  apply le_of_mul_le_mul_right _ hβ
  linarith only [hlog, mul_le_mul_of_nonneg_left hex (Nat.cast_nonneg (α := ℝ) k)]

theorem log_loss_bound (hp : 0 < p) (hle : p ≤ 1 / 32) (k d : ℕ) :
    Real.log (loss p k d) ≤ (k : ℝ) / 360 + 2 * d / 15 := by
  have hq : 0 < 1 - 2*p := by linarith
  have hr := div_pos (mergeAlpha_pos p) (pow_pos hq 2)
  have hb := log_stay_bound hle
  have hex : Real.log (mergeAlpha p / (1 - 2*p)^2) ≤ 1 / 360 := by
    linarith only [log_excess hp hle, hb]
  rw [loss, Real.log_div (pow_pos hr _).ne' (pow_pos hq _).ne',
    Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hex (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) d)]

/-- Combining the two estimates on the expected rank increment κ rules
out a positive-rank reverse comparison with weak pair correlations. -/
theorem constants_contradiction (hp : 0 < p) (hle : p ≤ 1 / 32) (hk : 0 < k)
    (hr : r ≤ k) (hl : l ≤ r)
    (hpow : (1 - 2*p)^(k+r-l) ≤ (mergeAlpha p)^k)
    (hκ : (r : ℝ) - d ≤ 8 * κ)
    (hcount : Real.log 2 * κ + ((r+d : ℕ) : ℝ) * Real.log 2 ≤
      2 * Real.log (loss p k d) + ((r+l : ℕ) : ℝ) * Real.log 2) :
    False := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr' : (r : ℝ) ≤ k := by exact_mod_cast hr
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hlarge : (k : ℝ) / 12 + 7 * d / 8 ≤ κ + d - l := by
    linarith only [hκ, hr', small_rank_loss hp hle hl hpow]
  have hpos : 0 ≤ κ + d - l := by linarith only [hlarge, hk', hd]
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [Nat.cast_add, Nat.cast_add] at hcount
  linarith only [mul_le_mul_of_nonneg_left htwo hpos, hcount,
    hlarge, log_loss_bound hp hle k d, hk', hd]

end LazyWalk.Exact

module

public import Review.Tikhomirov.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Section 5 lattice combinatorics: elementary real-number facts

Helpers shared by `Permutations.lean`, `Corollary.lean` and `Admissible.lean`:

* the half-integer powers of two that occur in the definition of
  `𝒜(n, δ, ν, T)` (TeX 1870-1871) and in Lemma 5.4 (TeX 1818-1819):
  `(2^{k/2})² = 2^k`, `2 · 2^{(t+1)/2} = 2^{(t+3)/2}`, `√8 = 2 · 2^{1/2}`;
* what the first property of `Y(p, x, L, s)` (TeX 1791-1792,
  `‖(√n/T) x - Y‖_∞ ≤ 1`) gives for one coordinate:
  `c|x_k| - 1 ≤ |Y_k| ≤ c|x_k| + 1`;
* membership in the integer boxes `boxRange`, `boxHole` of `Defs.lean` from
  real inequalities.
-/

namespace Tikhomirov.Lattice5

open Finset

noncomputable section

/-- `(2^{k/2})² = 2^k`. -/
theorem rpow_half_sq (k : ℕ) : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k := by
  have h := Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) ((k : ℝ) / 2) 2
  rw [Real.rpow_two, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast] at h
  exact h.symm

/-- `2 · 2^{(t+1)/2} = 2^{(t+3)/2}`: the factor `2` lost in passing from
`T_p(x, L) ≥ T/2` to `T` turns the exponent `(j+1)/2` of Lemma 5.4 into the
exponent `(j+3)/2` of the definition of `𝒜(n, δ, ν, T)`. -/
theorem two_mul_rpow_half (t : ℝ) :
    2 * (2 : ℝ) ^ ((t + 1) / 2) = (2 : ℝ) ^ ((t + 3) / 2) := by
  have h : (t + 3) / 2 = (t + 1) / 2 + 1 := by ring
  rw [h, Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]

/-- `√8 = 2 · 2^{1/2}`. -/
theorem sqrt_eight : Real.sqrt 8 = 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
  have h2 := rpow_half_sq 1
  rw [Nat.cast_one, pow_one] at h2
  have h0 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  have h8 : (8 : ℝ) = (2 * (2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, h2]
    norm_num
  rw [h8, Real.sqrt_sq h0]

/-- Lower bound for a coordinate of an integer vector within distance `1` of
`c x`. -/
theorem abs_spv_ge {c xk yk : ℝ} (hc : 0 ≤ c) (h : |c * xk - yk| ≤ 1) :
    c * |xk| - 1 ≤ |yk| := by
  have h1 := abs_sub_abs_le_abs_sub (c * xk) yk
  rw [abs_mul, abs_of_nonneg hc] at h1
  linarith

/-- Upper bound for a coordinate of an integer vector within distance `1` of
`c x`. -/
theorem abs_spv_le {c xk yk : ℝ} (hc : 0 ≤ c) (h : |c * xk - yk| ≤ 1) :
    |yk| ≤ c * |xk| + 1 := by
  have h1 := abs_sub_abs_le_abs_sub yk (c * xk)
  rw [abs_sub_comm, abs_mul, abs_of_nonneg hc] at h1
  linarith

/-- An integer of absolute value at most `r + 1` lies in
`[-⌈r⌉ - 1, ⌈r⌉ + 1]`. -/
theorem mem_boxRange {r : ℝ} {y : ℤ} (h : |(y : ℝ)| ≤ r + 1) : y ∈ boxRange r := by
  unfold boxRange
  rw [Finset.mem_Icc]
  have hc : r ≤ (⌈r⌉ : ℝ) := Int.le_ceil r
  rw [abs_le] at h
  constructor
  · have h1 : ((-⌈r⌉ - 1 : ℤ) : ℝ) ≤ (y : ℝ) := by
      push_cast
      linarith
    exact Int.cast_le.mp h1
  · have h1 : (y : ℝ) ≤ ((⌈r⌉ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_le.mp h1

/-- An integer of absolute value greater than `ν/T - 1` is outside the
removed interval `[1 - ⌊ν/T⌋, ⌊ν/T⌋ - 1]`. No relation between `ν` and `T` is
needed. -/
theorem not_mem_boxHole {ν T : ℝ} {y : ℤ} (h : ν / T - 1 < |(y : ℝ)|) :
    y ∉ boxHole ν T := by
  unfold boxHole
  rw [Finset.mem_Icc]
  rintro ⟨h1, h2⟩
  have hfl : (⌊ν / T⌋ : ℝ) ≤ ν / T := Int.floor_le _
  have h1' : ((1 - ⌊ν / T⌋ : ℤ) : ℝ) ≤ (y : ℝ) := Int.cast_le.mpr h1
  have h2' : (y : ℝ) ≤ ((⌊ν / T⌋ - 1 : ℤ) : ℝ) := Int.cast_le.mpr h2
  push_cast at h1' h2'
  have habs : |(y : ℝ)| ≤ (⌊ν / T⌋ : ℝ) - 1 := by
    rw [abs_le]
    constructor <;> linarith
  linarith

end

end Tikhomirov.Lattice5

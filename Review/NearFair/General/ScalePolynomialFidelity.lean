module

public import Review.NearFair.General.MainCountFidelity
public import Review.NearFair.HigherMotifFairPolynomials

@[expose] public section

/-! # Exact fair-law second and third polynomials in the paper's notation

`extendedMainCount` agrees with `UniformCorank.mainCount` at positive corank
and supplies the needed value `N₀(n) = 1` for the theta term at corank two.
These are identities for the actual finite motif first moments.
-/

namespace NearFair.General

open Finset
open scoped Classical

noncomputable section

theorem higherSecondSquareFirstMoment_half_extendedMainCount {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    higherSecondSquareFirstMoment (1 / 2) n k =
      (2 : ℝ) ^ (k + 3) * (extendedMainCount (k - 1) n : ℝ) *
        (n - (k - 1)).choose 4 * ((3 / 4 : ℝ) * (1 / 2) ^ k) ^ n := by
  rw [higherSecondSquareFirstMoment_half_unsigned hk,
    card_unsignedCopyLevel_eq_extendedMainCount]

theorem higherSecondSquareFirstMoment_half_mainCount {k : ℕ}
    (hk : 2 ≤ k) (n : ℕ) :
    higherSecondSquareFirstMoment (1 / 2) n k =
      (2 : ℝ) ^ (k + 3) * (UniformCorank.mainCount (k - 1) n : ℝ) *
        (n - (k - 1)).choose 4 * ((3 / 4 : ℝ) * (1 / 2) ^ k) ^ n := by
  rw [higherSecondSquareFirstMoment_half_extendedMainCount (by omega),
    extendedMainCount_eq_mainCount (show 0 < k - 1 by omega)]

theorem higherThirdSquareFirstMoment_half_extendedMainCount {k : ℕ}
    (hk : 2 ≤ k) (n : ℕ) :
    higherThirdSquareFirstMoment (1 / 2) n k =
      ((2 : ℝ) ^ (k + 5) * (extendedMainCount (k - 1) n : ℝ) *
          (n - (k - 1)).choose 6 +
        15 * (2 : ℝ) ^ (k + 4) * (extendedMainCount (k - 2) n : ℝ) *
          (n - (k - 2)).choose 6) * ((5 / 8 : ℝ) * (1 / 2) ^ k) ^ n := by
  rw [higherThirdSquareFirstMoment_half_unsigned hk,
    card_unsignedCopyLevel_eq_extendedMainCount,
    card_unsignedCopyLevel_eq_extendedMainCount]

theorem higherThirdSquareFirstMoment_half_mainCount {k : ℕ}
    (hk : 3 ≤ k) (n : ℕ) :
    higherThirdSquareFirstMoment (1 / 2) n k =
      ((2 : ℝ) ^ (k + 5) * (UniformCorank.mainCount (k - 1) n : ℝ) *
          (n - (k - 1)).choose 6 +
        15 * (2 : ℝ) ^ (k + 4) * (UniformCorank.mainCount (k - 2) n : ℝ) *
          (n - (k - 2)).choose 6) * ((5 / 8 : ℝ) * (1 / 2) ^ k) ^ n := by
  rw [higherThirdSquareFirstMoment_half_extendedMainCount (by omega),
    extendedMainCount_eq_mainCount (show 0 < k - 1 by omega),
    extendedMainCount_eq_mainCount (show 0 < k - 2 by omega)]

theorem second_scale_base_eq (k : ℕ) :
    (3 / 4 : ℝ) * (1 / 2) ^ k = 3 / (2 : ℝ) ^ (k + 2) := by
  rw [pow_add, one_div_pow]
  norm_num
  field_simp

theorem third_scale_base_eq (k : ℕ) :
    (5 / 8 : ℝ) * (1 / 2) ^ k = 5 / (2 : ℝ) ^ (k + 3) := by
  rw [pow_add, one_div_pow]
  norm_num
  field_simp

/-- The second coefficient exactly as displayed in the source note. -/
theorem higherSecondSquareFirstMoment_half_paper {k n : ℕ}
    (hk : 2 ≤ k) (hn : k ≤ n) :
    higherSecondSquareFirstMoment (1 / 2) n k =
      (2 : ℝ) ^ (k + 3) * (UniformCorank.mainCount (k - 1) n : ℝ) *
        (n - k + 1).choose 4 * (3 / (2 : ℝ) ^ (k + 2)) ^ n := by
  rw [higherSecondSquareFirstMoment_half_mainCount hk, second_scale_base_eq]
  have h1 : n - (k - 1) = n - k + 1 := by omega
  rw [h1]

/-- The third coefficient exactly as displayed, including `N₀(n) = 1`. -/
theorem higherThirdSquareFirstMoment_half_paper {k n : ℕ}
    (hk : 2 ≤ k) (hn : k ≤ n) :
    higherThirdSquareFirstMoment (1 / 2) n k =
      ((2 : ℝ) ^ (k + 5) * (extendedMainCount (k - 1) n : ℝ) *
          (n - k + 1).choose 6 +
        15 * (2 : ℝ) ^ (k + 4) * (extendedMainCount (k - 2) n : ℝ) *
          (n - k + 2).choose 6) * (5 / (2 : ℝ) ^ (k + 3)) ^ n := by
  rw [higherThirdSquareFirstMoment_half_extendedMainCount hk, third_scale_base_eq]
  have h1 : n - (k - 1) = n - k + 1 := by omega
  have h2 : n - (k - 2) = n - k + 2 := by omega
  rw [h1, h2]

#print axioms higherSecondSquareFirstMoment_half_mainCount
#print axioms higherThirdSquareFirstMoment_half_extendedMainCount
#print axioms higherSecondSquareFirstMoment_half_paper
#print axioms higherThirdSquareFirstMoment_half_paper

end

end NearFair.General

module

public import Review.NearFair.HigherThirdBounds

@[expose] public section

/-! # Exact complete S/T coefficients in unsigned-partition notation -/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem higherSecondSquareFirstMoment_half_unsigned {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    higherSecondSquareFirstMoment (1 / 2) n k =
      (2 : ℝ) ^ (k + 3) * (Fintype.card (UnsignedCopyLevelLabel n (k - 1)) : ℝ) *
        (n - (k - 1)).choose 4 * ((3 / 4 : ℝ) * (1 / 2) ^ k) ^ n := by
  have he : (1 / 2 : ℝ) ^ (k - 1) * (3 / 8) = (3 / 4 : ℝ) * (1 / 2) ^ k := by
    have hp := pow_add (1 / 2 : ℝ) (k - 1) 1
    rw [Nat.sub_add_cancel hk, pow_one] at hp
    rw [hp]
    ring
  have hc : 16 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k + 3) := by
    calc
      16 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ 4 * (2 : ℝ) ^ (k - 1) := by norm_num
      _ = (2 : ℝ) ^ (4 + (k - 1)) := (pow_add _ _ _).symm
      _ = _ := by congr 1; omega
  rw [higherSecondSquareFirstMoment_half, card_copyLevelLabel_eq, he]
  push_cast
  calc
    _ = (16 * (2 : ℝ) ^ (k - 1)) *
        (Fintype.card (UnsignedCopyLevelLabel n (k - 1)) : ℝ) * (n - (k - 1)).choose 4 *
        ((3 / 4 : ℝ) * (1 / 2) ^ k) ^ n := by ring
    _ = _ := by rw [hc]

theorem higherThirdSquareFirstMoment_half_unsigned {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    higherThirdSquareFirstMoment (1 / 2) n k =
      ((2 : ℝ) ^ (k + 5) * (Fintype.card (UnsignedCopyLevelLabel n (k - 1)) : ℝ) *
          (n - (k - 1)).choose 6 +
        15 * (2 : ℝ) ^ (k + 4) * (Fintype.card (UnsignedCopyLevelLabel n (k - 2)) : ℝ) *
          (n - (k - 2)).choose 6) * ((5 / 8 : ℝ) * (1 / 2) ^ k) ^ n := by
  have he1 : (1 / 2 : ℝ) ^ (k - 1) * (5 / 16) = (5 / 8 : ℝ) * (1 / 2) ^ k := by
    have hp := pow_add (1 / 2 : ℝ) (k - 1) 1
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega), pow_one] at hp
    rw [hp]
    ring
  have he2 : (1 / 2 : ℝ) ^ (k - 2) * (5 / 32) = (5 / 8 : ℝ) * (1 / 2) ^ k := by
    have hp := pow_add (1 / 2 : ℝ) (k - 2) 2
    rw [Nat.sub_add_cancel hk] at hp
    rw [hp]
    norm_num
    ring
  have hc1 : 64 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k + 5) := by
    calc
      64 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ 6 * (2 : ℝ) ^ (k - 1) := by norm_num
      _ = (2 : ℝ) ^ (6 + (k - 1)) := (pow_add _ _ _).symm
      _ = _ := by congr 1; omega
  have hc2 : 960 * (2 : ℝ) ^ (k - 2) = 15 * (2 : ℝ) ^ (k + 4) := by
    calc
      960 * (2 : ℝ) ^ (k - 2) = 15 * ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (k - 2)) := by norm_num; ring
      _ = 15 * (2 : ℝ) ^ (6 + (k - 2)) := by rw [pow_add]
      _ = _ := by congr 2; omega
  rw [higherThirdSquareFirstMoment_half, card_copyLevelLabel_eq, card_copyLevelLabel_eq, he1, he2]
  push_cast
  calc
    _ = ((64 * (2 : ℝ) ^ (k - 1)) *
          (Fintype.card (UnsignedCopyLevelLabel n (k - 1)) : ℝ) * (n - (k - 1)).choose 6 +
        (960 * (2 : ℝ) ^ (k - 2)) *
          (Fintype.card (UnsignedCopyLevelLabel n (k - 2)) : ℝ) * (n - (k - 2)).choose 6) *
        ((5 / 8 : ℝ) * (1 / 2) ^ k) ^ n := by ring
    _ = _ := by rw [hc1, hc2]

end

end NearFair

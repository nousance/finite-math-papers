module

public import Review.NearFair.HigherMotifMoments

@[expose] public section

/-!
# Positive all-n lower bases for the second and third scale

The complete moment is at least its fair value at every probability bias.
The first admissible second motif exists at n=k+3; the theta family gives
the third motif already at n=k+4.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem higherSecondSquareFirstMoment_lower_base {n k : ℕ} (hk : 1 ≤ k) (hn : k + 3 ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((3 / 4 : ℝ) * (1 / 2) ^ k) ^ n ≤ higherSecondSquareFirstMoment p n k := by
  have hc : (1 : ℝ) ≤ Fintype.card (CopyLevelLabel n (k - 1)) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (copyLevelLabel_nonempty (show k - 1 + 1 ≤ n by omega))
  have hb : (1 : ℝ) ≤ (n - (k - 1)).choose 4 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (show 4 ≤ n - (k - 1) by omega)))
  have hprod : (1 : ℝ) ≤ (Fintype.card (CopyLevelLabel n (k - 1)) : ℝ) * (n - (k - 1)).choose 4 := by
    have h := mul_le_mul hc hb (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    simpa only [one_mul] using h
  have hcoef : (1 : ℝ) ≤ 16 * (Fintype.card (CopyLevelLabel n (k - 1)) : ℝ) * (n - (k - 1)).choose 4 := by
    nlinarith
  have he : (1 / 2 : ℝ) ^ (k - 1) * (3 / 8) = (3 / 4 : ℝ) * (1 / 2) ^ k := by
    have hp := pow_add (1 / 2 : ℝ) (k - 1) 1
    rw [Nat.sub_add_cancel hk, pow_one] at hp
    rw [hp]
    ring
  have hfair := higherSecondSquareFirstMoment_half n k
  rw [he] at hfair
  have hlow := mul_le_mul_of_nonneg_right hcoef
    (by positivity : 0 ≤ ((3 / 4 : ℝ) * (1 / 2) ^ k) ^ n)
  have hf : ((3 / 4 : ℝ) * (1 / 2) ^ k) ^ n ≤ higherSecondSquareFirstMoment (1 / 2) n k := by
    rw [hfair]
    simpa only [one_mul] using hlow
  exact hf.trans (higherSecondSquareFirstMoment_half_le hp0 hp1)

theorem higherThirdSquareFirstMoment_lower_base {n k : ℕ} (hk : 2 ≤ k) (hn : k + 4 ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((5 / 8 : ℝ) * (1 / 2) ^ k) ^ n ≤ higherThirdSquareFirstMoment p n k := by
  have hc : (1 : ℝ) ≤ Fintype.card (CopyLevelLabel n (k - 2)) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (copyLevelLabel_nonempty (show k - 2 + 1 ≤ n by omega))
  have hb : (1 : ℝ) ≤ (n - (k - 2)).choose 6 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (show 6 ≤ n - (k - 2) by omega)))
  have hprod : (1 : ℝ) ≤ (Fintype.card (CopyLevelLabel n (k - 2)) : ℝ) * (n - (k - 2)).choose 6 := by
    have h := mul_le_mul hc hb (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    simpa only [one_mul] using h
  have hcoef : (1 : ℝ) ≤ 960 * (Fintype.card (CopyLevelLabel n (k - 2)) : ℝ) * (n - (k - 2)).choose 6 := by
    nlinarith
  have he : (1 / 2 : ℝ) ^ (k - 2) * (5 / 32) = (5 / 8 : ℝ) * (1 / 2) ^ k := by
    have hp := pow_add (1 / 2 : ℝ) (k - 2) 2
    rw [Nat.sub_add_cancel hk] at hp
    rw [hp]
    norm_num
    ring
  have hfair := higherThirdSquareFirstMoment_half n k
  rw [he] at hfair
  have hlow := mul_le_mul_of_nonneg_right hcoef
    (by positivity : 0 ≤ ((5 / 8 : ℝ) * (1 / 2) ^ k) ^ n)
  have hnonneg : (0 : ℝ) ≤
      64 * (Fintype.card (CopyLevelLabel n (k - 1)) : ℝ) * (n - (k - 1)).choose 6 *
        ((1 / 2 : ℝ) ^ (k - 1) * (5 / 16)) ^ n := by positivity
  have hf : ((5 / 8 : ℝ) * (1 / 2) ^ k) ^ n ≤ higherThirdSquareFirstMoment (1 / 2) n k := by
    rw [hfair]
    linarith
  exact hf.trans (higherThirdSquareFirstMoment_half_le hp0 hp1)

end

end NearFair

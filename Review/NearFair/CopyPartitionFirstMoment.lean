module

public import Review.NearFair.CopyPartitionBonferroni
public import Review.NearFair.CopyPartitionOrientations

@[expose] public section

/-! # Every-corank first moments, exact orientation sums and fair-law minima -/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem copyLevelSquareFirstMoment_orientations (p : ℝ) (n k : ℕ) :
    copyLevelSquareFirstMoment p n k =
      2 * ∑ r : UnsignedCopyLevelLabel n k, ∑ σ : UnsignedNonroot r.val → Bool,
        columnMass p (copyPartitionPattern (signedCopyPartition r.val σ)) ^ n := by
  unfold copyLevelSquareFirstMoment
  have he := (copyLevelOrientationEquiv n k).sum_comp
    (fun l : CopyLevelLabel n k => columnMass p (copyPartitionPattern l.val) ^ n)
  rw [← he, Fintype.sum_sigma]
  rfl

theorem copyLevelSquareFirstMoment_half_unsigned (n k : ℕ) :
    copyLevelSquareFirstMoment (1 / 2) n k =
      (2 : ℝ) ^ (k + 1) * (Fintype.card (UnsignedCopyLevelLabel n k) : ℝ) *
        (1 / 2 : ℝ) ^ (k * n) := by
  rw [copyLevelSquareFirstMoment_half, card_copyLevelLabel_eq]
  push_cast
  rw [pow_succ (2 : ℝ) k]
  ring

theorem copyLevelSquareFirstMoment_half_le {n k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    copyLevelSquareFirstMoment (1 / 2) n k ≤ copyLevelSquareFirstMoment p n k := by
  calc
    copyLevelSquareFirstMoment (1 / 2) n k =
        2 * ∑ r : UnsignedCopyLevelLabel n k, (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k * n) := by
      rw [copyLevelSquareFirstMoment_half_unsigned]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [pow_succ (2 : ℝ) k]
      ring
    _ ≤ 2 * ∑ r : UnsignedCopyLevelLabel n k, ∑ σ : UnsignedNonroot r.val → Bool,
        columnMass p (copyPartitionPattern (signedCopyPartition r.val σ)) ^ n := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      exact sum_le_sum (fun r _ => signedCopyLevel_power_lower hp0 hp1 r)
    _ = _ := (copyLevelSquareFirstMoment_orientations p n k).symm

theorem copyLevelSquareFirstMoment_nonneg {n k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ copyLevelSquareFirstMoment p n k := by
  unfold copyLevelSquareFirstMoment
  apply mul_nonneg (by norm_num)
  exact sum_nonneg (fun l _ => pow_nonneg (prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _) n)

theorem copyLevelStructured_relative_error_card {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    |prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) -
      copyLevelSquareFirstMoment p n k| ≤
      (2 * (Fintype.card (CopyLevelLabel n k) : ℝ)) * ((2 : ℝ) ^ k * h ^ (k + 1)) ^ n *
        copyLevelSquareFirstMoment p n k := by
  have hb := copyLevelStructured_probability_error_card hk hn hp0 hp1 hh hh1 hp hpc
  have hm := mul_le_mul_of_nonneg_left (copyLevelSquareFirstMoment_half_le (n := n) (k := k) hp0 hp1)
    (by positivity : 0 ≤ (2 * (Fintype.card (CopyLevelLabel n k) : ℝ)) *
      ((2 : ℝ) ^ k * h ^ (k + 1)) ^ n)
  rw [copyLevelSquareFirstMoment_half] at hm
  have he : ((2 : ℝ) ^ k * h ^ (k + 1)) ^ n * (1 / 2 : ℝ) ^ (k * n) = h ^ ((k + 1) * n) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    calc
      (2 : ℝ) ^ (k * n) * h ^ ((k + 1) * n) * (1 / 2 : ℝ) ^ (k * n) =
          ((2 : ℝ) * (1 / 2)) ^ (k * n) * h ^ ((k + 1) * n) := by rw [mul_pow]; ring
      _ = _ := by norm_num
  have hleft :
      (2 * (Fintype.card (CopyLevelLabel n k) : ℝ)) * ((2 : ℝ) ^ k * h ^ (k + 1)) ^ n *
        (2 * (Fintype.card (CopyLevelLabel n k) : ℝ) * (1 / 2 : ℝ) ^ (k * n)) =
      (2 * (Fintype.card (CopyLevelLabel n k) : ℝ)) ^ 2 * h ^ ((k + 1) * n) := by
    calc
      _ = (2 * (Fintype.card (CopyLevelLabel n k) : ℝ)) ^ 2 *
          (((2 : ℝ) ^ k * h ^ (k + 1)) ^ n * (1 / 2 : ℝ) ^ (k * n)) := by ring
      _ = _ := by rw [he]
  rw [hleft] at hm
  exact hb.trans hm

theorem copyLevelStructured_relative_error {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    |prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) -
      copyLevelSquareFirstMoment p n k| ≤
      (2 : ℝ) ^ (k + 1) * (n : ℝ) ^ (2 * k) * ((2 : ℝ) ^ k * h ^ (k + 1)) ^ n *
        copyLevelSquareFirstMoment p n k := by
  have hb := copyLevelStructured_relative_error_card hk hn hp0 hp1 hh hh1 hp hpc
  have hc : (Fintype.card (CopyLevelLabel n k) : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) ^ (2 * k) := by
    exact_mod_cast card_copyLevelLabel_le n k
  have hc' : 2 * (Fintype.card (CopyLevelLabel n k) : ℝ) ≤
      (2 : ℝ) ^ (k + 1) * (n : ℝ) ^ (2 * k) := by
    rw [pow_succ (2 : ℝ) k]
    linarith
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' (by positivity)) (copyLevelSquareFirstMoment_nonneg hp0 hp1))

end

end NearFair

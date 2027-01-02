module

public import Review.NearFair.CopyPartitionRelative

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem copyLevelSquareFirstMoment_le {n k : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    copyLevelSquareFirstMoment p n k ≤
      (2 : ℝ) ^ (k + 1) * (n : ℝ) ^ (2 * k) * h ^ (k * n) := by
  have hm (l : CopyLevelLabel n k) :
      columnMass p (copyPartitionPattern l.val) ^ n ≤ h ^ (k * n) := by
    have hmass := copyPartition_mass_le hp0 hp1 hh hp hpc l.val
    rw [l.property] at hmass
    have hpow := pow_le_pow_left₀ (prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _) hmass n
    simpa only [columnMass, ← pow_mul] using hpow
  have hsum := sum_le_sum (s := univ) (fun l _ => hm l)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
  have hc : (Fintype.card (CopyLevelLabel n k) : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) ^ (2 * k) := by
    exact_mod_cast card_copyLevelLabel_le n k
  have hcard := mul_le_mul_of_nonneg_right hc (pow_nonneg hh (k * n))
  unfold copyLevelSquareFirstMoment
  have h := mul_le_mul_of_nonneg_left (hsum.trans hcard) (by norm_num : (0 : ℝ) ≤ 2)
  rw [pow_succ (2 : ℝ) k]
  nlinarith only [h]

theorem copyLevelSquareFirstMoment_lower_of_nonempty {n k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hex : Nonempty (CopyLevelLabel n k)) :
    2 * (1 / 2 : ℝ) ^ (k * n) ≤ copyLevelSquareFirstMoment p n k := by
  let := hex
  have hc : (1 : ℝ) ≤ Fintype.card (CopyLevelLabel n k) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hex)
  have hb := copyLevelSquareFirstMoment_half_le (n := n) (k := k) hp0 hp1
  rw [copyLevelSquareFirstMoment_half] at hb
  have hpos := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k * n)
  nlinarith

end

end NearFair

module

public import Review.NearFair.HigherSecondUnion

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem card_partitionCircuitLabel_le (n a r : ℕ) :
    (Fintype.card (PartitionCircuitLabel n a r) : ℝ) ≤
      (2 : ℝ) ^ (a + r) * (n : ℝ) ^ (2 * a + (r + 1)) := by
  have hcopy : (Fintype.card (CopyLevelLabel n a) : ℝ) ≤
      (2 : ℝ) ^ a * (n : ℝ) ^ (2 * a) := by exact_mod_cast card_copyLevelLabel_le n a
  have hchoose : ((n - a).choose (r + 1) : ℝ) ≤ (n : ℝ) ^ (r + 1) := by
    have hb : ((n - a).choose (r + 1) : ℝ) ≤ ((n - a : ℕ) : ℝ) ^ (r + 1) := by
      exact_mod_cast Nat.choose_le_pow (n - a) (r + 1)
    exact hb.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n a) _)
  rw [card_partitionCircuitLabel]
  push_cast
  have hb := mul_le_mul hcopy (mul_le_mul_of_nonneg_right hchoose (by positivity))
    (by positivity : 0 ≤ ((n - a).choose (r + 1) : ℝ) * (2 : ℝ) ^ r) (by positivity)
  refine hb.trans_eq ?_
  rw [pow_add, pow_add]
  ring

theorem card_higherSecondLabel_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Fintype.card (HigherSecondLabel n k) : ℝ) ≤
      (2 : ℝ) ^ (k + 3) * (n : ℝ) ^ (2 * k + 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcopy : (Fintype.card (CopyLevelLabel n k) : ℝ) ≤
      (2 : ℝ) ^ k * (n : ℝ) ^ (2 * k) := by exact_mod_cast card_copyLevelLabel_le n k
  have hcopy' : (Fintype.card (CopyLevelLabel n k) : ℝ) ≤
      (2 : ℝ) ^ k * (n : ℝ) ^ (2 * k + 2) := hcopy.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' (by omega)) (by positivity))
  have hcircuit := card_partitionCircuitLabel_le n (k - 1) 3
  have he1 : k - 1 + 3 = k + 2 := by omega
  have he2 : 2 * (k - 1) + (3 + 1) = 2 * k + 2 := by omega
  rw [he1, he2] at hcircuit
  have hcoef : (2 : ℝ) ^ k + (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (k + 3) := by
    simp only [pow_add]
    norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
  rw [Fintype.card_sum, Nat.cast_add]
  have hm := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (n : ℝ) ^ (2 * k + 2))
  exact (add_le_add hcopy' hcircuit).trans
    (by simpa only [add_mul] using hm)

theorem higherSecondStructured_probability_error {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    |prob (bernMat p (Fin n) (Fin n)) (higherSecondStructuredEvent n k) -
      (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k)| ≤
      (2 : ℝ) ^ (2 * k + 8) * (n : ℝ) ^ (4 * k + 4) * h ^ ((k + 1) * n) := by
  have hb := higherSecondStructured_probability_error_card hk hn hp0 hp1 hh hh1 hp hpc
  have hc := card_higherSecondLabel_le (n := n) (k := k) (by omega) (by omega)
  have hc2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (Fintype.card (HigherSecondLabel n k) : ℝ))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) 2
  have he : (2 * ((2 : ℝ) ^ (k + 3) * (n : ℝ) ^ (2 * k + 2))) ^ 2 =
      (2 : ℝ) ^ (2 * k + 8) * (n : ℝ) ^ (4 * k + 4) := by
    simp only [mul_pow, ← pow_mul]
    rw [← mul_assoc, ← pow_add]
    congr 1 <;> congr 1 <;> omega
  rw [he] at hc2
  exact hb.trans (mul_le_mul_of_nonneg_right hc2 (pow_nonneg hh _))

end

end NearFair

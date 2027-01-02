module

public import Review.NearFair.FairBitsRank
public import Review.Tikhomirov.Consequences.Columns

@[expose] public section

namespace NearFair

open Tikhomirov Matrix Finset
open scoped Classical
noncomputable section

theorem bernMat_half {m n : ℕ} (W : Fin m → Fin n → Bool) :
    bernMat (1 / 2) (Fin m) (Fin n) W = (1 / 2 : ℝ) ^ (m * n) := by
  change (∏ i : Fin m, bernVec (1 / 2) (Fin n) (W i)) = _
  simp_rw [Consequences.bernVec_half]
  simp only [Fintype.card_fin, prod_const, card_univ, ← pow_mul]
  rw [Nat.mul_comm]

theorem prob_bernMat_half_eq_count {m n : ℕ}
    (E : (Fin m → Fin n → Bool) → Prop) :
    prob (bernMat (1 / 2) (Fin m) (Fin n)) E =
      (((univ : Finset (Fin m → Fin n → Bool)).filter E).card : ℝ) /
        (2 : ℝ) ^ (m * n) := by
  classical
  have he : prob (bernMat (1 / 2) (Fin m) (Fin n)) E =
      ∑ W ∈ (univ : Finset (Fin m → Fin n → Bool)).filter E,
        bernMat (1 / 2) (Fin m) (Fin n) W := by
    simp [prob, ind, sum_filter]
  rw [he]
  simp_rw [bernMat_half]
  simp only [sum_const, nsmul_eq_mul]
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]

theorem fair_sign_probability_eq_rat_count (k n : ℕ) :
    prob (bernMat (1 / 2) (Fin n) (Fin n))
      (fun W => (signMatrixRect W).rank + k ≤ n) =
        (UniformCorank.signCorankProb k n : ℝ) := by
  have he := prob_congr (bernMat (1 / 2) (Fin n) (Fin n))
    (fun W => show ((signMatrixRect W).rank + k ≤ n) ↔
      ((UniformCorank.signMatrix W).rank + k ≤ n) by rw [signMatrixRect_rank_rat])
  rw [he, prob_bernMat_half_eq_count]
  simp only [UniformCorank.signCorankProb, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_ofNat, UniformCorank.signCorankCount, pow_two]
  congr 2
  congr 1
  ext W
  simp only [mem_filter]

theorem fair_bit_probability_eq_rat_count (k n : ℕ) :
    prob (bernMat (1 / 2) (Fin n) (Fin n))
      (fun W => (realBitMatrix W).rank + k ≤ n) =
        (UniformCorank.bitCorankProb k n : ℝ) := by
  have he := prob_congr (bernMat (1 / 2) (Fin n) (Fin n))
    (fun W => show ((realBitMatrix W).rank + k ≤ n) ↔
      ((UniformCorank.bitMatrix W).rank + k ≤ n) by rw [realBitMatrix_rank_rat])
  rw [he, prob_bernMat_half_eq_count]
  simp only [UniformCorank.bitCorankProb, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_ofNat, UniformCorank.bitCorankCount, pow_two]
  congr 2
  congr 1
  ext W
  simp only [mem_filter]

/-- The exact fair-bit/fair-sign border identity in the actual probability model,
with both ranks taken over the real numbers. -/
theorem fair_bit_probability_eq_sign_succ (k n : ℕ) :
    prob (bernMat (1 / 2) (Fin n) (Fin n))
      (fun W => (realBitMatrix W).rank + k ≤ n) =
        prob (bernMat (1 / 2) (Fin (n + 1)) (Fin (n + 1)))
          (fun W => (signMatrixRect W).rank + k ≤ n + 1) := by
  rw [fair_bit_probability_eq_rat_count, fair_sign_probability_eq_rat_count,
    UniformCorank.bitCorankProb_eq_signCorankProb_succ]

#print axioms matrix_rank_algebraMap
#print axioms fair_bit_probability_eq_sign_succ

end
end NearFair

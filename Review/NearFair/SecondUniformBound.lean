module

public import Review.NearFair.SecondUnion
public import Review.NearFair.Fidelity
public import Review.NearFair.FiniteInitialSegment

@[expose] public section

namespace NearFair
open Tikhomirov Matrix Finset
noncomputable section

theorem second_error_uniform_bound (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |prob (bernMat p (Fin n) (Fin n)) (fun W => (signMatrixRect W).rank + 2 ≤ n) -
      (FirstMoment n p + secondSquareFirstMoment p n)| ≤
        1 + 2 * (Fintype.card (SecondLabel n) : ℝ) := by
  let μ := bernMat p (Fin n) (Fin n)
  let E := fun W : Fin n → Fin n → Bool => (signMatrixRect W).rank + 2 ≤ n
  have hP0 : 0 ≤ prob μ E := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).prob_nonneg E
  have hP1 : prob μ E ≤ 1 := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).prob_le_one E
  have hc0 (l : SecondLabel n) : 0 ≤ columnMass p (secondPattern l) :=
    (isLaw_bernVec hp0 hp1 (Fin n)).prob_nonneg (secondPattern l)
  have hc1 (l : SecondLabel n) : columnMass p (secondPattern l) ≤ 1 :=
    (isLaw_bernVec hp0 hp1 (Fin n)).prob_le_one (secondPattern l)
  have hs0 : 0 ≤ ∑ l : SecondLabel n, columnMass p (secondPattern l) ^ n :=
    sum_nonneg fun l _ => pow_nonneg (hc0 l) n
  have hs1 : (∑ l : SecondLabel n, columnMass p (secondPattern l) ^ n) ≤
      (Fintype.card (SecondLabel n) : ℝ) := by
    have h := sum_le_sum (fun (l : SecondLabel n) (_ : l ∈ univ) =>
      pow_le_one₀ (hc0 l) (hc1 l) (n := n))
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using h
  have he := secondFirstMoment_eq p n
  rw [firstMoment_eq_labels]
  change |prob μ E - (copy2SquareFirstMoment p n + secondSquareFirstMoment p n)| ≤ _
  apply abs_le.mpr
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (SecondLabel n))]

theorem firstMoment_half (n : ℕ) :
    FirstMoment n (1 / 2) =
      (24 * (n.choose 4 : ℝ) + 8 * n.choose 3) * ((1 : ℝ) / 4) ^ n := by
  have hpow : (((1 : ℝ) / 2) ^ n) ^ 2 = ((1 : ℝ) / 4) ^ n := by
    rw [pow_two, ← mul_pow]
    norm_num
  have hsum : (((1 : ℝ) / 2) ^ n + ((1 : ℝ) / 2) ^ n) ^ 2 =
      4 * ((1 : ℝ) / 4) ^ n := by
    rw [show ((1 : ℝ) / 2) ^ n + ((1 : ℝ) / 2) ^ n = 2 * ((1 : ℝ) / 2) ^ n by ring,
      mul_pow, hpow]
    norm_num
  unfold FirstMoment
  norm_num
  rw [hsum]
  ring

end
end NearFair

module

public import Review.NearFair.ThirdUnion
public import Review.NearFair.Fidelity
public import Review.NearFair.FiniteInitialSegment

@[expose] public section

namespace NearFair
open Tikhomirov Matrix Finset
noncomputable section

theorem third_error_uniform_bound (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |prob (bernMat p (Fin n) (Fin n)) (fun W => (signMatrixRect W).rank + 2 ≤ n) -
      (FirstMoment n p + secondSquareFirstMoment p n + thirdSquareFirstMoment p n)| ≤
        1 + 2 * (Fintype.card (ThirdLabel n) : ℝ) := by
  let μ := bernMat p (Fin n) (Fin n)
  let E := fun W : Fin n → Fin n → Bool => (signMatrixRect W).rank + 2 ≤ n
  have hP0 : 0 ≤ prob μ E := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).prob_nonneg E
  have hP1 : prob μ E ≤ 1 := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).prob_le_one E
  have hc0 (l : ThirdLabel n) : 0 ≤ columnMass p (thirdPattern l) :=
    (isLaw_bernVec hp0 hp1 (Fin n)).prob_nonneg (thirdPattern l)
  have hc1 (l : ThirdLabel n) : columnMass p (thirdPattern l) ≤ 1 :=
    (isLaw_bernVec hp0 hp1 (Fin n)).prob_le_one (thirdPattern l)
  have hs0 : 0 ≤ ∑ l : ThirdLabel n, columnMass p (thirdPattern l) ^ n :=
    sum_nonneg fun l _ => pow_nonneg (hc0 l) n
  have hs1 : (∑ l : ThirdLabel n, columnMass p (thirdPattern l) ^ n) ≤
      (Fintype.card (ThirdLabel n) : ℝ) := by
    have h := sum_le_sum (fun (l : ThirdLabel n) (_ : l ∈ univ) =>
      pow_le_one₀ (hc0 l) (hc1 l) (n := n))
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using h
  have he := thirdFirstMoment_eq p n
  rw [firstMoment_eq_labels]
  change |prob μ E - (copy2SquareFirstMoment p n + secondSquareFirstMoment p n + thirdSquareFirstMoment p n)| ≤ _
  apply abs_le.mpr
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (ThirdLabel n))]

end
end NearFair

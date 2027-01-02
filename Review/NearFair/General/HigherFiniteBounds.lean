module
public import Review.NearFair.General.HigherErrorRate
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

theorem label_firstMoment_error_finite {n : ℕ} {Λ : Type*} [Fintype Λ]
    (P : Λ → (Fin n → Bool) → Prop) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    |R p k n - 2 * ∑ l : Λ, columnMass p (P l) ^ n| ≤ 1 + 2 * (Fintype.card Λ : ℝ) := by
  have hmass0 (l : Λ) : 0 ≤ columnMass p (P l) :=
    (isLaw_bernVec hp0 hp1 (Fin n)).prob_nonneg _
  have hmass1 (l : Λ) : columnMass p (P l) ≤ 1 :=
    (isLaw_bernVec hp0 hp1 (Fin n)).prob_le_one _
  have hs0 : 0 ≤ ∑ l : Λ, columnMass p (P l) ^ n :=
    sum_nonneg (fun l _ => pow_nonneg (hmass0 l) n)
  have hs1 : (∑ l : Λ, columnMass p (P l) ^ n) ≤ Fintype.card Λ := by
    have h := sum_le_sum (s := (univ : Finset Λ)) (fun l _ => pow_le_one₀ (hmass0 l) (hmass1 l) (n := n))
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using h
  have hR0 := R_nonneg hp0 hp1 k n
  have hR1 : R p k n ≤ 1 := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).prob_le_one _
  apply abs_le.mpr
  constructor <;> linarith

theorem higherSecond_error_finite {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    |R p k n - (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k)| ≤
      1 + 2 * (Fintype.card (HigherSecondLabel n k) : ℝ) := by
  rw [← higherSecondFirstMoment_eq]
  exact label_firstMoment_error_finite higherSecondPattern hp0 hp1 k

theorem higherThird_error_finite {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    |R p k n - (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
      higherThirdSquareFirstMoment p n k)| ≤ 1 + 2 * (Fintype.card (HigherThirdLabel n k) : ℝ) := by
  rw [← higherThirdFirstMoment_eq]
  exact label_firstMoment_error_finite higherThirdPattern hp0 hp1 k

end
end NearFair.General

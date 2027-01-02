module
public import Review.NearFair.General.Leading
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

/-- The same fully closed theorem with the finite initial range included.
The dimension restriction is exactly the range where level-k copy labels
are nonempty; the geometric error constant absorbs the initial dimensions. -/
theorem theoremN_all_k_all_dimensions {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C ρ : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, k + 1 ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |R p k n - copyLevelSquareFirstMoment p n k| ≤
          C * ρ ^ n * copyLevelSquareFirstMoment p n k := by
  obtain ⟨w, C, ρ, hw, hwc, hC, hρ, hρ1, N, hN⟩ := theoremN_all_k hk
  let t : ℝ := (1 / 2 : ℝ) ^ k
  let B : ℝ := ((t ^ N)⁻¹ + 1) * (ρ ^ N)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨w, C + B, ρ, hw, hwc, add_pos hC hB, hρ, hρ1, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hF0 := copyLevelSquareFirstMoment_nonneg (n := n) (k := k) hp0 hp1
  by_cases hnN : N ≤ n
  · exact (hN n hnN p hp).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + B) (pow_nonneg hρ.le n)) hF0)
  · have hnN' : n ≤ N := by omega
    have hFbase : t ^ N ≤ copyLevelSquareFirstMoment p n k := by
      have he : t ^ n = (1 / 2 : ℝ) ^ (k * n) := (pow_mul _ _ _).symm
      have hFl := copyLevelSquareFirstMoment_lower hn hp0 hp1
      have hpw := pow_le_pow_of_le_one ht.le ht1 hnN'
      rw [he] at hpw
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k * n)]
    have hone : 1 ≤ (t ^ N)⁻¹ * copyLevelSquareFirstMoment p n k := by
      have h := mul_le_mul_of_nonneg_left hFbase (inv_nonneg.mpr (pow_nonneg ht.le N))
      simpa only [inv_mul_cancel₀ (pow_pos ht N).ne'] using h
    have hρN : ρ ^ N ≤ ρ ^ n := pow_le_pow_of_le_one hρ.le hρ1.le hnN'
    have hBρ : (t ^ N)⁻¹ + 1 ≤ B * ρ ^ n := by
      calc
        _ = B * ρ ^ N := by dsimp [B]; rw [mul_assoc, inv_mul_cancel₀ (pow_pos hρ N).ne', mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hρN hB.le
    have hR0 := R_nonneg hp0 hp1 k n
    have hR1 : R p k n ≤ 1 := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).prob_le_one _
    have habs : |R p k n - copyLevelSquareFirstMoment p n k| ≤
        1 + copyLevelSquareFirstMoment p n k := by
      apply abs_le.mpr
      constructor <;> linarith
    calc
      |R p k n - copyLevelSquareFirstMoment p n k| ≤
          1 + copyLevelSquareFirstMoment p n k := habs
      _ ≤ ((t ^ N)⁻¹ + 1) * copyLevelSquareFirstMoment p n k := by nlinarith only [hone]
      _ ≤ B * ρ ^ n * copyLevelSquareFirstMoment p n k := mul_le_mul_of_nonneg_right hBρ hF0
      _ ≤ (C + B) * ρ ^ n * copyLevelSquareFirstMoment p n k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : B ≤ C + B) (pow_nonneg hρ.le n)) hF0

end
end NearFair.General

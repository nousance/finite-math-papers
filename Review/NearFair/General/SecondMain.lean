module
public import Review.NearFair.General.SecondAbsolute
public import Review.NearFair.General.RectangularFidelity
public import Review.NearFair.HigherMotifLower
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

/-- Closed second scale, with an absolute relative error factor. -/
theorem theoremS_all_k {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, k + 3 ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |R p k n - (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k)| ≤
          C * (49 / 50 : ℝ) ^ n * higherSecondSquareFirstMoment p n k := by
  obtain ⟨w, C, hw, hwc, hC, hN⟩ := theoremS_all_k_absolute hk
  refine ⟨w, C, hw, hwc, hC, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hM := higherSecondSquareFirstMoment_lower_base (by omega) hn hp0 hp1
  have he : (147 / 200 : ℝ) * (1 / 2) ^ k =
      (49 / 50) * ((3 / 4 : ℝ) * (1 / 2) ^ k) := by ring
  calc
    _ ≤ C * ((147 / 200 : ℝ) * (1 / 2) ^ k) ^ n := hN n p hp
    _ = C * (49 / 50 : ℝ) ^ n * (((3 / 4 : ℝ) * (1 / 2) ^ k) ^ n) := by
      rw [he, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

theorem theoremS_all_k_corank {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, k + 3 ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n)) (fun W => k ≤ n - (signMatrixRect W).rank) -
          (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k)| ≤
          C * (49 / 50 : ℝ) ^ n * higherSecondSquareFirstMoment p n k := by
  obtain ⟨w, C, hw, hwc, hC, hN⟩ := theoremS_all_k hk
  exact ⟨w, C, hw, hwc, hC, fun n hn p hp => by
    simpa only [R_eq_corank_probability] using hN n hn p hp⟩

/-- The exponent c is quantified before the corank. -/
theorem theoremS_all_k_exponential :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
        ∀ n : ℕ, k + 3 ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
          |prob (bernMat p (Fin n) (Fin n)) (fun W => k ≤ n - (signMatrixRect W).rank) -
            (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k)| ≤
            C * Real.exp (-c * (n : ℝ)) * higherSecondSquareFirstMoment p n k := by
  refine ⟨-Real.log (49 / 50), neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)), ?_⟩
  intro k hk
  obtain ⟨w, C, hw, hwc, hC, hN⟩ := theoremS_all_k_corank hk
  refine ⟨w, C, hw, hwc, hC, ?_⟩
  intro n hn p hp
  simpa only [neg_neg, Real.exp_mul_natCast, Real.exp_log (by norm_num : (0 : ℝ) < 49 / 50)]
    using hN n hn p hp

end
end NearFair.General

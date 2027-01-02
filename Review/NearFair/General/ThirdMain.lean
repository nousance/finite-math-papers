module
public import Review.NearFair.General.ThirdAbsolute
public import Review.NearFair.General.RectangularFidelity
public import Review.NearFair.HigherMotifLower
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

/-- Closed third scale, with an absolute relative error factor. -/
theorem theoremT_all_k {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, k + 4 ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |R p k n - (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
            higherThirdSquareFirstMoment p n k)| ≤
          C * (612 / 625 : ℝ) ^ n * higherThirdSquareFirstMoment p n k := by
  obtain ⟨w, C, hw, hwc, hC, hN⟩ := theoremT_all_k_absolute hk
  refine ⟨w, C, hw, hwc, hC, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hM := higherThirdSquareFirstMoment_lower_base (by omega) hn hp0 hp1
  have he : (153 / 250 : ℝ) * (1 / 2) ^ k =
      (612 / 625) * ((5 / 8 : ℝ) * (1 / 2) ^ k) := by ring
  calc
    _ ≤ C * ((153 / 250 : ℝ) * (1 / 2) ^ k) ^ n := hN n p hp
    _ = C * (612 / 625 : ℝ) ^ n * (((5 / 8 : ℝ) * (1 / 2) ^ k) ^ n) := by
      rw [he, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

theorem theoremT_all_k_corank {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, k + 4 ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n)) (fun W => k ≤ n - (signMatrixRect W).rank) -
          (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
            higherThirdSquareFirstMoment p n k)| ≤
          C * (612 / 625 : ℝ) ^ n * higherThirdSquareFirstMoment p n k := by
  obtain ⟨w, C, hw, hwc, hC, hN⟩ := theoremT_all_k hk
  exact ⟨w, C, hw, hwc, hC, fun n hn p hp => by
    simpa only [R_eq_corank_probability] using hN n hn p hp⟩

/-- The exponent c is quantified before the corank. -/
theorem theoremT_all_k_exponential :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
        ∀ n : ℕ, k + 4 ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
          |prob (bernMat p (Fin n) (Fin n)) (fun W => k ≤ n - (signMatrixRect W).rank) -
            (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
            higherThirdSquareFirstMoment p n k)| ≤
            C * Real.exp (-c * (n : ℝ)) * higherThirdSquareFirstMoment p n k := by
  refine ⟨-Real.log (612 / 625), neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)), ?_⟩
  intro k hk
  obtain ⟨w, C, hw, hwc, hC, hN⟩ := theoremT_all_k_corank hk
  refine ⟨w, C, hw, hwc, hC, ?_⟩
  intro n hn p hp
  simpa only [neg_neg, Real.exp_mul_natCast, Real.exp_log (by norm_num : (0 : ℝ) < 612 / 625)]
    using hN n hn p hp

end
end NearFair.General

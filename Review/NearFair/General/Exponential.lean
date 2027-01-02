module
public import Review.NearFair.General.LeadingFidelity
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

/-- Literal-corank form with the paper's exponential relative-error notation. -/
theorem theoremN_all_k_exponential {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C c : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧ 0 < c ∧
      ∀ n : ℕ, k + 1 ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n))
          (fun W => k ≤ n - (signMatrixRect W).rank) - copyLevelSquareFirstMoment p n k| ≤
          C * Real.exp (-c * (n : ℝ)) * copyLevelSquareFirstMoment p n k := by
  obtain ⟨w, C, ρ, hw, hwc, hC, hρ, hρ1, hN⟩ := theoremN_all_k_corank hk
  refine ⟨w, C, -Real.log ρ, hw, hwc, hC, neg_pos.mpr (Real.log_neg hρ hρ1), ?_⟩
  intro n hn p hp
  simpa only [neg_neg, Real.exp_mul_natCast, Real.exp_log hρ] using hN n hn p hp

end
end NearFair.General

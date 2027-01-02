module
public import Review.NearFair.General.AllDimensions
public import Review.NearFair.General.RectangularFidelity
public import Review.NearFair.Fidelity
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

theorem theoremN_all_k_corank {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C ρ : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, k + 1 ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n))
          (fun W => k ≤ n - (signMatrixRect W).rank) - copyLevelSquareFirstMoment p n k| ≤
          C * ρ ^ n * copyLevelSquareFirstMoment p n k := by
  obtain ⟨w, C, ρ, hw, hwc, hC, hρ, hρ1, hN⟩ := theoremN_all_k_all_dimensions hk
  refine ⟨w, C, ρ, hw, hwc, hC, hρ, hρ1, ?_⟩
  intro n hn p hp
  simpa only [R_eq_corank_probability] using hN n hn p hp

theorem theoremN_all_k_kernel_dimension {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C ρ : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, k + 1 ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n))
          (fun W => k ≤ Module.finrank ℝ (LinearMap.ker (signMatrixRect W).mulVecLin)) -
          copyLevelSquareFirstMoment p n k| ≤ C * ρ ^ n * copyLevelSquareFirstMoment p n k := by
  obtain ⟨w, C, ρ, hw, hwc, hC, hρ, hρ1, hN⟩ := theoremN_all_k_all_dimensions hk
  refine ⟨w, C, ρ, hw, hwc, hC, hρ, hρ1, ?_⟩
  intro n hn p hp
  have he : R p k n = prob (bernMat p (Fin n) (Fin n))
      (fun W => k ≤ Module.finrank ℝ (LinearMap.ker (signMatrixRect W).mulVecLin)) :=
    prob_congr _ (fun W => rank_defect_iff_kernel_dimension (d := k) (signMatrixRect W))
  rw [← he]
  exact hN n hn p hp

theorem theoremN_all_k_fair {k : ℕ} (hk : 2 ≤ k) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, k + 1 ≤ n →
      |R (1 / 2) k n - 2 * (Fintype.card (CopyLevelLabel n k) : ℝ) * (1 / 2 : ℝ) ^ (k * n)| ≤
        C * ρ ^ n * (2 * (Fintype.card (CopyLevelLabel n k) : ℝ) * (1 / 2 : ℝ) ^ (k * n)) := by
  obtain ⟨w, C, ρ, hw, _, hC, hρ, hρ1, hN⟩ := theoremN_all_k_all_dimensions hk
  refine ⟨C, ρ, hC, hρ, hρ1, ?_⟩
  intro n hn
  simpa only [copyLevelSquareFirstMoment_half] using hN n hn (1 / 2) (by simpa using hw.le)

end
end NearFair.General

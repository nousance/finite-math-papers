module

public import Review.NearFair.ThirdMain
public import Review.NearFair.ThirdUniformBound
public import Review.NearFair.SecondUniformBound

@[expose] public section

/-! # Theorem T with the paper's all-dimension quantifiers -/

namespace NearFair
open Tikhomirov Matrix Finset
noncomputable section

/-- The complete third-scale corank-two theorem, uniform in the bias and
valid in every dimension. No analytic estimate is a hypothesis. -/
theorem theoremT :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n)) (fun W => (signMatrixRect W).rank + 2 ≤ n) -
          (FirstMoment n p + secondSquareFirstMoment p n + thirdSquareFirstMoment p n)| ≤ C * ((29 : ℝ) / 200) ^ n := by
  obtain ⟨w, hw, hwcap, N, _, h⟩ := theoremT_eventual
  let G := fun n p => prob (bernMat p (Fin n) (Fin n))
    (fun W => (signMatrixRect W).rank + 2 ≤ n) - (FirstMoment n p + secondSquareFirstMoment p n + thirdSquareFirstMoment p n)
  let P := fun p : ℝ => |p - 1 / 2| ≤ w
  let B := fun n => 1 + 2 * (Fintype.card (ThirdLabel n) : ℝ)
  have hB : ∀ n, 0 ≤ B n := by intro n; dsimp [B]; positivity
  have hbound : ∀ n p, P p → |G n p| ≤ B n := by
    intro n p hp
    have hp0 : 0 ≤ p := by change |p - 1 / 2| ≤ w at hp; linarith [(abs_le.mp hp).1]
    have hp1 : p ≤ 1 := by change |p - 1 / 2| ≤ w at hp; linarith [(abs_le.mp hp).2]
    exact third_error_uniform_bound n hp0 hp1
  obtain ⟨C, hC, hAll⟩ := uniformize_geometric_error G P B
    (by norm_num : (0 : ℝ) < 29 / 200) hB hbound N h
  exact ⟨w, C, hw, hwcap, hC, hAll⟩

theorem theoremT_fair :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun W => (signMatrixRect W).rank + 2 ≤ n) -
        ((24 * (n.choose 4 : ℝ) + 8 * n.choose 3) * ((1 : ℝ) / 4) ^ n +
          (480 * (n.choose 6 : ℝ) + 320 * n.choose 5) * ((3 : ℝ) / 16) ^ n +
          (3584 * (n.choose 8 : ℝ) + 2688 * n.choose 7 + 960 * n.choose 6) * ((5 : ℝ) / 32) ^ n)| ≤
            C * ((29 : ℝ) / 200) ^ n := by
  obtain ⟨w, C, hw, _, hC, h⟩ := theoremT
  refine ⟨C, hC, fun n => ?_⟩
  rw [← firstMoment_half, ← secondSquareFirstMoment_half, ← thirdSquareFirstMoment_half]
  exact h n (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)

theorem theoremT_kernel_dimension :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n))
          (fun W => 2 ≤ Module.finrank ℝ (LinearMap.ker (signMatrixRect W).mulVecLin)) -
          (FirstMoment n p + secondSquareFirstMoment p n + thirdSquareFirstMoment p n)| ≤ C * ((29 : ℝ) / 200) ^ n := by
  obtain ⟨w, C, hw, hwcap, hC, h⟩ := theoremT
  refine ⟨w, C, hw, hwcap, hC, ?_⟩
  intro n p hp
  have he := prob_congr (bernMat p (Fin n) (Fin n))
    (fun W => rank_defect_iff_kernel_dimension (d := 2) (signMatrixRect W))
  rw [← he]
  exact h n p hp

end
end NearFair

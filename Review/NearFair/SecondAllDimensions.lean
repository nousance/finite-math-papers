module

public import Review.NearFair.SecondMain
public import Review.NearFair.SecondUniformBound

@[expose] public section

/-! # Theorem S with the paper's all-dimension quantifiers -/

namespace NearFair
open Tikhomirov Matrix Finset
noncomputable section

/-- The complete second-scale corank-two theorem, uniform in the bias and
valid in every dimension. No analytic estimate is a hypothesis. -/
theorem theoremS :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n)) (fun W => (signMatrixRect W).rank + 2 ≤ n) -
          (FirstMoment n p + secondSquareFirstMoment p n)| ≤ C * ((9 : ℝ) / 50) ^ n := by
  obtain ⟨w, hw, hwcap, N, _, h⟩ := theoremS_eventual
  let G := fun n p => prob (bernMat p (Fin n) (Fin n))
    (fun W => (signMatrixRect W).rank + 2 ≤ n) - (FirstMoment n p + secondSquareFirstMoment p n)
  let P := fun p : ℝ => |p - 1 / 2| ≤ w
  let B := fun n => 1 + 2 * (Fintype.card (SecondLabel n) : ℝ)
  have hB : ∀ n, 0 ≤ B n := by intro n; dsimp [B]; positivity
  have hbound : ∀ n p, P p → |G n p| ≤ B n := by
    intro n p hp
    have hp0 : 0 ≤ p := by change |p - 1 / 2| ≤ w at hp; linarith [(abs_le.mp hp).1]
    have hp1 : p ≤ 1 := by change |p - 1 / 2| ≤ w at hp; linarith [(abs_le.mp hp).2]
    exact second_error_uniform_bound n hp0 hp1
  obtain ⟨C, hC, hAll⟩ := uniformize_geometric_error G P B
    (by norm_num : (0 : ℝ) < 9 / 50) hB hbound N h
  exact ⟨w, C, hw, hwcap, hC, hAll⟩

theorem theoremS_relative :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, 5 ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n)) (fun W => (signMatrixRect W).rank + 2 ≤ n) -
          (FirstMoment n p + secondSquareFirstMoment p n)| ≤
            C * ((24 : ℝ) / 25) ^ n * secondSquareFirstMoment p n := by
  obtain ⟨w, C, hw, hwcap, hC, h⟩ := theoremS
  refine ⟨w, C, hw, hwcap, hC, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hs := secondSquareFirstMoment_lower_base hn hp0 hp1
  have hs' : ((3 : ℝ) / 16) ^ n ≤ secondSquareFirstMoment p n := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 16) n]
  calc _ ≤ C * ((9 : ℝ) / 50) ^ n := h n p hp
       _ = C * ((24 : ℝ) / 25) ^ n * ((3 : ℝ) / 16) ^ n := by
         rw [show (9 : ℝ) / 50 = (24 / 25) * (3 / 16) by norm_num, mul_pow]
         ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hs' (by positivity)

theorem theoremS_fair :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun W => (signMatrixRect W).rank + 2 ≤ n) -
        ((24 * (n.choose 4 : ℝ) + 8 * n.choose 3) * ((1 : ℝ) / 4) ^ n +
          (480 * (n.choose 6 : ℝ) + 320 * n.choose 5) * ((3 : ℝ) / 16) ^ n)| ≤
            C * ((9 : ℝ) / 50) ^ n := by
  obtain ⟨w, C, hw, _, hC, h⟩ := theoremS
  refine ⟨C, hC, fun n => ?_⟩
  rw [← firstMoment_half, ← secondSquareFirstMoment_half]
  exact h n (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)

theorem theoremS_kernel_dimension :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n))
          (fun W => 2 ≤ Module.finrank ℝ (LinearMap.ker (signMatrixRect W).mulVecLin)) -
          (FirstMoment n p + secondSquareFirstMoment p n)| ≤ C * ((9 : ℝ) / 50) ^ n := by
  obtain ⟨w, C, hw, hwcap, hC, h⟩ := theoremS
  refine ⟨w, C, hw, hwcap, hC, ?_⟩
  intro n p hp
  have he := prob_congr (bernMat p (Fin n) (Fin n))
    (fun W => rank_defect_iff_kernel_dimension (d := 2) (signMatrixRect W))
  rw [← he]
  exact h n p hp

end
end NearFair

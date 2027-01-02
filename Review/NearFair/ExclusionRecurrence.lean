module

public import Review.NearFair.KernelFrames
public import Review.NearFair.CircuitExclusions

@[expose] public section

/-! # Kernel split under actual row and column circuit exclusions -/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

def CircuitFreeRankDefect (d : ℕ) (K : Finset ℕ) {m n : ℕ}
    (W : Fin m → Fin n → Bool) : Prop := RankDefectWith d (NoShortBoth K) W

theorem circuitFreeRankDefect_transpose_iff {n d : ℕ} (K : Finset ℕ) (W : Fin n → Fin n → Bool) :
    CircuitFreeRankDefect d K (fun j i => W i j) ↔ CircuitFreeRankDefect d K W := by
  have ht : signMatrixRect (fun j i => W i j) = (signMatrixRect W).transpose := rfl
  simp only [CircuitFreeRankDefect, RankDefectWith, ht, Matrix.rank_transpose, noShortBoth_transpose]

theorem prob_circuitFree_left_incompressible {n d : ℕ} (K : Finset ℕ) (p δ ν : ℝ) :
    prob (bernMat p (Fin n) (Fin n))
        (fun W => CircuitFreeRankDefect d K W ∧ HasIncompressibleKernel δ ν (fun j i => W i j)) =
      prob (bernMat p (Fin n) (Fin n))
        (fun W => CircuitFreeRankDefect d K W ∧ HasIncompressibleKernel δ ν W) := by
  have he : (fun W : Fin n → Fin n → Bool =>
      CircuitFreeRankDefect d K W ∧ HasIncompressibleKernel δ ν (fun j i => W i j)) =
    (fun W => CircuitFreeRankDefect d K (fun j i => W i j) ∧
      HasIncompressibleKernel δ ν (fun j i => W i j)) := by
    funext W
    exact propext (and_congr (circuitFreeRankDefect_transpose_iff K W).symm Iff.rfl)
  rw [he]
  exact Reduction.prob_bernMat_swap (ι := Fin n) (κ := Fin n) p
    (fun W => CircuitFreeRankDefect d K W ∧ HasIncompressibleKernel δ ν W)

theorem prob_circuitFree_kernel_split {n d : ℕ} (K : Finset ℕ) {p δ ν : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernMat p (Fin n) (Fin n)) (CircuitFreeRankDefect d K) ≤
      2 * prob (bernMat p (Fin n) (Fin n))
        (fun W => CircuitFreeRankDefect d K W ∧ HasIncompressibleKernel δ ν W) +
        prob (bernMat p (Fin n) (Fin n)) (HasBothCompressibleFrames d δ ν) := by
  let μ := bernMat p (Fin n) (Fin n)
  let E := CircuitFreeRankDefect d K (m := n) (n := n)
  let A := fun W => E W ∧ HasIncompressibleKernel δ ν W
  let B := fun W => E W ∧ HasIncompressibleKernel δ ν (fun j i => W i j)
  let C := HasBothCompressibleFrames d δ ν (n := n)
  have hlaw := isLaw_bernMat hp0 hp1 (Fin n) (Fin n)
  have hcover : ∀ W, E W → A W ∨ B W ∨ C W := by
    intro W hW
    rcases rank_defect_kernel_cases W hW.1 with hr | hl | hc
    · exact Or.inl ⟨hW, hr⟩
    · exact Or.inr (Or.inl ⟨hW, hl⟩)
    · exact Or.inr (Or.inr hc)
  have h0 := (prob_mono hlaw.nonneg hcover).trans (prob_or_le hlaw.nonneg A (fun W => B W ∨ C W))
  have h1 := prob_or_le hlaw.nonneg B C
  have h2 : prob μ B = prob μ A := prob_circuitFree_left_incompressible K p δ ν
  change prob μ E ≤ 2 * prob μ A + prob μ C
  change _ ≤ prob μ B + prob μ C at h1
  linarith

end

end NearFair

module

public import Review.NearFair.KernelFrames

@[expose] public section

/-!
# The full finite pairless recurrence

Both one-sided incompressible cases and the simultaneous compressible
case are events in the original Bernoulli square matrix. This identity of
models is the connection needed before inserting their numerical bounds.
-/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

theorem pairlessRankDefect_transpose_iff {n d : ℕ} (W : Fin n → Fin n → Bool) :
    PairlessRankDefect d (fun j i => W i j) ↔ PairlessRankDefect d W := by
  have ht : signMatrixRect (fun j i => W i j) = (signMatrixRect W).transpose := rfl
  simp only [PairlessRankDefect, NoProportionalCols, ht, Matrix.rank_transpose,
    Matrix.transpose_transpose]
  exact and_congr_right fun _ => and_comm

theorem prob_pairless_left_incompressible {n d : ℕ} (p δ ν : ℝ) :
    prob (bernMat p (Fin n) (Fin n))
        (fun W => PairlessRankDefect d W ∧ HasIncompressibleKernel δ ν (fun j i => W i j)) =
      prob (bernMat p (Fin n) (Fin n))
        (fun W => PairlessRankDefect d W ∧ HasIncompressibleKernel δ ν W) := by
  have he : (fun W : Fin n → Fin n → Bool =>
      PairlessRankDefect d W ∧ HasIncompressibleKernel δ ν (fun j i => W i j)) =
    (fun W => PairlessRankDefect d (fun j i => W i j) ∧
      HasIncompressibleKernel δ ν (fun j i => W i j)) := by
    funext W
    exact propext (and_congr (pairlessRankDefect_transpose_iff W).symm Iff.rfl)
  rw [he]
  exact Reduction.prob_bernMat_swap (ι := Fin n) (κ := Fin n) p
    (fun W => PairlessRankDefect d W ∧ HasIncompressibleKernel δ ν W)

theorem prob_pairless_kernel_split {n d : ℕ} {p δ ν : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernMat p (Fin n) (Fin n)) (PairlessRankDefect d) ≤
      2 * prob (bernMat p (Fin n) (Fin n))
        (fun W => PairlessRankDefect d W ∧ HasIncompressibleKernel δ ν W) +
        prob (bernMat p (Fin n) (Fin n)) (HasBothCompressibleFrames d δ ν) := by
  let μ := bernMat p (Fin n) (Fin n)
  let E := PairlessRankDefect d (m := n) (n := n)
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
  have h2 : prob μ B = prob μ A := prob_pairless_left_incompressible p δ ν
  change prob μ E ≤ 2 * prob μ A + prob μ C
  change _ ≤ prob μ B + prob μ C at h1
  linarith

theorem prob_pairless_recurrence {m d : ℕ} {p L δ ν b : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 1 ≤ L) (hb : 0 ≤ b) :
    prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (PairlessRankDefect (d + 1)) ≤
      2 * ((m : ℝ) + 1) *
        (prob (bernMat p (Fin m) (Fin (m + 1)))
          (Rectangular.BadThreshold p (-1 / 2) L δ ν b) +
          L * b ^ (m + 1) *
            prob (bernMat p (Fin m) (Fin (m + 1))) (PairlessRankDefect d)) +
        prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
          (HasBothCompressibleFrames (d + 1) δ ν) := by
  let μ := bernMat p (Fin (m + 1)) (Fin (m + 1))
  let E := PairlessRankDefect (d + 1) (m := m + 1) (n := m + 1)
  let A := fun W => E W ∧ HasIncompressibleKernel δ ν W
  let B := fun W => E W ∧ HasIncompressibleKernel δ ν (fun j i => W i j)
  let C := HasBothCompressibleFrames (d + 1) δ ν (n := m + 1)
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin (m + 1))
  have hcover : ∀ W, E W → A W ∨ B W ∨ C W := by
    intro W hW
    rcases rank_defect_kernel_cases W hW.1 with hr | hl | hc
    · exact Or.inl ⟨hW, hr⟩
    · exact Or.inr (Or.inl ⟨hW, hl⟩)
    · exact Or.inr (Or.inr hc)
  have h0 := (prob_mono hlaw.nonneg hcover).trans (prob_or_le hlaw.nonneg A (fun W => B W ∨ C W))
  have h1 := prob_or_le hlaw.nonneg B C
  have h2 : prob μ B = prob μ A := prob_pairless_left_incompressible p δ ν
  have h3 := prob_pairless_incomp_le_one_row (m := m) (n := m + 1) (d := d)
    (δ := δ) (ν := ν) hp0 hp1 hL hb
  change prob μ A ≤ _ at h3
  change prob μ E ≤ _
  change _ ≤ prob μ B + prob μ C at h1
  nlinarith

end

end NearFair

module

public import Review.NearFair.Main
public import Review.NearFair.Pairless.Fidelity

@[expose] public section

/-!
# Statement fidelity at the completed near-fair endpoints

`FirstMoment` is the displayed expression in the paper, without a label
definition. `TheoremNStatement` uses actual real matrix rank under the
finite Bernoulli product law. A second endpoint states corank using the
dimension of the actual linear-map kernel.
-/

namespace NearFair

open Tikhomirov Matrix Finset

noncomputable section

def FirstMoment (n : ℕ) (p : ℝ) : ℝ :=
  2 * (n.choose 3 : ℝ) * ((p ^ 3 + (1 - p) ^ 3) ^ n + 3 * (p * (1 - p)) ^ n) +
    6 * (n.choose 4 : ℝ) * ((p ^ 2 + (1 - p) ^ 2) ^ n + (2 * p * (1 - p)) ^ n) ^ 2

def TheoremNStatement : Prop :=
  ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ, 4 ≤ N ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
      |prob (bernMat p (Fin n) (Fin n))
        (fun W => (signMatrixRect W).rank + 2 ≤ n) - FirstMoment n p| ≤
          2 * ((49 : ℝ) / 50) ^ n * FirstMoment n p

theorem firstMoment_eq_labels (n : ℕ) (p : ℝ) :
    FirstMoment n p = copy2SquareFirstMoment p n := (copy2SquareFirstMoment_eq p n).symm

theorem theoremN_explicit : TheoremNStatement := by
  unfold TheoremNStatement
  simp_rw [firstMoment_eq_labels]
  exact theoremN

theorem rank_defect_iff_kernel_dimension {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.rank + d ≤ n ↔ d ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  simp only [finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at h
  omega

theorem theoremN_kernel_dimension :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ, 4 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n))
          (fun W => 2 ≤ Module.finrank ℝ (LinearMap.ker (signMatrixRect W).mulVecLin)) -
            FirstMoment n p| ≤ 2 * ((49 : ℝ) / 50) ^ n * FirstMoment n p := by
  obtain ⟨w, hw, hwcap, N, hN, h⟩ := theoremN_explicit
  refine ⟨w, hw, hwcap, N, hN, ?_⟩
  intro n hn p hp
  have he := prob_congr (bernMat p (Fin n) (Fin n))
    (fun W => rank_defect_iff_kernel_dimension (d := 2) (signMatrixRect W))
  rw [← he]
  exact h n hn p hp

end

end NearFair

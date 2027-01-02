module

public import Review.NearFair.FairBitsProbability
public import Review.NearFair.Fidelity
public import Review.NearFair.SecondAllDimensions
public import Review.NearFair.ThirdAllDimensions

@[expose] public section

/-! # Fair zero-one consequences in the real probability model

The exact border identity holds for every corank and every dimension. The
three displayed consequences specialize the completed sign theorems at
dimension `n + 1`, including their actual exponential remainder bounds.
-/

namespace NearFair
open Tikhomirov Matrix Finset
noncomputable section

theorem fair_bit_kernel_probability_eq_sign_succ (k n : ℕ) :
    prob (bernMat (1 / 2) (Fin n) (Fin n))
      (fun W => k ≤ Module.finrank ℝ (LinearMap.ker (realBitMatrix W).mulVecLin)) =
        prob (bernMat (1 / 2) (Fin (n + 1)) (Fin (n + 1)))
          (fun W => k ≤ Module.finrank ℝ (LinearMap.ker (signMatrixRect W).mulVecLin)) := by
  calc _ = prob (bernMat (1 / 2) (Fin n) (Fin n))
        (fun W => (realBitMatrix W).rank + k ≤ n) :=
      prob_congr _ (fun W => (rank_defect_iff_kernel_dimension (d := k) (realBitMatrix W)).symm)
    _ = prob (bernMat (1 / 2) (Fin (n + 1)) (Fin (n + 1)))
        (fun W => (signMatrixRect W).rank + k ≤ n + 1) :=
      fair_bit_probability_eq_sign_succ k n
    _ = _ := prob_congr _ (fun W => rank_defect_iff_kernel_dimension (d := k) (signMatrixRect W))

theorem theoremN_fair_bits :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      |prob (bernMat (1 / 2) (Fin n) (Fin n))
          (fun W => (realBitMatrix W).rank + 2 ≤ n) -
        (24 * ((n + 1).choose 4 : ℝ) + 8 * (n + 1).choose 3) * ((1 : ℝ) / 4) ^ (n + 1)| ≤
          2 * ((49 : ℝ) / 50) ^ (n + 1) *
            ((24 * ((n + 1).choose 4 : ℝ) + 8 * (n + 1).choose 3) * ((1 : ℝ) / 4) ^ (n + 1)) := by
  obtain ⟨w, hw, _, N, hN, h⟩ := theoremN_explicit
  refine ⟨N, hN, ?_⟩
  intro n hn
  rw [fair_bit_probability_eq_sign_succ, ← firstMoment_half]
  exact h (n + 1) (by omega) (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)

theorem theoremS_fair_bits :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |prob (bernMat (1 / 2) (Fin n) (Fin n))
          (fun W => (realBitMatrix W).rank + 2 ≤ n) -
        ((24 * ((n + 1).choose 4 : ℝ) + 8 * (n + 1).choose 3) * ((1 : ℝ) / 4) ^ (n + 1) +
          (480 * ((n + 1).choose 6 : ℝ) + 320 * (n + 1).choose 5) * ((3 : ℝ) / 16) ^ (n + 1))| ≤
            C * ((9 : ℝ) / 50) ^ (n + 1) := by
  obtain ⟨C, hC, h⟩ := theoremS_fair
  refine ⟨C, hC, fun n => ?_⟩
  rw [fair_bit_probability_eq_sign_succ]
  exact h (n + 1)

theorem theoremT_fair_bits :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |prob (bernMat (1 / 2) (Fin n) (Fin n))
          (fun W => (realBitMatrix W).rank + 2 ≤ n) -
        ((24 * ((n + 1).choose 4 : ℝ) + 8 * (n + 1).choose 3) * ((1 : ℝ) / 4) ^ (n + 1) +
          (480 * ((n + 1).choose 6 : ℝ) + 320 * (n + 1).choose 5) * ((3 : ℝ) / 16) ^ (n + 1) +
          (3584 * ((n + 1).choose 8 : ℝ) + 2688 * (n + 1).choose 7 + 960 * (n + 1).choose 6) *
            ((5 : ℝ) / 32) ^ (n + 1))| ≤ C * ((29 : ℝ) / 200) ^ (n + 1) := by
  obtain ⟨C, hC, h⟩ := theoremT_fair
  refine ⟨C, hC, fun n => ?_⟩
  rw [fair_bit_probability_eq_sign_succ]
  exact h (n + 1)

#print axioms fair_bit_kernel_probability_eq_sign_succ
#print axioms theoremN_fair_bits
#print axioms theoremS_fair_bits
#print axioms theoremT_fair_bits

end
end NearFair

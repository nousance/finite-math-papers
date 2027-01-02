module

public import Review.NearFair.General.LeadingFidelity
public import Review.NearFair.General.LeadingAllN
public import Review.NearFair.General.SecondMain
public import Review.NearFair.General.ThirdMain
public import Review.NearFair.FairBits

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
noncomputable section

/-- Every fixed-corank leading theorem transfers through the proved real-rank border identity. -/
theorem theoremN_all_k_fair_bits {k : ℕ} (hk : 2 ≤ k) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, k ≤ n →
        |prob (bernMat (1 / 2) (Fin n) (Fin n))
            (fun W => (realBitMatrix W).rank + k ≤ n) -
          copyLevelSquareFirstMoment (1 / 2) (n + 1) k| ≤
          C * ρ ^ (n + 1) * copyLevelSquareFirstMoment (1 / 2) (n + 1) k := by
  obtain ⟨w, C, ρ, hw, _, hC, hρ, hρ1, hN⟩ := theoremN_all_k_all_dimensions hk
  refine ⟨C, ρ, hC, hρ, hρ1, ?_⟩
  intro n hn
  rw [fair_bit_probability_eq_sign_succ]
  exact hN (n + 1) (by omega) (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)

/-- The completed second scale for fair zero-one matrices, for every fixed corank. -/
theorem theoremS_all_k_fair_bits {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, k + 2 ≤ n →
      |prob (bernMat (1 / 2) (Fin n) (Fin n))
          (fun W => (realBitMatrix W).rank + k ≤ n) -
        (copyLevelSquareFirstMoment (1 / 2) (n + 1) k +
          higherSecondSquareFirstMoment (1 / 2) (n + 1) k)| ≤
        C * (49 / 50 : ℝ) ^ (n + 1) * higherSecondSquareFirstMoment (1 / 2) (n + 1) k := by
  obtain ⟨w, C, hw, _, hC, hN⟩ := theoremS_all_k hk
  refine ⟨C, hC, ?_⟩
  intro n hn
  rw [fair_bit_probability_eq_sign_succ]
  exact hN (n + 1) (by omega) (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)

#print axioms theoremN_all_k_fair_bits
#print axioms theoremS_all_k_fair_bits

/-- The completed third scale for fair zero-one matrices, for every fixed corank. -/
theorem theoremT_all_k_fair_bits {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, k + 3 ≤ n →
      |prob (bernMat (1 / 2) (Fin n) (Fin n))
          (fun W => (realBitMatrix W).rank + k ≤ n) -
        (copyLevelSquareFirstMoment (1 / 2) (n + 1) k +
          higherSecondSquareFirstMoment (1 / 2) (n + 1) k +
          higherThirdSquareFirstMoment (1 / 2) (n + 1) k)| ≤
        C * (612 / 625 : ℝ) ^ (n + 1) * higherThirdSquareFirstMoment (1 / 2) (n + 1) k := by
  obtain ⟨w, C, hw, _, hC, hN⟩ := theoremT_all_k hk
  refine ⟨C, hC, ?_⟩
  intro n hn
  rw [fair_bit_probability_eq_sign_succ]
  exact hN (n + 1) (by omega) (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)

#print axioms theoremT_all_k_fair_bits

/-- The leading fair-bit theorem includes every dimension, including empty events. -/
theorem theoremN_all_n_fair_bits {k : ℕ} (hk : 2 ≤ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
      |prob (bernMat (1 / 2) (Fin n) (Fin n))
          (fun W => (realBitMatrix W).rank + k ≤ n) -
        copyLevelSquareFirstMoment (1 / 2) (n + 1) k| ≤
        C * Real.exp (-c * ((n + 1 : ℕ) : ℝ)) * copyLevelSquareFirstMoment (1 / 2) (n + 1) k := by
  obtain ⟨w, C, c, hw, _, hC, hc, hN⟩ := theoremN_all_n_exponential hk
  refine ⟨C, c, hC, hc, ?_⟩
  intro n
  have h := hN (n + 1) (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)
  rw [← R_eq_corank_probability] at h
  rw [fair_bit_probability_eq_sign_succ]
  exact h

#print axioms theoremN_all_n_fair_bits

end
end NearFair.General

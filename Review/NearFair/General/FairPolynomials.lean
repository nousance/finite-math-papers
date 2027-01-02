module

public import Review.NearFair.General.LeadingAllN
public import Review.NearFair.General.ScalePolynomialFidelity
public import Review.NearFair.General.ThirdMain
public import Review.NearFair.General.FairBits

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
noncomputable section

def fairLeadingPolynomial (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 1) * (UniformCorank.mainCount k n : ℝ) * (1 / 2 : ℝ) ^ (k * n)

def fairSecondPolynomial (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 3) * (UniformCorank.mainCount (k - 1) n : ℝ) *
    (n - (k - 1)).choose 4 * ((3 / 4 : ℝ) * (1 / 2) ^ k) ^ n

def fairThirdPolynomial (n k : ℕ) : ℝ :=
  ((2 : ℝ) ^ (k + 5) * (extendedMainCount (k - 1) n : ℝ) *
      (n - (k - 1)).choose 6 +
    15 * (2 : ℝ) ^ (k + 4) * (extendedMainCount (k - 2) n : ℝ) *
      (n - (k - 2)).choose 6) * ((5 / 8 : ℝ) * (1 / 2) ^ k) ^ n

theorem leadingMoment_eq_fairPolynomial {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    copyLevelSquareFirstMoment (1 / 2) n k = fairLeadingPolynomial n k :=
  copyLevelSquareFirstMoment_half_mainCount (by omega) n

theorem secondMoment_eq_fairPolynomial {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    higherSecondSquareFirstMoment (1 / 2) n k = fairSecondPolynomial n k :=
  higherSecondSquareFirstMoment_half_mainCount hk n

theorem thirdMoment_eq_fairPolynomial {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    higherThirdSquareFirstMoment (1 / 2) n k = fairThirdPolynomial n k :=
  higherThirdSquareFirstMoment_half_extendedMainCount hk n

/-- The explicit associated-Stirling leading polynomial for the actual fair-sign probability. -/
theorem theoremN_all_k_fair_polynomial {k : ℕ} (hk : 2 ≤ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
      |prob (bernMat (1 / 2) (Fin n) (Fin n))
          (fun W => k ≤ n - (signMatrixRect W).rank) - fairLeadingPolynomial n k| ≤
        C * Real.exp (-c * (n : ℝ)) * fairLeadingPolynomial n k := by
  obtain ⟨w, C, c, hw, _, hC, hc, hN⟩ := theoremN_all_n_exponential hk
  refine ⟨C, c, hC, hc, ?_⟩
  intro n
  simpa only [leadingMoment_eq_fairPolynomial hk] using
    hN n (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)

/-- The first two explicit fair-sign polynomials, including a strict smaller remainder. -/
theorem theoremS_all_k_fair_polynomial {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |prob (bernMat (1 / 2) (Fin n) (Fin n))
          (fun W => k ≤ n - (signMatrixRect W).rank) -
        (fairLeadingPolynomial n k + fairSecondPolynomial n k)| ≤
        C * ((147 / 200 : ℝ) * (1 / 2) ^ k) ^ n := by
  obtain ⟨w, C, hw, _, hC, hN⟩ := theoremS_all_k_absolute hk
  refine ⟨C, hC, ?_⟩
  intro n
  have h := hN n (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)
  rw [R_eq_corank_probability, leadingMoment_eq_fairPolynomial hk,
    secondMoment_eq_fairPolynomial hk] at h
  exact h

/-- All three explicit fair-sign polynomials, for every fixed corank and every dimension. -/
theorem theoremT_all_k_fair_polynomial {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |prob (bernMat (1 / 2) (Fin n) (Fin n))
          (fun W => k ≤ n - (signMatrixRect W).rank) -
        (fairLeadingPolynomial n k + fairSecondPolynomial n k + fairThirdPolynomial n k)| ≤
        C * ((153 / 250 : ℝ) * (1 / 2) ^ k) ^ n := by
  obtain ⟨w, C, hw, _, hC, hN⟩ := theoremT_all_k_absolute hk
  refine ⟨C, hC, ?_⟩
  intro n
  have h := hN n (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)
  rw [R_eq_corank_probability, leadingMoment_eq_fairPolynomial hk,
    secondMoment_eq_fairPolynomial hk, thirdMoment_eq_fairPolynomial hk] at h
  exact h

/-- The same three explicit polynomials for actual fair-bit matrices via the exact border identity. -/
theorem theoremT_all_k_fair_bit_polynomial {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |prob (bernMat (1 / 2) (Fin n) (Fin n))
          (fun W => (realBitMatrix W).rank + k ≤ n) -
        (fairLeadingPolynomial (n + 1) k + fairSecondPolynomial (n + 1) k +
          fairThirdPolynomial (n + 1) k)| ≤
        C * ((153 / 250 : ℝ) * (1 / 2) ^ k) ^ (n + 1) := by
  obtain ⟨C, hC, hN⟩ := theoremT_all_k_fair_polynomial hk
  refine ⟨C, hC, ?_⟩
  intro n
  have h := hN (n + 1)
  rw [← R_eq_corank_probability] at h
  rw [fair_bit_probability_eq_sign_succ]
  exact h

#print axioms theoremN_all_k_fair_polynomial
#print axioms theoremS_all_k_fair_polynomial
#print axioms theoremT_all_k_fair_polynomial
#print axioms theoremT_all_k_fair_bit_polynomial

end
end NearFair.General

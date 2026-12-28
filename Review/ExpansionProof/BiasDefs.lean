module

public import Review.ExpansionProof.ExpansionDefs

@[expose] public section

/-! # One-zero gain and conditional sign correlations in §18 -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Core
open scoped Classical

variable {m : ℕ}

/-- The bit at i is ignored, so both choices are counted. -/
def forcedZero (V : Space m) (i : Fin m) : Finset (Fin m → Bool) :=
  univ.filter fun y => Function.update (signs y) i 0 ∈ V

@[simp] theorem mem_forcedZero {V : Space m} {i : Fin m} {y : Fin m → Bool} :
    y ∈ forcedZero V i ↔ Function.update (signs y) i 0 ∈ V := by
  simp [forcedZero]

/-- Fair probability of acceptance with one specified coordinate set to zero. -/
def zeroFair (V : Space m) (i : Fin m) : ℝ :=
  ((forcedZero V i).card : ℝ) / 2^m

def gain (V : Space m) : ℝ :=
  ∑ i ∈ active V, zeroFair V i / fair V

theorem gain_eq_card (V : Space m) :
    gain V = ∑ i ∈ active V, ((forcedZero V i).card : ℝ) / (accepted V).card := by
  unfold gain zeroFair fair
  exact sum_congr rfl fun _ _ => div_div_div_cancel_right₀ (by positivity : (2 : ℝ)^m ≠ 0) _ _

theorem gain_eq_zero {V : Space m} (h : ∀ i ∈ active V, forcedZero V i = ∅) :
    gain V = 0 := by
  rw [gain_eq_card]
  exact sum_eq_zero fun i hi => by simp [h i hi]

theorem gain_eq_single {V : Space m} {i : Fin m} (hi : i ∈ active V)
    (h : ∀ j ∈ active V, j ≠ i → forcedZero V j = ∅) :
    gain V = ((forcedZero V i).card : ℝ) / (accepted V).card := by
  rw [gain_eq_card]
  exact sum_eq_single_of_mem i hi fun j hj hji => by simp [h j hj hji]

/-- Four times the sum of the conditional pair correlations, with the
actual orientation retained for each accepted sign vector. -/
def sigma (V : Space m) : ℝ :=
  4 * (∑ y ∈ accepted V, ∑ i ∈ active V, ∑ j ∈ active V with i < j,
    signs y i * signs y j) / (accepted V).card

theorem sigma_eq_sum (V : Space m) :
    sigma V = 4 * ∑ i ∈ active V, ∑ j ∈ active V with i < j,
      (∑ y ∈ accepted V, signs y i * signs y j) / (accepted V).card := by
  rw [sigma, mul_div_assoc, sum_comm]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, sum_div]

end FiniteMath.Boundary.Expansion
end

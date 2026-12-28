module

public import Review.LostGaussProof.Points
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Points at which no nonzero nonnegative polynomial vanishes
-/

noncomputable section
namespace FiniteMath.Verification.LostRandomGauss

/-- For M ≥ 0 and a nonempty open set U there are an open set Ω in U and a set Y of
(M+r choose r) points of Ω such that the only polynomial of degree at most 2M+1 that is
nonnegative on Ω and zero on Y is 0. -/
theorem gauss {r : ℕ} (M : ℕ) {U : Set (Fin r → ℝ)} (hU : IsOpen U) (ne : U.Nonempty) :
    ∃ Ω ⊆ U, IsOpen Ω ∧ ∃ Y : Finset (Fin r → ℝ), Y.card = (M+r).choose r ∧
      (Y : Set (Fin r → ℝ)) ⊆ Ω ∧ ∀ f : MvPolynomial (Fin r) ℝ, f.totalDegree ≤ 2*M+1 →
        (∀ z ∈ Ω, 0 ≤ MvPolynomial.eval z f) → (∀ z ∈ Y, MvPolynomial.eval z f = 0) → f = 0 :=
  LostGauss.gauss M hU ne

end FiniteMath.Verification.LostRandomGauss

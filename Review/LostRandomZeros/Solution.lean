module

public import Review.LostNearProof.Zeros
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Group.Even

@[expose] public section

/-!
# A nonnegative polynomial with many zeros in a given open set
-/

noncomputable section
open Finset
namespace FiniteMath.Verification.LostRandomZeros

/-- The set X(n) of the vectors q of nonnegative integers with
q₁ + ... + q_r + max q_i ≤ n - 1. -/
def X (r n : ℕ) : Set (Fin r → ℕ) := {q | ∑ i, q i + univ.sup q + 1 ≤ n}

/-- The second derivative of f at x is positive definite. -/
def definite {r : ℕ} (f : MvPolynomial (Fin r) ℝ) (x : Fin r → ℝ) : Prop :=
  ∀ v : Fin r → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * v j *
    MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))

/-- For even n ≥ 2 and a nonempty open set U some polynomial f of degree at most n is zero at
exactly |X(n)| points, all of them in U, and positive elsewhere. Its second derivative at the zeros
is positive definite, and the values and first derivatives at the zeros can be prescribed freely
by polynomials of degree at most n. -/
theorem many_zeros {r n : ℕ} (hn : 2 ≤ n) (even : Even n) {U : Set (Fin r → ℝ)} (hU : IsOpen U)
    (ne : U.Nonempty) : ∃ f : MvPolynomial (Fin r) ℝ, f.totalDegree ≤ n ∧
      ∃ Z : Finset (Fin r → ℝ), Z.card = Nat.card (X r n) ∧ (Z : Set (Fin r → ℝ)) ⊆ U ∧
      (∀ z ∈ Z, MvPolynomial.eval z f = 0) ∧ (∀ z, z ∉ Z → 0 < MvPolynomial.eval z f) ∧
      (∀ z ∈ Z, definite f z) ∧
      ∀ (a : (Fin r → ℝ) → ℝ) (d : (Fin r → ℝ) → Fin r → ℝ), ∃ Q : MvPolynomial (Fin r) ℝ,
        Q.totalDegree ≤ n ∧ ∀ z ∈ Z, MvPolynomial.eval z Q = a z ∧
          ∀ i, MvPolynomial.eval z (MvPolynomial.pderiv i Q) = d z i :=
  LostRandom.many_zeros hn even hU ne

end FiniteMath.Verification.LostRandomZeros

module

public import Review.LostRandomProof.Grid
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Double points on a grid impose independent conditions
-/

noncomputable section
open Finset
namespace FiniteMath.Verification.LostRandomGrid

/-- The set X(n) of the vectors q of nonnegative integers with
q₁ + ... + q_r + max q_i ≤ n - 1. -/
def X (r n : ℕ) : Set (Fin r → ℕ) := {q | ∑ i, q i + univ.sup q + 1 ≤ n}

/-- For increasing sequences α i the values and all first derivatives at the points
(α₁(q₁), ..., α_r(q_r)) with q in X(n) can be prescribed freely by real polynomials of degree
at most n: a q is the value and d q i the derivative in direction i. -/
theorem grid {r : ℕ} (α : Fin r → ℕ → ℝ) (hα : ∀ i, StrictMono (α i)) (n : ℕ)
    (a : (Fin r → ℕ) → ℝ) (d : (Fin r → ℕ) → Fin r → ℝ) :
    ∃ f : MvPolynomial (Fin r) ℝ, f.totalDegree ≤ n ∧ ∀ q ∈ X r n,
      MvPolynomial.eval (fun i => α i (q i)) f = a q ∧
      ∀ i, MvPolynomial.eval (fun i => α i (q i)) (MvPolynomial.pderiv i f) = d q i :=
  LostRandom.grid α hα n a d

end FiniteMath.Verification.LostRandomGrid

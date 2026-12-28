module

public import Review.LostFoldProof.Count
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# A polynomial map that folds many orbits of a finite linear group onto each point
-/

noncomputable section
namespace FiniteMath.Verification.LostRandomFolding

variable {r : ℕ}

/-- The polynomial takes the same value at x and at g x, for all g in G. -/
def isInvariant (G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))) (P : MvPolynomial (Fin r) ℝ) : Prop :=
  ∀ g ∈ G, ∀ x, MvPolynomial.eval (g x) P = MvPolynomial.eval x P

/-- Let G be a finite linear group with k elements and Ω a set with 0 in its interior. There are
G-invariant real polynomials F₁, ..., F_r of degree k whose leading forms have only the common
complex zero 0, and a nonempty open set U, such that for all y in U the system F(x) = y has exactly
k^r complex solutions x. All of them are real interior points of Ω, and no element of G except 1
fixes any of them. -/
theorem folding {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} [Finite G] (hr : 1 ≤ r)
    {Ω : Set (Fin r → ℝ)} (h0 : (0 : Fin r → ℝ) ∈ interior Ω) :
    ∃ F : Fin r → MvPolynomial (Fin r) ℝ, (∀ i, isInvariant G (F i)) ∧
      (∀ i, (F i).totalDegree = Nat.card G) ∧
      (∀ x : Fin r → ℂ, (∀ i, MvPolynomial.eval₂ Complex.ofRealHom x
        (MvPolynomial.homogeneousComponent (Nat.card G) (F i)) = 0) → x = 0) ∧
      ∃ U : Set (Fin r → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U,
        {x : Fin r → ℂ | ∀ i, MvPolynomial.eval₂ Complex.ofRealHom x (F i) = (y i : ℂ)}.ncard = Nat.card G ^ r ∧
        ∀ x : Fin r → ℂ, (∀ i, MvPolynomial.eval₂ Complex.ofRealHom x (F i) = (y i : ℂ)) →
          ∃ z : Fin r → ℝ, (∀ i, x i = z i) ∧ z ∈ interior Ω ∧ ∀ g ∈ G, g z = z → g = 1 :=
  LostFold.folding hr h0

end FiniteMath.Verification.LostRandomFolding

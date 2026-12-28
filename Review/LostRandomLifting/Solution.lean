module

public import Review.LostBothProof.Everywhere
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Composition with the folding map and summation over its fibres

One polynomial map F that folds orbits of a finite linear group, together with the three ways in
which it moves polynomials.
-/

noncomputable section
namespace FiniteMath.Verification.LostRandomLifting

variable {r : ℕ}

/-- The polynomial takes the same value at x and at g x, for all g in G. -/
def isInvariant (G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))) (P : MvPolynomial (Fin r) ℝ) : Prop :=
  ∀ g ∈ G, ∀ x, MvPolynomial.eval (g x) P = MvPolynomial.eval x P

/-- The ideal of the system F(x) = y in the complex polynomials. -/
def system (F : Fin r → MvPolynomial (Fin r) ℝ) (y : Fin r → ℂ) : Ideal (MvPolynomial (Fin r) ℂ) :=
  Ideal.span (Set.range fun i => MvPolynomial.map Complex.ofRealHom (F i) - MvPolynomial.C (y i))

/-- The multiplicity of the solution x of F(x) = y: the complex dimension of the part of the
quotient ring by the ideal of the system that consists of the elements killed by a power of
X i - x i for every i. This part is the local ring of the system at x. -/
def multiplicity (F : Fin r → MvPolynomial (Fin r) ℝ) (y x : Fin r → ℂ) : ℕ :=
  Module.finrank ℂ (⨅ i, Module.End.maxGenEigenspace (LinearMap.mulLeft ℂ
    (Ideal.Quotient.mk (system F y) (MvPolynomial.X i))) (x i) :
      Submodule ℂ (MvPolynomial (Fin r) ℂ ⧸ system F y))

/-- Let G be a finite linear group with k elements and Ω a set with 0 in its interior. There are
G-invariant real polynomials F₁, ..., F_r of degree k whose leading forms have only the common
complex zero 0, and a nonempty open set U, such that for all y in U the system F(x) = y has exactly
k^r complex solutions x, all of them real interior points of Ω that no element of G except 1 fixes.
Moreover:
(1) Some k^r polynomials b j of degree at most r(k-1) are such that every polynomial f is a sum
of products b j · a j(F) with exactly one choice of the polynomials a j.
(2) For f of degree at most n there is a polynomial T with k · deg T ≤ n whose value at every
complex y is the sum of f over the complex solutions of F(x) = y with multiplicity. There is also
one whose value at every y in U is the sum of f over the different real solutions.
(3) Let Y be a finite subset of U, and Z a set of points above Y with at most one point in each
orbit. If the values and first derivatives at Y can be prescribed freely by polynomials of degree
at most n, then those at Z can be prescribed freely by invariant polynomials of degree at most
kn + r(k-1). The same holds for values alone. -/
theorem lifting {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} [Finite G] (hr : 1 ≤ r)
    {Ω : Set (Fin r → ℝ)} (h0 : (0 : Fin r → ℝ) ∈ interior Ω) :
    ∃ F : Fin r → MvPolynomial (Fin r) ℝ, (∀ i, isInvariant G (F i)) ∧
      (∀ i, (F i).totalDegree = Nat.card G) ∧
      (∀ x : Fin r → ℂ, (∀ i, MvPolynomial.eval₂ Complex.ofRealHom x
        (MvPolynomial.homogeneousComponent (Nat.card G) (F i)) = 0) → x = 0) ∧
      ∃ U : Set (Fin r → ℝ), IsOpen U ∧ U.Nonempty ∧ (∀ y ∈ U,
        {x : Fin r → ℂ | ∀ i, MvPolynomial.eval₂ Complex.ofRealHom x (F i) = (y i : ℂ)}.ncard = Nat.card G ^ r ∧
        ∀ x : Fin r → ℂ, (∀ i, MvPolynomial.eval₂ Complex.ofRealHom x (F i) = (y i : ℂ)) →
          ∃ z : Fin r → ℝ, (∀ i, x i = z i) ∧ z ∈ interior Ω ∧ ∀ g ∈ G, g z = z → g = 1) ∧
      (∃ b : Fin (Nat.card G ^ r) → MvPolynomial (Fin r) ℝ,
        (∀ j, (b j).totalDegree ≤ r * (Nat.card G - 1)) ∧
        ∀ f, ∃! a : Fin (Nat.card G ^ r) → MvPolynomial (Fin r) ℝ,
          f = ∑ j, b j * MvPolynomial.aeval F (a j)) ∧
      (∀ (n : ℕ) (f : MvPolynomial (Fin r) ℝ), f.totalDegree ≤ n →
        ∃ T : MvPolynomial (Fin r) ℝ, Nat.card G * T.totalDegree ≤ n ∧ ∀ y : Fin r → ℂ,
          MvPolynomial.eval₂ Complex.ofRealHom y T =
            ∑ᶠ x ∈ {x : Fin r → ℂ | ∀ i, MvPolynomial.eval₂ Complex.ofRealHom x (F i) = y i},
              (multiplicity F y x : ℂ) * MvPolynomial.eval₂ Complex.ofRealHom x f) ∧
      (∀ (n : ℕ) (f : MvPolynomial (Fin r) ℝ), f.totalDegree ≤ n →
        ∃ T : MvPolynomial (Fin r) ℝ, Nat.card G * T.totalDegree ≤ n ∧ ∀ y ∈ U,
          MvPolynomial.eval y T =
            ∑ᶠ x ∈ {x : Fin r → ℝ | ∀ i, MvPolynomial.eval x (F i) = y i}, MvPolynomial.eval x f) ∧
      ∀ (Y Z : Finset (Fin r → ℝ)) (n : ℕ), (Y : Set (Fin r → ℝ)) ⊆ U →
        (∀ z ∈ Z, (fun i => MvPolynomial.eval z (F i)) ∈ Y) →
        (∀ z ∈ Z, ∀ z' ∈ Z, ∀ g ∈ G, g z = z' → z = z') →
        ((∀ (a : (Fin r → ℝ) → ℝ) (d : (Fin r → ℝ) → Fin r → ℝ), ∃ Q : MvPolynomial (Fin r) ℝ,
            Q.totalDegree ≤ n ∧ ∀ y ∈ Y, MvPolynomial.eval y Q = a y ∧
              ∀ i, MvPolynomial.eval y (MvPolynomial.pderiv i Q) = d y i) →
          ∀ (a : (Fin r → ℝ) → ℝ) (d : (Fin r → ℝ) → Fin r → ℝ), ∃ Q : MvPolynomial (Fin r) ℝ,
            Q.totalDegree ≤ Nat.card G * n + r * (Nat.card G - 1) ∧ isInvariant G Q ∧
              ∀ z ∈ Z, MvPolynomial.eval z Q = a z ∧
                ∀ i, MvPolynomial.eval z (MvPolynomial.pderiv i Q) = d z i) ∧
        ((∀ a : (Fin r → ℝ) → ℝ, ∃ Q : MvPolynomial (Fin r) ℝ,
            Q.totalDegree ≤ n ∧ ∀ y ∈ Y, MvPolynomial.eval y Q = a y) →
          ∀ a : (Fin r → ℝ) → ℝ, ∃ Q : MvPolynomial (Fin r) ℝ,
            Q.totalDegree ≤ Nat.card G * n + r * (Nat.card G - 1) ∧ isInvariant G Q ∧
              ∀ z ∈ Z, MvPolynomial.eval z Q = a z) :=
  LostFold.lifting_all hr h0

end FiniteMath.Verification.LostRandomLifting

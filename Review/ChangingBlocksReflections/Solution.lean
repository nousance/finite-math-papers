module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Review.BlocksMirrorProof.Main

@[expose] public section

/-!
# Group sizes when each report loses one of several reflections

K is a compact set of points of ℝ^d with 0 in its interior. A law is a Borel probability
measure on K, and a mixture is a law on finitely many points. Each a in a nonempty set S of
nonzero vectors gives the reflection in the hyperplane through 0 orthogonal to a, and these
reflections generate the group W. A report of size n gives, for each of these reflections,
exactly the integrals of the polynomials of degree at most n that the reflection leaves
unchanged.
-/

noncomputable section
open MeasureTheory
namespace FiniteMath.Verification.ChangingBlocksReflections

variable {d : ℕ}

/-- The reflection in the hyperplane through 0 that is orthogonal to a. -/
def mirror (a : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (ℝ ∙ a)ᗮ.reflection

/-- The value of a polynomial at a point. -/
def value (P : MvPolynomial (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (fun i => y i) P

/-- The two laws have the same reports of size n. -/
def sameReports (S : Set (EuclideanSpace ℝ (Fin d))) {K : Set (EuclideanSpace ℝ (Fin d))}
    (n : ℕ) (μ ν : Measure K) : Prop :=
  ∀ a ∈ S, ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n →
    (∀ y, value P (mirror a y) = value P y) → ∫ p : K, value P p ∂μ = ∫ p : K, value P p ∂ν

/-- The law is a mixture of at most h points. -/
def atMost {K : Set (EuclideanSpace ℝ (Fin d))} (h : ℕ) (μ : Measure K) : Prop :=
  ∃ s : Finset K, s.card ≤ h ∧ ∀ᵐ p ∂μ, p ∈ s

/-- Reports of size n tell any two different mixtures of at most h points of K apart. -/
def tellMixtures (S K : Set (EuclideanSpace ℝ (Fin d))) (n h : ℕ) : Prop :=
  ∀ μ ν : Measure K, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    atMost h μ → atMost h ν → sameReports S n μ ν → μ = ν

/-- Reports of size n tell every mixture of at most h points of K apart from every other
law on K. -/
def tellLaws (S K : Set (EuclideanSpace ℝ (Fin d))) (n h : ℕ) : Prop :=
  ∀ μ ν : Measure K, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    atMost h μ → sameReports S n μ ν → μ = ν

/-- Let W be infinite, or finite with more than 2h elements. Then size 2h-1 is needed and
enough for two mixtures, and size 2h against every other law. -/
theorem sizes (S : Set (EuclideanSpace ℝ (Fin d))) (nonempty : S.Nonempty)
    (h0 : ∀ a ∈ S, a ≠ 0) (K : Set (EuclideanSpace ℝ (Fin d))) (compact : IsCompact K)
    (inner : 0 ∈ interior K)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hW : W = Subgroup.closure (mirror '' S)) (h : ℕ) (hh : 0 < h)
    (big : Infinite W ∨ Finite W ∧ 2 * h < Nat.card W) (n : ℕ) :
    (tellMixtures S K n h ↔ 2 * h - 1 ≤ n) ∧ (tellLaws S K n h ↔ 2 * h ≤ n) := by
  exact ChangingBlocks.Mirrors.sizes S nonempty h0 K compact inner W hW h hh big n

/-- If W is finite, there are two different mixtures with half as many points as W has
elements, with equal weights, that have the same reports for every n. -/
theorem invisible (S : Set (EuclideanSpace ℝ (Fin d))) (nonempty : S.Nonempty)
    (h0 : ∀ a ∈ S, a ≠ 0) (K : Set (EuclideanSpace ℝ (Fin d))) (compact : IsCompact K)
    (inner : 0 ∈ interior K)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hW : W = Subgroup.closure (mirror '' S)) (fin : Finite W) :
    ∃ s t : Finset K, 2 * s.card = Nat.card W ∧ 2 * t.card = Nat.card W ∧
      ∃ μ ν : Measure K, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        (∀ᵐ p ∂μ, p ∈ s) ∧ (∀ᵐ p ∂ν, p ∈ t) ∧
        (∀ p ∈ s, μ.real {p} = 1 / s.card) ∧ (∀ p ∈ t, ν.real {p} = 1 / t.card) ∧
        ∀ n, sameReports S n μ ν := by
  obtain ⟨s, t, cs, ct, μ, ν, hμ, hν, ne, a1, a2, a3, a4, e⟩ :=
    ChangingBlocks.Mirrors.invisible S nonempty h0 K compact inner W hW fin
  exact ⟨s, t, cs, ct, μ, ν, hμ, hν, ne, a1, a2, a3, a4, fun n a ha P _ inv => e n a ha P inv⟩

end FiniteMath.Verification.ChangingBlocksReflections

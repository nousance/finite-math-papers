module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.BinaryProductProof.LevelOneBound

@[expose] public section

/-! # Two-level polytopes other than the cube and the cross-polytope

The bound is Theorem 2 of Kupavskii and Tsarev. Here are also all cases of equality.
Polytopes, vertices and facets are defined as in the comparison `ProductPolytopes`. -/

noncomputable section
namespace FiniteMath.Verification.ProductLevelOne

open Set Module
open scoped Classical

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {K : Set (Space d)}

/-- A full-dimensional polytope: the hull of finitely many points that affinely span. -/
def Body (K : Set (Space d)) : Prop :=
  (∃ S : Finset (Space d), K = convexHull ℝ (S : Set (Space d))) ∧ affineSpan ℝ K = ⊤

def vertices (K : Set (Space d)) : Set (Space d) := K.extremePoints ℝ

/-- A nonempty intersection with a supporting hyperplane, of dimension `d - 1`. -/
def Facet (K F : Set (Space d)) : Prop :=
  F.Nonempty ∧ (∃ (a : Space d) (b : ℝ), (∀ x ∈ K, a ⬝ᵥ x ≤ b) ∧ F = {x ∈ K | a ⬝ᵥ x = b}) ∧
    finrank ℝ (vectorSpan ℝ F) + 1 = d

def facets (K : Set (Space d)) : Set (Set (Space d)) := {F | Facet K F}

/-- Whenever a hyperplane cuts out a facet, all vertices lie on it or on one
parallel hyperplane. -/
def TwoLevel (K : Set (Space d)) : Prop :=
  Body K ∧ ∀ (a : Space d) (b : ℝ), (∀ x ∈ K, a ⬝ᵥ x ≤ b) → Facet K {x ∈ K | a ⬝ᵥ x = b} →
    ∃ c, ∀ x ∈ vertices K, a ⬝ᵥ x = b ∨ a ⬝ᵥ x = c

def AffineEquivalent (K L : Set (Space d)) : Prop := ∃ e : Space d ≃ᵃ[ℝ] Space d, e '' K = L

def cube {d : ℕ} : Set (Space d) := {x | ∀ i, |x i| ≤ 1}

def cross {d : ℕ} : Set (Space d) := {x | ∑ i, |x i| ≤ 1}

/-- A cross-polytope in the first `s` coordinates times a cube in the others. -/
def prism {d : ℕ} (s : ℕ) : Set (Space d) :=
  {x | ∑ i with i.val < s, |x i| ≤ 1 ∧ ∀ i, s ≤ i.val → |x i| ≤ 1}

def polar {d : ℕ} (P : Set (Space d)) : Set (Space d) := {y | ∀ x ∈ P, y ⬝ᵥ x ≤ 1}

/-- The bound of Kupavskii and Tsarev in all dimensions `d > 1`. -/
theorem bound (two : TwoLevel K) (dim : 2 ≤ d) (no : ¬ AffineEquivalent K cube)
    (no' : ¬ AffineEquivalent K cross) :
    (vertices K).ncard * (facets K).ncard ≤ (d-1)*(2^(d+1)+8) := by
  have h : SignProjection.Polytope.TwoLevel K := two
  exact h.stability dim no no'

#print axioms bound

/-- The complete list at equality, up to affine equivalence. -/
theorem equality (two : TwoLevel K) (dim : 4 ≤ d) (no : ¬ AffineEquivalent K cube)
    (no' : ¬ AffineEquivalent K cross) :
    (vertices K).ncard * (facets K).ncard = (d-1)*(2^(d+1)+8) ↔
    AffineEquivalent K (prism (d-1)) ∨ AffineEquivalent K (polar (prism (d-1))) ∨
    (d = 5 ∧ (AffineEquivalent K (prism 3) ∨ AffineEquivalent K (polar (prism 3)))) := by
  have h : SignProjection.Polytope.TwoLevel K := two
  exact h.stability_equality dim no no'

#print axioms equality

/-- Equality implies the size test at level one. -/
theorem automatic (two : TwoLevel K) (dim : 4 ≤ d) (no : ¬ AffineEquivalent K cube)
    (no' : ¬ AffineEquivalent K cross)
    (eq : (vertices K).ncard * (facets K).ncard = (d-1)*(2^(d+1)+8)) :
    2*d < (vertices K).ncard ∧ 2*d < (facets K).ncard := by
  have h : SignProjection.Polytope.TwoLevel K := two
  exact (h.level_one dim no no' eq.ge).2

#print axioms automatic

/-- In dimensions two and three only the excluded pair attains the bound. -/
theorem small (two : TwoLevel K) (dim : d = 2 ∨ d = 3) :
    (vertices K).ncard * (facets K).ncard = (d-1)*(2^(d+1)+8) ↔
    AffineEquivalent K cube ∨ AffineEquivalent K cross := by
  have h : SignProjection.Polytope.TwoLevel K := two
  exact h.stability_small dim

#print axioms small

/-- The listed polytopes differ from the excluded pair, so none of the hypotheses is empty. -/
theorem different (dim : 4 ≤ d) :
    (∀ K : Set (Space d), K = prism (d-1) ∨ K = polar (prism (d-1)) →
      TwoLevel K ∧ ¬ AffineEquivalent K cube ∧ ¬ AffineEquivalent K cross) ∧
    (∀ K : Set (Space 5), K = prism 3 ∨ K = polar (prism 3) →
      TwoLevel K ∧ ¬ AffineEquivalent K cube ∧ ¬ AffineEquivalent K cross) := by
  refine ⟨fun K e => ?_, fun K e => ?_⟩
  · exact SignProjection.Polytope.prism_different dim (Or.inl (by omega)) e
  · exact SignProjection.Polytope.prism_different (by norm_num) (Or.inr ⟨rfl, rfl⟩) e

#print axioms different

end FiniteMath.Verification.ProductLevelOne

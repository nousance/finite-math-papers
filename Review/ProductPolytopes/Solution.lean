module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.BinaryProductProof.PolytopeClass

@[expose] public section

/-! # Two-level polytopes

Vertices are extreme points and facets are faces of dimension `d - 1`, for actual convex
hulls of finite sets in `ℝ^d`. The parameters are the dimension `d` and the level `l`. -/

noncomputable section
namespace FiniteMath.Verification.ProductPolytopes

open Set Module
open scoped Classical

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d l : ℕ} {K : Set (Space d)}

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

def Parallel (F G : Set (Space d)) : Prop := F ≠ G ∧ vectorSpan ℝ F = vectorSpan ℝ G

/-- The facets with no parallel facet. -/
def single (K : Set (Space d)) : Set (Set (Space d)) :=
  {F ∈ facets K | ∀ G ∈ facets K, ¬ Parallel F G}

/-- A cross-polytope in the first `s` coordinates times a cube in the others. -/
def prism {d : ℕ} (s : ℕ) : Set (Space d) :=
  {x | ∑ i with i.val < s, |x i| ≤ 1 ∧ ∀ i, s ≤ i.val → |x i| ≤ 1}

def polar {d : ℕ} (P : Set (Space d)) : Set (Space d) := {y | ∀ x ∈ P, y ⬝ᵥ x ≤ 1}

def AffineEquivalent (K L : Set (Space d)) : Prop := ∃ e : Space d ≃ᵃ[ℝ] Space d, e '' K = L

def Eligible (d l v f : ℕ) : Prop :=
  l < d ∧ (l = 0 ∨ ((d-l+1)*2^l < v ∧ (d-l+1)*2^l < f))

def value (d l : ℕ) := (d-l)*(2^(d-l-1)+l)*2^l

/-- The loss estimate. Subtraction of numbers of vertices is truncated at zero, so
exchanging the two facets gives the absolute difference. -/
theorem loss (two : TwoLevel K) (test : Eligible d l (vertices K).ncard (facets K).ncard) :
    (∀ F ∈ facets K, ∀ G ∈ facets K, Parallel F G →
      ((vertices K).ncard + ((vertices K ∩ F).ncard - (vertices K ∩ G).ncard)) *
        ((facets K).ncard + (single K).ncard) ≤ 4 * value d l) ∧
    ((∀ F ∈ facets K, ∀ G ∈ facets K, ¬ Parallel F G) →
      (vertices K).ncard * ((facets K).ncard + 1) ≤ 4 * value d l) := by
  have h : SignProjection.Polytope.TwoLevel K := two
  exact ⟨fun _ hF _ hG p => h.loss test hF hG p, fun no => h.alone test no⟩

#print axioms loss

/-- The product bound. Equality forces parallel, balanced facets and a centre of symmetry. -/
theorem product (two : TwoLevel K) (test : Eligible d l (vertices K).ncard (facets K).ncard) :
    (vertices K).ncard * (facets K).ncard ≤ 4 * value d l ∧
    ((vertices K).ncard * (facets K).ncard = 4 * value d l →
      (∀ F ∈ facets K, ∃ G ∈ facets K, Parallel F G) ∧
      (∀ F ∈ facets K, 2 * (vertices K ∩ F).ncard = (vertices K).ncard) ∧
      ∃ c, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) := by
  have h : SignProjection.Polytope.TwoLevel K := two
  refine ⟨h.sharp test, fun eq => ?_⟩
  obtain ⟨a, b, c, -, -, sym⟩ := h.centre test eq
  exact ⟨a, b, c, sym⟩

#print axioms product

/-- The complete list at equality, up to affine equivalence. -/
theorem equality (two : TwoLevel K) (test : Eligible d l (vertices K).ncard (facets K).ncard) :
    (vertices K).ncard * (facets K).ncard = 4 * value d l ↔
    AffineEquivalent K (prism (d-l)) ∨ AffineEquivalent K (polar (prism (d-l))) ∨
    (d = 5 ∧ l = 1 ∧ (AffineEquivalent K (prism 3) ∨ AffineEquivalent K (polar (prism 3)))) := by
  have h : SignProjection.Polytope.TwoLevel K := two
  exact h.equality_iff test

#print axioms equality

/-- The listed polytopes are two-level, with these numbers of vertices and facets. -/
theorem models {s : ℕ} (hs : 1 ≤ s) (le : s ≤ d) :
    (TwoLevel (prism (d := d) s) ∧ (vertices (prism (d := d) s)).ncard = 2*(s*2^(d-s)) ∧
      (facets (prism (d := d) s)).ncard = 2^s+2*(d-s)) ∧
    (TwoLevel (polar (prism (d := d) s)) ∧
      (vertices (polar (prism (d := d) s))).ncard = 2^s+2*(d-s) ∧
      (facets (polar (prism (d := d) s))).ncard = 2*(s*2^(d-s))) := by
  exact SignProjection.Polytope.models hs le

#print axioms models

/-- Neither strict test can be weakened when the standard example passes it. -/
theorem strict (pos : 1 ≤ l) (small : l < d) (test : (d-l+1)*2^l < 2^(d-l)+2*l) :
    ∃ K L : Set (Space d), TwoLevel K ∧ TwoLevel L ∧
      (vertices K).ncard = (d-l+1)*2^l ∧ (d-l+1)*2^l < (facets K).ncard ∧
      (facets L).ncard = (d-l+1)*2^l ∧ (d-l+1)*2^l < (vertices L).ncard ∧
      4 * value d l < (vertices K).ncard * (facets K).ncard ∧
      4 * value d l < (vertices L).ncard * (facets L).ncard := by
  exact SignProjection.Polytope.strict pos small test

#print axioms strict

end FiniteMath.Verification.ProductPolytopes

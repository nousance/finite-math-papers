module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.BinaryProductProof.DirectionList

@[expose] public section

/-! # Facet directions of two-level polytopes

Parallel facets have one direction. The numbers of vertices and of directions satisfy
the bound for binary scalar products at every level `k`, in dimension `d`. All polytopes
at equality are listed. Polytopes, vertices and facets are defined as in the comparison
`ProductPolytopes`. -/

noncomputable section
namespace FiniteMath.Verification.ProductDirections

open Set Module
open scoped Classical

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d k : ℕ} {K : Set (Space d)}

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

/-- The linear hyperplanes parallel to a facet. Two parallel facets give the same one. -/
def directions (K : Set (Space d)) : Set (Submodule ℝ (Space d)) :=
  {W | ∃ F ∈ facets K, vectorSpan ℝ F = W}

/-- The facets that contain the point `x`. -/
def through (K : Set (Space d)) (x : Space d) : Set (Set (Space d)) := {F ∈ facets K | x ∈ F}

def AffineEquivalent (K L : Set (Space d)) : Prop := ∃ e : Space d ≃ᵃ[ℝ] Space d, e '' K = L

/-- A cross-polytope in the first `s` coordinates times a cube in the others. -/
def prism {d : ℕ} (s : ℕ) : Set (Space d) :=
  {x | ∑ i with i.val < s, |x i| ≤ 1 ∧ ∀ i, s ≤ i.val → |x i| ≤ 1}

/-- Successive pyramids over the cube in the first `m` coordinates. The apices are the
unit vectors of the other coordinates. -/
def pyramid {d : ℕ} (m : ℕ) : Set (Space d) :=
  convexHull ℝ ({x | (∀ i, i.val < m → x i = 0 ∨ x i = 1) ∧ ∀ i, m ≤ i.val → x i = 0} ∪
    {x | ∃ i : Fin d, m ≤ i.val ∧ x = Pi.single i 1})

/-- A simplex in the first `m` coordinates times a cube in the others. -/
def wedge {d : ℕ} (m : ℕ) : Set (Space d) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i with i.val < m, x i ≤ 1 ∧ ∀ i, m ≤ i.val → x i ≤ 1}

def cube {d : ℕ} : Set (Space d) := {x | ∀ i, |x i| ≤ 1}

/-- The size test for two numbers, doubled. Level zero needs no test. -/
def Eligible (d k v w : ℕ) : Prop :=
  k ≤ d ∧ (k = 0 ∨ (2^k*(d-k+2) < 2*v ∧ 2^k*(d-k+2) < 2*w))

def value (d k : ℕ) := (2^(d-k)+k)*2^k*(d-k+1)

/-- At positive levels a cross-polytope times a cube, at level zero the cube. -/
def First (d k : ℕ) (K : Set (Space d)) : Prop :=
  (k = 0 ∧ AffineEquivalent K cube) ∨ (1 ≤ k ∧ AffineEquivalent K (prism (d+1-k))) ∨
  (d = 4 ∧ k = 1 ∧ AffineEquivalent K (prism 3))

/-- The other polytopes at equality. -/
def Second (d k : ℕ) (K : Set (Space d)) : Prop :=
  (k = 0 ∧ d = 2 ∧ AffineEquivalent K (wedge 2)) ∨
  (k = 1 ∧ AffineEquivalent K (pyramid (d-1))) ∨
  (1 ≤ k ∧ d+1-k = 3 ∧ AffineEquivalent K (wedge 2)) ∨
  (d = 4 ∧ k = 1 ∧ AffineEquivalent K (wedge 2))

/-- The bound for vertices and facet directions. -/
theorem bound (two : TwoLevel K) (pos : 1 ≤ d)
    (test : Eligible d k (vertices K).ncard ((directions K).ncard + 1)) :
    (vertices K).ncard * ((directions K).ncard + 1) ≤ value d k := by
  have h : SignProjection.Polytope.TwoLevel K := two
  exact h.directions_le pos test

#print axioms bound

/-- The complete list at equality, up to affine equivalence. -/
theorem equality (two : TwoLevel K) (pos : 1 ≤ d)
    (test : Eligible d k (vertices K).ncard ((directions K).ncard + 1)) :
    (vertices K).ncard * ((directions K).ncard + 1) = value d k ↔ First d k K ∨ Second d k K := by
  have h : SignProjection.Polytope.TwoLevel K := two
  exact h.directions_iff pos test

#print axioms equality

/-- The numbers of vertices, facet directions and facets of the listed polytopes. -/
theorem models {s : ℕ} (dim : d + 1 = s + k) :
    (1 ≤ s → 1 ≤ k → TwoLevel (prism (d := d) s) ∧
      (vertices (prism (d := d) s)).ncard = s*2^k ∧
      (directions (prism (d := d) s)).ncard = 2^(s-1)+k-1 ∧
      (facets (prism (d := d) s)).ncard = 2*(2^(s-1)+k-1)) ∧
    (2 ≤ s → 1 ≤ k → TwoLevel (pyramid (d := d) (s-1)) ∧
      (vertices (pyramid (d := d) (s-1))).ncard = 2^(s-1)+k ∧
      (directions (pyramid (d := d) (s-1))).ncard = 2*s-2+k ∧
      (facets (pyramid (d := d) (s-1))).ncard = 2*s-2+k) ∧
    (3 ≤ s → TwoLevel (wedge (d := d) (s-1)) ∧
      (vertices (wedge (d := d) (s-1))).ncard = s*2^k ∧
      (directions (wedge (d := d) (s-1))).ncard = s+k ∧
      (facets (wedge (d := d) (s-1))).ncard = s+2*k) ∧
    (1 ≤ d → TwoLevel (cube (d := d)) ∧ (vertices (cube (d := d))).ncard = 2^d ∧
      (directions (cube (d := d))).ncard = d ∧ (facets (cube (d := d))).ncard = 2*d) := by
  exact SignProjection.Polytope.direction_models dim

#print axioms models

/-- The number of facets through a vertex, and the number of all facets. -/
theorem facets_through (two : TwoLevel K) (pos : 1 ≤ d) {x : Space d} (hx : x ∈ vertices K) :
    (through K x).ncard ≤ (directions K).ncard ∧
    (facets K).ncard ≤ 2 * (directions K).ncard ∧
    (Eligible d k (vertices K).ncard ((directions K).ncard + 1) →
      (vertices K).ncard * ((through K x).ncard + 1) ≤ value d k ∧
      ((vertices K).ncard * ((through K x).ncard + 1) = value d k ↔ First d k K) ∧
      (vertices K).ncard * ((facets K).ncard + 2) ≤ 2 * value d k ∧
      ((vertices K).ncard * ((facets K).ncard + 2) = 2 * value d k ↔ First d k K)) := by
  have h : SignProjection.Polytope.TwoLevel K := two
  exact h.through_bound pos hx

#print axioms facets_through

/-- The test cannot be weakened when the standard example passes it. -/
theorem strict (pos : 1 ≤ k) (le : k ≤ d) (test : (d-k+2)*2^k ≤ 2^(d+1-k)) :
    ∃ K : Set (Space d), TwoLevel K ∧
      2^k*(d-k+2) ≤ 2*(vertices K).ncard ∧ 2^k*(d-k+2) ≤ 2*((directions K).ncard + 1) ∧
      (2^k*(d-k+2) = 2*(vertices K).ncard ∨ 2^k*(d-k+2) = 2*((directions K).ncard + 1)) ∧
      value d k < (vertices K).ncard * ((directions K).ncard + 1) := by
  exact SignProjection.Polytope.directions_strict pos le test

#print axioms strict

end FiniteMath.Verification.ProductDirections

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.BinaryProductProof.MoreStrict

@[expose] public section

/-! # The strict tests are needed

At a positive level `k` whose bound is attained, the example of the preceding level meets the
size test with equality on one side and exceeds the bound of level `k`. The excess is stated
exactly. This holds for pairs of sets, for the vertices and facet directions of a polytope,
and, one level lower, for its vertices and facets. Polytopes, vertices, facets and directions
are defined as in the comparison `ProductDirections`. -/

noncomputable section
namespace FiniteMath.Verification.ProductStrict

open Set Module

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d k l : ℕ}

/-- Two spanning sets with scalar products zero and one. -/
def Pair (A B : Set (Space d)) : Prop :=
  Submodule.span ℝ A = ⊤ ∧ Submodule.span ℝ B = ⊤ ∧ ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1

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

def cube {d : ℕ} : Set (Space d) := {x | ∀ i, |x i| ≤ 1}

/-- A cross-polytope in the first `s` coordinates times a cube in the others. -/
def prism {d : ℕ} (s : ℕ) : Set (Space d) :=
  {x | ∑ i with i.val < s, |x i| ≤ 1 ∧ ∀ i, s ≤ i.val → |x i| ≤ 1}

/-- Twice the size that both sides must exceed at level `k`. -/
def test (d k : ℕ) := (d-k+2)*2^k

/-- The bound of level `k`. -/
def value (d k : ℕ) := (2^(d-k)+k)*2^k*(d-k+1)

/-- Spanning sets. One size equals the threshold, the other exceeds it, and the product
exceeds the bound. The pair can be read in either order, so neither test can be weakened. -/
theorem sets (pos : 1 ≤ k) (le : k ≤ d) (eligible : test d k ≤ 2^(d-k+1)) :
    ∃ A B : Set (Space d), Pair A B ∧ Pair B A ∧
      A.ncard = 2^(d-k+1)+(k-1) ∧ B.ncard = (d-k+2)*2^(k-1) ∧
      2 * B.ncard = test d k ∧ test d k < 2 * A.ncard ∧
      A.ncard * B.ncard + 2^(k-1)*((d-k)*k+(d-k+2)) = value d k + 2^(k-1)*2^(d-k+1) ∧
      value d k < A.ncard * B.ncard := by
  exact SignProjection.Origin.strict_sets pos le eligible

#print axioms sets

/-- Vertices and facet directions. The example is the cube at level one, and a
cross-polytope times a cube at higher levels. Each direction has two facets, and each vertex
lies on one of them. -/
theorem polytopes (pos : 1 ≤ k) (le : k ≤ d) (eligible : test d k ≤ 2^(d-k+1)) :
    ∃ K : Set (Space d), K = (if k = 1 then cube else prism (d-k+2)) ∧ TwoLevel K ∧
      (k = 1 → 2 * ((directions K).ncard + 1) = test d k ∧ test d k < 2 * (vertices K).ncard) ∧
      (2 ≤ k → 2 * (vertices K).ncard = test d k ∧ test d k < 2 * ((directions K).ncard + 1)) ∧
      (facets K).ncard = 2 * (directions K).ncard ∧
      (∀ x ∈ vertices K, (through K x).ncard = (directions K).ncard) ∧
      (vertices K).ncard * ((directions K).ncard + 1) + 2^(k-1)*((d-k)*k+(d-k+2)) =
        value d k + 2^(k-1)*2^(d-k+1) ∧
      value d k < (vertices K).ncard * ((directions K).ncard + 1) := by
  exact SignProjection.Polytope.strict_polytopes pos le eligible

#print axioms polytopes

/-- Vertices and facets at level `l`, where the bound is `4 (d-l) (2^(d-l-1)+l) 2^l` and both
numbers must exceed `(d-l+1) 2^l`. In the example the number of vertices equals this
threshold, and the last line makes the excess positive. -/
theorem facet_excess (pos : 1 ≤ l) (small : l < d) (eligible : (d-l+1)*2^l ≤ 2^(d-l)) :
    TwoLevel (prism (d := d) (d-l+1)) ∧
      (vertices (prism (d := d) (d-l+1))).ncard = (d-l+1)*2^l ∧
      (d-l+1)*2^l < (facets (prism (d := d) (d-l+1))).ncard ∧
      (vertices (prism (d := d) (d-l+1))).ncard * (facets (prism (d := d) (d-l+1))).ncard +
          2^(l+1)*((d-l-1)*(l+1)+2) = 4*((d-l)*(2^(d-l-1)+l)*2^l) + 2^(l+1)*2^(d-l) ∧
      (d-l-1)*(l+1)+2 < 2^(d-l) := by
  exact SignProjection.Polytope.strict_facets pos small eligible

#print axioms facet_excess

end FiniteMath.Verification.ProductStrict

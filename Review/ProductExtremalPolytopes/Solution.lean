module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.BinaryProductProof.FrontExtremal

@[expose] public section

/-! # The two-level polytopes at the maximal pairs

A two-level polytope whose numbers of vertices and facets are one of the maximal pairs is
affinely equivalent to a sequentially Hanner polytope. The maximal pairs in dimension `d` are
the pairs `(2a, 2b)` with `(a, b)` in `F_(d-1)`, by `maximal` in the comparison
`ProductMaximalPairs`. Two-level polytopes are defined as in the comparison
`ProductPolytopes`. -/

noncomputable section
namespace FiniteMath.Verification.ProductExtremalPolytopes

open Set Module

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {K Q : Set (Space d)}

/-! ## Two-level polytopes -/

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

/-! ## Sequentially Hanner polytopes -/

/-- The point `(x, t)` in one more dimension. -/
def extend (x : Space d) (t : ℝ) : Space (d+1) := Fin.snoc (α := fun _ => ℝ) x t

/-- The product `Q × [-1, 1]`. -/
def prismOver (Q : Set (Space d)) : Set (Space (d+1)) :=
  {z | ∃ x ∈ Q, ∃ t ∈ Icc (-1 : ℝ) 1, z = extend x t}

/-- The convex hull of `Q × {0}` and `{0} × [-1, 1]`. -/
def bipyramidOver (Q : Set (Space d)) : Set (Space (d+1)) :=
  convexHull ℝ ({z | ∃ x ∈ Q, z = extend x 0} ∪ {z | ∃ t ∈ Icc (-1 : ℝ) 1, z = extend 0 t})

/-- The sets that arise from the segment `[-1, 1]` by repeated steps of these two kinds. -/
inductive SequentiallyHanner : {d : ℕ} → Set (Space d) → Prop
  | segment : SequentiallyHanner (d := 1) {x | x 0 ∈ Icc (-1 : ℝ) 1}
  | prism {d : ℕ} {Q : Set (Space d)} : SequentiallyHanner Q → SequentiallyHanner (prismOver Q)
  | bipyramid {d : ℕ} {Q : Set (Space d)} :
      SequentiallyHanner Q → SequentiallyHanner (bipyramidOver Q)

/-- A two-level polytope that is symmetric about the origin has its facets in opposite pairs.
With one linear form for each pair, with values `1` and `-1` at the vertices, both steps are
described by inequalities. -/
theorem forms (pos : 1 ≤ d) (two : TwoLevel Q) (sym : ∀ x ∈ Q, -x ∈ Q) :
    (∀ F ∈ facets Q, {x | -x ∈ F} ∈ facets Q ∧ Disjoint F {x | -x ∈ F}) ∧
    ∃ L : Finset (Space d), 2*L.card = (facets Q).ncard ∧
      (∀ a ∈ L, ∀ x ∈ vertices Q, a ⬝ᵥ x = 1 ∨ a ⬝ᵥ x = -1) ∧
      Q = {x | ∀ a ∈ L, |a ⬝ᵥ x| ≤ 1} ∧
      (∀ x t, extend x t ∈ prismOver Q ↔ (∀ a ∈ L, |a ⬝ᵥ x| ≤ 1) ∧ |t| ≤ 1) ∧
      ∀ x t, extend x t ∈ bipyramidOver Q ↔ ∀ a ∈ L, |a ⬝ᵥ x| + |t| ≤ 1 := by
  exact ⟨fun F hF => SignProjection.Front.opposite_facet two pos sym hF,
    SignProjection.Front.linear_forms two pos sym⟩

/-- Both steps preserve the two-level property and the symmetry about the origin. They change
the numbers of vertices and facets as stated. This fails for the point, `d = 0`, whose
bipyramid is a segment with two vertices. -/
theorem steps (pos : 1 ≤ d) (two : TwoLevel Q) (sym : ∀ x ∈ Q, -x ∈ Q) :
    (TwoLevel (prismOver Q) ∧ (∀ z ∈ prismOver Q, -z ∈ prismOver Q) ∧
      (vertices (prismOver Q)).ncard = 2*(vertices Q).ncard ∧
      (facets (prismOver Q)).ncard = (facets Q).ncard+2) ∧
    (TwoLevel (bipyramidOver Q) ∧ (∀ z ∈ bipyramidOver Q, -z ∈ bipyramidOver Q) ∧
      (vertices (bipyramidOver Q)).ncard = (vertices Q).ncard+2 ∧
      (facets (bipyramidOver Q)).ncard = 2*(facets Q).ncard) := by
  exact SignProjection.Front.two_steps two pos sym

/-- The sets are those of the library. -/
theorem sequential {Q : Set (Space d)} (h : SequentiallyHanner Q) :
    SignProjection.Front.Hanner Q := by
  induction h with
  | segment => exact .segment
  | prism _ ih => exact ih.prism
  | bipyramid _ ih => exact ih.bipyramid

theorem of_library {Q : Set (Space d)} (h : SignProjection.Front.Hanner Q) :
    SequentiallyHanner Q := by
  induction h with
  | segment => exact .segment
  | prism _ ih => exact ih.prism
  | bipyramid _ ih => exact ih.bipyramid

/-- So all these sets are two-level polytopes that are symmetric about the origin. -/
theorem hanner (h : SequentiallyHanner Q) : TwoLevel Q ∧ ∀ x ∈ Q, -x ∈ Q := by
  exact (sequential h).twoLevel.2

/-! ## The maximal pairs -/

/-- The sets `F_m`. The first is `{(1, 1)}`. The next one consists of the maximal pairs among
`(2a, b+1)` and `(a+1, 2b)` with `(a, b)` in the one before. Pairs of numbers are compared in
both entries. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

/-- The sets are those of the library. -/
theorem front_same : ∀ m, front m = SignProjection.Front.front m
  | 0 => rfl
  | m + 1 => by simp only [front, SignProjection.Front.front, front_same m]

/-- Every pair `(2a, 2b)` with `(a, b)` in `F_(d-1)` occurs for a sequentially Hanner polytope,
and this polytope is two-level. -/
theorem attained (pos : 1 ≤ d) {a b : ℕ} (h : (a, b) ∈ front (d-1)) :
    ∃ Q : Set (Space d), SequentiallyHanner Q ∧ TwoLevel Q ∧
      (vertices Q).ncard = 2*a ∧ (facets Q).ncard = 2*b := by
  obtain ⟨Q, hanner, two, hv, hf⟩ :=
    SignProjection.Front.front_hanner pos (front_same (d-1) ▸ h)
  exact ⟨Q, of_library hanner, two, hv, hf⟩

/-- Every two-level polytope with such a pair is affinely equivalent to a sequentially Hanner
polytope. -/
theorem extremal (pos : 1 ≤ d) (two : TwoLevel K) {a b : ℕ} (h : (a, b) ∈ front (d-1))
    (hv : (vertices K).ncard = 2*a) (hf : (facets K).ncard = 2*b) :
    ∃ Q : Set (Space d), SequentiallyHanner Q ∧ AffineEquivalent K Q := by
  obtain ⟨Q, hanner, e⟩ := SignProjection.Front.extremal pos two (front_same (d-1) ▸ h) hv hf
  exact ⟨Q, of_library hanner, e⟩

#print axioms forms
#print axioms steps
#print axioms hanner
#print axioms attained
#print axioms extremal

end FiniteMath.Verification.ProductExtremalPolytopes

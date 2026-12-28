module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.BinaryProductProof.FrontMaximal

@[expose] public section

/-! # The maximal pairs of numbers of vertices and facets of two-level polytopes

Two-level polytopes are defined as in the comparison `ProductPolytopes`. Pairs of numbers
are compared in both entries, so `(a, b) ≤ (a', b')` means `a ≤ a'` and `b ≤ b'`. -/

noncomputable section
namespace FiniteMath.Verification.ProductMaximalPairs

open Set Module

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

/-- The sets `F_m`. The first is `{(1, 1)}`. The next one consists of the maximal pairs among
`(2a, b+1)` and `(a+1, 2b)` with `(a, b)` in the one before. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

/-- The pairs `(v, f)` of numbers of vertices and facets of the two-level polytopes in `ℝ^d`. -/
def pairs (d : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ K : Set (Space d), TwoLevel K ∧ p = ((vertices K).ncard, (facets K).ncard)}

/-- The maximal ones among these pairs. -/
def maximalPairs (d : ℕ) : Set (ℕ × ℕ) := {p | Maximal (fun q => q ∈ pairs d) p}

/-- The sets are those of the library. -/
theorem front_same : ∀ m, front m = SignProjection.Front.front m
  | 0 => rfl
  | m + 1 => by simp only [front, SignProjection.Front.front, front_same m]

/-- The bound for every two-level polytope. -/
theorem bound (pos : 1 ≤ d) (two : TwoLevel K) :
    ∃ a b, (a, b) ∈ front (d-1) ∧ (vertices K).ncard ≤ 2*a ∧ (facets K).ncard ≤ 2*b := by
  rw [front_same]
  exact SignProjection.Front.polytope_below two pos

#print axioms bound

/-- Every pair in the bound occurs. -/
theorem attained (pos : 1 ≤ d) {a b : ℕ} (h : (a, b) ∈ front (d-1)) :
    ∃ K : Set (Space d), TwoLevel K ∧ (vertices K).ncard = 2*a ∧ (facets K).ncard = 2*b := by
  rw [front_same] at h
  obtain ⟨Q, -, two, hv, hf⟩ := SignProjection.Front.front_hanner pos h
  exact ⟨Q, two, hv, hf⟩

#print axioms attained

/-- So the maximal pairs are the doubles of the elements of `F_(d-1)`. By `bound` every pair
is at most one of them. -/
theorem maximal (pos : 1 ≤ d) :
    maximalPairs d = {p | ∃ a b, (a, b) ∈ front (d-1) ∧ p = (2*a, 2*b)} := by
  rw [front_same]
  exact SignProjection.Front.maximal_sizes pos

#print axioms maximal

/-- The maximal pairs up to dimension six. -/
theorem lists :
    maximalPairs 1 = {(2, 2)} ∧
    maximalPairs 2 = {(4, 4)} ∧
    maximalPairs 3 = {(8, 6), (6, 8)} ∧
    maximalPairs 4 = {(16, 8), (12, 10), (10, 12), (8, 16)} ∧
    maximalPairs 5 = {(32, 10), (24, 12), (20, 14), (18, 16),
      (16, 18), (14, 20), (12, 24), (10, 32)} ∧
    maximalPairs 6 = {(64, 12), (48, 14), (40, 16), (36, 18), (34, 20), (28, 22), (26, 24),
      (24, 26), (22, 28), (20, 34), (18, 36), (16, 40), (14, 48), (12, 64)} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [maximal (by norm_num), front_same]
  · rw [SignProjection.Front.front_double {(2, 2)} (by decide +kernel)]; simp
  · rw [SignProjection.Front.front_double {(4, 4)} (by decide +kernel)]; simp
  · rw [SignProjection.Front.front_double {(8, 6), (6, 8)} (by decide +kernel)]; simp
  · rw [SignProjection.Front.front_double {(16, 8), (12, 10), (10, 12), (8, 16)}
      (by decide +kernel)]; simp
  · rw [SignProjection.Front.front_double {(32, 10), (24, 12), (20, 14), (18, 16), (16, 18),
      (14, 20), (12, 24), (10, 32)} (by decide +kernel)]; simp
  · rw [SignProjection.Front.front_double {(64, 12), (48, 14), (40, 16), (36, 18), (34, 20),
      (28, 22), (26, 24), (24, 26), (22, 28), (20, 34), (18, 36), (16, 40), (14, 48), (12, 64)}
      (by decide +kernel)]; simp

#print axioms lists

/-- An explicit bound for each number in terms of the other. The exponents are integers and
can be negative. -/
theorem explicit (hd : 2 ≤ d) (two : TwoLevel K) :
    ((vertices K).ncard : ℝ) ≤
      2^(d-1) + (2 : ℝ)^(2*(d : ℤ)-1-⌈((facets K).ncard : ℝ)/2⌉) ∧
    ((facets K).ncard : ℝ) ≤
      2^(d-1) + (2 : ℝ)^(2*(d : ℤ)-1-⌈((vertices K).ncard : ℝ)/2⌉) := by
  exact SignProjection.Front.explicit_bound two (by omega)

#print axioms explicit

/-- For `2(d+j)` facets with `j ≤ d-2` the first bound is `2^(d-1) + 2^(d-1-j)`, and some
two-level polytope attains it. -/
theorem explicit_sharp (hd : 2 ≤ d) {j : ℕ} (hj : j ≤ d-2) :
    (2 : ℝ)^(d-1) + (2 : ℝ)^(2*(d : ℤ)-1-⌈((2*(d+j) : ℕ) : ℝ)/2⌉) =
      ((2^(d-1) + 2^(d-1-j) : ℕ) : ℝ) ∧
    (2^(d-1) + 2^(d-1-j), 2*(d+j)) ∈ pairs d := by
  refine ⟨?_, SignProjection.Front.sharp_sizes hd hj⟩
  rw [show ((2*(d+j) : ℕ) : ℝ)/2 = (((d+j : ℕ) : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast,
    show 2*(d : ℤ)-1-((d+j : ℕ) : ℤ) = ((d-1-j : ℕ) : ℤ) by omega, zpow_natCast]
  push_cast; ring

#print axioms explicit_sharp

end FiniteMath.Verification.ProductMaximalPairs

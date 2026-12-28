module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-! # The size of the smaller count

The largest value of the smaller one of the numbers of cliques and of stable sets over all
graphs with `m` vertices, the empty set included in both, and its leading term. The number of
vertices and the number of facets of a two-level polytope of dimension `m+1` are compared in
the same way. -/

noncomputable section
namespace FiniteMath.Verification.ProductOscillation

open Filter Asymptotics Module

/-! ## Graphs -/

def cliques {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ := {S : Set (Fin m) | G.IsClique S}.ncard

def stableSets {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ := {S : Set (Fin m) | G.IsIndepSet S}.ncard

/-- The values of the smaller count. -/
def smaller (m : ℕ) : Set ℕ :=
  {n | ∃ G : SimpleGraph (Fin m), n = min (cliques G) (stableSets G)}

/-- The largest smaller count over graphs with `m` vertices. -/
def M (m : ℕ) : ℕ := sSup (smaller m)

/-- The value is attained. -/
theorem greatest (m : ℕ) : IsGreatest (smaller m) (M m) := by
  sorry

/-- The two counts of the graph of `q` isolated vertices and then `m - q` vertices that are
joined to all earlier ones. -/
def twoRuns (m q : ℕ) : ℕ × ℕ := ((q+1) * 2^(m-q), 2^q + m - q)

/-- The two counts of a graph with a large product are at most those of two runs, up to a
factor `1 + O(log m / m)` that does not depend on the graph, after an exchange if necessary. -/
theorem two_runs : ∃ (C : ℝ) (N : ℕ), ∀ m, N ≤ m → ∀ G : SimpleGraph (Fin m),
    (m : ℝ) * 2^m / 4 ≤ cliques G * stableSets G →
    ∃ q : ℕ, (m : ℝ)/5 ≤ q ∧ q ≤ m ∧
      ((cliques G : ℝ) ≤ (1 + C * (Real.log m / m)) * (twoRuns m q).1 ∧
        (stableSets G : ℝ) ≤ (1 + C * (Real.log m / m)) * (twoRuns m q).2 ∨
       (stableSets G : ℝ) ≤ (1 + C * (Real.log m / m)) * (twoRuns m q).1 ∧
        (cliques G : ℝ) ≤ (1 + C * (Real.log m / m)) * (twoRuns m q).2) := by
  sorry

def x (m : ℕ) : ℝ := (m + Real.logb 2 (m/2)) / 2

/-- The distance from `x m` to the nearest integer. -/
def δ (m : ℕ) : ℝ := ⨅ j : ℤ, |x m - j|

/-- The leading term. -/
def leading (m : ℕ) : ℝ := √((m : ℝ)/2 * 2^m) * (2 : ℝ) ^ (-δ m)

/-- The relative error is of the order `log m / m`. -/
theorem oscillation :
    (fun m : ℕ => (M m : ℝ) / leading m - 1) =O[atTop] fun m : ℕ => Real.log m / m := by
  sorry

/-- The lower and the upper limit. -/
theorem limits :
    liminf (fun m : ℕ => (M m : ℝ) / √(m * 2^m)) atTop = 1/2 ∧
    limsup (fun m : ℕ => (M m : ℝ) / √(m * 2^m)) atTop = 1/√2 := by
  sorry

/-! ## Two-level polytopes -/

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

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

/-- The values of the smaller one of the numbers of vertices and facets. -/
def smallerPolytope (d : ℕ) : Set ℕ :=
  {n | ∃ K : Set (Space d), TwoLevel K ∧ n = min (vertices K).ncard (facets K).ncard}

/-- The largest one in dimension `m + 1` is `2 M m`. -/
theorem polytopes (m : ℕ) : IsGreatest (smallerPolytope (m+1)) (2 * M m) := by
  sorry

/-- The lower and the upper limit for polytopes. -/
theorem polytope_limits :
    liminf (fun d : ℕ => ((sSup (smallerPolytope d) : ℕ) : ℝ) / √(d * 2^d)) atTop = 1/√2 ∧
    limsup (fun d : ℕ => ((sSup (smallerPolytope d) : ℕ) : ℝ) / √(d * 2^d)) atTop = 1 := by
  sorry

end FiniteMath.Verification.ProductOscillation

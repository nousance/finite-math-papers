module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Basic
public import Review.CliqueTopologyProof.LeastPoints

@[expose] public section

/-! # The least number of points of a topology with a given number of open sets

For all but few `k` the difference between this least number and `log₂ k` is known to two terms, and
the same holds for the least number of vertices of a graph with `k` cliques. All logarithms are to
base two. -/

noncomputable section
namespace FiniteMath.Verification.CliqueLeastPoints

open Finset Filter Real
open scoped Classical Topology

/-- The number of open sets of a topology on `n` points. -/
def openCount {n : ℕ} (t : TopologicalSpace (Fin n)) : ℕ := {U : Set (Fin n) | IsOpen[t] U}.ncard

/-- The numbers of open sets of all topologies on `n` points. -/
def T (n : ℕ) : Set ℕ := {k | ∃ t : TopologicalSpace (Fin n), openCount t = k}

/-- The number of cliques of a graph, counting the empty clique. -/
def cliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  #(univ.filter fun S : Finset V => G.IsClique (S : Set V))

/-- All clique counts of graphs on n vertices. -/
def spectrum (n : ℕ) : Finset ℕ := univ.image fun G : SimpleGraph (Fin n) => cliqueCount G

/-- The least number of points of a topology with exactly `k` open sets. -/
def leastPoints (k : ℕ) : ℕ := sInf {n | k ∈ T n}

/-- The least number of vertices of a graph with exactly `k` cliques. -/
def leastVertices (k : ℕ) : ℕ := sInf {n | k ∈ spectrum n}

/-- Every positive `k` occurs for some number of points and of vertices, so the least numbers mean
what they say. -/
theorem attained {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {n | k ∈ T n} (leastPoints k) ∧ IsLeast {n | k ∈ spectrum n} (leastVertices k) := by
  exact CliqueTopology.attained hk

#print axioms attained

def L (k : ℕ) : ℝ := logb 2 (logb 2 k)
def u (k : ℕ) : ℝ := logb 2 (L k)
def v (k : ℕ) : ℝ := logb 2 (u k)

/-- The corollary on the least number of points. There is a constant `C` such that the following
holds for all large `z`. Every `k` with `2^z ≤ k < 2^(z+1)` satisfies the upper bound, and all of
these `k` with at most `2^z/z` exceptions satisfy the lower bound. The same two bounds hold for the
least number of vertices of a graph. As `u - v` tends to infinity, the denominators are positive
for large `z`. -/
theorem least_points : ∃ C : ℝ, ∀ᶠ z : ℕ in atTop, ∀ m ∈ [leastPoints, leastVertices],
    (∀ k : ℕ, 2^z ≤ k → k < 2^(z+1) → (m k : ℝ) ≤ logb 2 k + (L k)^2/(2*(u k - v k - C))) ∧
    ({k : ℕ | 2^z ≤ k ∧ k < 2^(z+1) ∧
      ¬logb 2 k + (L k)^2/(2*(u k - v k + C)) ≤ (m k : ℝ)}.ncard : ℝ) ≤ 2^z/z := by
  exact CliqueTopology.least_points

#print axioms least_points

end FiniteMath.Verification.CliqueLeastPoints

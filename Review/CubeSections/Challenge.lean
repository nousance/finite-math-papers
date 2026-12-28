module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # How many sizes can a section of the binary cube have?

Intersect a real `k`-plane in any finite ambient dimension with the points
whose coordinates are all zero or one. The statements concern the integers
that occur as sizes, and how they compare with the clique counts of graphs on
`k` vertices. -/

noncomputable section
namespace FiniteMath.Review.CubeSections

open Finset Filter Real Module
open scoped Classical Topology

/-- The number of cliques of a graph, counting the empty clique. -/
def cliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  #(univ.filter fun S : Finset V => G.IsClique (S : Set V))

/-- All clique counts of simple graphs on exactly `n` labelled vertices. -/
def spectrum (n : ℕ) : Finset ℕ := univ.image fun G : SimpleGraph (Fin n) => cliqueCount G

/-- Sizes of sections by linear `k`-planes, in every ambient dimension. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- The same for affine planes `o + V`. An empty section has size zero. -/
def sizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (o : Fin n → ℝ),
    finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x - o ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- The members of a set of sizes that are at least `α * 2^k`. -/
def tail (S : ℕ → Set ℕ) (k : ℕ) (α : ℝ) : Set ℕ := {q ∈ S k | α * 2^k ≤ (q:ℝ)}

def graphs (k : ℕ) : Set ℕ := spectrum k

/-- `f k` lies between two positive multiples of `k^e` for large `k`. -/
def HasOrder (e : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ k in atTop, (k+1)^e ≤ C*f k ∧ f k ≤ C*(k+1)^e

/-- There are finitely many sizes, so the cardinalities below mean what they say. -/
theorem finite (k : ℕ) : (sizes k).Finite ∧ linearSizes k ⊆ sizes k := by
  sorry

/-- Every graph on `k` vertices gives a linear section of dimension `k`. -/
theorem graph_sections (k : ℕ) : graphs k ⊆ linearSizes k := by
  sorry

/-- A set of integers that may move with `k` contains few sizes. -/
theorem any_window (S : ℕ → Set ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k : ℕ => ((S k ∩ sizes k).ncard : ℝ) / (δ * 2^k)) atTop (𝓝 0) := by
  sorry

/-- Groenland and Johnston, Conjecture C, with half of the interval missing. -/
theorem conjecture_C (M : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ((Set.Icc 0 (2^(k-M)) ∩ linearSizes k).ncard : ℝ) ≤ 1/2 * 2^(k-M) := by
  sorry

/-- The number of sizes of density at least `α`, for `2^(-d-1) < α ≤ 2^(-d)`. -/
theorem growth {d : ℕ} {α : ℝ} (lo : 1 < α * 2^(d+1)) (hi : α * 2^d ≤ 1) :
    HasOrder (2^d-1) (fun k => (tail graphs k α).ncard) ∧
    HasOrder (2^d-1) (fun k => (tail linearSizes k α).ncard) ∧
    HasOrder (2^d-1) (fun k => (tail sizes k α).ncard) := by
  sorry

/-- From one eighth down, sizes that graphs miss have the full order. -/
theorem missed (d : ℕ) (hd : 3 ≤ d) :
    HasOrder (2^d-1) (fun k => {q ∈ linearSizes k | 2^(k-d) < q ∧ q ∉ graphs k}.ncard) := by
  sorry

/-- At three sixteenths graphs miss a cubic number of sizes. -/
theorem three_sixteenths (k : ℕ) {α : ℝ} (hα : α ≤ 3/16) :
    2 * (k-167).choose 3 ≤ (tail linearSizes k α \ tail graphs k α).ncard := by
  sorry

/-- A linear section of dimension nine that no graph on nine vertices matches. -/
theorem nine : 127 ∈ linearSizes 9 ∧ 127 ∉ graphs 9 := by
  sorry

/-- Every positive integer below a bound of graph type is a size. -/
theorem initial_sizes : ∃ M : ℕ → ℕ, (∀ k y, 1 ≤ y → y ≤ M k → y ∈ linearSizes k) ∧
    ∀ᶠ k : ℕ in atTop,
      let L := logb 2 k
      let u := logb 2 L
      |(k - logb 2 (M k)) - L^2/(2*u) - L^2*logb 2 u/(2*u^2)| ≤ 1024*L^2/u^2 := by
  sorry

end FiniteMath.Review.CubeSections

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Review.SymmLawsEdgesProof.Families

@[expose] public section

/-! # Graphs with a prescribed edge count and a prescribed rank

Low rank at fixed edge density and prescribed entry counts, Proposition 3.1. Rank is the rank of
the real adjacency matrix. The first `a` of the `N₀ = a + b` vertices are active, the other `b`
carry the complete `h`-partite graph of a colouring `c` in which each colour occurs. Thus
`n = a + b + 2`, and `t = r + 2` with `r = a + h` or `r = 2a + h`. -/

noncomputable section
namespace FiniteMath.Verification.SymmLawsEdges
open Finset
open scoped Classical

/-- The real adjacency matrix. -/
def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

/-- `N(n,m,= t)` when `exactRank` is true and `N(n,m,≤ t)` otherwise: the number of graphs on `n`
labelled vertices with `m` edges and this adjacency rank. -/
def count (n m t : ℕ) (exactRank : Bool) : ℕ :=
  {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m ∧
    if exactRank then (adjacency G).rank = t else (adjacency G).rank ≤ t}.ncard

/-- The number of edges of the complete multipartite graph whose parts are the classes of `c`. -/
def partite {b h : ℕ} (c : Fin b → Fin h) : ℕ :=
  (univ.filter fun p : Fin b × Fin b => p.1 < p.2 ∧ c p.1 ≠ c p.2).card

/-- Internal positions free. Here `a = r - h ≥ 3`, an active vertex `i` is joined to all `b`
inactive vertices or to none according to the fixed rule `s`, `f' = a choose 2`,
`W = f' + N₀ - 2a`, and `z` is the number of prescribed edges. A value `y < 0` in the paper
gives an empty binomial, hence no assertion. -/
theorem internal_family (n m t a b h y : ℕ) (hn : n = a + b + 2) (ht : t = a + h + 2) (ha : 3 ≤ a)
    (hh : 2 ≤ h) (c : Fin b → Fin h) (hc : Function.Surjective c) (s : Fin a → Bool)
    (z : ℕ) (hz : z = partite c + b * (univ.filter fun i => s i = true).card)
    (hy : (y:ℤ) = (m:ℤ) - z - 1 - a) :
    (a.choose 2 + (a + b) - 2*a).choose y ≤ count n m t true := by
  subst ht
  exact FiniteMath.SymmLaws.internal ha hh c hc s hn (by
    have e1 : FiniteMath.SymmLaws.partite c = partite c := by unfold FiniteMath.SymmLaws.partite partite; congr!
    have e2 : FiniteMath.SymmLaws.ones s = (univ.filter fun i => s i = true).card := by
      unfold FiniteMath.SymmLaws.ones; rw [card_filter]
    rw [e1, e2]; omega)

/-- All positions meeting an active vertex free. Here `a = (r - h)/2 ≥ 1`,
`f' = a choose 2 + a b` and `W = f' + N₀ - 2a`. The rank condition `t ≤ n` is `a + h ≤ b`. -/
theorem incident_family (n m t a b h y : ℕ) (hn : n = a + b + 2) (ht : t = 2*a + h + 2) (htn : t ≤ n)
    (ha : 1 ≤ a) (hh : 2 ≤ h) (c : Fin b → Fin h) (hc : Function.Surjective c)
    (z : ℕ) (hz : z = partite c) (hy : (y:ℤ) = (m:ℤ) - z - 1 - a) :
    (a.choose 2 + a*b + (a + b) - 2*a).choose y ≤ count n m t true := by
  subst ht
  exact FiniteMath.SymmLaws.incident hh (by omega) c hc hn (by
    have e1 : FiniteMath.SymmLaws.partite c = partite c := by unfold FiniteMath.SymmLaws.partite partite; congr!
    rw [e1]; omega)

end FiniteMath.Verification.SymmLawsEdges

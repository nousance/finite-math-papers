module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Separation.Basic

@[expose] public section

/-! # Finite topologies and clique counts for at most 11 points

This is less than the proposition of the paper. That has the equality for `n ≤ 14`, it says that for
`n = 15` only the clique count 3821 is missing, and its table goes up to `n = 15`. -/

noncomputable section
namespace FiniteMath.Verification.CliqueTopologyEleven

open Finset
open scoped Classical Topology

/-- The number of open sets of a topology on `n` points. -/
def openCount {n : ℕ} (t : TopologicalSpace (Fin n)) : ℕ := {U : Set (Fin n) | IsOpen[t] U}.ncard

/-- The numbers of open sets of all topologies on `n` points. -/
def T (n : ℕ) : Set ℕ := {k | ∃ t : TopologicalSpace (Fin n), openCount t = k}

/-- The numbers of open sets of the T₀ topologies on `n` points. -/
def T₀ (n : ℕ) : Set ℕ := {k | ∃ t : TopologicalSpace (Fin n), @T0Space (Fin n) t ∧ openCount t = k}

/-- The number of cliques of a graph, counting the empty clique. -/
def cliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  #(univ.filter fun S : Finset V => G.IsClique (S : Set V))

/-- All clique counts of graphs on n vertices. -/
def spectrum (n : ℕ) : Finset ℕ := univ.image fun G : SimpleGraph (Fin n) => cliqueCount G

/-- The least integer `k ≥ 2` that is not the number of open sets of a topology on `n` points. -/
def firstMissing (n : ℕ) : ℕ := sInf {k | 2 ≤ k ∧ k ∉ T n}

/-- The first 11 columns of the table for small `n`: `n`, the number of elements of `T₀(n)`, that of
the set of clique counts, and the first missing number. -/
def smallTable : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 3), (2, 2, 2, 5), (3, 4, 4, 7), (4, 8, 8, 11), (5, 16, 16, 19), (6, 30, 30, 29),
    (7, 55, 55, 47), (8, 99, 99, 79), (9, 178, 178, 127), (10, 318, 318, 191), (11, 573, 573, 379)]

/-- The sets for at most 11 points. This is a part of the proposition of the paper, which goes up to
15 points. The numbers of open sets of the T₀ topologies are the clique counts. The table gives the
size of the two sets and the first missing number. All topologies give in addition the integers from
2 to `n`. -/
theorem up_to_11 :
    (∀ n, 1 ≤ n → n ≤ 11 → T₀ n = spectrum n) ∧
    (∀ p ∈ smallTable, (T₀ p.1).ncard = p.2.1 ∧ #(spectrum p.1) = p.2.2.1 ∧
      firstMissing p.1 = p.2.2.2) ∧
    ∀ n, 1 ≤ n → n ≤ 11 → T n = T₀ n ∪ Set.Icc 2 n := by
  sorry

end FiniteMath.Verification.CliqueTopologyEleven

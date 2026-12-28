module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Defs.Basic
public import Review.CliqueTopologyProof.Search16
public import Review.CliqueTopologyProof.Start16

@[expose] public section

/-! # Clique counts that no finite topology has, for every number of points from 16 on

The theorem of the paper also has the clique counts `3821 · 2^(n-15)` for `n ≥ 15`. They are not
stated here. -/

noncomputable section
namespace FiniteMath.Verification.CliqueTopologySearch

open Finset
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

/-- For every `n ≥ 16` the number `8983 · 2^(n-16)` is a clique count on `n` vertices and not the
number of open sets of a topology on `n` points. It lies between `2^(n-3)` and `2^(n-2)`. -/
theorem from_16 {n : ℕ} (hn : 16 ≤ n) :
    8983 * 2^(n-16) ∈ spectrum n ∧ 8983 * 2^(n-16) ∉ T n ∧
    2^(n-3) < 8983 * 2^(n-16) ∧ 8983 * 2^(n-16) < 2^(n-2) := by
  exact ⟨CliqueTopology.mem_from_16 hn, CliqueTopology.Search.not_16 hn, CliqueTopology.size_16 hn⟩

#print axioms from_16

end FiniteMath.Verification.CliqueTopologySearch

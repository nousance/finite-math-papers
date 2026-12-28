module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Basic
public import Review.CliqueTopologyProof.ManyMissing

@[expose] public section

/-! # Clique counts that no finite topology has, for many points

For `n ≥ 1066` some clique counts of graphs on `n` vertices are not the number of open sets of a
topology on `n` points. This part needs no computer. -/

noncomputable section
namespace FiniteMath.Verification.CliqueTopologyGap

open Finset Filter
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

/-- Numbers with six binary digits one and long gaps between them. Any two of `a₁ > a₂ > a₃ > a₄` and
`0` differ by at least 27, `a₁` is at most `2a₄ - 5`, and `m` is at least `a₁ + 896` and larger than
`2a₁`. With `n = m + 3`, the number `k` is a clique count on `n` vertices, it is not the number of
open sets of a topology on `n` points, and it lies between `2^(n-3)` and `2^(n-2)`. -/
theorem by_hand {m a₁ a₂ a₃ a₄ : ℕ} (h₄ : 27 ≤ a₄) (h₃₄ : a₄ + 27 ≤ a₃) (h₂₃ : a₃ + 27 ≤ a₂)
    (h₁₂ : a₂ + 27 ≤ a₁) (close : a₁ + 5 ≤ 2*a₄) (far : a₁ + 896 ≤ m) (half : 2*a₁ < m) :
    let k := 2^m + 2^a₁ + 2^a₂ + 2^a₃ + 2^a₄ + 1
    k ∈ spectrum (m+3) ∧ k ∉ T (m+3) ∧ 2^(m+3-3) < k ∧ k < 2^(m+3-2) := by
  exact ⟨CliqueTopology.hand_graph (by omega) (by omega) (by omega) half,
    CliqueTopology.hand_not h₄ h₃₄ h₂₃ h₁₂ close far half,
    CliqueTopology.hand_size h₄ h₃₄ h₂₃ h₁₂ far⟩

#print axioms by_hand

/-- One such number for every `n ≥ 1066`. -/
theorem from_1066 {n : ℕ} (hn : 1066 ≤ n) :
    2^(n-3) + 2^167 + 2^140 + 2^113 + 2^86 + 1 ∈ spectrum n ∧
    2^(n-3) + 2^167 + 2^140 + 2^113 + 2^86 + 1 ∉ T n := by
  exact CliqueTopology.missing_1066 hn

#print axioms from_1066

/-- At least `(1/3072 - o(1)) n⁴` clique counts on `n` vertices are not the number of open sets of a
topology on `n` points. -/
theorem many_missing : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (1/3072 - ε) * (n:ℝ)^4 ≤ ((spectrum n : Set ℕ) \ T n).ncard := by
  exact CliqueTopology.many

#print axioms many_missing

end FiniteMath.Verification.CliqueTopologyGap

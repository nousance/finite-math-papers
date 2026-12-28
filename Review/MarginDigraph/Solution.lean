module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.MarginDigraphProof.Digraph

@[expose] public section

/-! # Singular regular digraphs

Paper 8, the exponential rate in Corollary 1.2. We obtain an o(n) error in the logarithm.
A d-regular digraph on n labelled vertices has a binary adjacency matrix with d ones per row and column.
Diagonal ones are loops. The cutoff n₀ depends only on η and ε. For digraphs without loops the paper uses
the bounds for the number of perfect matchings of a regular bipartite graph (Kühn, Osthus and Treglown,
Theorem 18, from the theorems of Egorychev, Falikman and Brégman). They are a hypothesis here. -/

noncomputable section
namespace FiniteMath.Verification.MarginDigraph
open Finset
open scoped Nat Classical

/-- All rows and all columns have d ones. -/
def Regular {n : ℕ} (d : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i, #{j | A i j = true} = d) ∧ ∀ j, #{i | A i j = true} = d

/-- There are no loops. -/
def Loopless {n : ℕ} (A : Fin n → Fin n → Bool) : Prop := ∀ i, A i i = false

/-- The adjacency matrix is singular over the reals. -/
def Singular {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  (Matrix.of fun i j => if A i j then (1 : ℝ) else 0).det = 0

/-- The probability that a uniform d-regular digraph on n vertices is singular, loops allowed. -/
def singularLoops (n d : ℕ) : ℝ :=
  (#{A : Fin n → Fin n → Bool | Regular d A ∧ Singular A} : ℝ) / #{A : Fin n → Fin n → Bool | Regular d A}

/-- The probability that a uniform d-regular digraph on n vertices without loops is singular. -/
def singularLoopless (n d : ℕ) : ℝ :=
  (#{A : Fin n → Fin n → Bool | (Regular d A ∧ Loopless A) ∧ Singular A} : ℝ) /
    #{A : Fin n → Fin n → Bool | Regular d A ∧ Loopless A}

/-- The cited theorem. A d-regular bipartite graph with n vertices on each side has at least
n! (d/n)^n and at most (d!)^(n/d) perfect matchings. -/
def MatchingBounds : Prop :=
  ∀ n d : ℕ, 1 ≤ d → ∀ G : Fin n → Fin n → Bool, Regular d G →
    (n ! : ℝ) * ((d : ℝ) / n) ^ n ≤ #{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} ∧
    (#{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} : ℝ) ≤ (d ! : ℝ) ^ ((n : ℝ) / d)

/-- Exponential rate in Corollary 1.2 with loops allowed. -/
theorem loops_allowed {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → (d : ℝ) ≤ (1 - η) * n →
      (n.choose d : ℝ) ^ (-(1 + ε)) ≤ singularLoops n d ∧ singularLoops n d ≤ (n.choose d : ℝ) ^ (-(1 - ε)) := by
  intro ε hε
  obtain ⟨n₁, h1⟩ := _root_.MarginDigraph.singular_lower hη hη1 hε
  obtain ⟨n₂, h2⟩ := _root_.MarginDigraph.first_rate hη hη1 ε hε
  exact ⟨max n₁ n₂, fun n d hn a b => ⟨h1 n d (by omega) a b, h2 n d (by omega) a b⟩⟩

/-- Exponential rate in Corollary 1.2 with loops forbidden. -/
theorem loops_forbidden (cited : MatchingBounds) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → (d : ℝ) ≤ (1 - η) * n →
      (n.choose d : ℝ) ^ (-(1 + ε)) ≤ singularLoopless n d ∧
        singularLoopless n d ≤ (n.choose d : ℝ) ^ (-(1 - ε)) := by
  intro ε hε
  obtain ⟨n₀, h⟩ := _root_.MarginDigraph.digraphs (cited := cited) hη hη1 (_root_.MarginDigraph.first_rate hη hη1) ε hε
  refine ⟨n₀, fun n d hn a b => ?_⟩
  have := (h n d hn a b).2 false
  rw [_root_.MarginDigraph.cond_eq] at this
  exact this

end FiniteMath.Verification.MarginDigraph

#print axioms FiniteMath.Verification.MarginDigraph.loops_forbidden

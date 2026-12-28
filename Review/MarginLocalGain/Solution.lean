module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Review.MarginGainProof.Answer

@[expose] public section

/-! # A strict saving outside the link patterns

Paper 8, Lemma 14.2. A regular table of density p is a binary m by n table with row sums a = pn
and column sums c = pm, and pr is the uniform law on these tables. H is the binary entropy with the
natural logarithm. The exceptional events have probability at most exp(-knH - Cn), where C > 0 and the
cutoff for n depend on k, lam, eta (and tau) only. -/

noncomputable section
namespace FiniteMath.Verification.MarginLocalGain
open Finset
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | X i j = true} = a) ∧ ∀ j, #{i | X i j = true} = c

/-- The rank deficiency D = m - rk X, with the rank over the reals. -/
def deficiency {m n : ℕ} (X : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{X : Fin m → Fin n → Bool | Regular a c X ∧ E X} : ℝ) /
    #{X : Fin m → Fin n → Bool | Regular a c X}

/-- Two rows are linked if they are equal or, at density one half, complementary. -/
def Linked {m n : ℕ} (p : ℝ) (X : Fin m → Fin n → Bool) (i i' : Fin m) : Prop :=
  X i = X i' ∨ p = 1 / 2 ∧ ∀ j, X i j = !X i' j

/-- A forest with k edges on the rows, all of them links. -/
def LinkForest {m n : ℕ} (p : ℝ) (k : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  ∃ G : SimpleGraph (Fin m), G.IsAcyclic ∧ G.edgeSet.ncard = k ∧ ∀ i i', G.Adj i i' → Linked p X i i'

/-- The transposed table. -/
def transposed {m n : ℕ} (X : Fin m → Fin n → Bool) : Fin n → Fin m → Bool := fun j i => X i j

/-- The event S_tau for a square: the row space or the column space of Z = X - p contains a nonzero
vector with entries -1, 0, 1 and at most tau n nonzero entries. -/
def Sparse {n : ℕ} (τ p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  ∃ w : Fin n → ℝ, w ≠ 0 ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ (#{i | w i ≠ 0} : ℝ) ≤ τ * n ∧
    (w ∈ Submodule.span ℝ (Set.range fun i j => (if X i j then (1 : ℝ) else 0) - p) ∨
      w ∈ Submodule.span ℝ (Set.range fun j i => (if X i j then (1 : ℝ) else 0) - p))

/-- Lemma 14.2, Part 1. For m < n, outside the exceptional event, every table with D ≥ k has a
forest of k row links. -/
theorem rectangle {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m < n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        pr m n a c (fun X => k ≤ deficiency X ∧ ¬ LinkForest p k X) ≤
          Real.exp (-(k * n * Real.binEntropy p) - C * n) := 
  MarginGain.Answer.rectangle hl hη hk

/-- Lemma 14.2, Part 2. For m = n, outside the exceptional event, every table with D = k has a forest
of k row links or of k column links, with the additional assumption S_tau when k = 1. -/
theorem square {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hτ1 : τ < η * (1 - η))
    (hτ2 : Real.binEntropy τ + τ * Real.log 2 < Real.binEntropy η) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (fun X => deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧
          ¬ LinkForest p k X ∧ ¬ LinkForest p k (transposed X)) ≤
        Real.exp (-(k * n * Real.binEntropy p) - C * n) := 
  MarginGain.Answer.square hη hτ hτ1 hτ2 hk

end FiniteMath.Verification.MarginLocalGain

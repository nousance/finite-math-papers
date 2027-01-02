module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Bounds.Basic
public import Review.BallsFourProof.Four

@[expose] public section

/-! # What erasure recovery buys at order four

Companion to Paper 8, Rank distance in regular binary matrices, the example at order four with two
ones on every line. The largest family of tables that can be told apart after erasing any three
rows or any three columns has six members. The largest family with pairwise difference rank at
least three has three members. -/

noncomputable section
namespace FiniteMath.Verification.BallsFour
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- All line sums are d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def tables (n d : ℕ) : Finset (Table n) := univ.filter fun X => Regular X d

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- No two members agree outside three rows, and no two agree outside three columns. -/
def Erasable (K : Finset (Table 4)) : Prop := ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → ∀ I : Finset (Fin 4), #I = 3 →
  (¬ ∀ i, i ∉ I → ∀ j, Y i j = X i j) ∧ ¬ ∀ j, j ∉ I → ∀ i, Y i j = X i j

/-- Erasing any three rows or any three columns: the best family has size six. -/
theorem erasure_max : IsGreatest {m | ∃ K ⊆ tables 4 2, Erasable K ∧ #K = m} 6 := ⟨BallsFr.six_ge, fun _ ⟨_, h1, h2, h3⟩ => h3 ▸ BallsFr.six_le h1 h2⟩

/-- Pairwise difference rank at least three: the best family has size three. -/
theorem rank_max : IsGreatest {m | ∃ K ⊆ tables 4 2,
    (∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → 3 ≤ (difference Y X).rank) ∧ #K = m} 3 := ⟨BallsFr.three_ge, fun _ ⟨_, h1, h2, h3⟩ => h3 ▸ BallsFr.three_le h1 h2⟩

end FiniteMath.Verification.BallsFour

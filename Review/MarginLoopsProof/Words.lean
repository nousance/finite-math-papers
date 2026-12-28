module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # The words of the statement file -/

noncomputable section
namespace MarginLoops.Answer
open Finset
open scoped Nat Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (Y : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | Y i j = true} = a) ∧ ∀ j, #{i | Y i j = true} = c

/-- The probability of E for a uniform square table with a ones in every row and column. -/
def pr (n a : ℕ) (E : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  (#{Y : Fin n → Fin n → Bool | Regular a a Y ∧ E Y} : ℝ) / #{Y : Fin n → Fin n → Bool | Regular a a Y}

/-- All diagonal entries equal b. -/
def Diagonal {n : ℕ} (b : Bool) (Y : Fin n → Fin n → Bool) : Prop := ∀ i, Y i i = b

/-- The conditional probability of E given Z. -/
def cond (n a : ℕ) (E Z : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  pr n a (fun Y => E Y ∧ Z Y) / pr n a Z

/-- The cited theorem. A d-regular bipartite graph with n vertices on each side has at least
n! (d/n)^n and at most (d!)^(n/d) perfect matchings. -/
def MatchingBounds : Prop :=
  ∀ n d : ℕ, 1 ≤ d → ∀ G : Fin n → Fin n → Bool, Regular d d G →
    (n ! : ℝ) * ((d : ℝ) / n) ^ n ≤ #{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} ∧
    (#{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} : ℝ) ≤ (d ! : ℝ) ^ ((n : ℝ) / d)

end MarginLoops.Answer

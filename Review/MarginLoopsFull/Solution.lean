module

public import Review.MatchingProof.Bounds
public import Review.MarginLoopsProof.Loops
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # Removing loops

Paper 8, Proposition 13.1, without any hypothesis. The bounds for the number of perfect matchings of a regular
bipartite graph, which the paper cites from Kühn, Osthus and Treglown (Theorem 18, from the theorems of
Egorychev, Falikman and Brégman), are the first statement. -/

noncomputable section
namespace FiniteMath.Verification.MarginLoopsFull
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

/-- The cited bounds. A d-regular bipartite graph with n vertices on each side has at least
n! (d/n)^n and at most (d!)^(n/d) perfect matchings. -/
theorem matching_bounds (n d : ℕ) (hd : 1 ≤ d) (G : Fin n → Fin n → Bool) (h : Regular d d G) :
    (n ! : ℝ) * ((d : ℝ) / n) ^ n ≤ #{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} ∧
    (#{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} : ℝ) ≤ (d ! : ℝ) ^ ((n : ℝ) / d) := by
  convert _root_.Matching.bounds n d hd G ?_ ?_
  · convert h.1
  · convert h.2

/-- Proposition 13.1, for the condition that all diagonal entries are b. -/
theorem loopless {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : ∃ C > (0 : ℝ), ∀ n a : ℕ, 1 ≤ n →
    ∀ p, η ≤ p → p ≤ 1 - η → (a : ℝ) = p * n → ∀ E : (Fin n → Fin n → Bool) → Prop,
      (∀ (τ : Equiv.Perm (Fin n)) Y, E Y → E fun i j => Y i (τ j)) → ∀ b : Bool,
        (n : ℝ) ^ (-C) * pr n a E ≤ cond n a E (Diagonal b) ∧ cond n a E (Diagonal b) ≤ (n : ℝ) ^ C * pr n a E :=
  _root_.MarginLoops.Answer.loopless (fun n d hd G h => matching_bounds n d hd G h) hη hη1

end FiniteMath.Verification.MarginLoopsFull

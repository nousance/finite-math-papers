module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Choose.Basic
public import Review.BallsStabilityProof.Stable

@[expose] public section

/-! # Near the maximum almost every row lies in a full block

Companion to Paper 8, The largest rank balls in regular binary matrices, Proposition 6.2. The table
is a square with every line sum equal to d. A full block is an all-one square of side d. -/

noncomputable section
namespace FiniteMath.Verification.BallsStability
open Finset
open scoped Classical

abbrev Board (ι : Type) := ι → ι → Bool

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def row (X : Board ι) (i : ι) : Finset ι := univ.filter (fun j => X i j = true)
def col (X : Board ι) (j : ι) : Finset ι := univ.filter (fun i => X i j = true)

/-- Every line sum is d. -/
def Regular (X : Board ι) (d : ℕ) : Prop :=
  (∀ i, (row X i).card = d) ∧ (∀ j, (col X j).card = d)

def realTable (X : Board ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if X i j then 1 else 0

/-- The nonzero moves: other tables with the same line sums at rank distance one. -/
def changes (X : Board ι) (d : ℕ) : Finset (Board ι) :=
  univ.filter fun Y => Regular Y d ∧ Y ≠ X ∧ (realTable Y - realTable X).rank ≤ 1

/-- Row i belongs to an all-one square of side d. -/
def InFullBlock (X : Board ι) (d : ℕ) (i : ι) : Prop :=
  ∃ I J : Finset ι, I.card = d ∧ J.card = d ∧ i ∈ I ∧ ∀ i' ∈ I, ∀ j ∈ J, X i' j = true

/-- The right side of (8): (nq / 2d²) (binom(2d, d) - 1)² with q = n - d. -/
def bound (n d : ℕ) : ℝ := n * (n - d) / (2 * d ^ 2) * ((Nat.choose (2 * d) d : ℝ) - 1) ^ 2

/-- With at least a fraction 1 - δ of the bound in nonzero moves, at most 25 δ n rows are outside
full blocks. -/
theorem stability (X : Board ι) (d : ℕ) (hd : 0 < d) (hX : Regular X d) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : (1 - δ) * bound (Fintype.card ι) d ≤ (changes X d).card) :
    ((univ.filter fun i => ¬ InFullBlock X d i).card : ℝ) ≤ 25 * δ * Fintype.card ι := by
  have key := BallsStab.stable X d hd hX δ hδ h
  have e : univ.filter (fun i => ¬ InFullBlock X d i) =
      univ.filter fun i => ¬ BallsStab.Full X d i := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact not_congr (BallsStab.full_iff hd hX i).symm
  rw [e]
  exact key

end FiniteMath.Verification.BallsStability

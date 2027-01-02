module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Review.SquaresAtomsProof.Atoms

@[expose] public section

/-! # One bound for a new column

Companion to Paper 8, What makes a dense random regular digraph singular?, Section 4.1. The energy
T(v) of an array v of residues modulo q bounds the probability of any prescribed inner product of a
random column with v. The entries of the column are independent and one with probability p, where
η ≤ p ≤ 1 - η, and κ = η / 8. -/

noncomputable section
namespace FiniteMath.Verification.SquaresAtoms
open Finset
open scoped Classical

variable {n q : ℕ}

/-- The distance of x / q to the nearest integer. -/
def dist (x : ZMod q) : ℝ := |(x.valMinAbs : ℝ)| / q

/-- The maximum over b of the mean over z of exp(-κ ∑ i, ‖z (v i - v b) / q‖ ^ 2). -/
def T [NeZero q] (κ : ℝ) (v : Fin n → ZMod q) : ℝ :=
  ⨆ b, 1 / q * ∑ z : ZMod q, Real.exp (-κ * ∑ i, dist (z * (v i - v b)) ^ 2)

/-- The probability that the inner product of a column with v is t. -/
def innerProb (p : ℝ) (v : Fin n → ZMod q) (t : ZMod q) : ℝ :=
  ∑ x : Fin n → Bool, if ∑ i, (if x i then v i else 0) = t then ∏ i, (if x i then p else 1 - p) else 0

/-- Translating all entries by one residue preserves T. -/
theorem translate [NeZero q] (κ : ℝ) (v : Fin n → ZMod q) (c : ZMod q) :
    T κ (fun i => v i + c) = T κ v := SquaresAt.T_translate κ v c

/-- The probability of any prescribed inner product is at most T. -/
theorem inner_product [NeZero q] (hn : 0 < n) {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p)
    (p2 : p ≤ 1 - η) (v : Fin n → ZMod q) (t : ZMod q) : innerProb p v t ≤ T (η / 8) v := SquaresAt.atom_le hn hη hη1 p1 p2 v t

end FiniteMath.Verification.SquaresAtoms

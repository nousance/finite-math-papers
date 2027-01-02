module

public import Review.ExpansionProof.LinkRankReview
public import Review.ExpansionProof.LinkFiberReview
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! # Exact counts of sign arrays of small rank

Every array of signs `±1` is counted once and the rank is over the reals. A witness is a space
of allowed columns of codimension `k` that contains `2^(m-k)` sign vectors, the largest number
possible, and contains every column of the array. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkRank

open Filter Finset Module Topology
open scoped Classical Matrix

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)
abbrev Board (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {m n : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def board (x : Fin m → Fin n → Bool) : Board m n := Matrix.of fun i j => if x i j then 1 else -1

def Maximal (k : ℕ) (V : Space m) : Prop :=
  finrank ℝ V + k = m ∧ (univ.filter fun y : Fin m → Bool => signs y ∈ V).card = 2^(m-k)

def Fits (V : Space m) (A : Board m n) : Prop := ∀ j, (fun i => A i j) ∈ V

/-- Some maximal space of codimension `k` explains the rows of `A`. -/
def Witness (k : ℕ) (A : Board m n) : Prop := ∃ V : Space m, Maximal k V ∧ Fits V A

/-- The arrays of rank `d` with the property `E`. -/
def count (m n d : ℕ) (E : Board m n → Prop) : ℕ :=
  (univ.filter fun x : Fin m → Fin n → Bool => (board x).rank = d ∧ E (board x)).card

def ranked (m n d : ℕ) : ℕ := count m n d fun _ => True

/-- Signed partitions of `m` labels into `a` blocks. -/
def blocks (m a : ℕ) : ℕ := if a ≤ m then 2^(m-a) * Nat.stirlingSecond m a else 0

/-- Two rows agree up to a global sign. -/
def Same (A : Board m n) (i j : Fin m) : Prop := A i = A j ∨ A i = -A j

/-- The number of distinct rows up to sign: count each class at its least label. -/
def types (A : Board m n) : ℕ := (univ.filter fun i => ∀ j < i, ¬ Same A i j).card

/-- Arrays of rank `d` with exactly `a` row types and `b` column types. -/
def sector (m n d a b : ℕ) : ℕ := count m n d fun A => types A = a ∧ types Aᵀ = b

/-- Exactly one of the two sides has a witness at deficiency two. -/
def OneSide (A : Board m m) : Prop := (Witness 2 A ∧ ¬ Witness 2 Aᵀ) ∨ (Witness 2 Aᵀ ∧ ¬ Witness 2 A)

def Both (A : Board m m) : Prop := Witness 2 A ∧ Witness 2 Aᵀ

def Neither (A : Board m m) : Prop := ¬ Witness 2 A ∧ ¬ Witness 2 Aᵀ

/-- The spaces of three equal or opposite labels, all others free. -/
def Triple (V : Space m) : Prop := Maximal 2 V ∧ (univ.filter fun i => Pi.single i (1:ℝ) ∉ V).card = 3

/-- The spaces of two disjoint pairs of equal or opposite labels, all others free. -/
def TwoPairs (V : Space m) : Prop := Maximal 2 V ∧ (univ.filter fun i => Pi.single i (1:ℝ) ∉ V).card = 4

/-- Occurrences on both sides, summed over all arrays. -/
def occurrences (P : Space m → Prop) : ℕ :=
  ∑ x : Fin m → Fin m → Bool,
    ({V | P V ∧ Fits V (board x)}.ncard + {V | P V ∧ Fits V (board x)ᵀ}.ncard)

/-- The five-by-five array of the paper. -/
def five : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 1, 1, -1, -1; 1, -1, -1, 1, 1; -1, 1, -1, 1, -1; -1, -1, 1, -1, 1; 1, 1, 1, 1, 1]

end FiniteMath.Verification.ExpansionLinkRank
end

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

@[expose] public section

/-! # The definitions of the statement file `ExpansionSuppShares` -/

noncomputable section
namespace FiniteMath.Verification.ExpansionSuppShares

open Module Finset
open scoped Classical

/-- The number `q_c(t)`. The limiting share of a signed triple is `q_c(t)/(q + q_c(t))`. -/
def threshold (t : ℝ) : ℝ :=
  (Real.exp (12*t) + 3 * Real.exp (-4*t)) / (3 * Real.cosh (4*t) ^ 2)

/-- The same number as a function of `u = exp(8t)`. -/
def curve (u : ℝ) : ℝ := 4 * √u * (u^2 + 3) / (3 * (u+1)^2)

/-- The limiting share of a signed triple. -/
def share (q t : ℝ) : ℝ := threshold t / (q + threshold t)

/-- A plane of relations between m rows. -/
abbrev Plane (m : ℕ) := Submodule ℝ (Fin m → ℝ)

/-- An array with entries 0, 1, 2, which stand for the values 0, 1, -1. -/
abbrev Draw (m n : ℕ) := Matrix (Fin m) (Fin n) (Fin 3)

variable {m n : ℕ}

def letter : Fin 3 → ℝ := ![0, 1, -1]

/-- The law of one entry: zero with probability ρ, and signs with bias δ. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def real (x : Draw m n) : Matrix (Fin m) (Fin n) ℝ := x.map letter

/-- The law of a matrix with independent entries. -/
def law (ρ δ : ℝ) (x : Draw m n) : ℝ := ∏ i, ∏ j, entry ρ δ (x i j)

def pr (ρ δ : ℝ) (E : Set (Draw m n)) : ℝ := ∑ x, if x ∈ E then law ρ δ x else 0

def Satisfies (H : Plane m) (y : Fin m → ℝ) : Prop := ∀ u ∈ H, ∑ i, u i * y i = 0

/-- The probability that one random column satisfies every relation in H. -/
def mass (ρ δ : ℝ) (H : Plane m) : ℝ :=
  ∑ y : Fin m → Fin 3, if Satisfies H fun i => letter (y i) then ∏ i, entry ρ δ (y i) else 0

/-- The mass under fair signs, normalized by the largest mass in this dimension. -/
def beta (H : Plane m) : ℝ := 2 ^ finrank ℝ H * mass 0 0 H

/-- The planes above half the leading mass. -/
def listed (m d : ℕ) : Set (Plane m) := {H | finrank ℝ H = d ∧ 1/2 < beta H}

/-- A witness is a plane of relations between rows, or one between columns. -/
abbrev Witness (m n : ℕ) := Plane m ⊕ Plane n

/-- The full list. Relations between columns are counted for squares only. -/
def full (d m n : ℕ) : Set (Witness m n) :=
  {w | match w with
    | .inl H => H ∈ listed m d
    | .inr H => m = n ∧ H ∈ listed n d}

def Holds (w : Witness m n) (x : Draw m n) : Prop :=
  match w with
  | .inl H => ∀ j, Satisfies H fun i => real x i j
  | .inr H => ∀ i, Satisfies H fun j => real x i j

/-- Matrices with at least one witness in the list L. -/
def union (L : Set (Witness m n)) : Set (Draw m n) := {x | ∃ w ∈ L, Holds w x}

/-- The number of witnesses of a matrix in the list L. -/
def number (L : Set (Witness m n)) (x : Draw m n) : ℕ := {w ∈ L | Holds w x}.ncard

/-- Rank at most `m - d`. -/
def tail (d m n : ℕ) : Set (Draw m n) := {x | (real x).rank + d ≤ m}

/-- Total variation distance. -/
def tv (P Q : Draw m n → ℝ) : ℝ := (∑ x, |P x - Q x|) / 2

/-- The conditional law given E. -/
def given (ρ δ : ℝ) (E : Set (Draw m n)) (x : Draw m n) : ℝ :=
  if x ∈ E then law ρ δ x / pr ρ δ E else 0

/-- The probability of a witness: the mass of one column or row to the power of
their number. -/
def weight (ρ δ : ℝ) (w : Witness m n) : ℝ :=
  match w with
  | .inl H => mass ρ δ H ^ n
  | .inr H => mass ρ δ H ^ m

/-- Choose a witness from L with probability proportional to its weight, then draw
the matrix conditioned on that witness. -/
def mixture (ρ δ : ℝ) (L : Set (Witness m n)) (x : Draw m n) : ℝ :=
  ∑ᶠ w ∈ L, weight ρ δ w / (∑ᶠ v ∈ L, weight ρ δ v) * given ρ δ {x | Holds w x} x

/-- Rows i and k are equal up to one sign. -/
def Tied (x : Draw m n) (i k : Fin m) : Prop :=
  (∀ j, real x i j = real x k j) ∨ ∀ j, real x i j = - real x k j

end FiniteMath.Verification.ExpansionSuppShares

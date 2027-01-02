module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

/-! # The share of a signed triple, and the example with three rows of length four

Two finite steps of the supplement to Paper 4. The limiting share of a signed triple, among
square sign matrices of corank two, increases with the bias of the signs. For three fair sign
rows of length four the listed planes cover every dependent matrix, but the rule which first
draws a witness still has distance 7/88 from the conditional law. -/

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

/-- With `u = exp(8t)` the number `q_c(t)` is `4 √u (u^2+3) / (3 (u+1)^2)`. -/
theorem substitution (t : ℝ) : threshold t = curve (Real.exp (8*t)) := by
  sorry

/-- The derivative in u, with the sign of `(u-1)(u^2+6u-3)`, which is positive for `u > 1`. -/
theorem derivative {u : ℝ} (hu : 0 < u) :
    HasDerivAt curve (2 * ((u-1) * (u^2+6*u-3)) / (3 * √u * (u+1)^3)) u ∧
      (1 < u → 0 < (u-1) * (u^2+6*u-3)) := by
  sorry

/-- For fixed `q > 0` the share of a triple increases for `t ≥ 0`. -/
theorem growth {q : ℝ} (hq : 0 < q) : StrictMonoOn (share q) (Set.Ici 0) := by
  sorry

/-- At zero bias there is a tie for `q = 4/3`. The set of q for which a triple is more
probable is the interval from 0 to `q_c(t)`. It grows strictly with t. -/
theorem region : (∀ q, 0 < q → (share q 0 = 1/2 ↔ q = 4/3)) ∧
    (∀ t, {q | 0 < q ∧ 1/2 < share q t} = Set.Ioo 0 (threshold t)) ∧
    ∀ s t, 0 ≤ s → s < t →
      {q | 0 < q ∧ 1/2 < share q s} ⊂ {q | 0 < q ∧ 1/2 < share q t} := by
  sorry

/-- A plane contains at most four sign vectors. -/
theorem four (V : Submodule ℝ (Fin n → ℝ)) (hV : finrank ℝ V = 2) :
    {y | y ∈ V ∧ ∀ i, y i = 1 ∨ y i = -1}.ncard ≤ 4 := by
  sorry

/-- Three sign rows of any length are dependent only if two of them are equal up to sign. -/
theorem pair (x : Draw 3 n) (hx : ∀ i j, x i j ≠ 0) :
    (real x).rank ≤ 2 ↔ ∃ i k, i ≠ k ∧ Tied x i k := by
  sorry

/-- A signed triple of length four satisfies three witnesses. -/
theorem triple (x : Draw 3 4) (hx : ∀ i j, x i j ≠ 0) (h : ∀ i k, Tied x i k) :
    number (full 1 3 4) x = 3 := by
  sorry

/-- The three-by-four example with fair signs. The union of the listed witnesses has
probability 11/32 and equals the event of rank at most two up to probability zero. The sum of
the witness masses is 3/8. The mixture has distance 7/88 from the conditional law. -/
theorem example_three_four :
    pr 0 0 (union (full 1 3 4)) = 11/32 ∧ pr 0 0 (tail 1 3 4) = 11/32 ∧
    pr 0 0 (tail 1 3 4 ∩ (union (full 1 3 4))ᶜ) = 0 ∧
    ∑ᶠ w ∈ full 1 3 4, weight 0 0 w = 3/8 ∧ ∑ᶠ H ∈ listed 3 1, mass 0 0 H ^ 4 = 3/8 ∧
    tv (given 0 0 (tail 1 3 4)) (mixture 0 0 (full 1 3 4)) = 7/88 := by
  sorry

end FiniteMath.Verification.ExpansionSuppShares

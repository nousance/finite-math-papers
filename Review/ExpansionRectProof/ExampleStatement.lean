module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# The boundary in a concrete rectangle

The matrix has n−2 rows and n columns and the target rank is t = n−4. Thus
the row defect is a = 2 and the column defect is b = 4. Below, n = t+4.
The four rows of the table and the closed form of the column sum are stated
separately.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectExample

open Filter Module Finset Topology
open scoped Classical

/-- A space of allowed columns, or of allowed rows after transposition. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

/-- The mass of V under independent fair signs. -/
def fairMass (V : Space m) : ℝ :=
  (((univ : Finset (Fin m → Bool)).filter fun y => signs y ∈ V).card : ℝ) / 2^m

/-- The grid is {−1,0,1} when D is true and {−1,1} when D is false. The
space is spanned by its grid points, has codimension at least k and has
mass at least B under independent fair signs. -/
def Admissible (D : Bool) (B : ℝ) (k : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧
    ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} = V ∧
  finrank ℝ V + k ≤ m ∧ B ≤ fairMass V

/-- The recursion for the weights, starting with the largest spaces. -/
def WeightedList (D : Bool) (B : ℝ) (k : ℕ) (L : Finset (Space m)) (w : Space m → ℝ) : Prop :=
  (∀ V, V ∈ L ↔ Admissible D B k V) ∧
  ∀ V ∈ L, (∑ U ∈ L with V ≤ U, w U) = 1

/-- The masses of the letters 0, +1 and −1, in this order. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The mass of V under the actual product law. -/
def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3,
    if (fun i => ![(0:ℝ),1,-1] (y i)) ∈ V then ∏ i, entry ρ δ (y i) else 0

/-- Z m k l is the weighted sum of the l-th powers of the actual masses
over the spaces of codimension at least k in dimension m. -/
def Represents (D : Bool) (B : ℝ) (Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ m k : ℕ,
    (∃ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w) ∧
    ∀ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w →
      ∀ (l : ℕ) (ρ δ : ℝ), Z m k l ρ δ = ∑ V ∈ L, w V * mass ρ δ V ^ l

/-- The matrix has m rows and n columns. -/
def rankProbability (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => ![(0:ℝ),1,-1] (x j i)
    if P A.rank then ∏ j, ∏ i, entry ρ δ (x j i) else 0

/-- The n columns fall into classes f = j. Column i is the vector z of its
class, with sign e i. -/
def copySpace {n k : ℕ} (f : Fin n → Fin k) (e : Fin n → Bool) : Space n where
  carrier := {x | ∃ z : Fin k → ℝ, ∀ i, x i = signs e i * z (f i)}
  add_mem' := by
    rintro _ _ ⟨z, hz⟩ ⟨w, hw⟩
    exact ⟨z + w, fun i => by simp only [Pi.add_apply, hz i, hw i, mul_add]⟩
  zero_mem' := ⟨0, fun i => by simp⟩
  smul_mem' := by
    rintro c _ ⟨z, hz⟩
    exact ⟨c • z, fun i => by simp only [Pi.smul_apply, smul_eq_mul, hz i, mul_left_comm]⟩

end FiniteMath.Verification.ExpansionRectExample
end

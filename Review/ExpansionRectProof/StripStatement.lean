module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# The padding of rows and the two strips of fresh entries

Two steps in the proofs of the rank expansions for rectangular matrices. The first adds
independent rows while the number of columns stays fixed. The second tests the relations
of a square on the remaining columns and on the remaining rows. Relations and ranks are
defined for arbitrary real matrices. The random matrix has independent entries 0, +1 and
−1 with masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ).
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectSteps

open Filter Module Finset
open scoped Classical Matrix

variable {m n l : ℕ}

/-! ## Relations and local witnesses -/

/-- The span of the full rows with labels in I. -/
def rowSpan (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (A.row '' (I : Set (Fin m)))

/-- Some set of at most k s full rows has rank at most its size minus k. -/
def LocalWitness (k s : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ I : Finset (Fin m), I.card ≤ k * s ∧ finrank ℝ (rowSpan A I) + k ≤ I.card

/-- The labels with a nonzero coefficient. -/
def support (u : Fin m → ℝ) : Finset (Fin m) := univ.filter fun i => u i ≠ 0

/-- Rank at most t, and some left relation has more than s nonzero
coefficients. Shorter relations may coexist. -/
def LongRelation (t s : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  A.rank ≤ t ∧ ∃ u : Fin m → ℝ, u ᵥ* A = 0 ∧ s < (support u).card

/-! ## The entry law -/

/-- The masses of the letters 0, +1 and −1, in this order. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The largest entry mass. -/
def largest (ρ δ : ℝ) : ℝ := max ρ (max ((1-ρ)*(1/2+δ)) ((1-ρ)*(1/2-δ)))

/-- The matrix of a sample. The sample lists the columns. -/
def matrix (x : Fin n → Fin m → Fin 3) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => ![(0:ℝ),1,-1] (x j i)

/-- The mean of f for independent entries. -/
def mean (m n : ℕ) (ρ δ : ℝ) (f : Matrix (Fin m) (Fin n) ℝ → ℝ) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3, (∏ j, ∏ i, entry ρ δ (x j i)) * f (matrix x)

/-- The probability of E for independent entries. -/
def probability (m n : ℕ) (ρ δ : ℝ) (E : Matrix (Fin m) (Fin n) ℝ → Prop) : ℝ :=
  mean m n ρ δ fun A => if E A then 1 else 0

/-- The probability that an independent column is orthogonal to u. -/
def zeroMass (ρ δ : ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ y : Fin m → Fin 3, if (∑ i, u i * ![(0:ℝ),1,-1] (y i)) = 0 then ∏ i, entry ρ δ (y i) else 0

/-- The exceptional event on a square. Some long left relation is orthogonal to a fresh
column with probability above p. -/
def Exceptional (ρ δ p : ℝ) (s : ℕ) (W : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ u : Fin m → ℝ, u ᵥ* W = 0 ∧ s < (support u).card ∧ p < zeroMass ρ δ u

/-- The spaces in the sum Z_θ(m,k,·). The grid is {−1,0,1} when D is true and {−1,1} when
D is false. The space is spanned by its grid points, has codimension at least k and has
mass at least θ under independent fair signs. -/
def Listed (D : Bool) (θ : ℝ) (k : ℕ) (V : Submodule ℝ (Fin m → ℝ)) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧
    ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} = V ∧
  finrank ℝ V + k ≤ m ∧
  θ ≤ (((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1:ℝ) else -1) ∈ V).card : ℝ) / 2^m

/-! ## Two strips of fresh entries -/

/-- The retained square event. The square is singular, every nonzero relation on either side
has more than s nonzero coefficients, and there is no zero line and no equal or opposite
pair of lines in either orientation. -/
def Retained (s : ℕ) (Q : Matrix (Fin l) (Fin l) ℝ) : Prop :=
  Q.det = 0 ∧
  (∀ u, u ᵥ* Q = 0 → u ≠ 0 → s < (support u).card) ∧
  (∀ v, Q *ᵥ v = 0 → v ≠ 0 → s < (support v).card) ∧
  (∀ i, Q i ≠ 0 ∧ Qᵀ i ≠ 0) ∧
  ∀ i j, i ≠ j → Q i ≠ Q j ∧ Q i ≠ -Q j ∧ Qᵀ i ≠ Qᵀ j ∧ Qᵀ i ≠ -Qᵀ j

end FiniteMath.Verification.ExpansionRectSteps
end

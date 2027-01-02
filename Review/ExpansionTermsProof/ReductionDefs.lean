module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic

@[expose] public section

/-! # The definitions of the statement file `ExpansionTermsReduction` -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module Topology Matrix MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {m n d N : ℕ}

/-- The values 0, 1 and -1 of an entry. -/
def letter : Fin 3 → ℝ := ![0, 1, -1]

/-- The law of an entry: zero with probability `ρ`, and signs with bias `δ`. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1 - ρ) * (1/2 + δ), (1 - ρ) * (1/2 - δ)]

/-- The parameters of a law. -/
def IsLaw (ρ δ : ℝ) : Prop := 0 ≤ ρ ∧ ρ ≤ 1 ∧ |δ| ≤ 1/2

/-- An array of symbols for the entries of a matrix. -/
abbrev Draw (m n : ℕ) := Matrix (Fin m) (Fin n) (Fin 3)

def real (x : Draw m n) : Matrix (Fin m) (Fin n) ℝ := x.map letter

/-- The probability of an event when the entries are independent. -/
def pr (ρ δ : ℝ) (E : Set (Draw m n)) : ℝ :=
  ∑ x, if x ∈ E then ∏ i, ∏ j, entry ρ δ (x i j) else 0

/-- The laws allowed for `n` columns: `ρ_n` tends to zero and `n δ_n²` stays bounded. -/
structure Regime (ρ δ : ℕ → ℝ) : Prop where
  law : ∀ n, IsLaw (ρ n) (δ n)
  zero : Tendsto ρ atTop (𝓝 0)
  bias : ∃ T, ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T

/-- The upper limit of `|z_n|^(1/n)`. It may be infinite. -/
def base (z : ℕ → ℝ) : ℝ≥0∞ := limsup (fun n => ‖z n‖ₑ ^ (1 / (n : ℝ))) atTop

/-- A space of relations between `m` rows. -/
abbrev Relations (m : ℕ) := Submodule ℝ (Fin m → ℝ)

def Satisfies (H : Relations m) (x : Fin m → ℝ) : Prop := ∀ u ∈ H, ∑ i, u i * x i = 0

/-- The probability that a random column satisfies all relations. At `ρ = δ = 0` this is the fair
mass `h(H)`. -/
def mass (ρ δ : ℝ) (H : Relations m) : ℝ :=
  ∑ y : Fin m → Fin 3, if Satisfies H fun i => letter (y i) then ∏ i, entry ρ δ (y i) else 0

/-- The spaces of dimension `d` with `h(H) > θ 2^(-d)`. -/
def listed (θ : ℝ) (m d : ℕ) : Set (Relations m) :=
  {H | finrank ℝ H = d ∧ θ * (1/2) ^ d < mass 0 0 H}

/-- The coordinates used by a relation in `H`. -/
def active (H : Relations m) : Finset (Fin m) := univ.filter fun i => ∃ u ∈ H, u i ≠ 0

/-- The rows of `E` span `H`, and the columns selected by `p` form the identity matrix. Up to the
order of the columns `E` is the matrix `[I ∣ -A]` of a pivot form `y = A x`. -/
structure Pivot (H : Relations m) (p : Fin d ↪ Fin m) (E : Matrix (Fin d) (Fin m) ℝ) : Prop where
  span : Submodule.span ℝ (Set.range E.row) = H
  one : E.submatrix id p = 1

/-- The number `2^(1-l) binom(l,(l-1)/2)` for odd `l`. -/
def single (l : ℕ) : ℝ := l.choose ((l - 1) / 2) / 2 ^ (l - 1)

/-- The largest atom of an entry. -/
def atom (ρ δ : ℝ) : ℝ := max ρ (max ((1 - ρ) * (1/2 + δ)) ((1 - ρ) * (1/2 - δ)))

/-- The variance of an entry. -/
def spread (ρ δ : ℝ) : ℝ :=
  ∑ a, entry ρ δ a * letter a ^ 2 - (∑ a, entry ρ δ a * letter a) ^ 2

/-- The Euclidean norm. -/
def norm₂ {ι : Type} [Fintype ι] (x : ι → ℝ) : ℝ := √(∑ i, x i ^ 2)

/-- The constant `D` serves in Lemma 2 for the probability `b`. Here `‖u‖` is the largest absolute
value of a coefficient. -/
def Scalar (b D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ)
    (X : Fin N → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1) 1) → (∀ i, 1/2 ≤ Var[X i; P]) →
    ∀ (u : Fin N → ℝ) (z r : ℝ), 0 < r → b < P.real {ω | |∑ i, u i * X i ω - z| ≤ r} →
      norm₂ u ≤ D * max r ‖u‖

/-- The probability `q_r(Q,z)` that `Q^T Y` lies within `r` of `z`, for a random vector `Y`. -/
def close (ρ δ r : ℝ) (Q : Matrix (Fin N) (Fin d) ℝ) (z : Fin d → ℝ) : ℝ :=
  ∑ y : Fin N → Fin 3, if norm₂ (Qᵀ *ᵥ (fun i => letter (y i)) - z) ≤ r then
    ∏ i, entry ρ δ (y i) else 0

/-- Distance at most `ν` from a vector on at most `α N` coordinates. -/
def Compressible (α ν : ℝ) (x : Fin N → ℝ) : Prop :=
  ∃ y : Fin N → ℝ, ((univ.filter fun i => y i ≠ 0).card : ℝ) ≤ α * N ∧ norm₂ (x - y) ≤ ν

/-- Every column of the frame is compressible. -/
def Thin (α ν : ℝ) (Q : Matrix (Fin N) (Fin d) ℝ) : Prop := ∀ k, Compressible α ν fun i => Q i k

end FiniteMath.Verification.ExpansionTermsReduction
end

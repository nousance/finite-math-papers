module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Local rank loss, long relations and the deterministic deletion

Two estimates and the deletion argument inside the proofs of the rank
expansions for rectangular matrices. Matrices have m rows and n columns. Local witnesses
and relations are defined for arbitrary real matrices. The random matrix
has independent entries 0, +1 and −1 with masses ρ, (1−ρ)(1/2+δ) and
(1−ρ)(1/2−δ).
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectLocal

open Filter Module Finset
open scoped Classical Matrix

/-! ## Rows, relations and local witnesses -/

variable {m n : ℕ}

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

/-- Independent entries. The sample lists the columns. -/
def probability (m n : ℕ) (ρ δ : ℝ) (E : Matrix (Fin m) (Fin n) ℝ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    if E (Matrix.of fun i j => ![(0:ℝ),1,-1] (x j i)) then ∏ j, ∏ i, entry ρ δ (x j i) else 0

/-- The probability that an independent column is orthogonal to u. -/
def zeroMass (ρ δ : ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ y : Fin m → Fin 3, if (∑ i, u i * ![(0:ℝ),1,-1] (y i)) = 0 then ∏ i, entry ρ δ (y i) else 0

/-! ## The finite sum -/

/-- A space of allowed columns. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

/-- The grid is {−1,0,1} when D is true and {−1,1} when D is false. The
space is spanned by its grid points, has codimension at least k and has
mass at least B under independent fair signs. -/
def Admissible (D : Bool) (B : ℝ) (k : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧
    ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} = V ∧
  finrank ℝ V + k ≤ m ∧
  B ≤ (((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1:ℝ) else -1) ∈ V).card : ℝ) / 2^m

/-- The recursion for the weights, starting with the largest spaces. -/
def WeightedList (D : Bool) (B : ℝ) (k : ℕ) (L : Finset (Space m)) (w : Space m → ℝ) : Prop :=
  (∀ V, V ∈ L ↔ Admissible D B k V) ∧
  ∀ V ∈ L, (∑ U ∈ L with V ≤ U, w U) = 1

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

/-! ## The support cap -/

/-- The sizes s ≥ 1 for which the central binomial bound on the mass of one
equation with s nonzero coefficients is at least 2^(−j). -/
def equationSizes (j : ℕ) : Set ℕ :=
  {s | 1 ≤ s ∧ (1/2:ℝ)^j ≤ (s.choose (s/2) : ℝ) / 2^s}

/-- The largest such size. -/
def ell (j : ℕ) : ℕ := sSup (equationSizes j)

/-- The largest value of d ell(H+1−d) over 1 ≤ d ≤ H. -/
def cap (H : ℕ) : ℕ := (Icc 1 H).sup fun d => d * ell (H+1-d)

/-! ## Long relations and the omitted columns -/

/-- The exceptional event on a retained block. Some long left relation is
orthogonal to a fresh column with probability above p. -/
def Exceptional (ρ δ p : ℝ) (s : ℕ) (W : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ u : Fin m → ℝ, u ᵥ* W = 0 ∧ s < (support u).card ∧ p < zeroMass ρ δ u

/-! ## The deterministic deletion -/

/-- No nonzero relation among the full rows in I has at most s nonzero
coefficients. -/
def NoShort (s : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) : Prop :=
  ∀ u : Fin m → ℝ, support u ⊆ I → u ᵥ* A = 0 → u ≠ 0 → s < (support u).card

end FiniteMath.Verification.ExpansionRectLocal
end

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

/-- First line of the table. The terms of Theorem A of the supplement are
the spaces of codimension two with fair mass above 1/8, each once. The
remainder has upper base at most 1/8 for both rank events. -/
theorem supplement_line :
    ∀ T c : ℝ, 1/8 < c → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ t : ℕ in atTop, ∃ L : Finset (Space (t+2)),
        (∀ V, V ∈ L ↔ finrank ℝ V + 2 = t+2 ∧ 1/8 < fairMass V) ∧
        ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → ((t+4:ℕ):ℝ)*δ^2 ≤ T →
          |rankProbability (t+2) (t+4) ρ δ (fun r => r ≤ t) -
            ∑ V ∈ L, mass ρ δ V ^ (t+4)| ≤ c^(t+4) ∧
          |rankProbability (t+2) (t+4) ρ δ (fun r => r = t) -
            ∑ V ∈ L, mass ρ δ V ^ (t+4)| ≤ c^(t+4) := by
  sorry

/-- Second line. The row sums alone suffice at every cutoff above 1/16,
with an error of strictly smaller base than the cutoff. -/
theorem row_line :
    ∀ θ : ℝ, 1/16 < θ → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ T : ℝ, ∃ c ε : ℝ, 0 < c ∧ c < θ ∧ 0 < ε ∧
          ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ,
            0 ≤ ρ → ρ ≤ ε → ((t+4:ℕ):ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
              |rankProbability (t+2) (t+4) ρ δ (fun r => r ≤ t) - Z (t+2) 2 (t+4) ρ δ| ≤ c^(t+4) ∧
              |rankProbability (t+2) (t+4) ρ δ (fun r => r = t) -
                (Z (t+2) 2 (t+4) ρ δ - Z (t+2) 3 (t+4) ρ δ)| ≤ c^(t+4) := by
  sorry

/-- At θ = 1/8 the list of the second line contains spaces whose mass is
exactly 1/8, which the first line leaves in the remainder. -/
theorem equality_included :
    ∀ (D : Bool) (t : ℕ), 2 ≤ t → ∃ V : Space (t+2), Admissible D (1/8) 2 V ∧ fairMass V = 1/8 := by
  sorry

/-- Third line. At the cutoff 1/16 both signed row errors are eventually
positive and have root limit 1/16. -/
theorem boundary_line :
    ∀ D : Bool, ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D (1/16) Z ∧
      ∀ (T : ℝ) (ρ δ : ℕ → ℝ), Tendsto ρ atTop (𝓝 0) →
        (∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ ((t+4:ℕ):ℝ)*(δ t)^2 ≤ T ∧ (D = true ∨ ρ t = 0)) →
          let X := fun t => rankProbability (t+2) (t+4) (ρ t) (δ t) (fun r => r ≤ t) -
            Z (t+2) 2 (t+4) (ρ t) (δ t)
          let Y := fun t => rankProbability (t+2) (t+4) (ρ t) (δ t) (fun r => r = t) -
            (Z (t+2) 2 (t+4) (ρ t) (δ t) - Z (t+2) 3 (t+4) (ρ t) (δ t))
          (∀ᶠ t : ℕ in atTop, 0 < X t ∧ 0 < Y t) ∧
          Tendsto (fun t : ℕ => (X t) ^ (((t+4:ℕ):ℝ)⁻¹)) atTop (𝓝 (1/16)) ∧
          Tendsto (fun t : ℕ => (Y t) ^ (((t+4:ℕ):ℝ)⁻¹)) atTop (𝓝 (1/16)) := by
  sorry

/-- Fourth line. With the column sums the error has a base strictly below
the cutoff, for every cutoff from 1/32 on and including 1/32 itself. -/
theorem both_line :
    ∀ θ : ℝ, 1/32 ≤ θ → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ T : ℝ, ∃ c ε : ℝ, 0 < c ∧ c < θ ∧ 0 < ε ∧
          ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ,
            0 ≤ ρ → ρ ≤ ε → ((t+4:ℕ):ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
              |rankProbability (t+2) (t+4) ρ δ (fun r => r ≤ t) -
                (Z (t+2) 2 (t+4) ρ δ + Z (t+4) 4 (t+2) ρ δ)| ≤ c^(t+4) ∧
              |rankProbability (t+2) (t+4) ρ δ (fun r => r = t) -
                ((Z (t+2) 2 (t+4) ρ δ - Z (t+2) 3 (t+4) ρ δ) +
                  (Z (t+4) 4 (t+2) ρ δ - Z (t+4) 5 (t+2) ρ δ))| ≤ c^(t+4) := by
  sorry

/-- The column list is empty above 1/16. From 1/16 down it is nonempty for
every n ≥ 5. -/
theorem column_terms_enter :
    ∀ (θ : ℝ) (D : Bool),
      (1/16 < θ → ∀ (n : ℕ) (V : Space n), ¬ Admissible D θ 4 V) ∧
      (θ ≤ 1/16 → ∀ n : ℕ, 5 ≤ n → ∃ V : Space n, Admissible D θ 4 V) := by
  sorry

/-- At the cutoff 1/16 both signed row errors equal the column sum C₄ up
to a strictly smaller base, and C₅ is zero. -/
theorem row_errors_are_columns :
    ∀ D : Bool, ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D (1/16) Z ∧
      (∀ (n l : ℕ) (ρ δ : ℝ), Z n 5 l ρ δ = 0) ∧
      ∀ T : ℝ, ∃ c ε : ℝ, 0 < c ∧ c < 1/16 ∧ 0 < ε ∧
        ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ,
          0 ≤ ρ → ρ ≤ ε → ((t+4:ℕ):ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
            |(rankProbability (t+2) (t+4) ρ δ (fun r => r ≤ t) - Z (t+2) 2 (t+4) ρ δ) -
              Z (t+4) 4 (t+2) ρ δ| ≤ c^(t+4) ∧
            |(rankProbability (t+2) (t+4) ρ δ (fun r => r = t) -
                (Z (t+2) 2 (t+4) ρ δ - Z (t+2) 3 (t+4) ρ δ)) -
              Z (t+4) 4 (t+2) ρ δ| ≤ c^(t+4) := by
  sorry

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

/-- The spaces in C₄ are exactly the signed copies with n−4 nonempty
classes. They have codimension four, mass 1/16 and weight one. -/
theorem column_spaces :
    ∀ (D : Bool) (n : ℕ),
      (∀ V : Space n, Admissible D (1/16) 4 V ↔
        ∃ (k : ℕ) (f : Fin n → Fin k) (e : Fin n → Bool),
          k + 4 = n ∧ Function.Surjective f ∧ copySpace f e = V) ∧
      ∀ (L : Finset (Space n)) (w : Space n → ℝ), WeightedList D (1/16) 4 L w →
        ∀ V ∈ L, finrank ℝ V + 4 = n ∧ fairMass V = 1/16 ∧ w V = 1 := by
  sorry

/-- There are 16 S(n,n−4) of them. Fair signs give the closed form of C₄. -/
theorem column_sum :
    ∀ (D : Bool) (Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ), Represents D (1/16) Z → ∀ n : ℕ, 4 ≤ n →
      {V : Space n | Admissible D (1/16) 4 V}.ncard = 16 * Nat.stirlingSecond n (n-4) ∧
      Z n 4 (n-2) 0 0 = 16 * (Nat.stirlingSecond n (n-4) : ℝ) * (1/16)^(n-2) := by
  sorry

end FiniteMath.Verification.ExpansionRectExample
end

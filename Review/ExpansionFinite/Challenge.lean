module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Filter Module Finset
open scoped Classical

namespace FiniteSum

/-- An allowed column space V is the orthogonal complement of the
relation space H. Thus the defect is the codimension of V. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

/-- Set D to true for the ternary grid and false for the sign grid.
Closure requires the accepted grid points to span V. The mass cutoff
uses fair signs, including when D is true. -/
def Admissible (D : Bool) (B : ℝ) (k : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧
    ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} = V ∧
  finrank ℝ V + k ≤ m ∧
  B ≤ (((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1:ℝ) else -1) ∈ V).card : ℝ) / 2^m

/-- Every admissible space occurs once. Summing the weights over all
superspaces, including V itself, is the recursion for its coefficient. -/
def WeightedList (D : Bool) (B : ℝ) (k : ℕ) (L : Finset (Space m)) (w : Space m → ℝ) : Prop :=
  (∀ V, V ∈ L ↔ Admissible D B k V) ∧
  ∀ V ∈ L, (∑ U ∈ L with V ≤ U, w U) = 1

/-- Index the three letters by 0, 1 and 2 in the order 0, +1 and −1. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3,
    if (fun i => ![(0:ℝ),1,-1] (y i)) ∈ V then ∏ i, entry ρ δ (y i) else 0

/-- Z takes the ambient size, defect, number of trials and entry law.
The enumerations exist independently of the law and every valid choice
gives the same finite sum. -/
def Represents (D : Bool) (B : ℝ) (Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ m k : ℕ,
    (∃ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w) ∧
    ∀ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w →
      ∀ (l : ℕ) (ρ δ : ℝ), Z m k l ρ δ = ∑ V ∈ L, w V * mass ρ δ V ^ l

def rankProbability (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => ![(0:ℝ),1,-1] (x j i)
    if P A.rank then ∏ j, ∏ i, entry ρ δ (x j i) else 0

/-- A coordinate is inactive exactly when its unit vector is allowed. -/
def activeLabels (V : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1:ℝ) ∉ V

end FiniteSum

open FiniteSum

/-- Both rank formulas at the original cutoff. A single finite-sum rule
works for both orientations, both defects and every admissible law.
The sign grid can be used when the zero mass vanishes. -/
theorem finite_expansion :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ D : Bool,
      let B := (1/2:ℝ)^(a+b-1)
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D B Z ∧
        ∀ T : ℝ, ∃ θ ρ₀ : ℝ, 0 < θ ∧ θ < B ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
          ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ →
            ((t+b:ℕ):ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
            let m := t+a
            let n := t+b
            let Z₀ := Z m a n ρ δ + Z n b m ρ δ
            let Z₁ := Z m (a+1) n ρ δ + Z n (b+1) m ρ δ
            |rankProbability m n ρ δ (fun r => r ≤ t) - Z₀| ≤ θ^n ∧
            |rankProbability m n ρ δ (fun r => r = t) - (Z₀ - Z₁)| ≤ θ^n := by
  sorry

/-- The central binomial threshold controls the support sharply. For
fixed deficits and grid, every ambient size uses a common finite list
of fully active spaces, placed by injections into the ambient labels. -/
theorem finite_support :
    ∃ ell : ℕ → ℕ,
      (∀ j : ℕ, 1 ≤ j → IsGreatest {s : ℕ | 1 ≤ s ∧
        (1/2:ℝ)^j ≤ (s.choose (s/2) : ℝ) / 2^s} (ell j)) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → ∀ (D : Bool) (k : ℕ),
        let B := (1/2:ℝ)^(a+b-1)
        ∃ L : Finset (Σ s : ℕ, Space s),
          (∀ u ∈ L, Admissible D B k u.2 ∧ activeLabels u.2 = univ) ∧
          ∀ (m : ℕ) (V : Space m), Admissible D B k V →
            let d := m - finrank ℝ V
            k ≤ d ∧ d ≤ a+b-1 ∧ (activeLabels V).card ≤ d * ell (a+b-d) ∧
            ∃ u ∈ L, ∃ e : Fin u.1 ↪ Fin m, ∀ x, x ∈ V ↔ x ∘ e ∈ u.2 := by
  sorry

end FiniteMath.Boundary.Verification
end

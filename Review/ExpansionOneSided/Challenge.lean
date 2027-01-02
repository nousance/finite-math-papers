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

noncomputable section
namespace FiniteMath.Boundary.Verification.Rectangles

open Filter Module Finset Topology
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

/-- Fix the requested accuracy before the shape, rank and law. The column
defect can grow without bound. All ranks here are real ranks. -/
theorem uniform_row_expansion :
    ∀ θ : ℝ, 0 < θ → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ T : ℝ, ∃ γ ε : ℝ, 0 < γ ∧ γ < θ ∧ 0 < ε ∧ ε ≤ 1 ∧
          ∀ᶠ n : ℕ in atTop, ∀ m t : ℕ, t < m → t < n → (1/2:ℝ)^(n-t) < θ →
            ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
              let Z₀ := Z m (m-t) n ρ δ
              let Z₁ := Z m (m-t+1) n ρ δ
              |rankProbability m n ρ δ (fun r => r ≤ t) - Z₀| ≤ γ^n ∧
              |rankProbability m n ρ δ (fun r => r = t) - (Z₀-Z₁)| ≤ γ^n := by
  sorry

/-- For every fixed pair of offsets, every positive row cutoff at or
below the column scale, and every admissible sequence of laws, both
signed errors eventually have positive sign and exactly that root limit.
Their relative difference is exponentially small. -/
theorem sharp_row_boundary :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ θ : ℝ, 0 < θ → θ ≤ (1/2:ℝ)^b → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ (T : ℝ) (ρ δ : ℕ → ℝ), Tendsto ρ atTop (𝓝 0) →
          (∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ ((t+b:ℕ):ℝ)*(δ t)^2 ≤ T ∧ (D = true ∨ ρ t = 0)) →
          let X := fun t => rankProbability (t+a) (t+b) (ρ t) (δ t) (fun r => r ≤ t) -
            Z (t+a) a (t+b) (ρ t) (δ t)
          let Y := fun t => rankProbability (t+a) (t+b) (ρ t) (δ t) (fun r => r = t) -
            (Z (t+a) a (t+b) (ρ t) (δ t) - Z (t+a) (a+1) (t+b) (ρ t) (δ t))
          let rate := fun f : ℕ → ℝ => (∀ᶠ t : ℕ in atTop, 0 < f t) ∧
            Tendsto (fun t : ℕ => (f t) ^ (((t+b:ℕ):ℝ)⁻¹)) atTop (𝓝 ((1/2:ℝ)^b))
          rate X ∧ rate Y ∧
            ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ᶠ t : ℕ in atTop, |X t - Y t| ≤ τ^(t+b) * X t := by
  sorry

/-- When the cutoff also includes the next column scale, the relative
difference of the signed errors has exact exponential base one half. -/
theorem relative_scale :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ θ : ℝ, 0 < θ → θ ≤ (1/2:ℝ)^(b+1) → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ (T : ℝ) (ρ δ : ℕ → ℝ), Tendsto ρ atTop (𝓝 0) →
          (∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ ((t+b:ℕ):ℝ)*(δ t)^2 ≤ T ∧ (D = true ∨ ρ t = 0)) →
          let X := fun t => rankProbability (t+a) (t+b) (ρ t) (δ t) (fun r => r ≤ t) -
            Z (t+a) a (t+b) (ρ t) (δ t)
          let Y := fun t => rankProbability (t+a) (t+b) (ρ t) (δ t) (fun r => r = t) -
            (Z (t+a) a (t+b) (ρ t) (δ t) - Z (t+a) (a+1) (t+b) (ρ t) (δ t))
          (∀ᶠ t : ℕ in atTop, 0 < Y t ∧ Y t < X t) ∧
            Tendsto (fun t : ℕ => (1 - Y t / X t)^(((t+b:ℕ):ℝ)⁻¹)) atTop (𝓝 (1/2:ℝ)) := by
  sorry

/-- One finite support cap, independent of the rank and both dimensions.
The inner sums use only spaces active on all of their own labels. -/
theorem row_templates :
    ∀ θ : ℝ, 0 < θ → ∃ S : ℕ, ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ k : ℕ, ∃ (L : (s : ℕ) → Finset (Space s)) (w : (s : ℕ) → Space s → ℝ),
          (∀ s, WeightedList D θ k (L s) (w s)) ∧
          ∀ (m n : ℕ) (ρ δ : ℝ), Z m k n ρ δ =
            ∑ s ∈ range (S+1), (m.choose s : ℝ) *
              ∑ V ∈ L s with activeLabels V = univ, w s V * mass ρ δ V ^ n := by
  sorry

end FiniteMath.Boundary.Verification.Rectangles
end

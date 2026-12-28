module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace FiniteMath.Boundary.Verification

open Filter Matrix Finset
open scoped Classical

/-- The least positive integer clearing every coordinate in the column lattice
is the exponent of the finite quotient. This joint probability charges full row rank
and the event that every positive clearing integer is large. -/
theorem smith_exponent_tail :
    ∀ T κ : ℝ, 0 < κ → ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧
      ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ,
        0 ≤ ρ → ρ ≤ ρ₀ → (m : ℝ) * δ ^ 2 ≤ T →
        (∑ x : Fin (m+1) → Fin m → Fin 3,
          let A : Matrix (Fin m) (Fin (m+1)) ℤ := Matrix.of fun i j => ![(0 : ℤ),1,-1] (x j i)
          if (A.map (Int.castRingHom ℝ)).rank = m ∧
              ∀ h : ℕ, 0 < h →
                (∀ i : Fin m, ∃ u : Fin (m+1) → ℤ, A *ᵥ u = Pi.single i (h : ℤ)) →
                Real.exp (κ * m) ≤ (h : ℝ)
          then ∏ j, ∏ i, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x j i)
          else 0) ≤ Real.exp (-(c * m)) := by
  sorry

end FiniteMath.Boundary.Verification

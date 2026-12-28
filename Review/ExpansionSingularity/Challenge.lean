module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace FiniteMath.Boundary.Verification

open Filter Matrix Finset
open scoped Classical

/-- Among all Boolean sign arrays, the same strict error base works for real rank
less than n and for real rank exactly n−1. -/
theorem sign_singularity :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      let M := fun x : Fin n → Fin n → Bool =>
        (Matrix.of (fun i j => if x i j then (1 : ℝ) else -1) : Matrix (Fin n) (Fin n) ℝ)
      let main := 4 * (n.choose 2 : ℝ) * (1/2)^n
      |(((univ : Finset (Fin n → Fin n → Bool)).filter fun x => (M x).rank < n).card : ℝ)
        / 2^(n*n) - main| ≤ c^n ∧
      |(((univ : Finset (Fin n → Fin n → Bool)).filter fun x => (M x).rank = n-1).card : ℝ)
        / 2^(n*n) - main| ≤ c^n := by
  sorry

/-- With a zero atom and a small conditional sign bias, the signed pair probabilities
are different. Both have to be included in the leading term. -/
theorem ternary_singularity :
    ∀ T : ℝ, 0 ≤ T →
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ)*δ^2 ≤ T →
        let M := fun x : Fin n → Fin n → Fin 3 =>
          (Matrix.of (fun i j => ![(0 : ℤ),1,-1] (x j i))).map (Int.castRingHom ℝ)
        let w := fun x : Fin n → Fin n → Fin 3 =>
          ∏ j, ∏ i, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x j i)
        let p := ρ^2 + (1-ρ)^2 * (1/2 + 2*δ^2)
        let q := ρ^2 + (1-ρ)^2 * (1/2 - 2*δ^2)
        let main := 2 * (n.choose 2 : ℝ) * (p^n + q^n)
        |(∑ x, if (M x).rank < n then w x else 0) - main| ≤ c^n ∧
        |(∑ x, if (M x).rank = n-1 then w x else 0) - main| ≤ c^n := by
  sorry

end FiniteMath.Boundary.Verification

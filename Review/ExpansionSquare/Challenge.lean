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

/-- Among the 2^(n*n) Boolean arrays, count sign matrices singular over the reals.
Every distinct row pair and every distinct column pair must have both an agreement
and a disagreement. -/
theorem fair_sign_gap :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      (((univ : Finset (Fin n → Fin n → Bool)).filter fun x =>
        let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if x i j then 1 else -1
        M.rank < n ∧
          (∀ j k : Fin n, j ≠ k → (∃ i, x i j ≠ x i k) ∧ (∃ i, x i j = x i k)) ∧
          (∀ i k : Fin n, i ≠ k → (∃ j, x i j ≠ x k j) ∧ (∃ j, x i j = x k j))).card : ℝ)
        / 2 ^ (n*n) ≤ c ^ n := by
  sorry

/-- A single strict base and a positive window work for every large size and
every law in the bias budget. The tests exclude zero, equal and opposite rows
and columns. -/
theorem rare_zero_gap :
    ∀ T : ℝ, 0 ≤ T →
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ)*δ^2 ≤ T →
        (∑ x : Fin n → Fin n → Fin 3,
          let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ![(0 : ℤ),1,-1] (x j i)
          if (A.map (Int.castRingHom ℝ)).rank < n ∧
              ((∀ j, (fun i => A i j) ≠ 0) ∧
               ∀ j k, j ≠ k → (fun i => A i j) ≠ (fun i => A i k) ∧
                 (fun i => A i j) ≠ -(fun i => A i k)) ∧
              ((∀ i, (fun j => A i j) ≠ 0) ∧
               ∀ i k, i ≠ k → (fun j => A i j) ≠ (fun j => A k j) ∧
                 (fun j => A i j) ≠ -(fun j => A k j))
          then ∏ j, ∏ i, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x j i)
          else 0) ≤ c ^ n := by
  sorry

end FiniteMath.Boundary.Verification

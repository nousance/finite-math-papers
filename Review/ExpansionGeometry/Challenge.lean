module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Affine maps on the sign cube

A real affine map that sends strictly more than half the sign cube
back to signs has a totally unimodular linear part. No dimension bound
or rank assumption is imposed on the map.
-/

noncomputable section
namespace FiniteMath.Review.ExpansionGeometry
open Finset Matrix Function
open scoped Classical

variable {d m k : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def output (A : Matrix (Fin d) (Fin m) ℝ) (t : Fin d → ℝ)
    (x : Fin m → Bool) : Fin d → ℝ :=
  (A *ᵥ (fun i => sign (x i))) + t

def accepted (A : Matrix (Fin d) (Fin m) ℝ) (t : Fin d → ℝ) : Finset (Fin m → Bool) :=
  univ.filter (fun x => ∀ i, output A t x i = 1 ∨ output A t x i = -1)

/-- A strict majority of successful cube inputs forces total unimodularity. -/
theorem majority_unimodular (A : Matrix (Fin d) (Fin m) ℝ) (t : Fin d → ℝ)
    (h : 2 ^ m < 2 * (accepted A t).card) : A.IsTotallyUnimodular := by
  sorry

/-- Apply this to the full set of normalized pivot equations. -/
theorem normalized_unimodular (A : Matrix (Fin d) (Fin m) ℝ)
    (h : 2 ^ m < 2 * (accepted A 0).card) :
    (Matrix.fromCols (1 : Matrix (Fin d) (Fin d) ℝ) A).IsTotallyUnimodular := by
  sorry

/-- Each output coordinate depends on at most seven free signs. -/
theorem row_support (A : Matrix (Fin d) (Fin m) ℝ) (t : Fin d → ℝ)
    (h : 2 ^ m < 2 * (accepted A t).card) (i : Fin d) :
    (univ.filter fun j => A i j ≠ 0).card ≤ 7 := by
  sorry

/-- Even a linear map can fail the conclusion at exactly half of the cube. -/
theorem half_counterexample :
    ∃ A : Matrix (Fin 1) (Fin 2) ℝ,
      2 * (accepted A 0).card = 2 ^ 2 ∧ ¬ A.IsTotallyUnimodular := by
  sorry


end FiniteMath.Review.ExpansionGeometry
end

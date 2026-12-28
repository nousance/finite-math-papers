module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-! # Definitions for the box inequality (Paper 11, Section 7.4), proof namespace -/

noncomputable section
namespace FiniteMath.SymmNaming
open Module
open scoped Pointwise

variable {s : ℕ}

/-- The rational span `D_Y` of the differences of `Y`. -/
def diffSpan (Y : Finset (Fin s → ℚ)) : Submodule ℚ (Fin s → ℚ) :=
  Submodule.span ℚ ((Y : Set (Fin s → ℚ)) - (Y : Set (Fin s → ℚ)))

/-- The orthogonal complement for the standard dot product. -/
def orth (D : Submodule ℚ (Fin s → ℚ)) : Submodule ℚ (Fin s → ℚ) where
  carrier := {h | ∀ v ∈ D, h ⬝ᵥ v = 0}
  add_mem' := fun ha hb v hv => by rw [add_dotProduct, ha v hv, hb v hv, add_zero]
  zero_mem' := fun v _ => zero_dotProduct v
  smul_mem' := fun c h hh v hv => by rw [smul_dotProduct, hh v hv, smul_zero]

/-- The dictionary `𝒟_B = {1-B, …, B-1}^s`. -/
def dict (B : ℕ) : Set (Fin s → ℚ) := {v | ∀ i, ∃ n : ℤ, v i = n ∧ |n| ≤ (B:ℤ) - 1}

/-- `C_B`, the span of the dictionary words orthogonal to `D_Y`. -/
def shortSpan (B : ℕ) (Y : Finset (Fin s → ℚ)) : Submodule ℚ (Fin s → ℚ) :=
  Submodule.span ℚ (dict B ∩ (orth (diffSpan Y) : Set (Fin s → ℚ)))

/-- The excess `u_B = s - d - dim C_B` (never negative, since `C_B ⊆ D_Y^⊥`). -/
def excess (B : ℕ) (Y : Finset (Fin s → ℚ)) : ℕ :=
  s - finrank ℚ (diffSpan Y) - finrank ℚ (shortSpan B Y)

/-- The sumset `m Y` of sums of `m` points of `Y`, repetitions allowed. -/
def sumset (m : ℕ) (Y : Finset (Fin s → ℚ)) : Finset (Fin s → ℚ) :=
  (Fintype.piFinset fun _ : Fin m => Y).image fun f => ∑ i, f i

end FiniteMath.SymmNaming

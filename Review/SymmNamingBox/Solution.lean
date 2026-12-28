module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Review.SymmNamingBoxProof.Main

@[expose] public section

/-! # A box inequality for short equations

Paper 11, Lemma 7.4. `Y` is a set of cube points in `ℚ^s`, `D_Y` the rational span of its
differences, `d` its dimension, `C_B` the span of the short integer vectors (entries in
`{1-B, …, B-1}`) orthogonal to `D_Y`, and `u_B = s - d - dim C_B`. -/

noncomputable section
namespace FiniteMath.Verification.SymmNamingBox
open Module
open scoped Pointwise

variable {s : ℕ}

/-- The rational span `D_Y` of the differences of `Y`. -/
def diffSpan (Y : Finset (Fin s → ℚ)) : Submodule ℚ (Fin s → ℚ) :=
  Submodule.span ℚ ((Y : Set (Fin s → ℚ)) - (Y : Set (Fin s → ℚ)))

/-- The orthogonal complement for the standard dot product. -/
def orth (D : Submodule ℚ (Fin s → ℚ)) : Set (Fin s → ℚ) := {h | ∀ v ∈ D, h ⬝ᵥ v = 0}

/-- The dictionary `𝒟_B = {1-B, …, B-1}^s`. -/
def dict (B : ℕ) : Set (Fin s → ℚ) := {v | ∀ i, ∃ n : ℤ, v i = n ∧ |n| ≤ (B:ℤ) - 1}

/-- `C_B`, the span of the dictionary words orthogonal to `D_Y`. -/
def shortSpan (B : ℕ) (Y : Finset (Fin s → ℚ)) : Submodule ℚ (Fin s → ℚ) :=
  Submodule.span ℚ (dict B ∩ orth (diffSpan Y))

/-- The excess `u_B = s - d - dim C_B` (never negative, since `C_B ⊆ D_Y^⊥`). -/
def excess (B : ℕ) (Y : Finset (Fin s → ℚ)) : ℕ :=
  s - finrank ℚ (diffSpan Y) - finrank ℚ (shortSpan B Y)

/-- The sumset `m Y` of sums of `m` points of `Y`, repetitions allowed. -/
def sumset (m : ℕ) (Y : Finset (Fin s → ℚ)) : Finset (Fin s → ℚ) :=
  (Fintype.piFinset fun _ : Fin m => Y).image fun f => ∑ i, f i

/-- Lemma 7.4 (box inequality): for `Y ⊆ {0,1}^s`, an integer `B ≥ 2` and every positive
integer `m`, `B^(u_B) |m Y| ≤ binom(s,d) (m+d)^d`. -/
theorem box (Y : Finset (Fin s → ℚ)) (hY : ∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1)
    (B : ℕ) (hB : 2 ≤ B) (m : ℕ) (hm : 1 ≤ m) :
    B ^ excess B Y * (sumset m Y).card ≤
      s.choose (finrank ℚ (diffSpan Y)) * (m + finrank ℚ (diffSpan Y)) ^ finrank ℚ (diffSpan Y) := by
  exact FiniteMath.SymmBox.box Y hY B hB m hm

end FiniteMath.Verification.SymmNamingBox

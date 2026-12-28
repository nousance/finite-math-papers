module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmNamingPeelingProof.Main

@[expose] public section

/-! # Intrinsic peeling

Paper 11, Lemma 7.2, with `p = 3`. For a set `X` of cube points, `L_X` is the integer span
of its differences, `d_X` the rational dimension of their span and `Δ_X` the covolume of
`L_X`, the square root of the Gram determinant of a lattice basis (one for the zero
lattice). The uniform law of `y - y₀` on `L_Y / p L_Y` is `K`-spread when every coset of a
subgroup `H ⊇ p L_Y` of index `p^c` carries at most the fraction `2^(-c/K)` of `Y`. -/

noncomputable section
namespace FiniteMath.Verification.SymmNamingPeeling
open Module
open scoped Pointwise Classical

variable {s : ℕ}

/-- The lattice `L_X`, the integer span of the differences of `X`. -/
def diffLattice (X : Finset (Fin s → ℤ)) : Submodule ℤ (Fin s → ℤ) :=
  Submodule.span ℤ ((X : Set (Fin s → ℤ)) - (X : Set (Fin s → ℤ)))

/-- `d_X`, the dimension of the rational span of the differences of `X`. -/
def diffDim (X : Finset (Fin s → ℤ)) : ℕ :=
  finrank ℚ (Submodule.span ℚ ((fun v : Fin s → ℤ => fun i => (v i : ℚ)) ''
    ((X : Set (Fin s → ℤ)) - (X : Set (Fin s → ℤ)))))

/-- The covolume `Δ_X` of `L_X`: the square root of the Gram determinant of a basis. -/
def covol (X : Finset (Fin s → ℤ)) : ℝ :=
  let b := Module.Free.chooseBasis ℤ (diffLattice X)
  Real.sqrt (Matrix.det (Matrix.of fun k l => ∑ i, ((b k : Fin s → ℤ) i * (b l : Fin s → ℤ) i : ℝ)))

/-- The uniform law of `y - y₀` (`y ∈ Y`) on `L_Y / p L_Y` is `K`-spread. -/
def Spread (p : ℕ) (K : ℝ) (Y : Finset (Fin s → ℤ)) (y₀ : Fin s → ℤ) : Prop :=
  ∀ (H : AddSubgroup (diffLattice Y)), (∀ x, p • x ∈ H) → ∀ x : diffLattice Y,
    ((Y.filter fun y => ∃ v ∈ H, (v : Fin s → ℤ) = y - y₀ - x).card : ℝ) / Y.card ≤
      (2:ℝ) ^ (-(Real.logb p H.index) / K)

/-- Lemma 7.2 (intrinsic peeling) at `p = 3`. -/
theorem peeling (K : ℝ) (hK : 1 ≤ K) (X : Finset (Fin s → ℤ))
    (hX : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) (hne : X.Nonempty) :
    ∃ Y ⊆ X, Y.Nonempty ∧ (∀ y₀ ∈ Y, Spread 3 K Y y₀) ∧
      Real.logb 2 (X.card / Y.card) ≤
        (diffDim X * Real.logb 2 (3 * Real.sqrt s) - Real.logb 2 (covol X)) /
          (K * Real.logb 2 3) := by
  exact_mod_cast FiniteMath.SymmPeeling.peeling 3 (by norm_num) K hK X hX hne

end FiniteMath.Verification.SymmNamingPeeling

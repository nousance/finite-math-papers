module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # Catalogues of affine spaces containing the whole set

Paper 11, Theorem 10.2 (the cost of exact containment). -/

noncomputable section
namespace FiniteMath.Verification.SymmNameHosts
open Finset Module

/-- `d(P) = dim aff P`, over the rationals. -/
def affineDim {t : ℕ} (P : Set (Fin t → ℚ)) : ℕ := finrank ℚ (affineSpan ℚ P).direction

/-- `r(P) = d(P) - log₂ |P|`. -/
def setDeficiency {t : ℕ} (P : Set (Fin t → ℚ)) : ℝ := affineDim P - Real.logb 2 P.ncard

/-- `F` is a family of rational affine spaces such that every nonempty `P ⊆ {0,1}^t` with
`r(P) ≤ r` lies in some member of dimension at most `d(P) + r`. -/
def Contains (t : ℕ) (r : ℝ) (F : Finset (AffineSubspace ℚ (Fin t → ℚ))) : Prop :=
  ∀ P : Set (Fin t → ℚ), P.Nonempty → (∀ x ∈ P, ∀ i, x i = 0 ∨ x i = 1) → setDeficiency P ≤ r →
    ∃ A ∈ F, P ⊆ A ∧ (finrank ℚ A.direction : ℝ) ≤ affineDim P + r

/-- `H(t,r)`, the smallest size of such a family. -/
def H (t : ℕ) (r : ℝ) : ℕ := sInf {n | ∃ F, Contains t r F ∧ F.card = n}

/-- Theorem 10.2. With absolute constants `0 < c` and `C`, for all `t ≥ 1` and `0 ≤ r ≤ t`, the number
`log₂ H(t,r)` lies between `c` and `C` times `min (t (r + log₂ (t+1))) ((t - ⌊r⌋)²)`. The first clause
says that a smallest family exists, so that `H(t,r)` is its size. -/
theorem catalogues : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (t : ℕ) (r : ℝ), 1 ≤ t → 0 ≤ r → r ≤ t →
    (∃ F, Contains t r F ∧ F.card = H t r) ∧
    c * min (t * (r + Real.logb 2 (t+1))) (((t:ℝ) - ⌊r⌋)^2) ≤ Real.logb 2 (H t r) ∧
    Real.logb 2 (H t r) ≤ C * min (t * (r + Real.logb 2 (t+1))) (((t:ℝ) - ⌊r⌋)^2) := by
  sorry

end FiniteMath.Verification.SymmNameHosts

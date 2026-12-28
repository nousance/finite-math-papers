module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Paper 2, Theorem 14.1, first assertion. The intentional placeholders are confined to this statement file.
The statement was prepared by the same project as the proof. -/

noncomputable section
namespace FiniteMath.Review.MovingRate
open Finset Filter Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] [Algebra ℚ F]

/-- The cutoff is chosen before the law. Zero weights, including all
but one of the weights vanishing, are permitted. -/
theorem uniform_tail_rate (a : ι → F) (ha : Function.Injective a) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      let P := ∑ X : Matrix (Fin n) (Fin n) ι,
        if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0
      let M := max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1))
      M^n ≤ P ∧ 0 < P ∧ |(n:ℝ)⁻¹ * Real.log P - Real.log M| < ε := by
  sorry

end FiniteMath.Review.MovingRate

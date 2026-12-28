module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import FiniteMath.FiniteLaw.Moving.Final

@[expose] public section

/-! Paper 2, Theorem 14.1, second assertion. The proof file does not import the statement file.
The statement was prepared by the same project as the proof. -/

noncomputable section
namespace FiniteMath.Review.MovingPatterns
open Finset Filter Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] [Algebra ℚ F]

/-- The weights may vanish. At every point of the compact set two positive
weights are unequal. There is one exponential saving for the whole set,
for the tail and for exact corank. All nonzero ratios of letters are used. -/
theorem uniform_patterns (a : ι → F) (ha : Function.Injective a) (k : ℕ) (hk : 0 < k)
    (K : Set (ι → ℝ)) (hc : IsCompact K)
    (hs : ∀ w ∈ K, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∃ i j, 0 < w i ∧ 0 < w j ∧ w i ≠ w j) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ w ∈ K,
      let T := ∑ X : Matrix (Fin n) (Fin n) ι,
        if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0
      let P := ∑ X : Matrix (Fin n) (Fin n) ι,
        if (X.map a).rank + k = n then ∏ i, ∏ j, w (X i j) else 0
      let μ := fun y : F => ∑ i, if a i = y then w i else 0
      let R := ((univ : Finset (ι × ι)).filter (fun p => a p.1 ≠ 0 ∧ a p.2 ≠ 0)).image
        (fun p => a p.1 / a p.2)
      let D := fun g : Fin k → R => ∑ x, w x * ∏ i, μ ((g i : F) * a x)
      let M := max ((μ 0)^k) (∑ i, w i^(k+1))
      let L := 2 * (n.choose k : ℝ) * (μ 0)^(k*n) +
        2 * (n.choose (k+1) : ℝ) * ∑ g : Fin k → R, (D g)^n
      |T - L| ≤ M^n * Real.exp (-γ * n) ∧ |P - L| ≤ M^n * Real.exp (-γ * n) := by
  exact JSS.Moving.uniform_patterns a ha hk hc fun w hw =>
    ⟨⟨(hs w hw).1,(hs w hw).2.1⟩,(hs w hw).2.2⟩

end FiniteMath.Review.MovingPatterns

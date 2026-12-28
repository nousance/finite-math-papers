module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Review.SymmCountControlProof.Named

@[expose] public section

/-! # The quantitative named-pivot count

Paper 11, Proposition 7.1 at fair weights without the strict saving. Names here are kernels
of integer matrices with entries of magnitude at most `s`, as in Theorem 10.1. The columns of
`Λ₁`, `Λ₂` may be any bases of the two names since the rank of their pairing is independent of
the choice. The bounded-torsion Freiman-Ruzsa theorem at one prime `p` is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountControl
open Finset Module
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- The rational 0/1 matrix given by a Boolean table. -/
def pivotMatrix {s : ℕ} (U : Fin s → Fin s → Bool) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun i j => if U i j then 1 else 0

/-- The columns of `Λ` are a basis of the kernel of the integer matrix `H`, whose entries have
size at most `s`. -/
def IsNameBasis {s d m : ℕ} (H : Matrix (Fin m) (Fin s) ℤ) (Λ : Matrix (Fin s) (Fin d) ℚ) : Prop :=
  (∀ i j, |H i j| ≤ s) ∧ Λ.rank = d ∧
    LinearMap.range Λ.mulVecLin = LinearMap.ker (H.map (Int.cast : ℤ → ℚ)).mulVecLin

/-- For two names of common dimension `d ≤ s/2`, the rationally invertible symmetric 0/1 matrices
`U` of order `s` with `rank (Λ₁ᵀ U⁻¹ Λ₂) ≤ r` number at most `2^(s²/2 - ds/4 + rs/2 + O(s²/T_s))`,
where `T_s = log₂ (s+2)`. The constant is uniform. -/
theorem named_pivots (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) :
    ∃ E : ℝ, ∀ (s d r : ℕ), 2*d ≤ s → ∀ (m₁ m₂ : ℕ) (H₁ : Matrix (Fin m₁) (Fin s) ℤ)
      (H₂ : Matrix (Fin m₂) (Fin s) ℤ) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ),
      IsNameBasis H₁ Λ₁ → IsNameBasis H₂ Λ₂ →
      (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
        (∀ i j, U i j = U j i) ∧ IsUnit (pivotMatrix U).det ∧
          (Λ₁.transpose * (pivotMatrix U)⁻¹ * Λ₂).rank ≤ r).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - d*s/4 + r*s/2 + E*((s:ℝ)^2/Real.logb 2 (s+2))) := by
  obtain ⟨c, hc⟩ := FiniteMath.SymmCount.character_bias_sample p Cf hFR
  obtain ⟨E, hE⟩ := FiniteMath.SymmCount.named_count (c := c) hc
  exact ⟨E, fun s d r hd m₁ m₂ H₁ H₂ Λ₁ Λ₂ h₁ h₂ =>
    hE s d r hd m₁ m₂ H₁ H₂ h₁.1 h₂.1 Λ₁ Λ₂ h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2⟩

end FiniteMath.Verification.SymmCountControl

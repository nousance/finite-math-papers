module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmCatalogueProof.Theorem

@[expose] public section

/-! # Quantitative universal rational naming

Paper 11, Theorem 10.1. Cube points are Boolean words, read as rational vectors. The
bounded-torsion Freiman-Ruzsa theorem at one prime is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountNaming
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

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℝ) : ℝ := Real.logb 2 (s+2)

/-- `ω_s = sqrt (log₂ (2 T_s) / T_s)`. -/
def omega (s : ℝ) : ℝ := Real.sqrt (Real.logb 2 (2 * bigT s) / bigT s)

variable {s : ℕ}

/-- A cube point as a rational vector. -/
def value (x : Fin s → Bool) : Fin s → ℚ := fun i => if x i then 1 else 0

/-- `D_P`, the rational span of the differences of a set of cube points. -/
def diffSpan (P : Finset (Fin s → Bool)) : Submodule ℚ (Fin s → ℚ) :=
  Submodule.span ℚ {v | ∃ y ∈ P, ∃ y' ∈ P, v = value y - value y'}

/-- The kernel in `ℚ^s` of an integer matrix. -/
def kernel {m : ℕ} (H : Matrix (Fin m) (Fin s) ℤ) : Submodule ℚ (Fin s → ℚ) :=
  LinearMap.ker (H.map (Int.cast : ℤ → ℚ)).mulVecLin

/-- What the catalogue `𝒞` does, with logarithmic size at most `N`, dimension loss at most `a`
and excess at most `e`:
* each name is the kernel of an integer matrix with at most `s` rows and entries at most `s`;
* `𝒞` is closed under reductions to every smaller dimension, which do not raise the excess
  `dim S - dim (S ∩ D)` over any subspace `D`;
* every nonempty `P ⊆ {0,1}^s` has a name `S ∈ 𝒞` with `dim S ≥ log₂ |P| - a`, excess at most `e`
  over `D_P`, and a nonempty `Y ⊆ P` with `log₂ (|P|/|Y|) ≤ a`, `D_Y ⊆ S`, `dim S - dim D_Y ≤ e`. -/
def Names (𝒞 : Finset (Submodule ℚ (Fin s → ℚ))) (N a e : ℝ) : Prop :=
  Real.logb 2 𝒞.card ≤ N ∧
    (∀ S ∈ 𝒞, ∃ m ≤ s, ∃ H : Matrix (Fin m) (Fin s) ℤ, (∀ i j, |H i j| ≤ s) ∧ S = kernel H) ∧
    (∀ S ∈ 𝒞, ∀ d ≤ finrank ℚ S, ∃ S' ∈ 𝒞, S' ≤ S ∧ finrank ℚ S' = d ∧
      ∀ D : Submodule ℚ (Fin s → ℚ), finrank ℚ S' - finrank ℚ (S' ⊓ D : Submodule ℚ (Fin s → ℚ)) ≤
        finrank ℚ S - finrank ℚ (S ⊓ D : Submodule ℚ (Fin s → ℚ))) ∧
    ∀ P : Finset (Fin s → Bool), P.Nonempty → ∃ S ∈ 𝒞,
      Real.logb 2 P.card - a ≤ finrank ℚ S ∧
      (finrank ℚ S : ℝ) - finrank ℚ (S ⊓ diffSpan P : Submodule ℚ (Fin s → ℚ)) ≤ e ∧
      ∃ Y ⊆ P, Y.Nonempty ∧ Real.logb 2 ((P.card : ℝ) / Y.card) ≤ a ∧ diffSpan Y ≤ S ∧
        (finrank ℚ S : ℝ) - finrank ℚ (diffSpan Y) ≤ e

/-- Theorem 10.1. One sequence of catalogues has logarithmic size `O(s² ω_s)`, dimension loss
`O(s/T_s)` and excess `O(s ω_s)` for all `s ≥ 1`, and hence `o(s²)`, `o(s)` and `o(s)`. -/
theorem naming (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) :
    ∃ (K : ℝ) (𝒞 : ∀ s : ℕ, Finset (Submodule ℚ (Fin s → ℚ))),
      (∀ s : ℕ, 1 ≤ s → Names (𝒞 s) (K*((s:ℝ)^2*omega s)) (K*(s/bigT s)) (K*(s*omega s))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → Names (𝒞 s) (ε*(s:ℝ)^2) (ε*s) (ε*s) := by
  exact FiniteMath.SymmCount.naming_theorem p Cf hFR

end FiniteMath.Verification.SymmCountNaming

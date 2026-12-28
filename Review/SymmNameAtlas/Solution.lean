module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.SymmNameAtlasProof.Main

@[expose] public section

/-! # The Atlas lemma

Paper 11, Lemma 10.15. The first statement holds over every field. The second is over the
rationals, with an explicit `δ` in place of the two `o(·)`. -/

noncomputable section
namespace FiniteMath.Verification.SymmNameAtlas
open Module

variable {K : Type} [Field K] {t : ℕ}

/-- The cube points `W ∩ {0,1}^t` of an affine subspace `W` of `K^t`. -/
def cubeSet (W : AffineSubspace K (Fin t → K)) : Set (Fin t → K) :=
  {x | x ∈ W ∧ ∀ i, x i = 0 ∨ x i = 1}

/-- A closed flat is a nonempty affine subspace spanned by its cube points. -/
def Closed (W : AffineSubspace K (Fin t → K)) : Prop :=
  (cubeSet W).Nonempty ∧ affineSpan K (cubeSet W) = W

/-- The dimension `d` of the direction `D` of `W`. -/
def dim (W : AffineSubspace K (Fin t → K)) : ℕ := finrank K W.direction

/-- The rate `σ = log₂ |W ∩ {0,1}^t|`. -/
def rate (W : AffineSubspace K (Fin t → K)) : ℝ := Real.logb 2 (cubeSet W).ncard

/-- The deficiency `r = d - σ`. -/
def deficiency (W : AffineSubspace K (Fin t → K)) : ℝ := dim W - rate W

/-- The excess `u = dim S - dim (S ∩ D)` of a name `S`. -/
def excess (S : Submodule K (Fin t → K)) (W : AffineSubspace K (Fin t → K)) : ℝ :=
  (finrank K S : ℝ) - finrank K (S ⊓ W.direction : Submodule K (Fin t → K))

/-- The loss `w = d - dim (S ∩ D)` of a name `S`. -/
def loss (S : Submodule K (Fin t → K)) (W : AffineSubspace K (Fin t → K)) : ℝ :=
  (dim W : ℝ) - finrank K (S ⊓ W.direction : Submodule K (Fin t → K))

/-- The cost `w + 3u`. -/
def cost (S : Submodule K (Fin t → K)) (W : AffineSubspace K (Fin t → K)) : ℝ :=
  loss S W + 3 * excess S W

/-- Lemma 10.15, first part. The directions of `aff (W₀ ∩ {0,1}^t)`, for `W₀` in a finite family,
form a family no larger, and each names its flat at cost zero. -/
theorem atlas (𝒲 : Finset (AffineSubspace K (Fin t → K))) :
    ∃ 𝒮 : Finset (Submodule K (Fin t → K)), 𝒮.card ≤ 𝒲.card ∧
      ∀ W₀ ∈ 𝒲, (affineSpan K (cubeSet W₀)).direction ∈ 𝒮 ∧
        cost (affineSpan K (cubeSet W₀)).direction (affineSpan K (cubeSet W₀)) = 0 :=
  SymmName.atlas 𝒲

/-- Lemma 10.15, last sentence. For every `ε > 0` there is `δ > 0` such that, in every large
dimension `t`, one family of at most `2^(ε t²)` names serves, at cost zero, every flat with a cube
point that is defined by a system `M x = b` with integer entries of size at most `A` and total
support at most `δ t² / log₂ t`. The number `R` of rows is not restricted. -/
theorem atlas_sparse (A : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ 𝒮 : Finset (Submodule ℚ (Fin t → ℚ)),
      Real.logb 2 𝒮.card ≤ ε * (t:ℝ)^2 ∧
      ∀ (R : ℕ) (M : Matrix (Fin R) (Fin t) ℤ) (b : Fin R → ℚ) (W₀ : AffineSubspace ℚ (Fin t → ℚ)),
        (∀ i j, |M i j| ≤ A) →
        ((Finset.univ.filter fun p : Fin R × Fin t => M p.1 p.2 ≠ 0).card : ℝ) ≤
          δ * (t:ℝ)^2 / Real.logb 2 t →
        (∀ x, x ∈ W₀ ↔ (M.map (Int.cast : ℤ → ℚ)).mulVec x = b) →
        (cubeSet W₀).Nonempty →
          (affineSpan ℚ (cubeSet W₀)).direction ∈ 𝒮 ∧
          cost (affineSpan ℚ (cubeSet W₀)).direction (affineSpan ℚ (cubeSet W₀)) = 0 :=
  SymmName.atlas_sparse A ε hε

end FiniteMath.Verification.SymmNameAtlas

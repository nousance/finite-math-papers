module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.SymmNameSeamProof.Main

@[expose] public section

/-! # Seam names for chain complexes

Paper 11, Corollary 10.14. The complex `C₂ → C₁ → C₀` is given by integer matrices `D₂` and `D₁`
with `D₁ D₂ = 0`, and `t = dim C₁`. -/

noncomputable section
namespace FiniteMath.Verification.SymmNameSeam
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

/-- An integer matrix over the rationals. -/
def rat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ := M.map Int.cast

/-- An integer vector over the rationals. -/
def ratVec (v : Fin t → ℤ) : Fin t → ℚ := fun i => v i

/-- The seam of `x`: the cube points that differ from `x` by a rational boundary, that is
`{0,1}^t ∩ (x + B₁)` with `B₁ = im ∂₂ ⊗ ℚ`. -/
def seam {a : ℕ} (D₂ : Matrix (Fin t) (Fin a) ℤ) (x : Fin t → ℚ) : Set (Fin t → ℚ) :=
  {x' | (∀ i, x' i = 0 ∨ x' i = 1) ∧ ∃ y, x' - x = (rat D₂).mulVec y}

/-- Integral cocycles `ζ₁, …, ζ_h` of the complex `C₂ → C₁ → C₀` that represent a basis of its first
rational cohomology: every rational cocycle is a unique combination of them modulo coboundaries. -/
def CohomologyBasis {a c h : ℕ} (D₂ : Matrix (Fin t) (Fin a) ℤ) (D₁ : Matrix (Fin c) (Fin t) ℤ)
    (ζ : Fin h → Fin t → ℤ) : Prop :=
  (∀ j, Matrix.vecMul (ratVec (ζ j)) (rat D₂) = 0) ∧
    ∀ z : Fin t → ℚ, Matrix.vecMul z (rat D₂) = 0 →
      ∃! q : Fin h → ℚ, ∃ y : Fin c → ℚ,
        z = ∑ j, q j • ratVec (ζ j) + Matrix.vecMul y (rat D₁)

/-- The winding vector `κ(x) = (ζ_j · x)_j`. -/
def winding {h : ℕ} (ζ : Fin h → Fin t → ℤ) (x : Fin t → ℚ) : Fin h → ℚ :=
  fun j => ratVec (ζ j) ⬝ᵥ x

/-- Corollary 10.14, first sentence: two cube points with `∂₁ x = ∂₁ x' = b` have the same winding
vector if and only if they differ by a rational boundary. -/
theorem winding_iff {a c h : ℕ} (D₂ : Matrix (Fin t) (Fin a) ℤ) (D₁ : Matrix (Fin c) (Fin t) ℤ)
    (hD : D₁ * D₂ = 0) (ζ : Fin h → Fin t → ℤ) (hζ : CohomologyBasis D₂ D₁ ζ) (b : Fin c → ℚ)
    (x x' : Fin t → ℚ) (hx : ∀ i, x i = 0 ∨ x i = 1) (hx' : ∀ i, x' i = 0 ∨ x' i = 1)
    (hb : (rat D₁).mulVec x = b) (hb' : (rat D₁).mulVec x' = b) :
    winding ζ x = winding ζ x' ↔ ∃ y, x - x' = (rat D₂).mulVec y :=
  SymmName.winding_iff hζ x x' (hb.trans hb'.symm)

/-- The fibre of `κ` through a cube point `x` with `∂₁ x = b` is the seam `{0,1}^t ∩ (x + B₁)`. -/
theorem fibre_eq_seam {a c h : ℕ} (D₂ : Matrix (Fin t) (Fin a) ℤ) (D₁ : Matrix (Fin c) (Fin t) ℤ)
    (hD : D₁ * D₂ = 0) (ζ : Fin h → Fin t → ℤ) (hζ : CohomologyBasis D₂ D₁ ζ) (b : Fin c → ℚ)
    (x : Fin t → ℚ) (hx : ∀ i, x i = 0 ∨ x i = 1) (hb : (rat D₁).mulVec x = b) :
    {x' : Fin t → ℚ | (∀ i, x' i = 0 ∨ x' i = 1) ∧ (rat D₁).mulVec x' = b ∧
      winding ζ x' = winding ζ x} = seam D₂ x :=
  SymmName.seam_eq hD hζ b x hb

/-- `W₀` is the flat of all `x` with `∂₁ x = b` and prescribed pairings `v · x = p v` with a set `V`
of integral cocycles (the pins). Its cube set contains the seam of each of its points. -/
theorem union_of_seams {a c : ℕ} (D₂ : Matrix (Fin t) (Fin a) ℤ) (D₁ : Matrix (Fin c) (Fin t) ℤ)
    (hD : D₁ * D₂ = 0) (b : Fin c → ℚ) (V : Set (Fin t → ℤ))
    (hV : ∀ v ∈ V, Matrix.vecMul (ratVec v) (rat D₂) = 0) (p : (Fin t → ℤ) → ℚ)
    (W₀ : AffineSubspace ℚ (Fin t → ℚ))
    (hW₀ : ∀ x, x ∈ W₀ ↔ (rat D₁).mulVec x = b ∧ ∀ v ∈ V, ratVec v ⬝ᵥ x = p v) :
    ∀ x ∈ cubeSet W₀, seam D₂ x ⊆ cubeSet W₀ :=
  SymmName.union_seams hD b V hV p W₀ hW₀

/-- The naming statement. One catalogue of at most `2^t` names serves every pinned flat `W₀` of the
complex and right side `b`: for `W = aff (W₀ ∩ {0,1}^t)` and a largest seam in `W`, the direction of
the affine span of this seam lies in the catalogue, has excess zero and costs at most `r` plus the
logarithm of the number of seams met. -/
theorem seam_name {a c : ℕ} (D₂ : Matrix (Fin t) (Fin a) ℤ) (D₁ : Matrix (Fin c) (Fin t) ℤ)
    (hD : D₁ * D₂ = 0) (b : Fin c → ℚ) :
    ∃ 𝒮 : Finset (Submodule ℚ (Fin t → ℚ)), 𝒮.card ≤ 2 ^ t ∧
      ∀ (V : Set (Fin t → ℤ)) (_ : ∀ v ∈ V, Matrix.vecMul (ratVec v) (rat D₂) = 0)
        (p : (Fin t → ℤ) → ℚ) (W₀ : AffineSubspace ℚ (Fin t → ℚ))
        (_ : ∀ x, x ∈ W₀ ↔ (rat D₁).mulVec x = b ∧ ∀ v ∈ V, ratVec v ⬝ᵥ x = p v),
        let W := affineSpan ℚ (cubeSet W₀)
        ∀ x ∈ cubeSet W, (∀ x' ∈ cubeSet W, (seam D₂ x').ncard ≤ (seam D₂ x).ncard) →
          (affineSpan ℚ (seam D₂ x)).direction ∈ 𝒮 ∧
          excess (affineSpan ℚ (seam D₂ x)).direction W = 0 ∧
          cost (affineSpan ℚ (seam D₂ x)).direction W ≤
            deficiency W + Real.logb 2 ((seam D₂) '' cubeSet W).ncard :=
  SymmName.seam_name hD b

end FiniteMath.Verification.SymmNameSeam

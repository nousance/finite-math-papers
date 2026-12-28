module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Review.SymmNameFormsProof.Forms

@[expose] public section

/-! # Affine forms with few values on a spread set

Paper 11, Theorem 10.16. The theorem of Sudakov and Tomon is a hypothesis of the first part. The second
part assumes nothing. -/

noncomputable section
namespace FiniteMath.Verification.SymmNameForms
open Finset Module

variable {d : ℕ}

/-- The dimension `d` of the direction `D` of `W`. -/
def dim (W : AffineSubspace ℝ (Fin d → ℝ)) : ℕ := finrank ℝ W.direction

/-- The uniform law of the finite set `Z` is `κ`-spread: an affine subspace that meets `aff Z`
in codimension `c ≥ 1` contains at most a fraction `2^(-c/κ)` of `Z`. -/
def Spread (κ : ℝ) (Z : Set (Fin d → ℝ)) : Prop :=
  ∀ (F : AffineSubspace ℝ (Fin d → ℝ)) (c : ℕ), F ⊓ affineSpan ℝ Z ≠ ⊥ → 1 ≤ c →
    dim (F ⊓ affineSpan ℝ Z) + c = dim (affineSpan ℝ Z) →
      ((Z ∩ F).ncard : ℝ) ≤ 2 ^ (-(c:ℝ) / κ) * Z.ncard

/-- The affine forms on `ℝ^d` that take only values in `T` on `Z`. -/
def forms (Z : Set (Fin d → ℝ)) (T : Set ℝ) : Set ((Fin d → ℝ) →ᵃ[ℝ] ℝ) := {f | ∀ z ∈ Z, f z ∈ T}

/-- Theorem 1.1 of Sudakov and Tomon: a binary matrix `M` with `m` rows and `n` columns is constant on some
rectangle with at least `2^(-C √(rank M)) m` rows and `2^(-C √(rank M)) n` columns, `C` absolute. -/
def SudakovTomon : Prop :=
  ∃ C : ℝ, ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
      (2:ℝ)^(-(C * Real.sqrt M.rank)) * m ≤ A.card ∧ (2:ℝ)^(-(C * Real.sqrt M.rank)) * n ≤ B.card ∧
        ∀ i ∈ A, ∀ j ∈ B, M i j = v

theorem forms_eq (Z : Set (Fin d → ℝ)) (T : Finset ℝ) : forms Z (T : Set ℝ) = SymmForms.forms Z T := rfl

/-- Theorem 10.16, first part. For an absolute `c₀`: if the finite set `Z` affinely spans `ℝ^d` and its
uniform law is `κ`-spread, `κ ≥ 1`, at most `2^(c₀ (κ+1) √(d+1))` affine forms are zero or one on `Z`. -/
theorem binary_forms (hST : SudakovTomon) : ∃ c₀ : ℝ, ∀ (d : ℕ) (κ : ℝ) (Z : Set (Fin d → ℝ)),
    1 ≤ κ → Z.Finite → affineSpan ℝ Z = ⊤ → Spread κ Z →
      (forms Z {0, 1}).Finite ∧ ((forms Z {0, 1}).ncard : ℝ) ≤ 2^(c₀ * (κ+1) * Real.sqrt (d+1)):= by
  obtain ⟨c₀, h⟩ := SymmForms.binary hST
  refine ⟨c₀, fun d κ Z h1 h2 h3 h4 => ?_⟩
  have e : forms Z {0, 1} = SymmForms.forms Z {0, 1} := by rw [← forms_eq]; simp
  rw [e]
  exact ⟨SymmForms.forms_finite h2 h3 _, h d κ Z h1 h2 h3 h4⟩

/-- Theorem 10.16, second part. For every finite value set `T` there is a constant `C`, depending on `T`
alone, with at most `2^(C κ √(d+1) log₂ (d+2))` such forms. -/
theorem finite_forms (T : Set ℝ) (hT : T.Finite) : ∃ C : ℝ, ∀ (d : ℕ) (κ : ℝ) (Z : Set (Fin d → ℝ)),
    1 ≤ κ → Z.Finite → affineSpan ℝ Z = ⊤ → Spread κ Z →
      (forms Z T).Finite ∧
        ((forms Z T).ncard : ℝ) ≤ 2^(C * (κ * Real.sqrt (d+1) * Real.logb 2 (d+2))):= by
  obtain ⟨T, rfl⟩ := hT.exists_finset_coe
  obtain ⟨C, h⟩ := SymmForms.finite T
  exact ⟨C, fun d κ Z h1 h2 h3 h4 => ⟨SymmForms.forms_finite h2 h3 _, h d κ Z h1 h2 h3 h4⟩⟩

end FiniteMath.Verification.SymmNameForms

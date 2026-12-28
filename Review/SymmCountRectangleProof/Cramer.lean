module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # Extremal minors give integral elimination

The paper eliminates with pivots of smallest valuation. A minor of largest
weighted norm gives the same factorisation by Cramer's rule. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

noncomputable section
namespace FiniteMath.SymmCount
open Finset

variable {X Y : Type} [Finite X] [Finite Y] {K : Type} [Field K]

/-- A square minor, with repetitions allowed. -/
def minor (C : X → Y → K) {n : ℕ} (I : Fin n → X) (J : Fin n → Y) : K :=
  (Matrix.of fun i j => C (I i) (J j)).det

/-- The coefficients of row `x` in the rows `I`. -/
def coeff (C : X → Y → K) {n : ℕ} (I : Fin n → X) (J : Fin n → Y) (x : X) (i : Fin n) : K :=
  minor C (Function.update I i x) J / minor C I J

theorem coeff_eq (C : X → Y → K) {n : ℕ} (I : Fin n → X) (J : Fin n → Y) (x : X) :
    coeff C I J x = Matrix.vecMul (fun j => C x (J j)) (Matrix.of fun i j => C (I i) (J j))⁻¹ := by
  set P : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => C (I i) (J j) with hP
  ext i
  rw [Matrix.inv_def, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    ← Matrix.mulVec_transpose, Matrix.adjugate_transpose, ← Matrix.cramer_eq_adjugate_mulVec]
  rw [coeff, div_eq_inv_mul]
  congr 1
  rw [Matrix.cramer_transpose_apply, minor]
  congr 1
  ext a b
  by_cases h : a = i
  · subst h; simp [Matrix.updateRow_self]
  · simp [Matrix.updateRow_ne h, h, hP]

/-- The Schur complement of an entry. -/
theorem residual (C : X → Y → K) {n : ℕ} (I : Fin n → X) (J : Fin n → Y) (h : minor C I J ≠ 0)
    (x : X) (y : Y) :
    ∃ (I' : Fin (n+1) → X) (J' : Fin (n+1) → Y),
      minor C I' J' = minor C I J * (C x y - ∑ i, coeff C I J x i * C (I i) y) := by
  refine ⟨Fin.snoc I x, Fin.snoc J y, ?_⟩
  set P : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => C (I i) (J j) with hP
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 h
  letI : Invertible P := P.invertibleOfIsUnitDet hu
  have key := Matrix.det_fromBlocks₁₁ P (Matrix.of fun i (_ : Fin 1) => C (I i) y)
    (Matrix.of fun (_ : Fin 1) j => C x (J j)) (Matrix.of fun _ _ => C x y)
  have e : minor C (Fin.snoc I x : Fin (n+1) → X) (Fin.snoc J y : Fin (n+1) → Y) =
      (Matrix.fromBlocks P (Matrix.of fun i (_ : Fin 1) => C (I i) y)
        (Matrix.of fun (_ : Fin 1) j => C x (J j)) (Matrix.of fun _ _ => C x y)).det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv.symm, minor]
    congr 1
    ext a b
    have s1 : ∀ i : Fin n, (Fin.snoc I x : Fin (n+1) → X) (Fin.castAdd 1 i) = I i :=
      fun i => Fin.snoc_castSucc (α := fun _ => X) x I i
    have s2 : (Fin.snoc I x : Fin (n+1) → X) (Fin.natAdd n 0) = x :=
      Fin.snoc_last (α := fun _ => X) x I
    have s3 : ∀ i : Fin n, (Fin.snoc J y : Fin (n+1) → Y) (Fin.castAdd 1 i) = J i :=
      fun i => Fin.snoc_castSucc (α := fun _ => Y) y J i
    have s4 : (Fin.snoc J y : Fin (n+1) → Y) (Fin.natAdd n 0) = y :=
      Fin.snoc_last (α := fun _ => Y) y J
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Matrix.of_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, s1, s3,
        Matrix.fromBlocks_apply₁₁, hP]
    · rw [Subsingleton.elim j 0]
      simp only [Matrix.of_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, s1, s4, Matrix.fromBlocks_apply₁₂]
    · rw [Subsingleton.elim i 0]
      simp only [Matrix.of_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, s2, s3, Matrix.fromBlocks_apply₂₁]
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [Matrix.of_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, s2, s4, Matrix.fromBlocks_apply₂₂]
  rw [e, key]
  change P.det * _ = P.det * _
  congr 1
  rw [Matrix.det_fin_one, Matrix.sub_apply, Matrix.invOf_eq_nonsing_inv, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 1
  rw [coeff_eq]
  rfl

end FiniteMath.SymmCount

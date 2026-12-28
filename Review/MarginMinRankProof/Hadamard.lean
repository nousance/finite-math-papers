module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # Hadamard's inequality and a bordered determinant -/

noncomputable section
namespace MarginMinRank
open Finset Matrix Module

theorem hadamard {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : |A.det| ≤ ∏ i, √(∑ j, A i j ^ 2) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin N)) = N) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (A i)
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [Orientation.volumeForm_robust' _ b v, Basis.det_apply] at h
  have e : b.toBasis.toMatrix v = Aᵀ := by
    ext i j
    simp [Basis.toMatrix_apply, b, v]
  rw [e, det_transpose] at h
  refine h.trans (le_of_eq (prod_congr rfl fun i _ => ?_))
  rw [EuclideanSpace.norm_eq]
  simp [v]

theorem hadamard' {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    |A.det| ≤ ∏ i, √(∑ j, A i j ^ 2) := by
  let e := Fintype.equivFin ι
  have h := hadamard (A.submatrix e.symm e.symm)
  rw [det_submatrix_equiv_self] at h
  refine h.trans (le_of_eq ?_)
  rw [← e.symm.prod_comp fun i => √(∑ j, A i j ^ 2)]
  apply prod_congr rfl; intro i _
  rw [← e.symm.sum_comp fun j => A (e.symm i) j ^ 2]; rfl

/-- A square matrix bordered by ones, with a zero corner. -/
def border {R : Type*} [Zero R] [One R] {r : ℕ} (U : Matrix (Fin r) (Fin r) R) : Matrix (Unit ⊕ Fin r) (Unit ⊕ Fin r) R :=
  fromBlocks 0 (of fun _ _ => 1) (of fun _ _ => 1) U

lemma border_double {r : ℕ} (U : Matrix (Fin r) (Fin r) ℝ) :
    2 * (border (of fun i j => 2 * U i j - 1)).det = 2 ^ r * (border U).det := by
  let L : Matrix (Unit ⊕ Fin r) (Unit ⊕ Fin r) ℝ := fromBlocks 1 0 (of fun _ _ => -1) ((2 : ℝ) • 1)
  let D : Matrix (Unit ⊕ Fin r) (Unit ⊕ Fin r) ℝ := fromBlocks ((2 : ℝ) • 1) 0 0 1
  have h : L * border U = border (of fun i j => 2 * U i j - 1) * D := by
    unfold border
    rw [fromBlocks_multiply, fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
    · ext i j; simp [Matrix.mul_apply, Matrix.one_apply]; ring
  have d := congrArg det h
  rw [det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂] at d
  have e1 : ((2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)).det = 2 ^ r := by
    rw [det_smul]; simp
  have e2 : ((2 : ℝ) • (1 : Matrix Unit Unit ℝ)).det = 2 := by
    rw [det_smul]; simp
  rw [e1, e2] at d
  simp only [det_one, one_mul, mul_one] at d
  linarith

lemma border_bound {r : ℕ} (U : Matrix (Fin r) (Fin r) ℝ) (h : ∀ i j, U i j = 0 ∨ U i j = 1) :
    2 ^ r * |(border U).det| ≤ 2 * (√r * √(r + 1) ^ r) := by
  have a := hadamard' (border (of fun i j => 2 * U i j - 1))
  have b := border_double U
  have sq : ∀ i j, (2 * U i j - 1) ^ 2 = 1 := by
    intro i j; rcases h i j with e | e <;> rw [e] <;> norm_num
  rw [Fintype.prod_sum_type] at a
  simp only [Fintype.sum_sum_type, border, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, of_apply, sq] at a
  simp at a
  have : 2 ^ r * |(border U).det| = 2 * |(border (of fun i j => 2 * U i j - 1)).det| := by
    have := congrArg abs b
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r)] at this
    exact this.symm
  rw [this]
  unfold border
  rw [add_comm (r : ℝ) 1]
  linarith

/-- The bordered determinant of an invertible matrix. -/
lemma border_det {r : ℕ} (U : Matrix (Fin r) (Fin r) ℝ) (hU : IsUnit U) :
    (border U).det = -(U.det * ∑ i, ∑ j, U⁻¹ i j) := by
  have := hU.invertible
  unfold border
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  have : (0 - (of fun _ _ => 1 : Matrix Unit (Fin r) ℝ) * U⁻¹ * (of fun _ _ => 1 : Matrix (Fin r) Unit ℝ)).det =
      -∑ i, ∑ j, U⁻¹ i j := by
    rw [det_unique, Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.mul_apply]
    simp only [Matrix.mul_apply, of_apply, one_mul, mul_one]
    rw [sum_comm]
  rw [this]; ring

end MarginMinRank

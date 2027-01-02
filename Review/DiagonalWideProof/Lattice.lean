module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # A lattice of integer vectors in coordinates

A subgroup Λ of ℤ^B is A(ℤ^D) for an integer matrix A whose real extension satisfies |y|^2 ≤ C |A y|^2. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset
open scoped Classical

variable {B : Type} [Fintype B] {D : ℕ}

/-- The integer combination of the columns of a. -/
def app (a : Fin D → B → ℤ) (z : Fin D → ℤ) (x : B) : ℤ := ∑ j, z j * a j x

/-- The real extension. -/
def appR (a : Fin D → B → ℤ) (y : Fin D → ℝ) (x : B) : ℝ := ∑ j, y j * a j x

theorem app_cast (a : Fin D → B → ℤ) (z : Fin D → ℤ) (x : B) : ((app a z x : ℤ) : ℝ) = appR a (fun j => (z j : ℝ)) x := by
  simp [app, appR]

/-- The Gram matrix. -/
def gr (a : Fin D → B → ℤ) : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j => ∑ x, a i x * a j x

theorem gr_det {a : Fin D → B → ℤ} (inj : ∀ z, app a z = 0 → z = 0) : (gr a).det ≠ 0 := by
  intro h
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine v0 (inj v ?_)
  have q : ∑ x, app a v x ^ 2 = 0 := by
    have e : ∑ x, app a v x ^ 2 = ∑ i, v i * (gr a).mulVec v i := by
      simp only [Matrix.mulVec, dotProduct, gr, Matrix.of_apply, app, pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      exact sum_congr rfl fun x _ => by ring
    rw [e, hv]; simp
  funext x
  have := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (app a v x)).1 q x (mem_univ x)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

theorem lower {a : Fin D → B → ℤ} (inj : ∀ z, app a z = 0 → z = 0) : ∃ c : ℝ, 0 < c ∧ ∀ y : Fin D → ℝ, c * ∑ i, y i ^ 2 ≤ ∑ x, appR a y x ^ 2 := by
  set G : Matrix (Fin D) (Fin D) ℝ := (gr a).map (Int.cast : ℤ → ℝ) with hG
  have dG : G.det ≠ 0 := by
    have : G.det = (((gr a).det : ℤ) : ℝ) := (Int.cast_det (R := ℝ) (gr a)).symm
    rw [this]; exact_mod_cast gr_det inj
  have u : IsUnit G.det := isUnit_iff_ne_zero.mpr dG
  -- G y = a (A y)
  have g1 : ∀ y i, G.mulVec y i = ∑ x, (a i x : ℝ) * appR a y x := by
    intro y i
    simp only [Matrix.mulVec, dotProduct, hG, Matrix.map_apply, gr, Matrix.of_apply, appR, mul_sum, Int.cast_sum, Int.cast_mul, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring
  set K : Fin D → B → ℝ := fun i x => ∑ j, G⁻¹ i j * a j x with hK
  have g2 : ∀ y i, y i = ∑ x, K i x * appR a y x := by
    intro y i
    have : (G⁻¹.mulVec (G.mulVec y)) i = y i := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G u, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec, dotProduct]
    simp only [g1, hK, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring
  set S := ∑ i, ∑ x, K i x ^ 2 with hS
  have S0 : 0 ≤ S := sum_nonneg fun i _ => sum_nonneg fun x _ => sq_nonneg _
  refine ⟨1 / (S + 1), by positivity, fun y => ?_⟩
  have Q0 : 0 ≤ ∑ x, appR a y x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have b : ∑ i, y i ^ 2 ≤ S * ∑ x, appR a y x ^ 2 := by
    rw [hS, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [g2 y i]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- Coordinates for a subgroup. -/
theorem coords (Λ : Submodule ℤ (B → ℤ)) : ∃ (D : ℕ) (a : Fin D → B → ℤ), (∀ z, app a z ∈ Λ) ∧ (∀ h ∈ Λ, ∃ z, app a z = h) ∧ Function.Injective (app a) := by
  obtain ⟨D, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ B) Λ
  have e : ∀ z : Fin D → ℤ, app (fun j => (b j : B → ℤ)) z = ((∑ j, z j • b j : Λ) : B → ℤ) := by
    intro z; funext x; simp [app]
  refine ⟨D, fun j => (b j : B → ℤ), fun z => by rw [e]; exact Subtype.property _, fun h hh => ⟨b.repr ⟨h, hh⟩, by rw [e, b.sum_repr]⟩, fun z z' hz => ?_⟩
  rw [e, e] at hz
  have := Subtype.ext hz
  exact b.equivFun.symm.injective (by rw [b.equivFun_symm_apply, b.equivFun_symm_apply]; exact this)

end DiagonalWide

module

public import Review.DiagonalWideProof.Lattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! # Orthonormal coordinates on the space of the lattice -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset MeasureTheory
open scoped Classical InnerProductSpace

variable {B : Type} [Fintype B] {D r D0 : ℕ}

/-- The real extension as a linear map. -/
def lin (a : Fin D → B → ℤ) : (Fin D → ℝ) →ₗ[ℝ] EuclideanSpace ℝ B where
  toFun y := WithLp.toLp 2 (appR a y)
  map_add' y z := by ext x; simp [appR, add_mul, sum_add_distrib]
  map_smul' c y := by ext x; simp [appR, mul_sum, mul_assoc]

theorem lin_apply (a : Fin D → B → ℤ) (y : Fin D → ℝ) (x : B) : lin a y x = appR a y x := rfl

theorem lin_inj {a : Fin D → B → ℤ} (inj : ∀ z, app a z = 0 → z = 0) : Function.Injective (lin a) := by
  obtain ⟨c, c0, hc⟩ := lower inj
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h0 : ∀ x, appR a y x = 0 := fun x => by rw [← lin_apply, hy]; rfl
  have := hc y
  simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at this
  have s : ∑ i, y i ^ 2 = 0 := le_antisymm (by nlinarith [show 0 ≤ ∑ i, y i ^ 2 from sum_nonneg fun i _ => sq_nonneg _]) (sum_nonneg fun i _ => sq_nonneg _)
  funext i
  exact pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 s i (mem_univ i))

/-- Orthonormal coordinates that extend given ones: D = D0 + r, and in new coordinates g the vector A y has norm |g| and
the inner products with the given o_i are the first D0 coordinates. -/
theorem coordinates {a : Fin D → B → ℤ} (inj : ∀ z, app a z = 0 → z = 0) (o : Fin D0 → B → ℝ)
    (orth : ∀ i j, ∑ x, o i x * o j x = if i = j then 1 else 0) (mem : ∀ i, ∃ y, appR a y = o i) :
    ∃ (r : ℕ) (L : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D0 ⊕ Fin r → ℝ)), (∀ y, ∑ x, appR a y x ^ 2 = ∑ i, L y i ^ 2) ∧
      ∀ y i, ∑ x, o i x * appR a y x = L y (Sum.inl i) := by
  set V := LinearMap.range (lin a) with hV
  have li := lin_inj inj
  have fV : Module.finrank ℝ V = D := by rw [hV, LinearMap.finrank_range_of_inj li]; simp
  have ho : ∀ i, (WithLp.toLp 2 (o i) : EuclideanSpace ℝ B) ∈ V := fun i => by
    obtain ⟨y, hy⟩ := mem i; exact ⟨y, by ext x; rw [lin_apply, hy]⟩
  let w : Fin D0 → V := fun i => ⟨WithLp.toLp 2 (o i), ho i⟩
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Submodule.coe_inner]
    simp only [w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← orth i j]; exact sum_congr rfl fun x _ => mul_comm _ _
  have le : D0 ≤ D := by
    have := hw.linearIndependent.fintype_card_le_finrank
    rwa [fV, Fintype.card_fin] at this
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le le
  let v : Fin D0 ⊕ Fin r → V := Sum.elim w fun _ => 0
  have hv : Orthonormal ℝ ((Set.range Sum.inl).domRestrict v) := by
    have e : ((Set.range Sum.inl).domRestrict v) = w ∘ (Equiv.ofInjective (Sum.inl : Fin D0 → Fin D0 ⊕ Fin r) Sum.inl_injective).symm := by
      funext ⟨x, hx⟩
      obtain ⟨i, rfl⟩ := hx
      have : (Equiv.ofInjective (Sum.inl : Fin D0 → Fin D0 ⊕ Fin r) Sum.inl_injective).symm ⟨Sum.inl i, i, rfl⟩ = i := by
        rw [Equiv.symm_apply_eq]; rfl
      rw [Function.comp, this]; rfl
    rw [e]; exact hw.comp _ (Equiv.injective _)
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by rw [fV, hr]; simp)
  let e1 : (Fin D → ℝ) ≃ₗ[ℝ] V := LinearEquiv.ofInjective (lin a) li
  let L : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D0 ⊕ Fin r → ℝ) := e1.trans (b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _))
  have Lv : ∀ y i, L y i = ⟪b i, e1 y⟫_ℝ := fun y i => b.repr_apply_apply (e1 y) i
  refine ⟨r, L, fun y => ?_, fun y i => ?_⟩
  · have n1 : ‖e1 y‖ ^ 2 = ∑ i, L y i ^ 2 := by
      rw [← b.sum_sq_norm_inner_right (e1 y)]
      exact sum_congr rfl fun i _ => by rw [Lv, Real.norm_eq_abs, sq_abs]
    rw [← n1]
    change _ = ‖lin a y‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun x _ => by rw [lin_apply, Real.norm_eq_abs, sq_abs]
  · rw [Lv, hb _ ⟨i, rfl⟩, Submodule.coe_inner]
    change _ = ⟪(WithLp.toLp 2 (o i) : EuclideanSpace ℝ B), lin a y⟫_ℝ
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact sum_congr rfl fun x _ => mul_comm _ _

end DiagonalWide

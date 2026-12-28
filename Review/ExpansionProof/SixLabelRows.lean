module

public import Review.ExpansionProof.SixLabelTests

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Sign arrays and four-dimensional allowed spaces

The array is the ordered list of signed row vectors. The map `synth` takes
real linear combinations, so its range is the allowed space. The projective
column criterion is independent of orientations and of repeated columns.
-/

abbrev Rows (m : ℕ) := Index → Fin m → Bool

def col (A : Rows m) (j : Fin m) : Ray × Bool :=
  columnEquiv.symm (fun i => A i j)

def rays (A : Rows m) : Finset Ray :=
  univ.image (fun j => (col A j).1)

def assemble (m : ℕ) : ((Fin m → Ray) × (Fin m → Bool)) ≃ Rows m where
  toFun z i j := columnEquiv (z.1 j, z.2 j) i
  invFun A := (fun j => (col A j).1, fun j => (col A j).2)
  left_inv := by
    intro z
    simp [col]
  right_inv := by
    intro A
    funext i j
    simp [col]

theorem rays_assemble (z : (Fin m → Ray) × (Fin m → Bool)) :
    rays (assemble m z) = univ.image z.1 := by
  unfold rays
  congr 1
  funext j
  change (columnEquiv.symm (columnEquiv (z.1 j, z.2 j))).1 = _
  rw [Equiv.symm_apply_apply]

theorem signs_col (A : Rows m) (j : Fin m) :
    (fun i => sign (A i j)) = sign (col A j).2 • vertex (col A j).1 := by
  have he : decode (col A j) = fun i => A i j := columnEquiv.apply_symm_apply _
  rw [← signs_decode (col A j), he]
  rfl

def synth (A : Rows m) : Coeff →ₗ[ℝ] (Fin m → ℝ) where
  toFun x := ∑ i, x i • signs (A i)
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' a x := by simp [smul_sum, mul_smul]

def rowSpan (A : Rows m) : Space m := LinearMap.range (synth A)

theorem synth_apply (A : Rows m) (x : Coeff) (j : Fin m) :
    synth A x j = sign (col A j).2 * dot x (vertex (col A j).1) := by
  change (∑ i, x i • signs (A i)) j = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot, mul_sum]
  apply sum_congr rfl
  intro i _
  change x i * sign (A i j) = _
  have h : sign (A i j) = sign (col A j).2 * vertex (col A j).1 i :=
    congrFun (signs_col A j) i
  rw [h, mul_left_comm]

theorem synth_zero_of_eq (A : Rows m) {x : Coeff} {j : Fin m}
    (hz : synth A x j = 0) : dot x (vertex (col A j).1) = 0 := by
  rw [synth_apply] at hz
  exact (mul_eq_zero.mp hz).resolve_left (sign_ne_zero _)

theorem synth_injective {A : Rows m} (hg : Good (rays A)) : Injective (synth A) := by
  intro x y h
  apply sub_eq_zero.mp
  apply hg.erase_spans (false,0)
  intro p hp _
  obtain ⟨j,-,rfl⟩ := mem_image.mp hp
  exact synth_zero_of_eq A (by rw [map_sub, h, sub_self]; rfl)

theorem active_rowSpan {A : Rows m} (hg : Good (rays A)) : active (rowSpan A) = univ := by
  apply eq_univ_of_forall
  intro j
  rw [mem_active]
  rintro ⟨x,hx⟩
  have hz : x = 0 := by
    apply hg.erase_spans (col A j).1
    intro p hp hne
    obtain ⟨k,-,rfl⟩ := mem_image.mp hp
    have hkj : k ≠ j := by intro he; subst k; exact hne rfl
    exact synth_zero_of_eq A (by rw [hx, Pi.single_eq_of_ne hkj])
  rw [hz, map_zero] at hx
  simpa using congrFun hx j

theorem UnitSign.with_orientation {a : ℝ} (ha : UnitSign a) (b : Bool) :
    UnitSign (sign b * a) := by
  obtain ⟨c,rfl⟩ := ha
  exact ⟨twist b c, (sign_twist ..).symm⟩

theorem all_tests (A : Rows m) (x : Coeff) :
    (∀ p ∈ rays A, UnitSign (dot x (vertex p))) ↔
      ∃ y, synth A x = signs y := by
  constructor
  · intro h
    have ht (j : Fin m) : ∃ c, synth A x j = sign c := by
      rw [synth_apply]
      exact (h _ (mem_image_of_mem _ (mem_univ j))).with_orientation _
    choose y hy using ht
    exact ⟨y, funext hy⟩
  · rintro ⟨y,hy⟩ p hp
    obtain ⟨j,-,rfl⟩ := mem_image.mp hp
    have hj : UnitSign (synth A x j) := ⟨y j, congrFun hy j⟩
    have hh := hj.with_orientation (col A j).2
    rw [synth_apply, ← mul_assoc, sign_mul_self, one_mul] at hh
    exact hh

def signedRow (A : Rows m) (q : Choice) (j : Fin m) : Bool :=
  twist q.2 (A q.1 j)

theorem synth_axis (A : Rows m) (q : Choice) : synth A (axis q) = signs (signedRow A q) := by
  funext j
  change (∑ i, axis q i • signs (A i)) j = _
  rw [Fintype.sum_eq_single q.1]
  · simp [axis, signedRow, signs]
  · intro i hi
    simp [axis, hi]

theorem signedRow_mem (A : Rows m) (q : Choice) : signedRow A q ∈ accepted (rowSpan A) :=
  mem_accepted.mpr ⟨axis q, synth_axis A q⟩

theorem row_mem (A : Rows m) (i : Index) : A i ∈ accepted (rowSpan A) :=
  signedRow_mem A (i,true)

theorem rowSpan_le {A : Rows m} {V : Space m} :
    rowSpan A ≤ V ↔ ∀ i, signs (A i) ∈ V := by
  constructor
  · exact fun h i => h (mem_accepted.mp (row_mem A i))
  · rintro h _ ⟨x,rfl⟩
    change ∑ i, x i • signs (A i) ∈ V
    exact V.sum_mem fun i _ => V.smul_mem _ (h i)

theorem signSpan_rowSpan (A : Rows m) : signSpan (rowSpan A) = rowSpan A :=
  le_antisymm (signSpan_le _) (rowSpan_le.mpr fun i =>
    Submodule.subset_span ⟨A i, row_mem A i, rfl⟩)

theorem signs_injective : Injective (signs (m := m)) :=
  fun _ _ h => funext fun j => FiniteMath.Review.ExpansionGeometry.sign_injective (congrFun h j)

theorem signedRow_injective {A : Rows m} (h : Injective (synth A)) :
    Injective (signedRow A) := by
  intro p q he
  apply axis_injective
  apply h
  rw [synth_axis, synth_axis, he]

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end

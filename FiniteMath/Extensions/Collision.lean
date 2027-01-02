module

public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
An algebraic check of the inverse count for Paper 11. Two rank-one changes
lead to the same symmetric target. If their terminal indices differ and
the two kernel witnesses start at the corresponding indices, the second
change acts trivially on the first kernel. This proves a rank identity
even before requiring the changed blocks to be disjoint.
-/

namespace SymmetricChanges

open Matrix Module

variable {I K : Type*} [Fintype I] [Field K]
variable {A A' B : Matrix I I K} {v w x y : I → K} {c d : K}

def increment (c : K) (v : I → K) : Matrix I I K := c • vecMulVec v v

omit [Fintype I] in
private theorem symm_inc (c : K) (v : I → K) : (increment c v).IsSymm := by
  apply IsSymm.smul
  apply IsSymm.ext
  intro i j
  exact mul_comm _ _

theorem action (c : K) (v x : I → K) :
    increment c v *ᵥ x = (c * (v ⬝ᵥ x)) • v := by
  rw [increment, smul_mulVec, vecMulVec_mulVec, mul_smul]
  congr 1
  funext i
  exact mul_comm _ _

private theorem exchange (hB : B.IsSymm) (x y : I → K) :
    x ⬝ᵥ B *ᵥ y = y ⬝ᵥ B *ᵥ x := by
  have h := dotProduct_transpose_mulVec B x y
  rw [hB.eq] at h
  exact h

private theorem cancel (hB : B.IsSymm) (z : I → K) (hy : B *ᵥ y = d • w)
    (hd : d ≠ 0) (hz : y ⬝ᵥ B *ᵥ z = 0) : w ⬝ᵥ z = 0 := by
  rw [exchange hB, hy, dotProduct_smul, smul_eq_mul, dotProduct_comm z w] at hz
  exact (mul_eq_zero.mp hz).resolve_left hd

/-- A nonzero action on one kernel vector raises the rank by one. -/
theorem step (hA : A.IsSymm) (hx : A *ᵥ x = 0) (hv : v ⬝ᵥ x ≠ 0)
    (hc : c ≠ 0) : (A + increment c v).rank = A.rank + 1 := by
  let p : (I → K) →ₗ[K] K :=
    { toFun := fun z => v ⬝ᵥ z
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hB : (A + increment c v).IsSymm := hA.add (symm_inc _ _)
  have hBx : (A + increment c v) *ᵥ x = (c * (v ⬝ᵥ x)) • v := by
    rw [add_mulVec, hx, zero_add, action]
  have inter : (A + increment c v).mulVecLin.ker = A.mulVecLin.ker ⊓ p.ker := by
    ext z
    simp only [Submodule.mem_inf, LinearMap.mem_ker, mulVecLin_apply]
    change _ ↔ _ ∧ v ⬝ᵥ z = 0
    constructor
    · intro hz
      have h := cancel hB z hBx (mul_ne_zero hc hv) (by rw [hz, dotProduct_zero])
      exact ⟨by simpa [add_mulVec, action, h] using hz, h⟩
    · rintro ⟨hz, hw⟩
      simp [add_mulVec, action, hz, hw]
  have strict : (A + increment c v).mulVecLin.ker < A.mulVecLin.ker := by
    rw [inter]
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hx' : x ∈ A.mulVecLin.ker ⊓ p.ker := by
      rw [heq]
      exact LinearMap.mem_ker.mpr hx
    exact hv (LinearMap.mem_ker.mp hx'.2)
  have less := Submodule.finrank_lt_finrank_of_lt strict
  have h₁ := A.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := (A + increment c v).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin] at h₁ h₂
  have h₃ := p.finrank_range_add_finrank_ker
  have h₄ := p.range.finrank_le
  rw [finrank_self] at h₄
  have h₅ := A.mulVecLin.ker.finrank_sup_add_finrank_inf_eq p.ker
  rw [← inter] at h₅
  have h₆ := (A.mulVecLin.ker ⊔ p.ker).finrank_le
  omega

variable [LinearOrder I] {i j : I}

/-- The direction ends where the witnessing kernel vector starts. -/
structure Meet (v x : I → K) (i : I) : Prop where
  last : v i ≠ 0
  first : x i ≠ 0
  later : ∀ k > i, v k = 0
  earlier : ∀ k < i, x k = 0

private theorem apart (hv : Meet v x i) (hw : Meet w y j) (h : i < j) :
    v ⬝ᵥ y = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hl : k < j
  · exact mul_eq_zero_of_right _ (hw.earlier _ hl)
  · exact mul_eq_zero_of_left (hv.later _ (lt_of_lt_of_le h (le_of_not_gt hl))) _

theorem Meet.nonzero (hv : Meet v x i) : v ⬝ᵥ x ≠ 0 := by
  unfold dotProduct
  rw [Finset.sum_eq_single i]
  · exact mul_ne_zero hv.last hv.first
  · intro k _ h
    rcases lt_or_gt_of_ne h with h | h
    · exact mul_eq_zero_of_right _ (hv.earlier _ h)
    · exact mul_eq_zero_of_left (hv.later _ h) _
  · simp

/-- Distinct terminal indices force cross orthogonality on the full
old kernel. We calculate with the common target on the two witnesses. -/
theorem collision (hB : B.IsSymm) (e : B = A + increment c v)
    (e' : B = A' + increment d w) (hc : c ≠ 0) (hd : d ≠ 0)
    (hx : A *ᵥ x = 0) (hy : A' *ᵥ y = 0)
    (hv : Meet v x i) (hw : Meet w y j) (hne : i ≠ j) :
    ∀ z, A *ᵥ z = 0 → w ⬝ᵥ z = 0 := by
  have hBx : B *ᵥ x = (c * (v ⬝ᵥ x)) • v := by rw [e, add_mulVec, hx, zero_add, action]
  have hBy : B *ᵥ y = (d * (w ⬝ᵥ y)) • w := by rw [e', add_mulVec, hy, zero_add, action]
  have vanish : v ⬝ᵥ y = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact apart hv hw h
    · apply cancel hB y hBx (mul_ne_zero hc hv.nonzero)
      rw [hBy, dotProduct_smul, dotProduct_comm x w, apart hw hv h, smul_zero]
  intro z hz
  apply cancel hB z hBy (mul_ne_zero hd hw.nonzero)
  rw [e, add_mulVec, hz, zero_add, action, dotProduct_smul, dotProduct_comm y v,
    vanish, smul_zero]

/-- Removing the second update from the first source lowers the rank
when the sources have equal rank. No alphabet hypothesis is used here. -/
theorem lower (hA : A.IsSymm) (e : A + increment c v = A' + increment d w)
    (hc : c ≠ 0) (hd : d ≠ 0) (hx : A *ᵥ x = 0) (hy : A' *ᵥ y = 0)
    (hv : Meet v x i) (hw : Meet w y j) (hne : i ≠ j) :
    (A - increment d w).rank + 1 = A'.rank := by
  have h := collision (hA.add (symm_inc c v)) rfl e hc hd hx hy hv hw hne x hx
  have hx' : (A - increment d w) *ᵥ x = 0 := by
    rw [sub_mulVec, hx, action, h, mul_zero, zero_smul, sub_zero]
  have s := step (hA.sub (symm_inc d w)) hx' hv.nonzero hc
  rw [sub_add_eq_add_sub, e, add_sub_cancel_right] at s
  exact s.symm

end SymmetricChanges

module

public import Mathlib.LinearAlgebra.Prod

@[expose] public section

/-!
Eliminating a linear assignment and its multiplier in a symmetric border.

For the assignment y = T x, the transpose map S and a Hessian Q on
(x, y), substitution has equations [I S] Q (x, T x) = 0. Keeping y and
imposing the assignment by a multiplier z gives the three equations in
augmented. The cancellation works for arbitrary linear maps, without
any inverse of Q. Iteration permits triangular assignments.
-/

namespace KernelBorder

open LinearMap

variable {K E F Z : Type*} [CommRing K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup Z] [Module K Z]

variable (Q : E × F →ₗ[K] E × F) (T : E →ₗ[K] F) (S : F →ₗ[K] E)

def substituted : E →ₗ[K] E :=
  ((fst K E F) + S.comp (snd K E F)).comp (Q.comp ((id : E →ₗ[K] E).prod T))

def augmented : (E × F) × F →ₗ[K] (E × F) × F :=
  let xy := fst K (E × F) F
  let z := snd K (E × F) F
  let x := (fst K E F).comp xy
  let y := (snd K E F).comp xy
  let out := Q.comp xy
  let left := (fst K E F).comp out - S.comp z
  let right := (snd K E F).comp out + z
  (left.prod right).prod (y - T.comp x)

/-- The equations in the two auxiliary slots uniquely recover both
variables on each fibre of the projection. -/
theorem equations (x : E) (y z : F) :
    augmented Q T S ((x, y), z) = 0 ↔
      substituted Q T S x = 0 ∧ y = T x ∧ z = -(Q (x, T x)).2 := by
  change (((Q (x, y)).1 - S z, (Q (x, y)).2 + z), y - T x) = (0, 0) ↔
    (Q (x, T x)).1 + S (Q (x, T x)).2 = 0 ∧ _
  constructor
  · intro h
    have h₁ := congrArg Prod.snd h
    change y - T x = 0 at h₁
    have hy := sub_eq_zero.mp h₁
    subst y
    have h₂ := congrArg (fun a : (E × F) × F => a.1.2) h
    change (Q (x, T x)).2 + z = 0 at h₂
    have hz := eq_neg_of_add_eq_zero_right h₂
    subst z
    have h₃ := congrArg (fun a : (E × F) × F => a.1.1) h
    change (Q (x, T x)).1 - S (-(Q (x, T x)).2) = 0 at h₃
    rw [map_neg, sub_neg_eq_add] at h₃
    exact ⟨h₃, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl⟩
    simp [map_neg, sub_neg_eq_add, h]

/-- Projecting away the new variable and its multiplier is a linear
equivalence of kernels. -/
def kernelEquiv : ker (augmented Q T S) ≃ₗ[K] ker (substituted Q T S) where
  toFun a := ⟨a.val.1.1, ((equations Q T S _ _ _).mp a.property).1⟩
  invFun a :=
    ⟨((a.val, T a.val), -(Q (a.val, T a.val)).2),
      (equations Q T S _ _ _).mpr ⟨a.property, rfl, rfl⟩⟩
  left_inv a := by
    rcases a with ⟨⟨⟨x, y⟩, z⟩, h⟩
    obtain ⟨_, rfl, rfl⟩ := (equations Q T S x y z).mp h
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In particular a kernel with an injective projection to fresh
coordinates retains this property when we add the two auxiliary slots. -/
theorem fresh_injective (fresh : E →ₗ[K] Z) :
    Function.Injective (fun a : ker (augmented Q T S) => fresh a.val.1.1) ↔
      Function.Injective (fun a : ker (substituted Q T S) => fresh a.val) := by
  let e := kernelEquiv Q T S
  constructor
  · intro h a b hEq
    have : e.symm a = e.symm b := h hEq
    exact e.symm.injective this
  · intro h a b hEq
    have : e a = e b := h hEq
    exact e.injective this

section Relation

variable (X Y : E →ₗ[K] F) (Xt : F →ₗ[K] E)
    (R Rt : F ≃ₗ[K] F) (D : Z →ₗ[K] F) (Dt : F →ₗ[K] Z) (C : Z →ₗ[K] Z)

/-- A relation given as a section plus the annihilator of its first projection.
The algebraic realisation needs only these data. The paper obtains them
by the limiting isotropic subspace argument. -/
def relation (x y : F) : Prop :=
  ∃ v w, x = X v ∧ y = Y v + w ∧ Xt w = 0

/-- In the application Xt, Rt and Dt denote ordinary transposes. -/
def border : Z × E × F →ₗ[K] Z × E × F :=
  let z := fst K Z (E × F)
  let v := (fst K E F).comp (snd K Z (E × F))
  let l := (snd K E F).comp (snd K Z (E × F))
  let left := C.comp z + Dt.comp l
  let middle := Xt.comp (Y.comp v - Rt.toLinearMap.comp l)
  let right := D.comp z - R.toLinearMap.comp (X.comp v)
  left.prod (middle.prod right)

theorem border_equations (z : Z) (v : E) (l : F) :
    (z, v, l) ∈ ker (border X Y Xt R Rt D Dt C) ↔
    C z + Dt l = 0 ∧ Xt (Y v - Rt l) = 0 ∧ D z = R (X v) := by
  change (C z + Dt l, Xt (Y v - Rt l), D z - R (X v)) = (0, 0, 0) ↔ _
  simp [sub_eq_zero]

/-- Passing to the symmetric system neither adds nor loses any
possible value of the fresh variable z. -/
theorem port_kernel (z : Z) :
    (∃ v l, (z, v, l) ∈ ker (border X Y Xt R Rt D Dt C)) ↔
    ∃ x y, relation X Y Xt x y ∧ R x = D z ∧ C z + Dt (Rt.symm y) = 0 := by
  constructor
  · rintro ⟨v, l, h⟩
    obtain ⟨hc, hx, hd⟩ := (border_equations X Y Xt R Rt D Dt C z v l).mp h
    refine ⟨X v, Rt l, ⟨v, Rt l - Y v, rfl, ?_, ?_⟩, hd.symm, ?_⟩
    · rw [add_sub_cancel]
    · rw [← neg_sub, map_neg, hx, neg_zero]
    · rwa [Rt.symm_apply_apply]
  · rintro ⟨x, y, ⟨v, w, rfl, rfl, hw⟩, hd, hc⟩
    refine ⟨v, Rt.symm (Y v + w), (border_equations X Y Xt R Rt D Dt C _ _ _).mpr
      ⟨hc, ?_, hd.symm⟩⟩
    rw [Rt.apply_symm_apply, sub_add_cancel_left, map_neg, hw, neg_zero]

theorem no_auxiliary_kernel (hX : Function.Injective X) (hDt : Function.Injective Dt)
    (v : E) (l : F) (h : (0, v, l) ∈ ker (border X Y Xt R Rt D Dt C)) :
    v = 0 ∧ l = 0 := by
  obtain ⟨hc, _, hd⟩ := (border_equations X Y Xt R Rt D Dt C _ _ _).mp h
  constructor
  · apply hX
    apply R.injective
    simpa using hd.symm
  · apply hDt
    simpa using hc

end Relation

end KernelBorder

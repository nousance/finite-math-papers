module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
Rectangular matrices after copying columns and rows. Write A for
the original column map, C for the coordinates of added columns
in terms of the old ones, and B for adding dependent rows while
retaining all the old rows. The kernel of B A [I C] splits as
the old kernel and one freely chosen variable per added column.
-/

namespace KernelCopies

open LinearMap

variable {K E F V W : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable (A : E →ₗ[K] F) (C : V →ₗ[K] E) (B : F →ₗ[K] W)

def addColumns : E × V →ₗ[K] W :=
  B.comp (A.comp (fst K E V + C.comp (snd K E V)))

theorem kernel_iff (hB : Function.Injective B) (x : E) (y : V) :
    (x, y) ∈ ker (addColumns A C B) ↔ A (x + C y) = 0 := by
  change B (A (x + C y)) = 0 ↔ _
  exact B.map_eq_zero_iff hB

/-- The extra parameters are precisely the coefficients on the new columns. -/
def splitting (hB : Function.Injective B) :
    ker (addColumns A C B) ≃ₗ[K] ker A × V where
  toFun a := (⟨a.val.1 + C a.val.2, (kernel_iff A C B hB _ _).mp a.property⟩, a.val.2)
  invFun a := ⟨(a.1.val - C a.2, a.2), (kernel_iff A C B hB _ _).mpr (by
    rw [sub_add_cancel]
    exact a.1.property)⟩
  left_inv a := by
    apply Subtype.ext
    exact Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv a := by
    exact Prod.ext (Subtype.ext (sub_add_cancel _ _)) rfl
  map_add' a b := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change (a.val.1 + b.val.1) + C (a.val.2 + b.val.2) =
      (a.val.1 + C a.val.2) + (b.val.1 + C b.val.2)
    rw [map_add, add_add_add_comm]
  map_smul' r a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change r • a.val.1 + C (r • a.val.2) = r • (a.val.1 + C a.val.2)
    rw [map_smul, smul_add]

theorem nullity (hB : Function.Injective B)
    [Module.Finite K (ker A)] [Module.Finite K V] :
    Module.finrank K (ker (addColumns A C B)) =
      Module.finrank K (ker A) + Module.finrank K V := by
  rw [(splitting A C B hB).finrank_eq, Module.finrank_prod]

theorem preserves_old (x : ker A) :
    (x.val, 0) ∈ ker (addColumns A C B) := by
  change B (A (x.val + C 0)) = 0
  rw [map_zero, add_zero, (mem_ker.mp x.property), map_zero]

theorem every_new (v : V) :
    (-C v, v) ∈ ker (addColumns A C B) := by
  change B (A (-C v + C v)) = 0
  rw [neg_add_cancel, map_zero, map_zero]

end KernelCopies

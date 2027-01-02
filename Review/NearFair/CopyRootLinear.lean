module

public import Review.NearFair.CopyPartitionDual
public import Review.NearFair.CopyPartitionConditional

@[expose] public section

/-!
# Linear lifting and projection between a copy partition and its roots

These maps retain the full sign-row semantics. Projection annihilates
the elementary relations, is a left inverse to root lifting, and cannot
increase support size.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def copyLevelRootEquiv {n a : ℕ} (l : CopyLevelLabel n a) : Fin (n - a) ≃ CopyRoot l.val :=
  (Fintype.equivFinOfCardEq ((card_copyRoot l.val).trans (congrArg (n - ·) l.property))).symm

def copyLevelRootEmbedding {n a : ℕ} (l : CopyLevelLabel n a) : Fin (n - a) ↪ Fin n :=
  (copyLevelRootEquiv l).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

theorem copyLevelRootEmbedding_not_dependent {n a : ℕ} (l : CopyLevelLabel n a) (i : Fin (n - a)) :
    copyLevelRootEmbedding l i ∉ copyDependent l.val := (copyLevelRootEquiv l i).property

def copyLevelLift {n a : ℕ} (l : CopyLevelLabel n a) (v : Fin (n - a) → ℝ) : Fin n → ℝ :=
  embeddedRelation (copyLevelRootEmbedding l) v

def copyLevelProjection {n a : ℕ} (l : CopyLevelLabel n a) (w : Fin n → ℝ) : Fin (n - a) → ℝ :=
  fun i => copyRootProjection l.val w (copyLevelRootEquiv l i)

theorem copyLevelLift_apply {n a : ℕ} (l : CopyLevelLabel n a) (v : Fin (n - a) → ℝ)
    (i : Fin (n - a)) : copyLevelLift l v (copyLevelRootEmbedding l i) = v i :=
  embeddedRelation_apply _ _ _

theorem copyLevelLift_dependent {n a : ℕ} (l : CopyLevelLabel n a) (v : Fin (n - a) → ℝ)
    (i : Fin n) (hi : i ∈ copyDependent l.val) : copyLevelLift l v i = 0 := by
  apply embeddedRelation_apply_off
  intro j he
  exact copyLevelRootEmbedding_not_dependent l j (he.symm ▸ hi)

theorem copyLevelLift_add {n a : ℕ} (l : CopyLevelLabel n a) (u v : Fin (n - a) → ℝ) :
    copyLevelLift l (u + v) = copyLevelLift l u + copyLevelLift l v := by
  simp only [copyLevelLift, embeddedRelation, Pi.add_apply, add_smul, sum_add_distrib]

theorem copyLevelLift_smul {n a : ℕ} (l : CopyLevelLabel n a) (b : ℝ) (v : Fin (n - a) → ℝ) :
    copyLevelLift l (b • v) = b • copyLevelLift l v := by
  simp only [copyLevelLift, embeddedRelation, Pi.smul_apply, smul_smul, Finset.smul_sum, smul_eq_mul]

theorem copyLevelLift_zero {n a : ℕ} (l : CopyLevelLabel n a) : copyLevelLift l 0 = 0 := by
  simp only [copyLevelLift, embeddedRelation, Pi.zero_apply, zero_smul, sum_const_zero]

theorem copyLevelProjection_add {n a : ℕ} (l : CopyLevelLabel n a) (u v : Fin n → ℝ) :
    copyLevelProjection l (u + v) = copyLevelProjection l u + copyLevelProjection l v := by
  funext i
  exact congrFun (copyRootProjection_add l.val u v) (copyLevelRootEquiv l i)

theorem copyLevelProjection_smul {n a : ℕ} (l : CopyLevelLabel n a) (b : ℝ) (w : Fin n → ℝ) :
    copyLevelProjection l (b • w) = b • copyLevelProjection l w := by
  funext i
  exact congrFun (copyRootProjection_smul l.val b w) (copyLevelRootEquiv l i)

theorem copyLevelProjection_of_mem {n a : ℕ} (l : CopyLevelLabel n a)
    (w : Fin n → ℝ) (hw : w ∈ copyPartitionSpace l.val) : copyLevelProjection l w = 0 := by
  funext i
  exact congrFun (copyRootProjection_of_mem l.val w hw) (copyLevelRootEquiv l i)

theorem copyLevelProjection_lift {n a : ℕ} (l : CopyLevelLabel n a) (v : Fin (n - a) → ℝ) :
    copyLevelProjection l (copyLevelLift l v) = v := by
  funext i
  change copyRootProjection l.val
    (embeddedRelation ((copyLevelRootEquiv l).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩) v)
      (copyLevelRootEquiv l i) = v i
  rw [copyRootProjection_embeddedRelation]
  exact embeddedRelation_apply (copyLevelRootEquiv l).toEmbedding v i

theorem copyLevelLift_injective {n a : ℕ} (l : CopyLevelLabel n a) :
    Function.Injective (copyLevelLift l) := by
  intro u v he
  have h := congrArg (copyLevelProjection l) he
  simpa only [copyLevelProjection_lift] using h

theorem realSupport_equiv_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (w : ι → ℝ) : (realSupport (fun i => w (e i))).card = (realSupport w).card := by
  have he : realSupport (fun i => w (e i)) = (realSupport w).map e.symm.toEmbedding := by
    ext i
    simp
  rw [he, card_map]

theorem copyLevelProjection_support_card_le {n a : ℕ} (l : CopyLevelLabel n a) (w : Fin n → ℝ) :
    (realSupport (copyLevelProjection l w)).card ≤ (realSupport w).card := by
  unfold copyLevelProjection
  rw [realSupport_equiv_card]
  exact copyRootProjection_support_card_le l.val w

def copyLevelLiftLinear {n a : ℕ} (l : CopyLevelLabel n a) :
    (Fin (n - a) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := copyLevelLift l
  map_add' := copyLevelLift_add l
  map_smul' := copyLevelLift_smul l

def copyLevelProjectionLinear {n a : ℕ} (l : CopyLevelLabel n a) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (n - a) → ℝ) where
  toFun := copyLevelProjection l
  map_add' := copyLevelProjection_add l
  map_smul' := copyLevelProjection_smul l

@[simp] theorem copyLevelLiftLinear_apply {n a : ℕ} (l : CopyLevelLabel n a) (v : Fin (n - a) → ℝ) :
    copyLevelLiftLinear l v = copyLevelLift l v := rfl

@[simp] theorem copyLevelProjectionLinear_apply {n a : ℕ} (l : CopyLevelLabel n a) (w : Fin n → ℝ) :
    copyLevelProjectionLinear l w = copyLevelProjection l w := rfl

theorem copyLevelProjection_relation {n a : ℕ} (l : CopyLevelLabel n a)
    (i : {i // i ∈ copyDependent l.val}) :
    copyLevelProjection l (copyPartitionRelation l.val i) = 0 :=
  copyLevelProjection_of_mem l _ (Submodule.subset_span (Set.mem_range_self i))

theorem copyLevelLift_dotProduct {n a : ℕ} (l : CopyLevelLabel n a)
    (v : Fin (n - a) → ℝ) (w : Fin n → ℝ) :
    copyLevelLift l v ⬝ᵥ w = v ⬝ᵥ (fun i => w (copyLevelRootEmbedding l i)) := by
  unfold copyLevelLift embeddedRelation
  rw [sum_dotProduct]
  simp only [smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
  rfl

end

end NearFair

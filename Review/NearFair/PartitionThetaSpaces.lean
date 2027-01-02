module

public import Review.NearFair.PartitionThetaLabels
public import Review.NearFair.PartitionCircuitSpaces

@[expose] public section

/-!
# Canonical higher-corank theta spaces

The intrinsic two-sparse subspace recovers the signed partition. The
root projection then recovers the canonical theta space. This proves
both within-family uniqueness and separation from the other scales.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem partitionTheta_copySpace_eq_of_space_eq {n a a' : ℕ}
    (l : PartitionThetaLabel n a) (l' : PartitionThetaLabel n a')
    (he : partitionThetaSpace l = partitionThetaSpace l') :
    copyPartitionSpace l.1.val = copyPartitionSpace l'.1.val := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply sparse_two_mem_partitionThetaSpace l' _ (copyPartitionRelation_sparse _ i)
    rw [← he]
    exact copyPartitionSpace_le_partitionThetaSpace l (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply sparse_two_mem_partitionThetaSpace l _ (copyPartitionRelation_sparse _ i)
    rw [he]
    exact copyPartitionSpace_le_partitionThetaSpace l' (Submodule.subset_span (Set.mem_range_self i))

theorem partitionTheta_copy_eq_of_space_eq {n a a' : ℕ}
    (l : PartitionThetaLabel n a) (l' : PartitionThetaLabel n a')
    (he : partitionThetaSpace l = partitionThetaSpace l') : l.1.val = l'.1.val :=
  copyPartitionSpace_injective (partitionTheta_copySpace_eq_of_space_eq l l' he)

theorem partitionTheta_thetaSpace_eq_of_space_eq {n a : ℕ}
    (l : CopyLevelLabel n a) (t t' : ThetaLabel (n - a))
    (he : partitionThetaSpace ⟨l, t⟩ = partitionThetaSpace ⟨l, t'⟩) : thetaSpace t = thetaSpace t' := by
  apply le_antisymm
  · rw [← thetaRelations_space]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hm : copyLevelLift l (thetaRelations t i) ∈ partitionThetaSpace ⟨l, t'⟩ :=
      he ▸ partitionThetaLift_mem ⟨l, t⟩ i
    have hp := partitionThetaSpace_projection_mem ⟨l, t'⟩ _ hm
    change thetaRelations t i ∈ thetaSpace t'
    simpa only [copyLevelProjection_lift] using hp
  · rw [← thetaRelations_space]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hm : copyLevelLift l (thetaRelations t' i) ∈ partitionThetaSpace ⟨l, t⟩ :=
      he.symm ▸ partitionThetaLift_mem ⟨l, t'⟩ i
    have hp := partitionThetaSpace_projection_mem ⟨l, t⟩ _ hm
    change thetaRelations t' i ∈ thetaSpace t
    simpa only [copyLevelProjection_lift] using hp

theorem partitionThetaSpace_injective {n a : ℕ} :
    Function.Injective (partitionThetaSpace (n := n) (a := a)) := by
  rintro ⟨l, t⟩ ⟨l', t'⟩ he
  have hl : l = l' := Subtype.ext (partitionTheta_copy_eq_of_space_eq _ _ he)
  subst l'
  have ht := FiniteMath.NearFair.Analytic.thetaSpace_injective
    (partitionTheta_thetaSpace_eq_of_space_eq l t t' he)
  subst t'
  rfl

theorem copyLevelSpace_ne_partitionThetaSpace {n k a : ℕ} (ha : a < k)
    (l : CopyLevelLabel n k) (t : PartitionThetaLabel n a) :
    copyPartitionSpace l.val ≠ partitionThetaSpace t := by
  intro he
  have hle : copyPartitionSpace l.val ≤ copyPartitionSpace t.1.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact sparse_two_mem_partitionThetaSpace t _ (copyPartitionRelation_sparse _ i)
      (he ▸ Submodule.subset_span (Set.mem_range_self i))
  have hdim := Submodule.finrank_mono hle
  rw [copyPartitionSpace_finrank, copyPartitionSpace_finrank, l.property, t.1.property] at hdim
  omega

theorem partitionCircuitSpace_ne_partitionThetaSpace {n a b r : ℕ}
    (hr : 2 ≤ r) (hab : a ≠ b)
    (l : PartitionCircuitLabel n a r) (t : PartitionThetaLabel n b) :
    partitionCircuitSpace l ≠ partitionThetaSpace t := by
  intro he
  have hleft : copyPartitionSpace l.1.val ≤ copyPartitionSpace t.1.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply sparse_two_mem_partitionThetaSpace t _ (copyPartitionRelation_sparse _ i)
    rw [← he]
    exact copyPartitionSpace_le_partitionCircuitSpace l (Submodule.subset_span (Set.mem_range_self i))
  have hright : copyPartitionSpace t.1.val ≤ copyPartitionSpace l.1.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply sparse_two_mem_partitionCircuitSpace hr l _ (copyPartitionRelation_sparse _ i)
    rw [he]
    exact copyPartitionSpace_le_partitionThetaSpace t (Submodule.subset_span (Set.mem_range_self i))
  have hd := congrArg (fun U : Submodule ℝ (Fin n → ℝ) => Module.finrank ℝ U) (le_antisymm hleft hright)
  rw [copyPartitionSpace_finrank, copyPartitionSpace_finrank, l.1.property, t.1.property] at hd
  exact hab hd

end

end NearFair

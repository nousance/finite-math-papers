module

public import Review.NearFair.CopyRootLinear
public import Review.NearFair.ThetaRelations
public import Review.NearFair.Analytic.ThetaInjectivity

@[expose] public section

/-!
# Theta motifs lifted through arbitrary copy partitions

A level-a partition and a canonical theta on its roots impose exactly
a+2 independent real relations. Their fair column mass and label count
are exact, and the relations refer to the original sign matrix.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev PartitionThetaLabel (n a : ℕ) := Σ _l : CopyLevelLabel n a, ThetaLabel (n - a)

def partitionThetaPattern {n a : ℕ} (l : PartitionThetaLabel n a) (x : Fin n → Bool) : Prop :=
  copyPartitionPattern l.1.val x ∧ thetaLabelPattern l.2 (fun i => x (copyLevelRootEmbedding l.1 i))

def partitionThetaRelations {n a : ℕ} (l : PartitionThetaLabel n a) :
    ({i // i ∈ copyDependent l.1.val} ⊕ Fin 2) → Fin n → ℝ :=
  Sum.elim (copyPartitionRelation l.1.val) (fun j => copyLevelLift l.1 (thetaRelations l.2 j))

def partitionThetaSpace {n a : ℕ} (l : PartitionThetaLabel n a) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range (partitionThetaRelations l))

theorem partitionThetaRelations_independent {n a : ℕ} (l : PartitionThetaLabel n a) :
    LinearIndependent ℝ (partitionThetaRelations l) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hleft (j : {j // j ∈ copyDependent l.1.val}) : c (Sum.inl j) = 0 := by
    have hj := congrFun hc j
    have hz (t : Fin 2) : copyLevelLift l.1 (thetaRelations l.2 t) j = 0 :=
      copyLevelLift_dependent l.1 _ j j.property
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_sum_type, partitionThetaRelations, Sum.elim_inl, Sum.elim_inr,
      copyPartitionRelation_pivot, hz, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true, sum_const_zero, add_zero] using hj
  have hp := congrArg (copyLevelProjectionLinear l.1) hc
  simp only [map_sum, map_smul, map_zero] at hp
  simp only [copyLevelProjectionLinear_apply,
    Fintype.sum_sum_type, partitionThetaRelations, Sum.elim_inl, Sum.elim_inr,
    copyLevelProjection_relation, copyLevelProjection_lift, smul_zero, sum_const_zero, zero_add] at hp
  have hright (j : Fin 2) : c (Sum.inr j) = 0 :=
    Fintype.linearIndependent_iff.mp (thetaRelations_independent l.2) _ hp j
  cases i with
  | inl i => exact hleft i
  | inr i => exact hright i

theorem partitionThetaPattern_relations {n a : ℕ} (l : PartitionThetaLabel n a)
    (x : Fin n → Bool) (hx : partitionThetaPattern l x) :
    relationPattern (partitionThetaRelations l) x := by
  intro i
  cases i with
  | inl i => exact copyPartitionPattern_relation l.1.val x hx.1 i
  | inr i =>
      change copyLevelLift l.1 (thetaRelations l.2 i) ⬝ᵥ
        (fun j => if x j then (1 : ℝ) else -1) = 0
      rw [copyLevelLift_dotProduct]
      exact thetaPattern_relations l.2 _ hx.2 i

theorem partitionTheta_event_forces_rank_defect {n a c : ℕ}
    (l : PartitionThetaLabel n a) (M : Fin n → Fin c → Bool)
    (hM : columnEvent (partitionThetaPattern l) M) :
    (signMatrixRect M).rank + (a + 2) ≤ n := by
  have hc : Fintype.card {i // i ∈ copyDependent l.1.val} = a := by
    simpa only [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter, copyDefect]
      using l.1.property
  have h := columnEvent_forces_rank_defect (partitionThetaRelations l)
    (partitionThetaRelations_independent l) M (fun j => partitionThetaPattern_relations l _ (hM j))
  simpa only [Fintype.card_sum, Fintype.card_fin, hc] using h

theorem partitionTheta_mass_half {n a : ℕ} (l : PartitionThetaLabel n a) :
    columnMass (1 / 2) (partitionThetaPattern l) = (1 / 2 : ℝ) ^ a * (5 / 32) := by
  have h := copyPartition_mass_inter_half l.1.val
    (fun f => thetaLabelPattern l.2 (fun i => f (copyLevelRootEquiv l.1 i)))
  change columnMass (1 / 2) (partitionThetaPattern l) = _ at h
  rw [l.1.property] at h
  have he := columnMass_embedding (1 / 2) (copyLevelRootEquiv l.1).toEmbedding (thetaLabelPattern l.2)
  rw [thetaLabelPattern_mass_half] at he
  exact h.trans (congrArg ((1 / 2 : ℝ) ^ a * ·) he)

theorem card_partitionThetaLabel (n a : ℕ) :
    Fintype.card (PartitionThetaLabel n a) =
      Fintype.card (CopyLevelLabel n a) * (480 * (n - a).choose 6) := by
  rw [Fintype.card_sigma]
  simp only [card_thetaLabel, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]

theorem partitionThetaSpace_finrank {n a : ℕ} (l : PartitionThetaLabel n a) :
    Module.finrank ℝ (partitionThetaSpace l) = a + 2 := by
  rw [partitionThetaSpace, finrank_span_eq_card (partitionThetaRelations_independent l)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [show (copyDependent l.1.val).card = a from l.1.property]

theorem copyPartitionSpace_le_partitionThetaSpace {n a : ℕ} (l : PartitionThetaLabel n a) :
    copyPartitionSpace l.1.val ≤ partitionThetaSpace l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span (Set.mem_range_self (Sum.inl i))

theorem partitionThetaLift_mem {n a : ℕ} (l : PartitionThetaLabel n a) (i : Fin 2) :
    copyLevelLift l.1 (thetaRelations l.2 i) ∈ partitionThetaSpace l :=
  Submodule.subset_span (Set.mem_range_self (Sum.inr i))

theorem thetaRelation_mem_space {n : ℕ} (l : ThetaLabel n) (i : Fin 2) :
    thetaRelations l i ∈ thetaSpace l := by
  rw [← thetaRelations_space]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem partitionThetaSpace_decompose {n a : ℕ} (l : PartitionThetaLabel n a)
    (w : Fin n → ℝ) (hw : w ∈ partitionThetaSpace l) :
    ∃ u ∈ copyPartitionSpace l.1.val, ∃ v ∈ thetaSpace l.2,
      u + copyLevelLift l.1 v = w := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      cases i with
      | inl i =>
          exact ⟨copyPartitionRelation l.1.val i, Submodule.subset_span (Set.mem_range_self i),
            0, (thetaSpace l.2).zero_mem, by simp only [copyLevelLift_zero, add_zero]; rfl⟩
      | inr i =>
          exact ⟨0, (copyPartitionSpace l.1.val).zero_mem, thetaRelations l.2 i,
            thetaRelation_mem_space l.2 i, by simp only [zero_add]; rfl⟩
  | zero =>
      exact ⟨0, (copyPartitionSpace l.1.val).zero_mem, 0, (thetaSpace l.2).zero_mem,
        by rw [copyLevelLift_zero, add_zero]⟩
  | add w z hw hz ihw ihz =>
      obtain ⟨u, hu, v, hv, rfl⟩ := ihw
      obtain ⟨u', hu', v', hv', rfl⟩ := ihz
      refine ⟨u + u', (copyPartitionSpace l.1.val).add_mem hu hu',
        v + v', (thetaSpace l.2).add_mem hv hv', ?_⟩
      rw [copyLevelLift_add]
      abel
  | smul b w hw ih =>
      obtain ⟨u, hu, v, hv, rfl⟩ := ih
      exact ⟨b • u, (copyPartitionSpace l.1.val).smul_mem b hu,
        b • v, (thetaSpace l.2).smul_mem b hv, by rw [copyLevelLift_smul, smul_add]⟩

theorem partitionThetaSpace_projection_mem {n a : ℕ} (l : PartitionThetaLabel n a)
    (w : Fin n → ℝ) (hw : w ∈ partitionThetaSpace l) :
    copyLevelProjection l.1 w ∈ thetaSpace l.2 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := partitionThetaSpace_decompose l w hw
  simpa only [copyLevelProjection_add, copyLevelProjection_of_mem _ _ hu,
    copyLevelProjection_lift, zero_add] using hv

theorem sparse_two_mem_partitionThetaSpace {n a : ℕ} (l : PartitionThetaLabel n a)
    (w : Fin n → ℝ) (hw : (realSupport w).card ≤ 2) (hmem : w ∈ partitionThetaSpace l) :
    w ∈ copyPartitionSpace l.1.val := by
  have hp0 := sparse_two_mem_thetaSpace_eq_zero l.2 (copyLevelProjection l.1 w)
    ((copyLevelProjection_support_card_le l.1 w).trans hw) (partitionThetaSpace_projection_mem l w hmem)
  obtain ⟨u, hu, v, hv, he⟩ := partitionThetaSpace_decompose l w hmem
  have hp := congrArg (copyLevelProjection l.1) he
  rw [copyLevelProjection_add, copyLevelProjection_of_mem _ _ hu,
    copyLevelProjection_lift, zero_add, hp0] at hp
  have huw : u = w := by simpa only [hp, copyLevelLift_zero, add_zero] using he
  exact huw ▸ hu

end

end NearFair

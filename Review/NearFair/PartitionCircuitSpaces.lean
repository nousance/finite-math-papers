module

public import Review.NearFair.PartitionCircuitLabels
public import Review.NearFair.CopyPartitionDual

@[expose] public section

/-!
# Uniqueness of higher-corank circuit spaces

The two-sparse vectors recover the entire copy subspace. Projection onto
its root coordinates then recovers the normalized circuit direction.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem partitionCircuitSpace_eq_sup {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    partitionCircuitSpace l = copyPartitionSpace l.1.val ⊔
      Submodule.span ℝ ({partitionCircuitVector l} : Set (Fin n → ℝ)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl i =>
        exact (show copyPartitionSpace l.1.val ≤ _ from le_sup_left)
          (Submodule.subset_span (Set.mem_range_self i))
    | inr i =>
        exact (show Submodule.span ℝ ({partitionCircuitVector l} : Set (Fin n → ℝ)) ≤ _ from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton _))
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (Sum.inl i))
    · apply Submodule.span_le.mpr
      rintro _ rfl
      exact Submodule.subset_span (Set.mem_range_self (Sum.inr ()))

theorem copyPartitionSpace_le_partitionCircuitSpace {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    copyPartitionSpace l.1.val ≤ partitionCircuitSpace l := by
  rw [partitionCircuitSpace_eq_sup]
  exact le_sup_left

theorem partitionCircuitVector_mem_space {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    partitionCircuitVector l ∈ partitionCircuitSpace l :=
  Submodule.subset_span (Set.mem_range_self (Sum.inr ()))

theorem partitionCircuitVector_ne_zero {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    partitionCircuitVector l ≠ 0 := by
  intro he
  have h := congrFun he (rootCircuitRows l.2.1 0)
  rw [partitionCircuitVector_first] at h
  exact one_ne_zero h

theorem partitionCircuitProjection {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    copyRootProjection l.1.val (partitionCircuitVector l) =
      embeddedRelation (selectedRootRows l.2.1) (partitionCircuitCoefficients l) :=
  copyRootProjection_embeddedRelation _ _ _

theorem partitionCircuitProjection_support_card {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    (realSupport (copyRootProjection l.1.val (partitionCircuitVector l))).card = r + 1 := by
  rw [partitionCircuitProjection, realSupport_embeddedRelation _ _
      (fun i => show partitionCircuitCoefficients l i ≠ 0 from copySign_ne_zero _),
    card_image_of_injective _ (selectedRootRows l.2.1).injective, card_univ, Fintype.card_fin]

theorem sparse_two_mem_partitionCircuitSpace {n a r : ℕ} (hr : 2 ≤ r)
    (l : PartitionCircuitLabel n a r) (w : Fin n → ℝ)
    (hw : (realSupport w).card ≤ 2) (hmem : w ∈ partitionCircuitSpace l) :
    w ∈ copyPartitionSpace l.1.val := by
  rw [partitionCircuitSpace_eq_sup] at hmem
  obtain ⟨u, hu, z, hz, huz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hz
  subst z
  have hb0 : b = 0 := by
    by_contra hb0
    have hp := congrArg (copyRootProjection l.1.val) huz
    rw [copyRootProjection_add, copyRootProjection_of_mem _ _ hu,
      copyRootProjection_smul, zero_add] at hp
    have hc := copyRootProjection_support_card_le l.1.val w
    rw [← hp, realSupport_smul _ hb0, partitionCircuitProjection_support_card] at hc
    omega
  have huw : u = w := by simpa only [hb0, zero_smul, add_zero] using huz
  exact huw ▸ hu

theorem partitionCircuit_copySpace_eq_of_space_eq {n a a' r r' : ℕ}
    (hr : 2 ≤ r) (hr' : 2 ≤ r')
    (l : PartitionCircuitLabel n a r) (l' : PartitionCircuitLabel n a' r')
    (he : partitionCircuitSpace l = partitionCircuitSpace l') :
    copyPartitionSpace l.1.val = copyPartitionSpace l'.1.val := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply sparse_two_mem_partitionCircuitSpace hr' l' _ (copyPartitionRelation_sparse _ i)
    rw [← he]
    exact copyPartitionSpace_le_partitionCircuitSpace l (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply sparse_two_mem_partitionCircuitSpace hr l _ (copyPartitionRelation_sparse _ i)
    rw [he]
    exact copyPartitionSpace_le_partitionCircuitSpace l' (Submodule.subset_span (Set.mem_range_self i))

theorem partitionCircuit_copy_eq_of_space_eq {n a a' r r' : ℕ}
    (hr : 2 ≤ r) (hr' : 2 ≤ r')
    (l : PartitionCircuitLabel n a r) (l' : PartitionCircuitLabel n a' r')
    (he : partitionCircuitSpace l = partitionCircuitSpace l') : l.1.val = l'.1.val :=
  copyPartitionSpace_injective (partitionCircuit_copySpace_eq_of_space_eq hr hr' l l' he)

theorem partitionCircuitVector_smul_of_space_eq {n a r r' : ℕ}
    (l : PartitionCircuitLabel n a r) (l' : PartitionCircuitLabel n a r')
    (hl : l.1 = l'.1) (he : partitionCircuitSpace l = partitionCircuitSpace l') :
    ∃ b : ℝ, b ≠ 0 ∧ b • partitionCircuitVector l = partitionCircuitVector l' := by
  have hmem : partitionCircuitVector l' ∈ partitionCircuitSpace l :=
    he.symm ▸ partitionCircuitVector_mem_space l'
  rw [partitionCircuitSpace_eq_sup] at hmem
  obtain ⟨u, hu, z, hz, huz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hz
  subst z
  have hu0 : u = 0 := by
    apply copyPartitionSpace_eq_zero_of_dependent_zero l.1.val u hu
    intro i hi
    have h := congrFun huz i
    have hleft := partitionCircuitVector_dependent l ⟨i, hi⟩
    have hright := partitionCircuitVector_dependent l' ⟨i, hl ▸ hi⟩
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hleft, hright, mul_zero, add_zero] using h
  have hbv : b • partitionCircuitVector l = partitionCircuitVector l' := by
    simpa only [hu0, zero_add] using huz
  refine ⟨b, ?_, hbv⟩
  intro hb0
  apply partitionCircuitVector_ne_zero l'
  rw [← hbv, hb0, zero_smul]

theorem realSupport_partitionCircuitVector {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    realSupport (partitionCircuitVector l) = l.2.1.val.image Subtype.val := by
  rw [partitionCircuitVector, realSupport_embeddedRelation _ _
    (fun i => show partitionCircuitCoefficients l i ≠ 0 from copySign_ne_zero _)]
  have himage : (univ : Finset (Fin (r + 1))).image (selectedRootRows l.2.1) = l.2.1.val := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact l.2.1.val.orderEmbOfFin_mem l.2.1.property i
    · intro hx
      have hrange : x ∈ Set.range (l.2.1.val.orderEmbOfFin l.2.1.property) := by
        rwa [range_orderEmbOfFin]
      obtain ⟨i, rfl⟩ := hrange
      exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
  have h := congrArg (Finset.image Subtype.val) himage
  change univ.image (fun i => (selectedRootRows l.2.1 i).val) = _
  simpa only [Finset.image_image, Function.comp_def] using h

theorem partitionCircuitVector_support_card {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    (realSupport (partitionCircuitVector l)).card = r + 1 := by
  rw [realSupport_partitionCircuitVector, card_image_of_injective _ Subtype.val_injective]
  exact l.2.1.property

theorem partitionCircuit_size_eq_of_space_eq {n a r r' : ℕ}
    (hr : 2 ≤ r) (hr' : 2 ≤ r')
    (l : PartitionCircuitLabel n a r) (l' : PartitionCircuitLabel n a r')
    (he : partitionCircuitSpace l = partitionCircuitSpace l') : r = r' := by
  have hl : l.1 = l'.1 := Subtype.ext (partitionCircuit_copy_eq_of_space_eq hr hr' l l' he)
  obtain ⟨b, hb0, hb⟩ := partitionCircuitVector_smul_of_space_eq l l' hl he
  have hs := congrArg (fun w => (realSupport w).card) hb
  rw [realSupport_smul _ hb0, partitionCircuitVector_support_card, partitionCircuitVector_support_card] at hs
  omega

theorem partitionCircuitSpace_injective {n a r : ℕ} (hr : 2 ≤ r) :
    Function.Injective (partitionCircuitSpace (n := n) (a := a) (r := r)) := by
  rintro ⟨l, B, σ⟩ ⟨l', B', σ'⟩ he
  have hl : l = l' := Subtype.ext (partitionCircuit_copy_eq_of_space_eq hr hr _ _ he)
  subst l'
  obtain ⟨b, hb0, hb⟩ := partitionCircuitVector_smul_of_space_eq
    (⟨l, B, σ⟩ : PartitionCircuitLabel n a r) (⟨l, B', σ'⟩ : PartitionCircuitLabel n a r) rfl he
  have hs := congrArg realSupport hb
  rw [realSupport_smul _ hb0, realSupport_partitionCircuitVector,
    realSupport_partitionCircuitVector] at hs
  have hB : B = B' := Subtype.ext (Finset.image_injective Subtype.val_injective hs)
  subst B'
  have hfirst := congrFun hb (rootCircuitRows B 0)
  change b * partitionCircuitVector ⟨l, B, σ⟩ (rootCircuitRows B 0) =
    partitionCircuitVector ⟨l, B, σ'⟩ (rootCircuitRows B 0) at hfirst
  rw [partitionCircuitVector_first, partitionCircuitVector_first, mul_one] at hfirst
  have hv : partitionCircuitVector ⟨l, B, σ⟩ = partitionCircuitVector ⟨l, B, σ'⟩ := by
    simpa only [hfirst, one_smul] using hb
  have hσ : σ = σ' := by
    funext i
    apply copySign_injective
    have hi := congrFun hv (rootCircuitRows B i.succ)
    simpa only [partitionCircuitVector, embeddedRelation_apply, partitionCircuitCoefficients,
      Fin.cons_succ] using hi
  subst σ'
  rfl

theorem partitionCircuitSpace_finrank {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    Module.finrank ℝ (partitionCircuitSpace l) = a + 1 := by
  rw [partitionCircuitSpace, finrank_span_eq_card (partitionCircuitRelations_independent l)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [show (copyDependent l.1.val).card = a from l.1.property]

theorem copyLevelSpace_ne_partitionCircuitSpace {n a r : ℕ} (hr : 2 ≤ r)
    (l : CopyLevelLabel n (a + 1)) (c : PartitionCircuitLabel n a r) :
    copyPartitionSpace l.val ≠ partitionCircuitSpace c := by
  intro he
  have hle : copyPartitionSpace l.val ≤ copyPartitionSpace c.1.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact sparse_two_mem_partitionCircuitSpace hr c _ (copyPartitionRelation_sparse _ i)
      (he ▸ Submodule.subset_span (Set.mem_range_self i))
  have hdim := Submodule.finrank_mono hle
  rw [copyPartitionSpace_finrank, copyPartitionSpace_finrank, l.property, c.1.property] at hdim
  omega

theorem copyLevelSpace_ne_partitionCircuitSpace_of_lt {n k a r : ℕ} (hr : 2 ≤ r) (ha : a < k)
    (l : CopyLevelLabel n k) (c : PartitionCircuitLabel n a r) :
    copyPartitionSpace l.val ≠ partitionCircuitSpace c := by
  intro he
  have hle : copyPartitionSpace l.val ≤ copyPartitionSpace c.1.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact sparse_two_mem_partitionCircuitSpace hr c _ (copyPartitionRelation_sparse _ i)
      (he ▸ Submodule.subset_span (Set.mem_range_self i))
  have hdim := Submodule.finrank_mono hle
  rw [copyPartitionSpace_finrank, copyPartitionSpace_finrank, l.property, c.1.property] at hdim
  omega

end

end NearFair

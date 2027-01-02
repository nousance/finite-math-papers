module

public import Review.NearFair.CircuitRank

@[expose] public section

/-!
# Canonical copy-and-circuit relation spaces

The unique two-sparse direction identifies the copy pair. Once that pair
is fixed, the circuit omits the dependent row, so its normalized direction
is identifiable inside the same two-dimensional relation space.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def realSupport {ι : Type*} [Fintype ι] (x : ι → ℝ) : Finset ι :=
  univ.filter (fun i => x i ≠ 0)

@[simp] theorem mem_realSupport {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    i ∈ realSupport x ↔ x i ≠ 0 := by simp [realSupport]

theorem realSupport_smul {ι : Type*} [Fintype ι] (x : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    realSupport (c • x) = realSupport x := by
  ext i
  simp [hc]

theorem realSupport_copyRelation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (hc : c ≠ 0) (i j : ι) (hij : i ≠ j) :
    realSupport (copyRelation c i j) = {i, j} := by
  ext k
  by_cases hki : k = i
  · subst k
    simp [copyRelation, hij, hc]
  · by_cases hkj : k = j
    · subst k
      simp [copyRelation, Ne.symm hij]
    · simp [copyRelation, hki, hkj]

theorem realSupport_embeddedRelation {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (e : κ ↪ ι) (a : κ → ℝ) (ha : ∀ i, a i ≠ 0) :
    realSupport (embeddedRelation e a) = univ.image e := by
  ext k
  by_cases hk : k ∈ (univ : Finset κ).image e
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hk
    rw [mem_realSupport, embeddedRelation_apply]
    exact iff_of_true (ha i) (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
  · have hoff : ∀ i, e i ≠ k := fun i he => hk (mem_image.mpr ⟨i, mem_univ i, he⟩)
    rw [mem_realSupport, embeddedRelation_apply_off e a k hoff]
    simp [hk]

/-- Three coordinates on which only the second generator is nonzero rule
out any nontrivial second-generator component in a two-sparse vector. -/
theorem sparse_two_mem_span_pair {ι : Type*} [Fintype ι]
    (u v w : ι → ℝ) (S : Finset ι) (hS : 3 ≤ S.card)
    (hu : ∀ i ∈ S, u i = 0) (hv : ∀ i ∈ S, v i ≠ 0)
    (hw : (realSupport w).card ≤ 2) (hmem : w ∈ Submodule.span ℝ ({u, v} : Set (ι → ℝ))) :
    ∃ a : ℝ, a • u = w := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  have hb : b = 0 := by
    by_contra hb
    have hsub : S ⊆ realSupport w := by
      intro i hi
      rw [mem_realSupport, ← hab]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu i hi, mul_zero, zero_add]
      exact mul_ne_zero hb (hv i hi)
    have hc := Finset.card_le_card hsub
    omega
  refine ⟨a, ?_⟩
  simpa only [hb, zero_smul, add_zero] using hab

def copyCircuitU {n r : ℕ} (l : CopyCircuitLabel n r) : Fin n → ℝ :=
  copyRelation (copySign l.2.1) (selectedRows l.1 0) (selectedRows l.1 1)

def copyCircuitCoeffs {n r : ℕ} (l : CopyCircuitLabel n r) : Fin (r + 1) → ℝ :=
  fun i => copySign (Fin.cons (α := fun _ : Fin (r + 1) => Bool) false l.2.2.2 i)

def copyCircuitV {n r : ℕ} (l : CopyCircuitLabel n r) : Fin n → ℝ :=
  embeddedRelation (circuitRows l.2.2.1) (copyCircuitCoeffs l)

def copyCircuitActive {n r : ℕ} (l : CopyCircuitLabel n r) : Finset (Fin n) :=
  univ.image (circuitRows l.2.2.1)

def copyCircuitSpace {n r : ℕ} (l : CopyCircuitLabel n r) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ({copyCircuitU l, copyCircuitV l} : Set (Fin n → ℝ))

theorem copyCircuitU_at_deleted {n r : ℕ} (l : CopyCircuitLabel n r) :
    copyCircuitU l (selectedRows l.1 1) = 1 := by
  have hne : selectedRows l.1 1 ≠ selectedRows l.1 0 := (selectedRows l.1).injective.ne (by decide)
  simp [copyCircuitU, copyRelation, hne]

theorem copyCircuitV_at_deleted {n r : ℕ} (l : CopyCircuitLabel n r) :
    copyCircuitV l (selectedRows l.1 1) = 0 :=
  embeddedRelation_apply_off _ _ _ (circuitRows_ne_dependent l.2.2.1)

theorem copyCircuitV_at_first {n r : ℕ} (l : CopyCircuitLabel n r) :
    copyCircuitV l (circuitRows l.2.2.1 0) = 1 := by
  change embeddedRelation _ _ _ = _
  rw [embeddedRelation_apply]
  rfl

theorem realSupport_copyCircuitU {n r : ℕ} (l : CopyCircuitLabel n r) :
    realSupport (copyCircuitU l) = l.1.val := by
  rw [copyCircuitU, realSupport_copyRelation _ (copySign_ne_zero _)
    _ _ ((selectedRows l.1).injective.ne (by decide))]
  have he : (univ : Finset (Fin 2)).image (selectedRows l.1) = l.1.val :=
    l.1.val.image_orderEmbOfFin_univ l.1.property
  simpa [Fin.univ_succ] using he

theorem realSupport_copyCircuitV {n r : ℕ} (l : CopyCircuitLabel n r) :
    realSupport (copyCircuitV l) = copyCircuitActive l :=
  realSupport_embeddedRelation _ _ (fun _ => copySign_ne_zero _)

theorem copyCircuitActive_card {n r : ℕ} (l : CopyCircuitLabel n r) :
    (copyCircuitActive l).card = r + 1 := by
  rw [copyCircuitActive, card_image_of_injective _ (circuitRows l.2.2.1).injective,
    card_univ, Fintype.card_fin]

theorem deleted_not_mem_copyCircuitActive {n r : ℕ} (l : CopyCircuitLabel n r) :
    selectedRows l.1 1 ∉ copyCircuitActive l := by
  rintro h
  obtain ⟨i, _, hi⟩ := mem_image.mp h
  exact circuitRows_ne_dependent l.2.2.1 i hi

theorem sparse_two_mem_copyCircuitSpace {n r : ℕ} (hr : 3 ≤ r)
    (l : CopyCircuitLabel n r) (w : Fin n → ℝ)
    (hw : (realSupport w).card ≤ 2) (hmem : w ∈ copyCircuitSpace l) :
    ∃ a : ℝ, a • copyCircuitU l = w := by
  let S := (copyCircuitActive l).erase (selectedRows l.1 0)
  have hS : 3 ≤ S.card := by
    dsimp only [S]
    by_cases hi : selectedRows l.1 0 ∈ copyCircuitActive l
    · rw [card_erase_of_mem hi, copyCircuitActive_card]
      omega
    · rw [erase_eq_of_notMem hi, copyCircuitActive_card]
      omega
  apply sparse_two_mem_span_pair (copyCircuitU l) (copyCircuitV l) w S hS
  · intro i hi
    have hi0 : i ≠ selectedRows l.1 0 := (mem_erase.mp hi).1
    have hi1 : i ≠ selectedRows l.1 1 := by
      intro he
      exact deleted_not_mem_copyCircuitActive l (he ▸ (mem_erase.mp hi).2)
    simp [copyCircuitU, copyRelation, hi0, hi1]
  · intro i hi
    rw [← mem_realSupport, realSupport_copyCircuitV]
    exact (mem_erase.mp hi).2
  · exact hw
  · exact hmem

theorem copyCircuitU_ne_zero {n r : ℕ} (l : CopyCircuitLabel n r) :
    copyCircuitU l ≠ 0 := by
  intro h
  have hj := congrFun h (selectedRows l.1 1)
  rw [copyCircuitU_at_deleted] at hj
  exact one_ne_zero hj

theorem copyCircuitV_ne_zero {n r : ℕ} (l : CopyCircuitLabel n r) :
    copyCircuitV l ≠ 0 := by
  intro h
  have hj := congrFun h (circuitRows l.2.2.1 0)
  rw [copyCircuitV_at_first] at hj
  exact one_ne_zero hj

theorem copyCircuitU_mem_space {n r : ℕ} (l : CopyCircuitLabel n r) :
    copyCircuitU l ∈ copyCircuitSpace l :=
  Submodule.subset_span (by simp)

theorem copyCircuitV_mem_space {n r : ℕ} (l : CopyCircuitLabel n r) :
    copyCircuitV l ∈ copyCircuitSpace l :=
  Submodule.subset_span (by simp)

theorem copyCircuitU_smul_of_space_eq {n r r' : ℕ} (hr : 3 ≤ r)
    (l : CopyCircuitLabel n r) (l' : CopyCircuitLabel n r')
    (he : copyCircuitSpace l = copyCircuitSpace l') :
    ∃ a : ℝ, a ≠ 0 ∧ a • copyCircuitU l = copyCircuitU l' := by
  have hs : (realSupport (copyCircuitU l')).card ≤ 2 := by
    rw [realSupport_copyCircuitU, l'.1.property]
  have hm : copyCircuitU l' ∈ copyCircuitSpace l := he.symm ▸ copyCircuitU_mem_space l'
  obtain ⟨a, ha⟩ := sparse_two_mem_copyCircuitSpace hr l (copyCircuitU l') hs hm
  refine ⟨a, ?_, ha⟩
  intro hz
  apply copyCircuitU_ne_zero l'
  rw [← ha, hz, zero_smul]

theorem copyCircuit_pair_eq_of_space_eq {n r r' : ℕ} (hr : 3 ≤ r)
    (l : CopyCircuitLabel n r) (l' : CopyCircuitLabel n r')
    (he : copyCircuitSpace l = copyCircuitSpace l') : l.1 = l'.1 := by
  obtain ⟨a, ha0, ha⟩ := copyCircuitU_smul_of_space_eq hr l l' he
  have hs := congrArg realSupport ha
  rw [realSupport_smul _ ha0, realSupport_copyCircuitU, realSupport_copyCircuitU] at hs
  exact Subtype.ext hs

theorem copyCircuitU_eq_of_space_eq {n r r' : ℕ} (hr : 3 ≤ r)
    (l : CopyCircuitLabel n r) (l' : CopyCircuitLabel n r')
    (he : copyCircuitSpace l = copyCircuitSpace l') : copyCircuitU l = copyCircuitU l' := by
  obtain ⟨a, _, ha⟩ := copyCircuitU_smul_of_space_eq hr l l' he
  have hp := copyCircuit_pair_eq_of_space_eq hr l l' he
  have hj := congrFun ha (selectedRows l.1 1)
  simp only [Pi.smul_apply, smul_eq_mul, copyCircuitU_at_deleted, mul_one] at hj
  rw [hp, copyCircuitU_at_deleted] at hj
  simpa only [hj, one_smul] using ha

theorem copyCircuitV_smul_of_space_eq {n r r' : ℕ} (hr : 3 ≤ r)
    (l : CopyCircuitLabel n r) (l' : CopyCircuitLabel n r')
    (he : copyCircuitSpace l = copyCircuitSpace l') :
    ∃ b : ℝ, b ≠ 0 ∧ b • copyCircuitV l = copyCircuitV l' := by
  have hp := copyCircuit_pair_eq_of_space_eq hr l l' he
  have hm : copyCircuitV l' ∈ copyCircuitSpace l := he.symm ▸ copyCircuitV_mem_space l'
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
  have hj := congrFun hab (selectedRows l.1 1)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, copyCircuitU_at_deleted,
    copyCircuitV_at_deleted, mul_one, mul_zero, add_zero] at hj
  rw [hp, copyCircuitV_at_deleted] at hj
  have hb : b • copyCircuitV l = copyCircuitV l' := by
    simpa only [hj, zero_smul, zero_add] using hab
  refine ⟨b, ?_, hb⟩
  intro hz
  apply copyCircuitV_ne_zero l'
  rw [← hb, hz, zero_smul]

theorem copyCircuitActive_eq_of_space_eq {n r r' : ℕ} (hr : 3 ≤ r)
    (l : CopyCircuitLabel n r) (l' : CopyCircuitLabel n r')
    (he : copyCircuitSpace l = copyCircuitSpace l') :
    copyCircuitActive l = copyCircuitActive l' := by
  obtain ⟨b, hb0, hb⟩ := copyCircuitV_smul_of_space_eq hr l l' he
  have hs := congrArg realSupport hb
  rwa [realSupport_smul _ hb0, realSupport_copyCircuitV, realSupport_copyCircuitV] at hs

theorem copyCircuit_size_eq_of_space_eq {n r r' : ℕ} (hr : 3 ≤ r)
    (l : CopyCircuitLabel n r) (l' : CopyCircuitLabel n r')
    (he : copyCircuitSpace l = copyCircuitSpace l') : r = r' := by
  have hc := congrArg Finset.card (copyCircuitActive_eq_of_space_eq hr l l' he)
  rw [copyCircuitActive_card, copyCircuitActive_card] at hc
  omega

theorem copySign_injective : Function.Injective copySign := by
  intro a b h
  cases a <;> cases b <;> norm_num [copySign] at h <;> norm_num

theorem copyCircuitActive_eq_image {n r : ℕ} (l : CopyCircuitLabel n r) :
    copyCircuitActive l = l.2.2.1.val.image Subtype.val := by
  ext k
  constructor
  · rintro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    exact mem_image.mpr ⟨l.2.2.1.val.orderEmbOfFin l.2.2.1.property i,
      l.2.2.1.val.orderEmbOfFin_mem l.2.2.1.property i, hi⟩
  · rintro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    have hrange : a ∈ Set.range (l.2.2.1.val.orderEmbOfFin l.2.2.1.property) := by
      rwa [range_orderEmbOfFin]
    obtain ⟨i, rfl⟩ := hrange
    exact mem_image.mpr ⟨i, mem_univ i, rfl⟩

/-- The normalized label is recoverable from its actual two-dimensional
real relation space. In particular four- and six-circuit labels are not
accidentally counted multiple times. -/
theorem copyCircuitSpace_injective {n r : ℕ} (hr : 3 ≤ r) :
    Function.Injective (copyCircuitSpace (n := n) (r := r)) := by
  rintro ⟨s, a, B, σ⟩ ⟨s', a', B', σ'⟩ he
  have hs := copyCircuit_pair_eq_of_space_eq hr _ _ he
  dsimp only at hs
  subst s'
  have hu := copyCircuitU_eq_of_space_eq hr _ _ he
  have hrep := congrFun hu (selectedRows s 0)
  have hne : selectedRows s 0 ≠ selectedRows s 1 := (selectedRows s).injective.ne (by decide)
  simp only [copyCircuitU, copyRelation, Pi.sub_apply, Pi.single_eq_same,
    Pi.smul_apply, smul_eq_mul, mul_one, Pi.single_eq_of_ne hne, zero_sub] at hrep
  have ha : a = a' := copySign_injective (neg_injective hrep)
  subst a'
  have hactive := copyCircuitActive_eq_of_space_eq hr _ _ he
  rw [copyCircuitActive_eq_image, copyCircuitActive_eq_image] at hactive
  have hB : B = B' := by
    apply Subtype.ext
    apply Finset.image_injective Subtype.val_injective
    exact hactive
  subst B'
  obtain ⟨b, _, hb⟩ := copyCircuitV_smul_of_space_eq hr _ _ he
  have hfirst := congrFun hb (circuitRows B 0)
  change b * copyCircuitV ⟨s, a, B, σ⟩ (circuitRows B 0) =
    copyCircuitV ⟨s, a, B, σ'⟩ (circuitRows B 0) at hfirst
  rw [copyCircuitV_at_first, copyCircuitV_at_first, mul_one] at hfirst
  have hv : copyCircuitV ⟨s, a, B, σ⟩ = copyCircuitV ⟨s, a, B, σ'⟩ := by
    simpa only [hfirst, one_smul] using hb
  have hσ : σ = σ' := by
    funext i
    apply copySign_injective
    have hi := congrFun hv (circuitRows B i.succ)
    simpa only [copyCircuitV, embeddedRelation_apply, copyCircuitCoeffs, Fin.cons_succ] using hi
  subst σ'
  rfl

end

end NearFair

module

public import Review.NearFair.UnsignedPartitionGrowth

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev UnsignedGrowthLabel (n a : ℕ) :=
  UnsignedCopyLevelLabel n (a + 1) ⊕ (Σ r : UnsignedCopyLevelLabel n a, UnsignedRoot r.val)

def unsignedGrowthMap {n a : ℕ} : UnsignedGrowthLabel n a → UnsignedCopyLevelLabel (n + 1) (a + 1)
  | .inl r => ⟨unsignedExtend r.val none, (unsignedExtend_defect_none r.val).trans r.property⟩
  | .inr ⟨r, j⟩ => ⟨unsignedExtend r.val (some j),
      (unsignedExtend_defect_some r.val j).trans (congrArg (· + 1) r.property)⟩

theorem unsignedGrowthMap_injective {n a : ℕ} :
    Function.Injective (unsignedGrowthMap (n := n) (a := a)) := by
  intro l l' he
  have hrest := congrArg (fun s : UnsignedCopyLevelLabel (n + 1) (a + 1) => unsignedRestrict s.val) he
  have hlast := congrArg (fun s : UnsignedCopyLevelLabel (n + 1) (a + 1) => s.val.val (Fin.last n)) he
  cases l with
  | inl r =>
      cases l' with
      | inl r' =>
          change unsignedRestrict (unsignedExtend r.val none) = unsignedRestrict (unsignedExtend r'.val none) at hrest
          rw [unsignedRestrict_extend, unsignedRestrict_extend] at hrest
          exact congrArg Sum.inl (Subtype.ext hrest)
      | inr t =>
          rcases t with ⟨r', j⟩
          change (unsignedExtend r.val none).val (Fin.last n) = (unsignedExtend r'.val (some j)).val (Fin.last n) at hlast
          rw [unsignedExtend_last, unsignedExtend_last] at hlast
          exact (Fin.castSucc_ne_last j.val hlast.symm).elim
  | inr t =>
      rcases t with ⟨r, i⟩
      cases l' with
      | inl r' =>
          change (unsignedExtend r.val (some i)).val (Fin.last n) = (unsignedExtend r'.val none).val (Fin.last n) at hlast
          rw [unsignedExtend_last, unsignedExtend_last] at hlast
          exact (Fin.castSucc_ne_last i.val hlast).elim
      | inr t' =>
          rcases t' with ⟨r', j⟩
          change unsignedRestrict (unsignedExtend r.val (some i)) = unsignedRestrict (unsignedExtend r'.val (some j)) at hrest
          rw [unsignedRestrict_extend, unsignedRestrict_extend] at hrest
          have hr : r = r' := Subtype.ext hrest
          subst r'
          change (unsignedExtend r.val (some i)).val (Fin.last n) = (unsignedExtend r.val (some j)).val (Fin.last n) at hlast
          rw [unsignedExtend_last, unsignedExtend_last] at hlast
          have hij : i = j := Subtype.ext (Fin.castSucc_injective n hlast)
          subst j
          rfl

theorem unsignedGrowthMap_surjective {n a : ℕ} :
    Function.Surjective (unsignedGrowthMap (n := n) (a := a)) := by
  intro s
  let r := unsignedRestrict s.val
  have hd := unsignedRestrict_defect s.val
  by_cases hlast : s.val.val (Fin.last n) = Fin.last n
  · have hr : unsignedCopyDefect r = a + 1 := by
      rw [s.property, ite_eq_left hlast, add_zero] at hd
      exact hd.symm
    refine ⟨Sum.inl ⟨r, hr⟩, ?_⟩
    apply Subtype.ext
    exact unsignedRestrict_reconstruct_none s.val hlast
  · have hr : unsignedCopyDefect r = a := by
      rw [s.property, ite_eq_right hlast] at hd
      exact Nat.add_right_cancel hd.symm
    obtain ⟨j, hj⟩ := unsignedRestrict_reconstruct_some s.val hlast
    refine ⟨Sum.inr ⟨⟨r, hr⟩, j⟩, ?_⟩
    apply Subtype.ext
    exact hj

theorem card_unsignedCopyLevel_succ (n a : ℕ) :
    Fintype.card (UnsignedCopyLevelLabel (n + 1) (a + 1)) =
      Fintype.card (UnsignedCopyLevelLabel n (a + 1)) +
        (n - a) * Fintype.card (UnsignedCopyLevelLabel n a) := by
  let e : UnsignedGrowthLabel n a ≃ UnsignedCopyLevelLabel (n + 1) (a + 1) :=
    Equiv.ofBijective unsignedGrowthMap ⟨unsignedGrowthMap_injective, unsignedGrowthMap_surjective⟩
  rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sigma]
  simp_rw [card_unsignedRoot]
  have hd (r : UnsignedCopyLevelLabel n a) : unsignedCopyDefect r.val = a := r.property
  simp_rw [hd]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  simp only [Nat.mul_comm, Nat.cast_id]

def unsignedDiscrete (n : ℕ) : UnsignedCopyPartition n :=
  ⟨id, fun _ => rfl, fun _ => le_rfl⟩

theorem unsignedDiscrete_defect (n : ℕ) : unsignedCopyDefect (unsignedDiscrete n) = 0 := by
  simp [unsignedCopyDefect, unsignedDiscrete]

theorem unsignedCopyDefect_eq_zero_iff {n : ℕ} (r : UnsignedCopyPartition n) :
    unsignedCopyDefect r = 0 ↔ r = unsignedDiscrete n := by
  constructor
  · intro h
    have he : (univ.filter (fun i => r.val i ≠ i)) = ∅ := card_eq_zero.mp h
    apply Subtype.ext
    funext i
    change r.val i = i
    by_contra hi
    have hm : i ∈ univ.filter (fun i => r.val i ≠ i) := mem_filter.mpr ⟨mem_univ i, hi⟩
    rw [he] at hm
    simp at hm
  · rintro rfl
    exact unsignedDiscrete_defect n

theorem card_unsignedCopyLevel_zero (n : ℕ) :
    Fintype.card (UnsignedCopyLevelLabel n 0) = 1 := by
  let _ : Unique (UnsignedCopyLevelLabel n 0) :=
    { default := ⟨unsignedDiscrete n, unsignedDiscrete_defect n⟩
      uniq := fun r => Subtype.ext ((unsignedCopyDefect_eq_zero_iff r.val).mp r.property) }
  exact Fintype.card_unique

theorem unsignedCopyDefect_le {n : ℕ} (r : UnsignedCopyPartition n) : unsignedCopyDefect r ≤ n := by
  have h := card_le_card (filter_subset (fun i => r.val i ≠ i) univ)
  simpa only [card_univ, Fintype.card_fin, unsignedCopyDefect] using h

theorem card_unsignedCopyLevel_empty (a : ℕ) :
    Fintype.card (UnsignedCopyLevelLabel 0 (a + 1)) = 0 := by
  let _ : IsEmpty (UnsignedCopyLevelLabel 0 (a + 1)) := ⟨fun r => by
    have h := unsignedCopyDefect_le r.val
    rw [r.property] at h
    omega⟩
  exact Fintype.card_of_isEmpty

end

end NearFair

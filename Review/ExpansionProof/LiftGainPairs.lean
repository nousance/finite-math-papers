module

public import Review.ExpansionProof.LiftGain

@[expose] public section

/-!
# Block sizes and the first omitted positive-gain term

The disjointness criterion amounts to singleton blocks at all the core
positions and size at most two everywhere. At defect two the smaller
six-label term instead attaches one copy to an ordinary position in the
five-term equation.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Core Finset Place Sixth.FourCube
open scoped Classical

variable {m k s : ℕ} {V : Space m}

theorem size_eq_deleted (C : SignedCopy m k) (j : Fin k) :
    C.size j = ((deleted C).filter (fun i => C.block i = j)).card + 1 := by
  have h : univ.filter (fun i => C.block i = j) =
      insert (C.rep j) ((deleted C).filter (fun i => C.block i = j)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_deleted]
    constructor
    · intro he
      rw [he]
      by_cases h : i = C.rep j
      · exact Or.inl h
      · exact Or.inr ⟨Ne.symm h,rfl⟩
    · rintro (rfl|⟨-,hi⟩)
      · exact C.block_rep _
      · exact hi
  rw [SignedCopy.size,Fintype.card_subtype,h,card_insert_of_notMem]
  simp [mem_deleted,C.block_rep]

theorem size_eq_one_iff (C : SignedCopy m k) (j : Fin k) :
    C.size j = 1 ↔ j ∉ copied C := by
  rw [size_eq_deleted]
  simp [copied,eq_empty_iff_forall_notMem]

theorem sizes_le_two (C : SignedCopy m k) :
    (∀ j, C.size j ≤ 2) ↔ Set.InjOn C.block ↑(deleted C) := by
  simp only [size_eq_deleted,Nat.succ_le_succ_iff,card_le_one]
  constructor
  · intro h i hi l hl he
    exact h (C.block l) i (mem_filter.mpr ⟨hi,he⟩) l (mem_filter.mpr ⟨hl,rfl⟩)
  · intro h j i hi l hl
    exact h (mem_filter.mp hi).1 (mem_filter.mp hl).1
      ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)

theorem isolatedPairs_iff {q : Signing m k} {A : Labels k s} :
    isolatedPairs q A ↔
      (∀ j ∈ A.val, (system q).size j = 1) ∧ ∀ j, (system q).size j ≤ 2 := by
  simp only [size_eq_one_iff,sizes_le_two,isolatedPairs,disjoint_left]

theorem sharp_iff :
    V ∈ Leaders.sharp m ↔
      ∃ (k : ℕ) (q : Signing m k) (A : Labels k 5) (i : Fin 5) (σ : Fin 5 → Bool) (j : Fin 5),
        k+1 = m ∧ j ≠ i ∧ copied (system q) = {labels (labels_card A) (.inl j)} ∧
          realize q A (equationSpace i σ) = V := by
  rw [Leaders.mem_sharp]
  constructor
  · rintro ⟨hv,ha,hg⟩
    obtain ⟨k,q,A,i,σ,hd,hi,rfl⟩ := gain_positive_iff.mp ⟨hv,hg⟩
    have he : (deleted (system q)).card = 1 := by rw [card_deleted]; omega
    obtain ⟨l,hl⟩ := card_eq_one.mp he
    have hcop : copied (system q) = {(system q).block l} := by rw [copied,hl,image_singleton]
    rw [card_active_realize q A (equation_core i σ)] at ha
    have hs := labels_card A
    have hu : A.val ∪ copied (system q) = A.val :=
      (eq_of_subset_of_card_le subset_union_left (by omega)).symm
    have hmem : (system q).block l ∈ A.val := by
      rw [← hu]
      exact mem_union_right _ (by simp [hcop])
    obtain ⟨j,hj⟩ := (mem_iff_inl (labels_card A)).mp hmem
    rw [← hj] at hcop
    have hn : j ≠ i := fun h => hi (by rw [hcop,h]; exact mem_singleton_self _)
    exact ⟨k,q,A,i,σ,j,by omega,hn,hcop,rfl⟩
  · rintro ⟨k,q,A,i,σ,j,hd,hne,hcop,rfl⟩
    have ht := equation_core i σ
    have hsub : copied (system q) ⊆ A.val := by
      rw [hcop,singleton_subset_iff]
      exact labels_inl _ _
    have hn : labels (labels_card A) (.inl i) ∉ copied (system q) := by
      rw [hcop,mem_singleton]
      exact (labels _).injective.ne (fun h => hne (Sum.inl.inj h).symm)
    refine ⟨realize_mem q A (by omega) ht,?_,?_⟩
    · rw [card_active_realize q A ht,union_eq_left.mpr hsub,labels_card]
      omega
    · rw [gain_realize_equation,ite_eq_right hn]

end FiniteMath.Boundary.Expansion.Lift
end

module

public import Review.ExpansionProof.LinkKerFamily

@[expose] public section

/-!
# Equality of the lazy comparison on a maximal sign section

Each block of a signed copy system has one representative. The remaining
labels are as numerous as the rank. Every nonzero column lies either at
one of these labels or at its representative. Attaining twice the rank
therefore forces all their representatives to be distinct.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Module Finset Function Core
open Review.LazyWalk (realSignMass realLazyMass SignedPairs)
open scoped Classical

variable {N : Type*} {m k : ℕ}

/-- For a collection of equal or opposite pairs covering all nonzero
columns, one column per pair spans the image. -/
private theorem pair_rank (A : Matrix N (Fin m) ℝ) (e : Fin k × Bool ↪ Fin m)
    (hp : ∀ i, A.col (e (i, true)) = A.col (e (i, false)) ∨
      A.col (e (i, true)) = -A.col (e (i, false)))
    (hz : ∀ j, j ∉ Set.range e → A.col j = 0) :
    LinearIndependent ℝ (fun i => A.col (e (i, false))) ↔ k = A.rank := by
  let v := fun i => A.col (e (i, false))
  have hs : Submodule.span ℝ (Set.range A.col) = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have hm (i : Fin k) : A.col (e (i, false)) ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.subset_span ⟨i,rfl⟩
      by_cases hj : j ∈ Set.range e
      · obtain ⟨⟨i,b⟩,rfl⟩ := hj
        cases b
        · exact hm i
        · rcases hp i with h|h
          · rw [h]; exact hm i
          · rw [h]; exact Submodule.neg_mem _ (hm i)
      · rw [hz j hj]; exact Submodule.zero_mem _
    · exact Submodule.span_mono (Set.range_comp_subset_range (fun i => e (i,false)) A.col)
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
    ← A.finrank_span_range_col, hs]

/-- Independent signed pairs saturate the count, even without a hypothesis
on the mass of the sign section. -/
theorem support_eq_of_signedPairs (A : Matrix N (Fin m) ℝ) (hp : SignedPairs ℝ A.col) :
    (univ.filter fun i => A.col i ≠ 0).card = 2 * A.rank := by
  obtain ⟨a,e,hi,hs,hz⟩ := hp
  have he : (univ.filter fun i => A.col i ≠ 0) = univ.image e := by
    ext j
    rw [mem_filter, mem_image]
    constructor
    · intro hj
      have h : j ∈ Set.range e := by
        by_contra hn
        exact hj.2 (hz j hn)
      obtain ⟨i,rfl⟩ := h
      exact ⟨i,mem_univ _,rfl⟩
    · rintro ⟨⟨i,b⟩,_,rfl⟩
      refine ⟨mem_univ _,?_⟩
      have h : A.col (e (i,false)) ≠ 0 := hi.ne_zero i
      cases b
      · exact h
      · rcases hs i with h'|h' <;> simp [h',h]
  rw [he,card_image_of_injective _ e.injective,card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,(pair_rank A e hs hz).mp hi,mul_comm]

private def others (C : SignedCopy m k) : Finset (Fin m) := (univ.image C.rep)ᶜ

private theorem mem_others {C : SignedCopy m k} {i : Fin m} :
    i ∈ others C ↔ i ≠ C.rep (C.block i) := by
  rw [others, mem_compl, mem_image]
  constructor
  · exact fun h hi => h ⟨_,mem_univ _,hi.symm⟩
  · rintro h ⟨j,_,rfl⟩
    exact h (by rw [C.block_rep])

private theorem rep_outside (C : SignedCopy m k) (j : Fin k) : C.rep j ∉ others C := by
  simp [mem_others,C.block_rep]

private theorem card_others (A : Matrix N (Fin m) ℝ) (C : SignedCopy m k)
    (hC : C.space = LinearMap.ker A.mulVecLin) : (others C).card = A.rank := by
  have hi : Injective C.rep := LeftInverse.injective C.block_rep
  have hk := rank_kernel A
  rw [← hC,C.dim] at hk
  rw [others, card_compl, card_image_of_injective _ hi, card_univ, Fintype.card_fin,
    Fintype.card_fin]
  omega

private theorem support_subset (A : Matrix N (Fin m) ℝ) (C : SignedCopy m k)
    (hC : C.space = LinearMap.ker A.mulVecLin) :
    (univ.filter fun i => A.col i ≠ 0) ⊆ others C ∪ (others C).image (C.rep ∘ C.block) := by
  rw [← active_kernel,← hC]
  intro i hi
  by_contra h
  apply Expansion.mem_active.mp hi
  apply C.mem_iff.mpr
  intro j
  by_cases hj : j ∈ others C
  · have hji : j ≠ i := fun he => h (mem_union.mpr (.inl (he ▸ hj)))
    have hri : C.rep (C.block j) ≠ i :=
      fun he => h (mem_union.mpr (.inr (mem_image.mpr ⟨j,hj,he⟩)))
    simp [hji,hri]
  · have he : j = C.rep (C.block j) := not_not.mp (mt mem_others.mpr hj)
    have ht : C.orient j = true := (congrArg C.orient he).trans (C.orient_rep _)
    rw [ht,← he]
    exact (one_mul _).symm

private theorem pair_columns (A : Matrix N (Fin m) ℝ) (C : SignedCopy m k)
    (hC : C.space = LinearMap.ker A.mulVecLin)
    (hinj : Set.InjOn (C.rep ∘ C.block) ↑(others C)) {i : Fin m} (hi : i ∈ others C) :
    A.col (C.rep (C.block i)) = A.col i ∨ A.col (C.rep (C.block i)) = -A.col i := by
  have hne := mem_others.mp hi
  have hx : C.lift (Pi.single (C.block i) 1) =
      Pi.single (C.rep (C.block i)) 1 + sign (C.orient i) • Pi.single i (1 : ℝ) := by
    funext j
    by_cases hr : j = C.rep (C.block i)
    · subst j
      rw [C.lift_rep]
      simp [hne.symm]
    by_cases hj : j = i
    · subst j
      simp [hne]
    have hb : C.block j ≠ C.block i := by
      intro he
      have hm : j ∈ others C := mem_others.mpr (by rw [he]; exact hr)
      exact hj (hinj hm hi (congrArg C.rep he))
    simp [hr,hj,hb]
  have hz : A.mulVecLin (C.lift (Pi.single (C.block i) 1)) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← hC]
    exact ⟨_,rfl⟩
  rw [hx,map_add,map_smul,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hz
  rcases sign_cases (C.orient i) with he|he
  · right
    simpa [he] using eq_neg_of_add_eq_zero_left hz
  · left
    simpa [he] using eq_neg_of_add_eq_zero_left hz

private theorem pairs_of_inj (A : Matrix N (Fin m) ℝ) (C : SignedCopy m k)
    (hC : C.space = LinearMap.ker A.mulVecLin)
    (hinj : Set.InjOn (C.rep ∘ C.block) ↑(others C)) : SignedPairs ℝ A.col := by
  let f := (others C).equivFin.symm
  let tag (p : Fin (others C).card × Bool) : Fin m :=
    if p.2 then C.rep (C.block (f p.1).val) else (f p.1).val
  have hi : Injective tag := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c <;> simp only [tag, Bool.false_eq_true, ↓reduceIte] at h
    · rw [f.injective (Subtype.ext h)]
    · exact False.elim (rep_outside C _ (h ▸ (f i).property))
    · exact False.elim (rep_outside C _ (h.symm ▸ (f j).property))
    · rw [f.injective (Subtype.ext (hinj (f i).property (f j).property h))]
  let e : Fin (others C).card × Bool ↪ Fin m := ⟨tag,hi⟩
  have hp (i) : A.col (e (i,true)) = A.col (e (i,false)) ∨
      A.col (e (i,true)) = -A.col (e (i,false)) :=
    pair_columns A C hC hinj (f i).property
  have hz (j) (hj : j ∉ Set.range e) : A.col j = 0 := by
    by_contra hn
    have hm := support_subset A C hC (mem_filter.mpr ⟨mem_univ j,hn⟩)
    apply hj
    rcases mem_union.mp hm with h|h
    · obtain ⟨i,hi⟩ := f.surjective ⟨j,h⟩
      exact ⟨(i,false),congrArg Subtype.val hi⟩
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi⟩ := f.surjective ⟨l,hl⟩
      exact ⟨(i,true),congrArg (C.rep ∘ C.block) (congrArg Subtype.val hi)⟩
  exact ⟨_,e,(pair_rank A e hp hz).mpr (card_others A C hC),hp,hz⟩

/-- At the pivot bound, each rank unit accounts for at most two
nonzero columns. -/
theorem support_le_twice_rank (A : Matrix N (Fin m) ℝ)
    (h : realSignMass A 0 = (1/2 : ℝ)^A.rank) :
    (univ.filter fun i => A.col i ≠ 0).card ≤ 2 * A.rank := by
  rw [← active_kernel]
  exact Expansion.Partition.active_bound ((kernel_family_iff A).mpr h)

/-- At maximal sign mass, equality in the support bound characterizes
independent signed pairs. The empty pairing is included. -/
theorem signedPairs_iff_support (A : Matrix N (Fin m) ℝ)
    (h : realSignMass A 0 = (1/2 : ℝ)^A.rank) :
    SignedPairs ℝ A.col ↔ (univ.filter fun i => A.col i ≠ 0).card = 2 * A.rank := by
  refine ⟨support_eq_of_signedPairs A,?_⟩
  intro hs
  obtain ⟨k,C,_,hC⟩ := Expansion.Partition.mem_family.mp ((kernel_family_iff A).mpr h)
  apply pairs_of_inj A C hC
  apply card_image_iff.mp
  have hle := (card_le_card (support_subset A C hC)).trans (card_union_le _ _)
  rw [hs,← card_others A C hC] at hle
  exact le_antisymm card_image_le (by omega)

/-- On a maximal sign section the sharp lazy comparison is an equality
exactly at the largest possible support. -/
theorem real_equality_iff_support {p : ℝ} (hp : 0 < p) (hle : p ≤ 1/32)
    (A : Matrix N (Fin m) ℝ) (h : realSignMass A 0 = (1/2 : ℝ)^A.rank) :
    (2 * (1 - 4*p + 6*p^2))^A.rank * realSignMass A 0 = realLazyMass p A ↔
      (univ.filter fun i => A.col i ≠ 0).card = 2 * A.rank := by
  rw [Review.LazyWalk.real_equality_iff hp hle, and_iff_right rfl, signedPairs_iff_support A h]

end FiniteMath.Boundary.Links
end

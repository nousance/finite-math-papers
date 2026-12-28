module

public import Review.ExpansionProof.TripodSplit

@[expose] public section

/-!
# Intersections in a family of triples

If no intersection has size one, meeting a given triple propagates
through any other intersecting triple. Distinct components would split
the input cube. A family covering five or more labels with every pair
meeting in at least two positions has a common pair.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Chart

open Module Finset Function
open scoped Classical

variable {m k : ℕ} {V : Space m}

private theorem overlap_trans {A B C : Finset (Fin k)} (hb : B.card = 3)
    (hab : 2 ≤ (A ∩ B).card) (hbc : 2 ≤ (B ∩ C).card) : 0 < (A ∩ C).card := by
  have hu := card_le_card (show (A ∩ B) ∪ (B ∩ C) ⊆ B from
    union_subset inter_subset_right inter_subset_left)
  have hi := card_le_card (show (A ∩ B) ∩ (B ∩ C) ⊆ A ∩ C from
    inter_subset_inter inter_subset_left inter_subset_right)
  have he := card_union_add_card_inter (A ∩ B) (B ∩ C)
  omega

private theorem overlap_all (P : Chart V k) (hr : Reduced V)
    (hc : 2 * (accepted V).card = 2 ^ k) (ht : ∀ i ∈ P.pivots, (support (P.form i)).card = 3)
    (hne : ∀ p ∈ P.pivots, ∀ q ∈ P.pivots, (support (P.form p) ∩ support (P.form q)).card ≠ 1)
    (p : Fin m) (hp : p ∈ P.pivots) (q : Fin m) (hq : q ∈ P.pivots) :
    2 ≤ (support (P.form p) ∩ support (P.form q)).card := by
  let meets := fun i => 2 ≤ (support (P.form p) ∩ support (P.form i)).card
  by_contra hn
  apply P.no_independent_parts hr hc (A := P.pivots.filter meets)
    (B := P.pivots.filter fun i => ¬meets i) ⟨p,mem_filter.mpr ⟨hp,by simp [meets,ht p hp]⟩⟩
    ⟨q,mem_filter.mpr ⟨hq,hn⟩⟩ (filter_union_filter_not_eq _ _)
  intro a ha b hb
  obtain ⟨ha,hpa⟩ := mem_filter.mp ha
  obtain ⟨hb,hpb⟩ := mem_filter.mp hb
  by_contra hd
  have hpos : 0 < (support (P.form a) ∩ support (P.form b)).card := by
    rw [card_pos,← ne_empty_iff_nonempty]
    exact fun h => hd (disjoint_iff_inter_eq_empty.mpr h)
  have hab := hne a ha b hb
  have hb' := hne p hp b hb
  have h := overlap_trans (C := support (P.form b)) (ht a ha) hpa (by omega)
  apply hpb
  unfold meets
  omega

private theorem outside {A : Finset (Fin k)} (h : A.card < k) : ∃ j, j ∉ A := by
  by_contra! h'
  rw [eq_univ_of_forall h',card_univ,Fintype.card_fin] at h
  exact lt_irrefl _ h

/-- If `t` is outside a second triple, the other two points are in it. -/
private theorem erase_eq_inter {A B : Finset (Fin k)} {t : Fin k} (ha : A.card = 3)
    (ht : t ∈ A) (hb : t ∉ B) (hi : 2 ≤ (A ∩ B).card) : A.erase t = A ∩ B := by
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    exact mem_erase.mpr ⟨fun he => hb (he ▸ hj'),hj⟩
  · rw [card_erase_of_mem ht,ha]
    exact hi

private theorem family_pair {I : Finset (Fin m)} {F : Fin m → Finset (Fin k)}
    (hk : 5 ≤ k) (ht : ∀ i ∈ I, (F i).card = 3)
    (hc : ∀ j, ∃ i ∈ I, j ∈ F i)
    (hi : ∀ i ∈ I, ∀ l ∈ I, 2 ≤ (F i ∩ F l).card) :
    ∃ a b, a ≠ b ∧ ∀ i ∈ I, a ∈ F i ∧ b ∈ F i := by
  obtain ⟨p,hp,-⟩ := hc ⟨0,by omega⟩
  obtain ⟨u,hu⟩ := outside (show (F p).card < k by rw [ht p hp]; omega)
  obtain ⟨q,hq,huq⟩ := hc u
  have hpq : (F p ∩ F q).card = 2 := by
    rw [inter_comm,← erase_eq_inter (ht q hq) huq hu (hi q hq p hp),
      card_erase_of_mem huq,ht q hq]
  have hsmall : (F p ∪ F q).card < k := by
    have h := card_union_add_card_inter (F p) (F q)
    rw [hpq,ht p hp,ht q hq] at h
    omega
  obtain ⟨t,htout⟩ := outside hsmall
  obtain ⟨r,hr,htr⟩ := hc t
  have hcore (i) (hi' : i ∈ I) (hti : t ∈ F i) : (F i).erase t = F p ∩ F q := by
    have hip := erase_eq_inter (ht i hi') hti (fun h => htout (mem_union_left _ h))
      (hi i hi' p hp)
    have hiq := erase_eq_inter (ht i hi') hti (fun h => htout (mem_union_right _ h))
      (hi i hi' q hq)
    apply eq_of_subset_of_card_le
    · exact subset_inter (by rw [hip]; exact inter_subset_right)
        (by rw [hiq]; exact inter_subset_right)
    · rw [hpq,card_erase_of_mem hti,ht i hi']
  obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp hpq
  refine ⟨a,b,hab,?_⟩
  intro i hi'
  have hsub : F p ∩ F q ⊆ F i := by
    by_cases hti : t ∈ F i
    · rw [← hcore i hi' hti]
      exact erase_subset ..
    · rw [← hcore r hr htr,erase_eq_inter (ht r hr) htr hti (hi r hr i hi')]
      exact inter_subset_right
  rw [hpair] at hsub
  exact ⟨hsub (by simp),hsub (by simp)⟩

/-- A reduced half-success system of triples has a common pair unless
some pair of outputs shares just one input. -/
theorem common_of_no_single (P : Chart V k) (hr : Reduced V)
    (hc : 2 * (accepted V).card = 2 ^ k) (hk : 5 ≤ k)
    (ht : ∀ i ∈ P.pivots, (support (P.form i)).card = 3)
    (hne : ∀ p ∈ P.pivots, ∀ q ∈ P.pivots, (support (P.form p) ∩ support (P.form q)).card ≠ 1) :
    ∃ a b, a ≠ b ∧ ∀ i ∈ P.pivots, a ∈ support (P.form i) ∧ b ∈ support (P.form i) := by
  apply family_pair (F := fun i => support (P.form i)) hk ht _ (P.overlap_all hr hc ht hne)
  intro j
  obtain ⟨i,hi,hij⟩ := P.exists_pivot (j := j) (hr.1 _)
  exact ⟨i,hi,mem_support.mpr hij⟩

end FiniteMath.Boundary.Core.Chart
end

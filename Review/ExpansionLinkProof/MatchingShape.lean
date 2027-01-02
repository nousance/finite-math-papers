module

public import Review.ExpansionLinkProof.MatchingDefs

@[expose] public section

/-! # One triple among pairs -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkMatching

open Finset Module
open scoped Classical
open FiniteMath.Boundary FiniteMath.Boundary.Expansion FiniteMath.Boundary.Expansion.Sixth.Triples
open ExpansionLinkSupport (maximal_iff_family order_pairs same_block active_iff_same active_count
  active_of_pairs pairs_of_active)

variable {m k t : ℕ}

theorem maximal_iff {V : Space m} : Maximal k V ↔ V ∈ Partition.family m k :=
  maximal_iff_family (V := V)

theorem support_eq (V : Space m) : support V = (active V).card := rfl

theorem matching_iff {V : Space m} (hV : Maximal k V) : support V = 2*k ↔ Matching k V :=
  ⟨fun h => ⟨hV, pairs_of_active hV h⟩, fun h => active_of_pairs hV h.2⟩

theorem triple_of_support {V : Space m} (hk : 2 ≤ k) (hV : Maximal k V) (h : support V = 2*k-1) :
    TripleAndPairs k V := by
  refine ⟨hV, ?_⟩
  obtain ⟨t, C, hd, rfl⟩ := Partition.mem_family.mp (maximal_iff.mp hV)
  have hc : (nonsingletons C).card + k = 2*k-1 := (active_count C hd).symm.trans h
  obtain ⟨u, hu, hle⟩ := (Links.active_next_iff C hd hk).mp h
  have huN : u ∈ nonsingletons C := (mem_nonsingletons C u).mpr (by omega)
  have hP : ((nonsingletons C).erase u).card = k-2 := by rw [card_erase_of_mem huN]; omega
  obtain ⟨e, heP, he⟩ := order_pairs C.block ((nonsingletons C).erase u) (k-2) hP (fun j hj => by
    rw [← size_eq]
    exact le_antisymm (hle j (ne_of_mem_erase hj))
      ((mem_nonsingletons C j).mp (mem_of_mem_erase hj)))
  have hu3 : (univ.filter fun i => C.block i = u).card = 3 := (size_eq C u).symm.trans hu
  let q := (equivFinOfCardEq hu3).symm
  let g : Fin 3 ↪ Fin m := ⟨fun a => (q a).val, fun a b h => q.injective (Subtype.ext h)⟩
  have hg (a) : C.block (g a) = u := (mem_filter.mp (q a).property).2
  have hg' (i) (hi : C.block i = u) : ∃ a, i = g a :=
    ⟨q.symm ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩,
      (congrArg Subtype.val (q.apply_symm_apply ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)).symm⟩
  refine ⟨g, e, ?_, fun i j hij => ?_⟩
  · rintro a ⟨b, c⟩ h
    exact ne_of_mem_erase (heP b c) ((congrArg C.block h).symm.trans (hg a))
  · rw [← he i j hij, show Same C.space i j ↔ C.block i = C.block j from same_block C i j]
    constructor
    · intro hb
      by_cases hi : C.block i = u
      · exact Or.inl ⟨hg' i hi, hg' j (hb ▸ hi)⟩
      · refine Or.inr ⟨hb, mem_erase.mpr ⟨hi, ?_⟩⟩
        rw [mem_nonsingletons, size_eq, ← Nat.lt_iff_add_one_le, one_lt_card_iff]
        exact ⟨i, j, by simp, by simp [hb], hij⟩
    · rintro (⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | h)
      · rw [hg, hg]
      · exact h.1

theorem support_of_triple {V : Space m} (hk : 2 ≤ k) (h : TripleAndPairs k V) :
    support V = 2*k-1 := by
  obtain ⟨hV, g, e, hne, he⟩ := h
  obtain ⟨t, C, hd, rfl⟩ := Partition.mem_family.mp (maximal_iff.mp hV)
  have ha : active C.space = univ.image g ∪ univ.image e := by
    ext i
    rw [show i ∈ active C.space ↔ _ from active_iff_same C i, mem_union, mem_image, mem_image]
    constructor
    · rintro ⟨j, hj, h⟩
      rcases (he i j hj.symm).mp h with ⟨⟨u, rfl⟩, -⟩ | ⟨a, b, rfl, -⟩
      · exact Or.inl ⟨u, mem_univ _, rfl⟩
      · exact Or.inr ⟨_, mem_univ _, rfl⟩
    · rintro (⟨u, -, rfl⟩ | ⟨⟨a, b⟩, -, rfl⟩)
      · have hn : u ≠ u + 1 := by fin_cases u <;> decide
        have hn' : g u ≠ g (u+1) := fun h => hn (g.injective h)
        exact ⟨g (u+1), hn'.symm, (he _ _ hn').mpr (Or.inl ⟨⟨u, rfl⟩, ⟨_, rfl⟩⟩)⟩
      · have hn : e (a, b) ≠ e (a, !b) := fun h => by simpa using e.injective h
        exact ⟨e (a, !b), hn.symm, (he _ _ hn).mpr (Or.inr ⟨a, b, rfl, rfl⟩)⟩
  have hdis : Disjoint (univ.image g) (univ.image e) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨u, -, rfl⟩ := mem_image.mp hi
    obtain ⟨z, -, hz⟩ := mem_image.mp hj
    exact hne u z hz.symm
  rw [support_eq, ha, card_union_of_disjoint hdis, card_image_of_injective _ g.injective,
    card_image_of_injective _ e.injective, card_univ, card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  omega

theorem triple_iff {V : Space m} (hk : 2 ≤ k) (hV : Maximal k V) :
    support V = 2*k-1 ↔ TripleAndPairs k V :=
  ⟨triple_of_support hk hV, support_of_triple hk⟩

theorem support_le {V : Space m} (hV : Maximal k V) : support V ≤ 2*k :=
  Partition.active_bound (maximal_iff.mp hV)

end FiniteMath.Verification.ExpansionLinkMatching
end

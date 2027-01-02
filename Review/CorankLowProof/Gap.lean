module

public import Review.CorankLowProof.Basic

@[expose] public section

/-! # Lists of columns that span too little or repeat too much -/

noncomputable section
namespace CorankLow

open Finset
open scoped Classical

variable {p y k M : ℕ}

abbrev Col (p : ℕ) := Fin p → Bool

/-- A finite set is listed by a tuple of any larger length. -/
theorem exists_list {α : Type} {W b : Finset α} (hb : b ⊆ W) (hW : W.Nonempty) (hk : #b ≤ k) :
    ∃ u : Fin k → α, (∀ i, u i ∈ W) ∧ ∀ v ∈ b, ∃ i, u i = v := by
  obtain ⟨w, hw⟩ := hW
  let e := b.equivFin
  refine ⟨fun i => if h : i.val < #b then (e.symm ⟨i, h⟩).val else w, fun i => ?_, fun v hv => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hb (e.symm ⟨i, h⟩).2
    · exact hw
  · refine ⟨⟨(e ⟨v, hv⟩).val, (e ⟨v, hv⟩).2.trans_le hk⟩, ?_⟩
    simp

/-- Lists whose entries lie in small sets chosen by `k` elements of `W`. -/
theorem cover_card {α : Type} [Fintype α] (W : Finset α) (S : (Fin k → α) → Finset α)
    (hS : ∀ u, #(S u) ≤ M) (B : Finset (Fin y → α))
    (hB : ∀ C ∈ B, ∃ u : Fin k → α, (∀ i, u i ∈ W) ∧ ∀ j, C j ∈ S u) :
    #B ≤ #W^k * M^y := by
  have sub : B ⊆ (Fintype.piFinset fun _ : Fin k => W).biUnion
      fun u => Fintype.piFinset fun _ : Fin y => S u := fun C hC => by
    obtain ⟨u, hu, h⟩ := hB C hC
    exact mem_biUnion.2 ⟨u, Fintype.mem_piFinset.2 hu, Fintype.mem_piFinset.2 h⟩
  refine (card_le_card sub).trans ?_
  refine (card_biUnion_le_card_mul _ _ (M^y) fun u _ => ?_).trans_eq ?_
  · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (hS u) y
  · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

/-- The space spanned by a set of columns. -/
def spanOf (W : Finset (Col p)) : Submodule ℝ (Fin p → ℝ) :=
  Submodule.span ℝ (vec '' (W : Set (Col p)))

theorem spanOf_mono {W X : Finset (Col p)} (h : W ⊆ X) : spanOf W ≤ spanOf X :=
  Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

theorem mem_spanOf {W : Finset (Col p)} {v : Col p} (h : v ∈ W) : vec v ∈ spanOf W :=
  Submodule.subset_span ⟨v, h, rfl⟩

/-- A basis chosen from the set. -/
theorem exists_basis (X : Finset (Col p)) :
    ∃ b ⊆ X, spanOf b = spanOf X ∧ #b = Module.finrank ℝ (spanOf X) := by
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent ℝ (vec '' (X : Set (Col p)))
  have fin : b.Finite := (X.finite_toSet.image _).subset hb
  have := fin.fintype
  let c := X.filter fun v => vec v ∈ b
  have hc : vec '' (c : Set (Col p)) = b := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (mem_filter.1 hv).2
    · intro hz
      obtain ⟨v, hv, rfl⟩ := hb hz
      exact ⟨v, mem_filter.2 ⟨hv, hz⟩, rfl⟩
  have hsp : spanOf c = spanOf X := by rw [spanOf, hc, hs]; rfl
  refine ⟨c, filter_subset _ _, hsp, ?_⟩
  rw [← hsp, spanOf, hc]
  have := finrank_span_eq_card (R := ℝ) (b := ((↑) : b → Fin p → ℝ)) hl
  rw [Subtype.range_coe] at this
  rw [this, ← Set.toFinset_card, ← card_image_of_injective c vec_inj]
  congr 1
  ext z
  rw [Set.mem_toFinset, ← hc]
  simp

theorem section_card (Z : Submodule ℝ (Fin p → ℝ)) :
    #(univ.filter fun v : Col p => vec v ∈ Z) ≤ 2^Module.finrank ℝ Z :=
  SignRectangle.sign_section ℝ Z

/-- Lists of columns in `W ∪ E` whose members in `W` span less than `W` does. -/
theorem gap {W E : Finset (Col p)} {d : ℕ} (hd : 1 ≤ d)
    (hW : Module.finrank ℝ (spanOf W) = d) (B : Finset (Fin y → Col p))
    (hB : ∀ C ∈ B, (∀ j, C j ∈ W ∨ C j ∈ E) ∧ spanOf (W.filter fun v => ∃ j, C j = v) ≠ spanOf W) :
    #B ≤ #W^(d-1) * (2^(d-1) + #E)^y := by
  have ne : W.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    have e : spanOf (∅ : Finset (Col p)) = ⊥ := by simp [spanOf]
    rw [e, finrank_bot] at hW
    omega
  refine cover_card W (fun u => (univ.filter fun v : Col p =>
    vec v ∈ Submodule.span ℝ (Set.range fun i => vec (u i))) ∪ E) (fun u => ?_) B fun C hC => ?_
  · refine (card_union_le _ _).trans (Nat.add_le_add_right ((section_card _).trans
      (Nat.pow_le_pow_right (by norm_num) ?_)) _)
    have h := finrank_range_le_card (R := ℝ) fun i => vec (u i)
    rwa [Fintype.card_fin] at h
  · obtain ⟨h, ns⟩ := hB C hC
    obtain ⟨b, hb, hs, hc⟩ := exists_basis (W.filter fun v => ∃ j, C j = v)
    have lt : spanOf (W.filter fun v => ∃ j, C j = v) < spanOf W :=
      lt_of_le_of_ne (spanOf_mono (filter_subset _ _)) ns
    have := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨u, hu, cov⟩ := exists_list (k := d-1) (hb.trans (filter_subset _ _)) ne (by omega)
    refine ⟨u, hu, fun j => ?_⟩
    rcases h j with h | h
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have m : vec (C j) ∈ spanOf b := hs ▸ mem_spanOf (mem_filter.2 ⟨h, j, rfl⟩)
      refine (Submodule.span_mono ?_ : spanOf b ≤ _) m
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨i, rfl⟩ := cov v hv
      exact ⟨i, rfl⟩
    · exact mem_union_right _ h

/-- Lists of columns with at most `c` types. -/
theorem few {W : Finset (Col p)} (ne : W.Nonempty) (c : ℕ) (B : Finset (Fin y → Col p))
    (hB : ∀ C ∈ B, (∀ j, C j ∈ W) ∧ types C ≤ c) : #B ≤ #W^c * (2*c)^y := by
  refine cover_card W (fun u => univ.image fun z : Bool × Fin c => fun a => xor z.1 (u z.2 a))
    (fun u => ?_) B fun C hC => ?_
  · refine card_image_le.trans ?_
    simp
  · obtain ⟨h, le⟩ := hB C hC
    obtain ⟨f, s, V, -, -, e, hV⟩ := exists_build C
    obtain ⟨u, hu, cov⟩ := exists_list (k := c) (b := univ.image V) (W := W) (fun v hv => by
        obtain ⟨a, -, rfl⟩ := mem_image.1 hv
        obtain ⟨i, hi⟩ := hV a
        exact hi ▸ h i) ne (card_image_le.trans (by simpa using le))
    refine ⟨u, hu, fun j => ?_⟩
    obtain ⟨i, hi⟩ := cov (V (f j)) (mem_image_of_mem _ (mem_univ _))
    refine mem_image.2 ⟨(s j, i), mem_univ _, ?_⟩
    rw [e]
    funext a
    change xor (s j) (u i a) = xor (s j) (V (f j) a)
    rw [hi]

end CorankLow

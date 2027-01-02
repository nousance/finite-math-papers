module

public import Review.BallsMoveProof.Move
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! # Marked lines

The marking argument of `RegularBalls`, repeated here so that other modules can use its steps. -/

noncomputable section
namespace BallsMove
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]


/-- For two fixed rows the marked columns come from the two opposite differences. -/
theorem frame_sum_squares (X : Board ι) (d : ℕ) (hX : Regular X d) :
    (frames X).card = ∑ p : ι × ι, (row X p.1 \ row X p.2).card ^ 2 := by
  unfold frames
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro p _
  have hf : (univ.filter fun q : ι × ι => framed X (p, q)) =
      (row X p.1 \ row X p.2) ×ˢ (row X p.2 \ row X p.1) := by
    ext q
    rw [mem_filter]
    simp [framed, row, and_assoc, and_left_comm, and_comm]
  have ht : (row X p.1 \ row X p.2).card = (row X p.2 \ row X p.1).card :=
    card_sdiff_eq_card_sdiff_iff.mpr ((hX.1 p.1).trans (hX.1 p.2).symm)
  rw [← card_filter, hf, card_product, ← ht, sq]

/-- Count oriented discrepancies one column at a time. -/
theorem frame_sum_discrepancies (X : Board ι) (d : ℕ) (hX : Regular X d) :
    (∑ p : ι × ι, (row X p.1 \ row X p.2).card) =
      Fintype.card ι * (d * (Fintype.card ι - d)) := by
  calc
    _ = ∑ p : ι × ι, ∑ j : ι, if j ∈ row X p.1 \ row X p.2 then 1 else 0 := by
      refine sum_congr rfl ?_
      intro p _
      rw [← card_filter]
      congr 1
      ext j
      simp
    _ = ∑ j : ι, d * (Fintype.card ι - d) := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro j _
      have hf : (univ.filter fun p : ι × ι => j ∈ row X p.1 \ row X p.2) =
          col X j ×ˢ (col X j)ᶜ := by
        ext p
        simp [row, col]
      rw [← card_filter, hf, card_product, card_compl, hX.2 j]
    _ = _ := by simp

theorem frame_square_tight (X : Board ι) (d : ℕ) (hX : Regular X d)
    (i j : ι) :
    (row X i \ row X j).card ^ 2 = (row X i \ row X j).card * d ↔
      row X i = row X j ∨ Disjoint (row X i) (row X j) := by
  have hi := card_sdiff_add_card_inter (row X i) (row X j)
  rw [hX.1 i] at hi
  rw [sq]
  constructor
  · intro h
    by_cases hz : (row X i \ row X j).card = 0
    · have hs := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
      exact Or.inl (eq_of_subset_of_card_le hs (by rw [hX.1 i, hX.1 j]))
    · have ht := Nat.mul_left_cancel (Nat.pos_of_ne_zero hz) h
      exact Or.inr (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  · rintro (h | h)
    · simp [h]
    · rw [disjoint_iff_inter_eq_empty.mp h, card_empty, Nat.add_zero] at hi
      rw [hi]

theorem bound_frames (X : Board ι) (d : ℕ) (hX : Regular X d) :
    (frames X).card ≤ Fintype.card ι * d^2 * (Fintype.card ι - d) ∧
    ((frames X).card = Fintype.card ι * d^2 * (Fintype.card ι - d) ↔ Blocks X) := by
  let t : ι × ι → ℕ := fun p => (row X p.1 \ row X p.2).card
  have hle : ∀ p ∈ univ, t p ^ 2 ≤ t p * d := by
    intro p _
    have ht : t p ≤ d :=
      (card_le_card (sdiff_subset : row X p.1 \ row X p.2 ⊆ row X p.1)).trans_eq (hX.1 p.1)
    rw [sq]
    exact Nat.mul_le_mul_left _ ht
  have hsum : (∑ p, t p * d) = Fintype.card ι * d^2 * (Fintype.card ι - d) := by
    unfold t
    rw [← sum_mul, frame_sum_discrepancies X d hX]
    ring
  rw [frame_sum_squares X d hX, ← hsum]
  refine ⟨sum_le_sum hle, (sum_eq_sum_iff_of_le hle).trans ?_⟩
  constructor
  · intro h i j
    exact (frame_square_tight X d hX i j).mp (h (i, j) (mem_univ _))
  · intro h p _
    exact (frame_square_tight X d hX p.1 p.2).mpr (h p.1 p.2)

/-- The four independent choices retain the marked lines and their one entries. -/
def extensionCandidates (X : Board ι) (k l : ℕ) (a : Frame ι) : Finset (Box ι) :=
  (((col X a.2.1).powersetCard k).filter ({a.1.1} ⊆ ·) ×ˢ
    ((col X a.2.2).powersetCard k).filter ({a.1.2} ⊆ ·)) ×ˢ
  (((row X a.1.1).powersetCard l).filter ({a.2.1} ⊆ ·) ×ˢ
    ((row X a.1.2).powersetCard l).filter ({a.2.2} ⊆ ·))

theorem extensions_subset_candidates (X : Board ι) (k l : ℕ) (a : Frame ι) :
    extensions X k l a ⊆ extensionCandidates X k l a := by
  intro p hp
  rw [extensions, mem_filter, sized, mem_filter, boxes, mem_filter] at hp
  obtain ⟨⟨⟨_, good⟩, hrow, hcol⟩, h1, h2, h3, h4⟩ := hp
  obtain ⟨_, _, hr, hc, _, _, h11, _, _, h22⟩ := good
  simp only [extensionCandidates, mem_product, mem_filter, mem_powersetCard,
    singleton_subset_iff]
  refine ⟨⟨⟨⟨?_, hrow⟩, h1⟩, ⟨⟨?_, hr.symm.trans hrow⟩, h2⟩⟩,
    ⟨⟨⟨?_, hcol⟩, h3⟩, ⟨⟨?_, hc.symm.trans hcol⟩, h4⟩⟩⟩
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, h11 i hi _ h3⟩
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, h22 i hi _ h4⟩
  · exact fun j hj => mem_filter.mpr ⟨mem_univ _, h11 _ h1 j hj⟩
  · exact fun j hj => mem_filter.mpr ⟨mem_univ _, h22 _ h2 j hj⟩

theorem candidates_subset_extensions (X : Board ι) (k l : ℕ) (a : Frame ι)
    (ha : framed X a) (hb : Blocks X) :
    extensionCandidates X k l a ⊆ extensions X k l a := by
  intro p hp
  simp only [extensionCandidates, mem_product, mem_filter, mem_powersetCard,
    singleton_subset_iff] at hp
  obtain ⟨⟨⟨⟨s1, c1⟩, h1⟩, ⟨⟨s2, c2⟩, h2⟩⟩,
    ⟨⟨⟨s3, c3⟩, h3⟩, ⟨⟨s4, c4⟩, h4⟩⟩⟩ := hp
  obtain ⟨f11, _, f21, f22⟩ := ha
  have entry {i j : ι} : j ∈ row X i ↔ X i j = true := by simp [row]
  have same {i i' j : ι} (hi : i ∈ col X j) (hi' : X i' j = true) :
      row X i = row X i' := by
    refine (hb i i').resolve_right fun h => ?_
    exact disjoint_left.mp h (entry.mpr (mem_filter.mp hi).2) (entry.mpr hi')
  have r1 (i : ι) (hi : i ∈ p.1.1) := same (s1 hi) f11
  have r2 (i : ι) (hi : i ∈ p.1.2) := same (s2 hi) f22
  have different : row X a.1.1 ≠ row X a.1.2 := by
    intro he
    have hh := entry.mpr f11
    rw [he, entry, f21] at hh
    contradiction
  have sep := (hb _ _).resolve_left different
  rw [extensions, mem_filter, sized, mem_filter, boxes, mem_filter]
  refine ⟨⟨⟨mem_univ _, ?_⟩, c1, c3⟩, h1, h2, h3, h4⟩
  refine ⟨⟨_, h1⟩, ⟨_, h3⟩, c1.trans c2.symm, c3.trans c4.symm, ?_,
    Disjoint.mono s3 s4 sep, ?_, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun i hi hi' => different ((r1 i hi).symm.trans (r2 i hi'))
  · intro i hi j hj
    rw [← entry, r1 i hi]
    exact s3 hj
  · intro i hi j hj
    apply Bool.eq_false_iff.mpr
    intro h
    rw [← entry, r1 i hi] at h
    exact disjoint_left.mp sep h (s4 hj)
  · intro i hi j hj
    apply Bool.eq_false_iff.mpr
    intro h
    rw [← entry, r2 i hi] at h
    exact disjoint_left.mp sep (s3 hj) h
  · intro i hi j hj
    rw [← entry, r2 i hi]
    exact s4 hj

theorem bound_extensions (X : Board ι) (d : ℕ) (hX : Regular X d)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (a : Frame ι) (ha : framed X a) :
    (extensions X k l a).card ≤
        (Nat.choose (d-1) (k-1))^2 * (Nat.choose (d-1) (l-1))^2 ∧
    (Blocks X → (extensions X k l a).card =
        (Nat.choose (d-1) (k-1))^2 * (Nat.choose (d-1) (l-1))^2) := by
  have hcard : (extensionCandidates X k l a).card =
      (Nat.choose (d-1) (k-1))^2 * (Nat.choose (d-1) (l-1))^2 := by
    have anchored (s : Finset ι) (x : ι) (m : ℕ) (hm : 0 < m) (hx : x ∈ s) :
        ((s.powersetCard m).filter ({x} ⊆ ·)).card = Nat.choose (s.card-1) (m-1) := by
      simpa only [card_singleton] using card_filter_powersetCard_subset {x} s m
        (singleton_subset_iff.mpr hx) (by rw [card_singleton]; exact Nat.succ_le_of_lt hm)
    rw [extensionCandidates, card_product, card_product, card_product,
      anchored _ _ k hk (by simp [col, ha.1]),
      anchored _ _ k hk (by simp [col, ha.2.2.2]),
      anchored _ _ l hl (by simp [row, ha.1]),
      anchored _ _ l hl (by simp [row, ha.2.2.2]),
      hX.2, hX.2, hX.1, hX.1, pow_two, pow_two]
  have sub := extensions_subset_candidates X k l a
  refine ⟨(card_le_card sub).trans_eq hcard, fun hb => ?_⟩
  exact (congrArg Finset.card (Subset.antisymm sub
    (candidates_subset_extensions X k l a ha hb))).trans hcard

omit [DecidableEq ι] in
theorem incidence_marks (X : Board ι) (p : Box ι) (hp : Good X p) :
    ((frames X).filter fun a => through p a) =
      (p.1.1 ×ˢ p.1.2) ×ˢ (p.2.1 ×ˢ p.2.2) := by
  rcases hp with ⟨_, _, _, _, _, _, h₁₁, h₁₂, h₂₁, h₂₂⟩
  ext a
  rw [mem_filter, mem_product, mem_product, mem_product]
  unfold through
  constructor
  · rintro ⟨_, hi, hj, hu, hv⟩
    exact ⟨⟨hi, hj⟩, hu, hv⟩
  · rintro ⟨⟨hi, hj⟩, hu, hv⟩
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hi, hj, hu, hv⟩
    exact ⟨h₁₁ _ hi _ hu, h₁₂ _ hi _ hv, h₂₁ _ hj _ hu, h₂₂ _ hj _ hv⟩

omit [DecidableEq ι] in
theorem marking (X : Board ι) (k l : ℕ) :
    (sized X k l).card * k^2 * l^2 = ∑ a ∈ frames X, (extensions X k l a).card := by
  calc
    _ = ∑ p ∈ sized X k l, ∑ a ∈ frames X, if through p a then 1 else 0 := by
      rw [Nat.mul_assoc]
      symm
      apply sum_const_nat
      intro p hp
      obtain ⟨hb, hk, hl⟩ := mem_filter.mp hp
      have hg : Good X p := (mem_filter.mp hb).2
      rw [sum_boole, Nat.cast_id, incidence_marks X p hg, card_product, card_product,
        card_product, ← hg.2.2.1, ← hg.2.2.2.1, hk, hl, pow_two, pow_two]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [extensions, card_eq_sum_ones, sum_filter]

omit [DecidableEq ι] in
theorem sum_sized (X : Board ι) (d : ℕ) (hX : Regular X d) :
    (boxes X).card = ∑ k ∈ Icc 1 d, ∑ l ∈ Icc 1 d, (sized X k l).card := by
  let size : Box ι → ℕ × ℕ := fun p => (p.1.1.card, p.2.1.card)
  have h : Set.MapsTo size ↑(boxes X) ↑(Icc 1 d ×ˢ Icc 1 d) := by
    intro p hp
    have hg : Good X p := (mem_filter.mp hp).2
    rcases hg with ⟨hA, hB, _, _, _, _, hAB, _⟩
    obtain ⟨i, hi⟩ := hA
    obtain ⟨j, hj⟩ := hB
    have ha : p.1.1 ⊆ col X j := fun u hu => mem_filter.mpr ⟨mem_univ _, hAB u hu j hj⟩
    have hb : p.2.1 ⊆ row X i := fun v hv => mem_filter.mpr ⟨mem_univ _, hAB i hi v hv⟩
    exact mem_product.mpr
      ⟨mem_Icc.mpr ⟨card_pos.mpr ⟨i, hi⟩, (card_le_card ha).trans_eq (hX.2 j)⟩,
       mem_Icc.mpr ⟨card_pos.mpr ⟨j, hj⟩, (card_le_card hb).trans_eq (hX.1 i)⟩⟩
  rw [card_eq_sum_card_fiberwise h, sum_product]
  simp only [size, Prod.mk.injEq, sized]

lemma pascal_nonempty (d : ℕ) :
    (∑ k ∈ Icc 1 d, d.choose k ^ 2) = (2*d).choose d - 1 := by
  have h : insert 0 (Icc 1 d) = range (d+1) := by
    ext i
    simp only [mem_insert, mem_Icc, mem_range]
    omega
  have hh := Nat.sum_range_choose_sq d
  rw [← h, sum_insert (by simp), Nat.choose_zero_right, one_pow] at hh
  omega

lemma pascal_positive {d : ℕ} (hd : 0 < d) :
    0 < (2*d).choose d - 1 := by
  rw [← pascal_nonempty]
  exact sum_pos (fun k hk => pow_pos (Nat.choose_pos (mem_Icc.mp hk).2) _)
    ⟨d, mem_Icc.mpr ⟨hd, le_rfl⟩⟩

lemma mark_factor {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    d * (d-1).choose (k-1) = d.choose k * k := by
  simpa only [Nat.sub_add_cancel hd, Nat.sub_add_cancel hk] using
    Nat.add_one_mul_choose_eq (d-1) (k-1)


end BallsMove

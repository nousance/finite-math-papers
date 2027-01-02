module

public import Review.BallsConcentrateProof.Center

@[expose] public section

/-! # Tables whose errors form a rectangle -/

noncomputable section
namespace BallsConc
open Finset BallsRect
open scoped Classical

variable {n : ℕ}

/-- Two different sign products differ in at least n cells. -/
lemma far {a b : Fin n → Bool} (h : ∃ i k, a i ≠ b k) : n ≤ #{c : Fin n × Fin n | a c.1 ≠ b c.2} := by
  by_cases h1 : ∀ i i', a i = a i'
  · obtain ⟨i, k, hik⟩ := h
    calc n = #(univ.image fun i' : Fin n => (i', k)) := by
          rw [card_image_of_injective _ (fun x y h => by simpa using h), card_univ, Fintype.card_fin]
      _ ≤ _ := card_le_card fun c hc => by
          obtain ⟨i', -, rfl⟩ := mem_image.mp hc
          exact mem_filter.mpr ⟨mem_univ _, by rw [h1 i' i]; exact hik⟩
  · push Not at h1
    obtain ⟨i, i', hi⟩ := h1
    have ch : ∀ k, ∃ j, a j ≠ b k := fun k => by
      by_cases h : a i = b k
      · exact ⟨i', fun h' => hi (h.trans h'.symm)⟩
      · exact ⟨i, h⟩
    choose j hj using ch
    calc n = #(univ.image fun k : Fin n => (j k, k)) := by
          rw [card_image_of_injective _ (fun x y h => (Prod.mk.injEq _ _ _ _ ▸ h).2), card_univ,
            Fintype.card_fin]
      _ ≤ _ := card_le_card fun c hc => by
          obtain ⟨k, -, rfl⟩ := mem_image.mp hc
          exact mem_filter.mpr ⟨mem_univ _, hj k⟩

/-- Signs with fewer than n/2 errors are the best and determine the errors. -/
lemma unique_errs {X : Fin n → Fin n → Bool} {s t : Fin n → Bool} (h : 2 * #(errs X s t) < n)
    (s' t' : Fin n → Bool) : errs X s' t' = errs X s t ∨ #(errs X s t) < #(errs X s' t') := by
  by_cases hd : ∃ i k, xor (s i) (s' i) ≠ xor (t k) (t' k)
  · right
    have f := far hd
    have : #{c : Fin n × Fin n | xor (s c.1) (s' c.1) ≠ xor (t c.2) (t' c.2)} ≤
        #(errs X s t) + #(errs X s' t') := by
      refine (card_le_card fun c hc => ?_).trans (card_union_le _ _)
      have hc := (mem_filter.mp hc).2
      obtain ⟨i, k⟩ := c
      rw [mem_union, mem_errs, mem_errs]
      revert hc
      simp only
      cases X i k <;> cases s i <;> cases s' i <;> cases t k <;> cases t' k <;> simp
    omega
  · left
    push Not at hd
    ext ⟨i, k⟩
    rw [mem_errs, mem_errs]
    have := hd i k
    revert this
    cases X i k <;> cases s i <;> cases s' i <;> cases t k <;> cases t' k <;> simp

def blocks (h : ℕ) (i j : Fin (2 * h)) : Bool := decide ((i : ℕ) < h ↔ (j : ℕ) < h)

def switched (h : ℕ) (I J : Finset (Fin (2 * h))) (i j : Fin (2 * h)) : Bool :=
  if i ∈ I ∧ j ∈ J then !blocks h i j else blocks h i j

def Half (h k : ℕ) (S : Finset (Fin (2 * h))) : Prop :=
  #{i ∈ S | i.val < h} = k ∧ #{i ∈ S | ¬ i.val < h} = k

lemma half_card {h k : ℕ} {S : Finset (Fin (2 * h))} (hS : Half h k S) : #S = 2 * k := by
  rw [← card_filter_add_card_filter_not (s := S) (fun i => i.val < h), hS.1, hS.2]; ring

lemma block_errs (h : ℕ) (I J : Finset (Fin (2 * h))) :
    errs (switched h I J) (fun i => decide (i.val < h)) (fun j => !decide (j.val < h)) = I ×ˢ J := by
  ext ⟨i, j⟩
  rw [mem_errs, mem_product]
  unfold switched blocks
  by_cases h1 : i ∈ I <;> by_cases h2 : j ∈ J <;> by_cases h3 : i.val < h <;>
    by_cases h4 : j.val < h <;> simp [h1, h2, h3, h4]

theorem switched_errs {h k : ℕ} (hk : 8 * k < 2 * h) {I J : Finset (Fin (2 * h))} (hI : Half h k I)
    (hJ : Half h 1 J) {s t : Fin (2 * h) → Bool} (hb : Best (switched h I J) s t) :
    errs (switched h I J) s t = I ×ˢ J := by
  have e := block_errs h I J
  have c : #(I ×ˢ J) = 4 * k := by rw [card_product, half_card hI, half_card hJ]; ring
  have u := unique_errs (X := switched h I J) (s := fun i => decide (i.val < h))
    (t := fun j => !decide (j.val < h)) (by rw [e, c]; omega) s t
  rw [e] at u
  refine u.resolve_right fun hlt => ?_
  have := hb (fun i => decide (i.val < h)) (fun j => !decide (j.val < h))
  rw [e] at this; omega

/-- Number the lines so that the lines of one sign come first. -/
lemma number {h : ℕ} {s : Fin (2 * h) → Bool} (hs : 2 * #{i | s i = true} = 2 * h) (b : Bool) :
    ∃ e : Equiv.Perm (Fin (2 * h)), ∀ i, (e i).val < h ↔ s i = b := by
  have a := split_card s (univ : Finset (Fin (2 * h))) true
  rw [card_univ, Fintype.card_fin] at a
  simp only [Bool.not_true] at a
  have c1 : Fintype.card {i // s i = b} = h := by
    rw [Fintype.card_subtype]
    cases b
    · omega
    · omega
  have c2 : Fintype.card {i : Fin (2 * h) // i.val < h} = h := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt]; omega
  let e₀ : {i // s i = b} ≃ {i : Fin (2 * h) // i.val < h} := Fintype.equivOfCardEq (c1.trans c2.symm)
  refine ⟨e₀.extendSubtype, fun i => ?_⟩
  by_cases hi : s i = b
  · exact ⟨fun _ => hi, fun _ => e₀.extendSubtype_mem i hi⟩
  · exact ⟨fun h' => absurd h' (e₀.extendSubtype_not_mem i hi), fun h' => absurd h' hi⟩

/-- With unbalanced column signs every row has an error. -/
lemma all_rows {X : Fin n → Fin n → Bool} {s t : Fin n → Bool} (h : HalfFull X)
    (ht : 2 * #{k | t k = true} ≠ n) (i : Fin n) : ∃ k, (i, k) ∈ errs X s t := by
  by_contra hne
  push Not at hne
  simp only [mem_errs, not_not] at hne
  have hi := h.1 i
  simp_rw [hne] at hi
  refine ht ?_
  cases hs : s i <;> rw [hs] at hi
  · simpa using hi
  · have a3 := split_card (fun k => t k) (univ : Finset (Fin n)) true
    rw [card_univ, Fintype.card_fin] at a3
    simp only [Bool.not_true, Bool.true_xor, Bool.not_eq_true'] at a3 hi
    omega

/-- Balanced signs: the table in standard order. -/
lemma standard {h : ℕ} {X : Fin (2 * h) → Fin (2 * h) → Bool} {s t : Fin (2 * h) → Bool}
    (hs : 2 * #{i | s i = true} = 2 * h) (ht : 2 * #{i | t i = true} = 2 * h)
    {I J : Finset (Fin (2 * h))} (hH : errs X s t = I ×ˢ J) :
    ∃ e f : Equiv.Perm (Fin (2 * h)), (∀ i, (e i).val < h ↔ s i = true) ∧
      (∀ i, (f i).val < h ↔ t i = false) ∧
      ∀ i j, X i j = switched h (I.image e) (J.image f) (e i) (f j) := by
  obtain ⟨e, he⟩ := number hs true
  obtain ⟨f, hf⟩ := number ht false
  refine ⟨e, f, he, hf, fun i j => ?_⟩
  have m := (Finset.ext_iff.mp hH) (i, j)
  rw [mem_errs, mem_product] at m
  have m1 : e i ∈ I.image e ↔ i ∈ I := by simp
  have m2 : f j ∈ J.image f ↔ j ∈ J := by simp
  have m3 := and_congr m1 m2
  have hb : blocks h (e i) (f j) = decide (s i = true ↔ t j = false) := by
    unfold blocks; simp only [he, hf]
  unfold switched
  rw [hb]
  simp only at m
  by_cases c : i ∈ I ∧ j ∈ J
  · rw [if_pos (m3.mpr c)]
    have := m.mpr c
    revert this
    cases X i j <;> cases s i <;> cases t j <;> simp
  · rw [if_neg (mt m3.mp c)]
    have := mt m.mp c
    revert this
    cases X i j <;> cases s i <;> cases t j <;> simp

/-- No errors. -/
theorem no_errs {h : ℕ} {X : Fin (2 * h) → Fin (2 * h) → Bool} (hX : HalfFull X)
    {s t : Fin (2 * h) → Bool} (hH : errs X s t = ∅) :
    ∃ e f : Equiv.Perm (Fin (2 * h)), ∀ i j, X i j = blocks h (e i) (f j) := by
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · exact ⟨1, 1, fun i => i.elim0⟩
  have ht : 2 * #{k | t k = true} = 2 * h := by
    by_contra hn
    obtain ⟨k, hk⟩ := all_rows (s := s) hX hn ⟨0, by omega⟩
    rw [hH] at hk; simp at hk
  have hs : 2 * #{k | s k = true} = 2 * h := by
    by_contra hn
    obtain ⟨k, hk⟩ := all_rows (s := t) (half_tr hX) hn ⟨0, by omega⟩
    rw [← tr_errs, hH] at hk; simp [tr] at hk
  obtain ⟨e, f, -, -, he⟩ := standard hs ht (I := ∅) (J := ∅) (by rw [hH]; rfl)
  exact ⟨e, f, fun i j => by rw [he i j]; simp [switched]⟩

/-- A rectangle of errors. -/
theorem rect_errs {h j : ℕ} (hj : 1 ≤ j) (hjh : j < 2 * h) (h2 : 2 ≤ h)
    {X : Fin (2 * h) → Fin (2 * h) → Bool} (hX : HalfFull X) {s t : Fin (2 * h) → Bool}
    (hR : IsRect j (errs X s t)) :
    ∃ (k : ℕ) (I J : Finset (Fin (2 * h))) (e f : Equiv.Perm (Fin (2 * h))), j = 2 * k ∧
      Half h k I ∧ Half h 1 J ∧ ∀ i l, X i l = switched h I J (e i) (f l) := by
  obtain ⟨I, w, w', hI, hw, hH⟩ := hR
  have ht : 2 * #{k | t k = true} = 2 * h := by
    by_contra hn
    have : (univ : Finset (Fin (2 * h))) ⊆ I := fun i _ => by
      obtain ⟨k, hk⟩ := all_rows (s := s) hX hn i
      rw [hH] at hk; exact (mem_product.mp hk).1
    have := card_le_card this
    rw [card_univ, Fintype.card_fin] at this; omega
  have hs : 2 * #{k | s k = true} = 2 * h := by
    by_contra hn
    have : (univ : Finset (Fin (2 * h))) ⊆ {w, w'} := fun i _ => by
      obtain ⟨k, hk⟩ := all_rows (s := t) (half_tr hX) hn i
      rw [← tr_errs, mem_tr, hH] at hk; exact (mem_product.mp hk).2
    have := (card_le_card this).trans (card_le_two)
    rw [card_univ, Fintype.card_fin] at this; omega
  have hB := balanced_errs hX hs ht
  obtain ⟨e, f, he, hf, hE⟩ := standard hs ht hH
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (show 0 < #I by omega)
  have cI : #{i ∈ I | s i = true} = #{i ∈ I | s i = false} := by
    have := hB.2 w
    simp only [hH, mem_product, mem_insert, true_or, and_true] at this
    convert this using 2 <;> (ext i; simp)
  have tw : t w ≠ t w' := by
    intro htw
    have := (side_of (E := fun i k => (i, k) ∈ errs X s t) (fun i => by convert hB.1 i)).one
      (i := i₀) (k := w) (by rw [hH]; simp [hi₀])
    obtain ⟨k', h1, h3⟩ := this
    rw [hH, mem_product] at h1
    have := h1.2
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    exacts [h3 rfl, h3 htw.symm]
  have sI := split_card s I true
  simp only [Bool.not_true] at sI
  refine ⟨#{i ∈ I | s i = true}, I.image e, ({w, w'} : Finset _).image f, e, f, by omega, ?_, ?_, hE⟩
  · constructor
    · rw [filter_image, card_image_of_injective _ e.injective]
      simp only [he]
    · rw [filter_image, card_image_of_injective _ e.injective]
      simp only [he, Bool.not_eq_true]; exact cI.symm
  · unfold Half
    rw [filter_image, filter_image, card_image_of_injective _ f.injective,
      card_image_of_injective _ f.injective]
    simp only [hf, filter_insert, filter_singleton]
    cases h1 : t w <;> cases h3 : t w' <;> simp [h1, h3] at tw ⊢

end BallsConc

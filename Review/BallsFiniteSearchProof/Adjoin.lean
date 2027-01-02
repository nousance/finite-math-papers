module

public import Review.BallsMoveProof.Move
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # One more full block -/

noncomputable section
namespace BallsFin
open Finset BallsMove
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {d : ℕ}

/-- Nonempty all-one rectangles. -/
def rects (Y : Board κ) : Finset (Finset κ × Finset κ) :=
  univ.filter fun p => p.1.Nonempty ∧ p.2.Nonempty ∧ ∀ i ∈ p.1, ∀ j ∈ p.2, Y i j = true

/-- All-one rectangles weighted by the rectangles of the same shape in a full block. -/
def F (Y : Board κ) (d : ℕ) : ℕ := ∑ p ∈ rects Y, d.choose #p.1 * d.choose #p.2

/-- A full block beside Y. -/
def adj (d : ℕ) (Y : Board κ) : Board (Fin d ⊕ κ)
  | .inl _, .inl _ => true
  | .inr i, .inr j => Y i j
  | _, _ => false

abbrev L (S : Finset (Fin d)) : Finset (Fin d ⊕ κ) := S.map .inl
abbrev R (S : Finset κ) : Finset (Fin d ⊕ κ) := S.map .inr

lemma L_inj {S T : Finset (Fin d)} : (L S : Finset (Fin d ⊕ κ)) = L T ↔ S = T := map_inj
lemma R_inj {S T : Finset κ} : (R S : Finset (Fin d ⊕ κ)) = R T ↔ S = T := map_inj

lemma all_L (S : Finset (Fin d ⊕ κ)) (h : ∀ x ∈ S, ∃ a, x = Sum.inl a) : ∃ T, S = L T := by
  refine ⟨S.toLeft, ?_⟩
  ext x
  rcases x with a | b
  · simp
  · simp only [L, mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false,
      iff_false]
    intro hb; obtain ⟨a, ha⟩ := h _ hb; simp at ha

lemma all_R (S : Finset (Fin d ⊕ κ)) (h : ∀ x ∈ S, ∃ a, x = Sum.inr a) : ∃ T, S = R T := by
  refine ⟨S.toRight, ?_⟩
  ext x
  rcases x with a | b
  · simp only [R, mem_map, Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false,
      iff_false]
    intro hb; obtain ⟨a, ha⟩ := h _ hb; simp at ha
  · simp

abbrev Shape (d : ℕ) (κ : Type) := (Finset κ × Finset κ) × (Finset (Fin d) × Finset (Fin d))

def pairs (d : ℕ) (Y : Board κ) : Finset (Shape d κ) :=
  univ.filter fun x => x.1 ∈ rects Y ∧ #x.1.1 = #x.2.1 ∧ #x.1.2 = #x.2.2

lemma pairs_card (Y : Board κ) : #(pairs d Y) = F Y d := by
  have : pairs d Y = (rects Y).biUnion fun q =>
      ({q} : Finset _) ×ˢ (powersetCard #q.1 univ ×ˢ powersetCard #q.2 univ) := by
    ext ⟨q, A, C⟩
    simp only [pairs, mem_filter, mem_univ, true_and, mem_biUnion, mem_product, mem_singleton,
      mem_powersetCard, subset_univ]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨q, h1, rfl, h2.symm, h3.symm⟩
    · rintro ⟨q', h1, rfl, h2, h3⟩; exact ⟨h1, h2.symm, h3.symm⟩
  rw [this, card_biUnion]
  · refine sum_congr rfl fun q _ => ?_
    rw [card_product, card_product, card_singleton, one_mul, card_powersetCard, card_powersetCard,
      card_univ, Fintype.card_fin]
  · intro q _ q' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p h1 h2
    exact hne ((mem_singleton.mp (mem_product.mp h1).1).symm.trans
      (mem_singleton.mp (mem_product.mp h2).1))

def m1 (p : Box κ) : Box (Fin d ⊕ κ) := ((R p.1.1, R p.1.2), (R p.2.1, R p.2.2))
def m2 (x : Shape d κ) : Box (Fin d ⊕ κ) := ((L x.2.1, R x.1.1), (L x.2.2, R x.1.2))
def m3 (x : Shape d κ) : Box (Fin d ⊕ κ) := ((R x.1.1, L x.2.1), (R x.1.2, L x.2.2))

lemma m1_inj : Function.Injective (m1 (κ := κ) (d := d)) := by
  rintro ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ h
  simp only [m1, Prod.mk.injEq, R_inj] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h; rfl
lemma m2_inj : Function.Injective (m2 (κ := κ) (d := d)) := by
  rintro ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ h
  simp only [m2, Prod.mk.injEq, R_inj, L_inj] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h; rfl
lemma m3_inj : Function.Injective (m3 (κ := κ) (d := d)) := by
  rintro ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ h
  simp only [m3, Prod.mk.injEq, R_inj, L_inj] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h; rfl

lemma dLR (S : Finset (Fin d)) (T : Finset κ) : Disjoint (L S : Finset (Fin d ⊕ κ)) (R T) := by
  rw [disjoint_left]; intro x h1 h2
  simp only [L, R, mem_map] at h1 h2
  obtain ⟨a, -, rfl⟩ := h1; obtain ⟨b, -, h⟩ := h2; simp at h

lemma m1_good (Y : Board κ) (p : Box κ) : Good (adj d Y) (m1 p) ↔ Good Y p := by
  simp [Good, m1, adj]

lemma m2_good (Y : Board κ) (x : Shape d κ) : Good (adj d Y) (m2 x) ↔ x ∈ pairs d Y := by
  obtain ⟨⟨B, D⟩, A, C⟩ := x
  simp only [Good, m2, pairs, rects, mem_filter, mem_univ, true_and, map_nonempty, card_map, dLR,
    mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply, adj, implies_true, and_true]
  constructor
  · rintro ⟨h1, h2, h3, h4, h⟩
    refine ⟨⟨?_, ?_, h⟩, h3.symm, h4.symm⟩
    · rw [← card_pos, ← h3, card_pos]; exact h1
    · rw [← card_pos, ← h4, card_pos]; exact h2
  · rintro ⟨⟨h1, h2, h⟩, h3, h4⟩
    refine ⟨?_, ?_, h3.symm, h4.symm, h⟩
    · rw [← card_pos, ← h3, card_pos]; exact h1
    · rw [← card_pos, ← h4, card_pos]; exact h2

lemma m3_good (Y : Board κ) (x : Shape d κ) : Good (adj d Y) (m3 x) ↔ x ∈ pairs d Y := by
  rw [← m2_good]
  constructor
  · exact fun h => doubleFlip_good h
  · exact fun h => doubleFlip_good h

/-- Rectangles of ones stay in one component. -/
lemma rect_side (Y : Board κ) {S T : Finset (Fin d ⊕ κ)} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : ∀ i ∈ S, ∀ j ∈ T, adj d Y i j = true) :
    (∃ A C, S = L A ∧ T = L C) ∨ ∃ A C, S = R A ∧ T = R C := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  rcases a with a | a <;> rcases b with b | b
  · left
    obtain ⟨A, rfl⟩ := all_L S fun x hx => by
      rcases x with x | x
      · exact ⟨x, rfl⟩
      · have := h _ hx _ hb; simp [adj] at this
    obtain ⟨C, rfl⟩ := all_L T fun x hx => by
      rcases x with x | x
      · exact ⟨x, rfl⟩
      · have := h _ ha _ hx; simp [adj] at this
    exact ⟨A, C, rfl, rfl⟩
  · have := h _ ha _ hb; simp [adj] at this
  · have := h _ ha _ hb; simp [adj] at this
  · right
    obtain ⟨A, rfl⟩ := all_R S fun x hx => by
      rcases x with x | x
      · have := h _ hx _ hb; simp [adj] at this
      · exact ⟨x, rfl⟩
    obtain ⟨C, rfl⟩ := all_R T fun x hx => by
      rcases x with x | x
      · have := h _ ha _ hx; simp [adj] at this
      · exact ⟨x, rfl⟩
    exact ⟨A, C, rfl, rfl⟩

lemma boxes_adj (Y : Board κ) : boxes (adj d Y) =
    (boxes Y).map ⟨m1, m1_inj⟩ ∪ ((pairs d Y).map ⟨m2, m2_inj⟩ ∪ (pairs d Y).map ⟨m3, m3_inj⟩) := by
  ext p
  simp only [boxes, mem_filter, mem_univ, true_and, mem_union, mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro h
    obtain ⟨⟨A, B⟩, C, D⟩ := p
    have h' := doubleFlip_good h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := id h
    obtain ⟨h1', h2', -⟩ := h'
    simp only [doubleFlip] at *
    rcases rect_side Y h1 h2 h7 with ⟨A', C', rfl, rfl⟩ | ⟨A', C', rfl, rfl⟩ <;>
      rcases rect_side Y h1' h2' h10 with ⟨B', D', rfl, rfl⟩ | ⟨B', D', rfl, rfl⟩
    · exfalso
      obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2'
      have := h8 a ha b hb
      simp only [L, mem_map] at ha hb
      obtain ⟨a, -, rfl⟩ := ha; obtain ⟨b, -, rfl⟩ := hb
      simp [adj] at this
    · exact Or.inr (Or.inl ⟨((B', D'), (A', C')), (m2_good Y _).mp h, rfl⟩)
    · exact Or.inr (Or.inr ⟨((A', C'), (B', D')), (m3_good Y _).mp h, rfl⟩)
    · exact Or.inl ⟨((A', B'), (C', D')), (m1_good Y _).mp h, rfl⟩
  · rintro (⟨q, h, rfl⟩ | ⟨q, h, rfl⟩ | ⟨q, h, rfl⟩)
    · exact (m1_good Y q).mpr h
    · exact (m2_good Y q).mpr h
    · exact (m3_good Y q).mpr h

lemma LR_ne {S : Finset (Fin d)} {T : Finset κ} (h : T.Nonempty) :
    (L S : Finset (Fin d ⊕ κ)) ≠ R T := by
  intro e
  obtain ⟨b, hb⟩ := h
  have : (Sum.inr b : Fin d ⊕ κ) ∈ L S := by rw [e]; exact mem_map_of_mem _ hb
  simp [L] at this

theorem boxes_card (Y : Board κ) : #(boxes (adj d Y)) = #(boxes Y) + 2 * F Y d := by
  have ne (x : Shape d κ) (hx : x ∈ pairs d Y) : x.1.1.Nonempty :=
    (mem_filter.mp (mem_filter.mp hx).2.1).2.1
  rw [boxes_adj, card_union_of_disjoint, card_union_of_disjoint, card_map, card_map, card_map,
    pairs_card, two_mul]
  · rw [disjoint_left]
    intro p h1 h2
    simp only [mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨x, hx, rfl⟩ := h1
    obtain ⟨y, hy, h⟩ := h2
    exact LR_ne (ne y hy) (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1.symm
  · rw [disjoint_left]
    intro p h1 h2
    simp only [mem_map, mem_union, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨x, hx, rfl⟩ := h1
    have g : Good Y x := (mem_filter.mp hx).2
    rcases h2 with ⟨y, hy, h⟩ | ⟨y, hy, h⟩
    · exact LR_ne g.1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1
    · refine LR_ne ?_ (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2
      rw [← card_pos, ← g.2.2.1, card_pos]; exact g.1

def eR (d : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] : Finset κ × Finset κ ↪ Finset (Fin d ⊕ κ) × Finset (Fin d ⊕ κ) :=
  ⟨fun p => (R p.1, R p.2), fun p q h => by
    obtain ⟨_, _⟩ := p; obtain ⟨_, _⟩ := q
    simp only [Prod.mk.injEq, R_inj] at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩
def eL (d : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    Finset (Fin d) × Finset (Fin d) ↪ Finset (Fin d ⊕ κ) × Finset (Fin d ⊕ κ) :=
  ⟨fun p => (L p.1, L p.2), fun p q h => by
    obtain ⟨_, _⟩ := p; obtain ⟨_, _⟩ := q
    simp only [Prod.mk.injEq, L_inj] at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩
lemma eR_a (p : Finset κ × Finset κ) : eR d κ p = (R p.1, R p.2) := rfl
lemma eL_a (p : Finset (Fin d) × Finset (Fin d)) : eL d κ p = (L p.1, L p.2) := rfl

/-- Rectangles of the larger table. -/
theorem F_adj (Y : Board κ) : F (adj d Y) d = F Y d + ((2 * d).choose d - 1) ^ 2 := by
  have e : rects (adj d Y) = (rects Y).map (eR d κ) ∪
      ((univ.filter fun A : Finset (Fin d) => A.Nonempty) ×ˢ
        (univ.filter fun A : Finset (Fin d) => A.Nonempty)).map (eL d κ) := by
    ext ⟨S, T⟩
    simp only [rects, mem_filter, mem_univ, true_and, mem_union, mem_map, mem_product, eR_a, eL_a]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases rect_side Y h1 h2 h3 with ⟨A, C, rfl, rfl⟩ | ⟨A, C, rfl, rfl⟩
      · exact Or.inr ⟨(A, C), ⟨map_nonempty.mp h1, map_nonempty.mp h2⟩, rfl⟩
      · refine Or.inl ⟨(A, C), ⟨map_nonempty.mp h1, map_nonempty.mp h2, fun i hi j hj => ?_⟩, rfl⟩
        exact h3 _ (mem_map_of_mem _ hi) _ (mem_map_of_mem _ hj)
    · rintro (⟨⟨A, C⟩, ⟨h1, h2, h3⟩, h⟩ | ⟨⟨A, C⟩, ⟨h1, h2⟩, h⟩) <;>
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      · exact ⟨h1.map, h2.map, by simpa [adj] using h3⟩
      · exact ⟨h1.map, h2.map, by simp [adj]⟩
  have s : ∑ A ∈ univ.filter (fun A : Finset (Fin d) => A.Nonempty), d.choose #A =
      (2 * d).choose d - 1 := by
    have h1 := sum_powerset_apply_card (fun k => d.choose k) (x := (univ : Finset (Fin d)))
    rw [card_univ, Fintype.card_fin, powerset_univ] at h1
    have h2 : ∑ A : Finset (Fin d), d.choose #A = (2 * d).choose d := by
      rw [h1, ← Nat.sum_range_choose_sq d]
      exact sum_congr rfl fun k _ => by rw [smul_eq_mul, sq]
    have h3 : (univ : Finset (Finset (Fin d))) =
        insert ∅ (univ.filter fun A : Finset (Fin d) => A.Nonempty) := by
      ext A; simp [eq_empty_or_nonempty]
    rw [h3, sum_insert (by simp)] at h2
    simp at h2; omega
  unfold F
  rw [e, sum_union, sum_map, sum_map, sum_product, sq]
  · congr 1
    · simp only [eR_a, card_map]
    · simp only [eL_a, card_map]
      simp_rw [← mul_sum, ← sum_mul, s]
  · rw [disjoint_left]
    intro p h1 h2
    simp only [mem_map, eR_a, eL_a] at h1 h2
    obtain ⟨x, hx, rfl⟩ := h1
    obtain ⟨y, hy, h⟩ := h2
    exact LR_ne (mem_filter.mp hx).2.1 (Prod.ext_iff.mp h).1

lemma changes_adj_aux (Y : Board κ) (hY : Regular Y d) (hZ : Regular (adj d Y) d) :
    #(changes (adj d Y) d) = #(changes Y d) + F Y d := by
  have h := boxes_card (d := d) Y
  rw [double_count _ d (update_mem _ d hZ) (represents _ d hZ),
    double_count _ d (update_mem _ d hY) (represents _ d hY)] at h
  omega

lemma mem_row {X : Board κ} {i j : κ} : j ∈ row X i ↔ X i j = true := by simp [row]
lemma mem_col {X : Board κ} {i j : κ} : i ∈ col X j ↔ X i j = true := by simp [col]

lemma adj_row (Y : Board κ) : (∀ i, row (adj d Y) (.inl i) = L univ) ∧
    ∀ i, row (adj d Y) (.inr i) = R (row Y i) := by
  constructor <;> intro i <;> ext (x | x) <;> simp [mem_row, adj]

lemma adj_col (Y : Board κ) : (∀ i, col (adj d Y) (.inl i) = L univ) ∧
    ∀ i, col (adj d Y) (.inr i) = R (col Y i) := by
  constructor <;> intro i <;> ext (x | x) <;> simp [mem_col, adj]

lemma adj_regular {Y : Board κ} : Regular (adj d Y) d ↔ Regular Y d := by
  unfold Regular
  simp [adj_row, adj_col]

theorem changes_adj {Y : Board κ} (hY : Regular Y d) :
    #(changes (adj d Y) d) = #(changes Y d) + F Y d :=
  changes_adj_aux Y hY (adj_regular.mpr hY)

end BallsFin

module

public import Review.CliqueTopologyProof.Basic
public import Review.CliqueCountProof.CliqueWidth

@[expose] public section

/-! # A largest antichain and the points outside it

The antichains of an order are the cliques of its incomparability graph. For a largest antichain `C`,
the core, every other point is above some points of `C` or below some, and not both. -/

noncomputable section
namespace CliqueTopology

open Finset CliqueCounts
open scoped Classical

/-! ## Any graph with a largest clique -/

section Graph
variable {V : Type*} {G : SimpleGraph V} {C S S' : Finset V} {p : V}

lemma common_empty : common G C ∅ = C := by ext; simp

lemma common_union : common G C (S ∪ S') = common G C S ∩ common G C S' := by
  ext x; simp only [mem_common, mem_union, mem_inter]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨⟨h, fun y hy => h' y (.inl hy)⟩, h, fun y hy => h' y (.inr hy)⟩
  · rintro ⟨⟨h, h1⟩, -, h2⟩; exact ⟨h, fun y hy => hy.elim (h1 y) (h2 y)⟩

lemma common_sub : common G C S ⊆ C := fun _ h => (mem_common.mp h).1

lemma common_card : #(common G C S) ≤ #C := card_le_card common_sub

/-- What two sets see together is almost all that one sees, if the other sees almost the whole core. -/
lemma common_two : #(common G C S) + #(common G C S') ≤ #(common G C (S ∪ S')) + #C := by
  rw [common_union, ← card_inter_add_card_union]
  exact Nat.add_le_add_left (card_le_card (union_subset common_sub common_sub)) _

/-- Each point outside takes away at most what it misses. -/
lemma common_many {q : ℕ} (hq : ∀ p ∈ S, #C ≤ #(common G C {p}) + q) :
    #C ≤ #(common G C S) + #S * q := by
  induction S using Finset.induction_on with
  | empty => simp [common_empty]
  | insert p S hp ih =>
    have h1 := ih fun x hx => hq x (mem_insert_of_mem hx)
    have h2 := hq p (mem_insert_self p S)
    have h3 := common_two (G := G) (C := C) (S := {p}) (S' := S)
    rw [← insert_eq] at h3
    rw [card_insert_of_notMem hp, add_mul]
    omega

variable [Fintype V]

lemma empty_outside : ∅ ∈ outside G C := by simp

lemma single_outside (hp : p ∉ C) : {p} ∈ outside G C := by simp [hp]

lemma sub_outside (h : S ∈ outside G C) (h' : S' ⊆ S) : S' ∈ outside G C := by
  rw [mem_outside] at h ⊢
  exact ⟨h.1.subset (coe_subset.mpr h'), h.2.mono_left h'⟩

lemma pow_core (hc : G.IsClique (C : Set V)) : 2^#C ≤ #(cliques G) := by
  rw [core_sum hc]
  have h := single_le_sum (f := fun S => 2^#(common G C S)) (fun _ _ => Nat.zero_le _)
    (empty_outside (G := G) (C := C))
  simpa only [common_empty] using h

/-- A largest clique exists. -/
lemma largest (G : SimpleGraph V) : ∃ C : Finset V, G.IsClique (C : Set V) ∧ ∀ T ∈ cliques G, #T ≤ #C := by
  obtain ⟨C, hC, h⟩ := exists_max_image (cliques G) card ⟨∅, by simp⟩
  exact ⟨C, mem_cliques.mp hC, h⟩

/-- Only cliques with points in `W₀`: they give at most `2^|C| (3/2)^|W₀|`. -/
lemma part_bound {W₀ : Finset V} (hc : G.IsClique (C : Set V)) (mx : ∀ T ∈ cliques G, #T ≤ #C) :
    (∑ S ∈ outside G C with S ⊆ W₀, 2^#(common G C S)) * 2^#W₀ ≤ 2^#C * 3^#W₀ := by
  have aux (X : Finset V) : (∑ S ∈ X.powerset, 2 ^ #(X \ S)) = (3:ℕ)^#X := by
    simpa using (prod_add (fun _ : V => (1:ℕ)) (fun _ => 2) X).symm
  rw [sum_mul, ← aux, mul_sum]
  refine le_trans (b := ∑ S ∈ outside G C with S ⊆ W₀, 2^#C * 2^#(W₀ \ S)) ?_ ?_
  · refine sum_le_sum fun S hs => ?_
    obtain ⟨hs, hs'⟩ := mem_filter.mp hs
    rw [← pow_add, ← pow_add, card_sdiff_of_subset hs']
    have := common_max hc mx hs
    have := card_le_card hs'
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact sum_le_sum_of_subset fun _ hs => mem_powerset.mpr (mem_filter.mp hs).2

end Graph

/-! ## Orders -/

section Order
variable {α : Type*} [PartialOrder α] {C S : Finset α} {p q c : α}

/-- The incomparability graph of an order. -/
def inc (α : Type*) [PartialOrder α] : SimpleGraph α where
  Adj a b := ¬a ≤ b ∧ ¬b ≤ a
  symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun _ h => h.1 le_rfl⟩

lemma inc_adj : (inc α).Adj p q ↔ ¬p ≤ q ∧ ¬q ≤ p := Iff.rfl

lemma inc_clique {S : Set α} : (inc α).IsClique S ↔ IsAntichain (· ≤ ·) S :=
  ⟨fun h _ ha _ hb hab => (h ha hb hab).1, fun h _ ha _ hb hab => ⟨h ha hb hab, h hb ha hab.symm⟩⟩

theorem inc_count {n : ℕ} (P : PartialOrder (Fin n)) :
    antichainCount P = #(cliques (@inc (Fin n) P)) := (clique_eq_antichain P).symm

/-- The core points that are comparable to a point outside the core. -/
def near (C : Finset α) (p : α) : Finset α := C.filter fun c => c < p ∨ p < c

/-- The point is above some point of the core. -/
def up (C : Finset α) (p : α) : Prop := ∃ c ∈ C, c < p

lemma mem_near : c ∈ near C p ↔ c ∈ C ∧ (c < p ∨ p < c) := by simp [near]

/-- An upper point is above all core points that are comparable to it. -/
lemma up_all (hC : IsAntichain (· ≤ ·) (C : Set α)) (h : up C p) (hc : c ∈ near C p) : c < p := by
  obtain ⟨c', hc', h⟩ := h
  obtain ⟨hc, h1 | h1⟩ := mem_near.mp hc
  · exact h1
  · exact absurd (h.trans h1).le (hC hc' hc (h.trans h1).ne)

/-- A lower point is below all core points that are comparable to it. -/
lemma low_all (h : ¬up C p) (hc : c ∈ near C p) : p < c := by
  obtain ⟨hc, h1 | h1⟩ := mem_near.mp hc
  · exact absurd ⟨c, hc, h1⟩ h
  · exact h1

/-- The first rule. -/
lemma rule_above (hC : IsAntichain (· ≤ ·) (C : Set α)) (h : p < q) (hp : up C p) :
    up C q ∧ near C p ⊆ near C q := by
  refine ⟨?_, fun c hc => ?_⟩
  · obtain ⟨c, hc, h'⟩ := hp
    exact ⟨c, hc, h'.trans h⟩
  · exact mem_near.mpr ⟨(mem_near.mp hc).1, .inl ((up_all hC hp hc).trans h)⟩

/-- The second rule. -/
lemma rule_below (h : p < q) (hq : ¬up C q) : ¬up C p ∧ near C q ⊆ near C p := by
  refine ⟨fun ⟨c, hc, h'⟩ => hq ⟨c, hc, h'.trans h⟩, fun c hc => ?_⟩
  exact mem_near.mpr ⟨(mem_near.mp hc).1, .inr (h.trans (low_all hq hc))⟩

/-- The third rule. -/
lemma rule_across (hC : IsAntichain (· ≤ ·) (C : Set α)) (hp : ¬up C p) (hq : up C q)
    (h : (near C p ∩ near C q).Nonempty) : p < q := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨h1, h2⟩ := mem_inter.mp hc
  exact (low_all hp h1).trans (up_all hC hq h2)

/-- The core points that a set outside sees are those that are not comparable to its points. -/
lemma common_eq (hS : Disjoint S C) : common (inc α) C S = C \ S.biUnion (near C) := by
  ext c
  simp only [mem_common, mem_sdiff, mem_biUnion, mem_near, not_exists, not_and, inc_adj]
  refine and_congr_right fun hc => forall₂_congr fun p hp => ?_
  have hne : c ≠ p := fun h => disjoint_left.mp hS hp (h ▸ hc)
  constructor
  · rintro ⟨h1, h2⟩ - (h | h)
    exacts [h1 h.le, h2 h.le]
  · intro h
    exact ⟨fun h1 => h hc (.inl (lt_of_le_of_ne h1 hne)), fun h1 => h hc (.inr (lt_of_le_of_ne h1 hne.symm))⟩

lemma near_sub : near C p ⊆ C := filter_subset _ _

lemma common_near (hS : Disjoint S C) : #(common (inc α) C S) + #(S.biUnion (near C)) = #C := by
  rw [common_eq hS]
  exact card_sdiff_add_card_eq_card (biUnion_subset.mpr fun _ _ => near_sub)

/-- Every point outside a largest antichain is comparable to a point of it. -/
lemma near_nonempty [Fintype α] (hC : IsAntichain (· ≤ ·) (C : Set α))
    (mx : ∀ T ∈ cliques (inc α), #T ≤ #C) (hp : p ∉ C) : (near C p).Nonempty := by
  have h := common_max (G := inc α) (inc_clique.mpr hC) mx (single_outside hp)
  have h2 := common_near (S := {p}) (C := C) (disjoint_singleton_left.mpr hp)
  rw [singleton_biUnion] at h2
  rw [card_singleton] at h
  exact card_pos.mp (by omega)

end Order

end CliqueTopology

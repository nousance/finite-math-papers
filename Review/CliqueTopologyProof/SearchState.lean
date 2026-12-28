module

public import Review.CliqueTopologyProof.SearchPack
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # The points outside the core, one after the other

An order on the points outside the core with the sets of core points that they are comparable to. The
next point is always one with the least key: first the number of its core points, then its side (lower
before upper), then the number of points under it on its side. -/

noncomputable section
namespace CliqueTopology.Search

open Finset
open scoped Classical

/-- A strict order on a finite set `W`, a mark "upper" for some points, and for each point the set of core
points that are comparable to it. The rules are those for a largest antichain. -/
structure Sys (α κ : Type*) where
  lt : α → α → Prop
  irrefl : ∀ p, ¬lt p p
  trans : ∀ p q r, lt p q → lt q r → lt p r
  W : Finset α
  near : α → Finset κ
  up : α → Prop
  above : ∀ p ∈ W, ∀ q ∈ W, lt p q → up p → up q ∧ near p ⊆ near q
  below : ∀ p ∈ W, ∀ q ∈ W, lt p q → ¬up q → ¬up p ∧ near q ⊆ near p
  across : ∀ p ∈ W, ∀ q ∈ W, ¬up p → up q → (near p ∩ near q).Nonempty → lt p q
  size : ∀ S ⊆ W, (∀ p ∈ S, ∀ q ∈ S, ¬lt p q) → #S ≤ #(S.biUnion near)

namespace Sys
variable {α κ : Type*} (σ : Sys α κ)

/-- No two points of the set are comparable. -/
def AC (S : Finset α) : Prop := ∀ p ∈ S, ∀ q ∈ S, ¬σ.lt p q

/-- The core points that are comparable to some point of the set. -/
def reach (S : Finset α) : Finset κ := S.biUnion σ.near

/-- Their number. -/
def d (S : Finset α) : ℕ := #(σ.reach S)

/-- The system with the order reversed. -/
def dual : Sys α κ where
  lt p q := σ.lt q p
  irrefl := σ.irrefl
  trans p q r h h' := σ.trans r q p h' h
  W := σ.W
  near := σ.near
  up p := ¬σ.up p
  above p hp q hq h hu := σ.below q hq p hp h hu
  below p hp q hq h hu := by
    have := σ.above q hq p hp h (not_not.mp hu)
    exact ⟨not_not.mpr this.1, this.2⟩
  across p hp q hq hu hu' h := σ.across q hq p hp hu' (not_not.mp hu) (by rwa [inter_comm])
  size S hS h := σ.size S hS fun p hp q hq => h q hq p hp

variable {σ} {S S' : Finset α} {l : List α} {x y : α}

lemma reach_mono (h : S ⊆ S') : σ.reach S ⊆ σ.reach S' := biUnion_subset_biUnion_of_subset_left _ h

lemma d_mono (h : S ⊆ S') : σ.d S ≤ σ.d S' := card_le_card (reach_mono h)

lemma reach_empty : σ.reach ∅ = ∅ := biUnion_empty

lemma d_empty : σ.d ∅ = 0 := by rw [d, reach_empty, card_empty]

lemma AC_empty : σ.AC ∅ := fun p hp => absurd hp (notMem_empty p)

lemma AC_mono (h : S ⊆ S') (h' : σ.AC S') : σ.AC S := fun p hp q hq => h' p (h hp) q (h hq)

lemma AC_single : σ.AC {x} := by
  intro p hp q hq
  rw [mem_singleton.mp hp, mem_singleton.mp hq]
  exact σ.irrefl x

lemma reach_insert : σ.reach (insert x S) = σ.near x ∪ σ.reach S := biUnion_insert

lemma d_insert : σ.d (insert x S) = σ.d S + #(σ.near x \ σ.reach S) := by
  rw [d, reach_insert, union_comm, ← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
  rfl

lemma d_single : σ.d {x} = #(σ.near x) := by rw [d, reach, singleton_biUnion]

lemma near_pos (hx : x ∈ σ.W) : 1 ≤ #(σ.near x) := by
  have h := σ.size {x} (singleton_subset_iff.mpr hx) AC_single
  rwa [card_singleton, singleton_biUnion] at h

/-! ## The next point -/

/-- 0 for lower points, 1 for upper points. -/
def side (σ : Sys α κ) (x : α) : ℕ := if σ.up x then 1 else 0

/-- The number of points below an upper point or above a lower one. -/
def height (σ : Sys α κ) (x : α) : ℕ := #(σ.W.filter fun y => if σ.up x then σ.lt y x else σ.lt x y)

/-- The key. -/
def key (σ : Sys α κ) (x : α) : ℕ ×ₗ ℕ ×ₗ ℕ := toLex (#(σ.near x), toLex (σ.side x, σ.height x))

lemma key_le (h : σ.key x ≤ σ.key y) : #(σ.near x) ≤ #(σ.near y) ∧
    (#(σ.near y) = #(σ.near x) → σ.side x ≤ σ.side y ∧ (σ.side y = σ.side x → σ.height x ≤ σ.height y)) := by
  rw [key, key, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex] at h
  dsimp only at h
  omega

/-- Two points on one side cannot be related against the order of their keys. -/
lemma no_rel (hx : x ∈ σ.W) (hy : y ∈ σ.W) (h : σ.key y ≤ σ.key x) :
    (σ.up x → ¬σ.lt x y) ∧ (¬σ.up x → ¬σ.lt y x) := by
  obtain ⟨h1, h2⟩ := key_le h
  constructor
  · intro hu hl
    obtain ⟨hu', hs⟩ := σ.above x hx y hy hl hu
    have e := le_antisymm (card_le_card hs) h1
    have h3 := (h2 e).2 (by simp [side, hu, hu'])
    refine absurd h3 (not_le.mpr (card_lt_card ?_))
    simp only [hu, hu', ite_true]
    refine ⟨fun z hz => ?_, fun hs => ?_⟩
    · obtain ⟨hz, hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz, σ.trans _ _ _ hz' hl⟩
    · exact σ.irrefl x (mem_filter.mp (hs (mem_filter.mpr ⟨hx, hl⟩))).2
  · intro hu hl
    obtain ⟨hu', hs⟩ := σ.below y hy x hx hl hu
    have e := le_antisymm (card_le_card hs) h1
    have h3 := (h2 e).2 (by simp [side, hu, hu'])
    refine absurd h3 (not_le.mpr (card_lt_card ?_))
    simp only [hu, hu', ite_false]
    refine ⟨fun z hz => ?_, fun hs => ?_⟩
    · obtain ⟨hz, hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz, σ.trans _ _ _ hl hz'⟩
    · exact σ.irrefl x (mem_filter.mp (hs (mem_filter.mpr ⟨hx, hl⟩))).2

lemma next_point (h : ∃ x ∈ σ.W, x ∉ l) : ∃ x ∈ σ.W, x ∉ l ∧ ∀ y ∈ σ.W, y ∉ l → σ.key x ≤ σ.key y := by
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨x, hx, h⟩ := exists_min_image (σ.W.filter fun x => x ∉ l) σ.key ⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩
  obtain ⟨hx, hx'⟩ := mem_filter.mp hx
  exact ⟨x, hx, hx', fun y hy hy' => h y (mem_filter.mpr ⟨hy, hy'⟩)⟩

/-- The placed points that are comparable to a point. -/
def rel (σ : Sys α κ) (l : List α) (x : α) : Finset α := l.toFinset.filter fun y => σ.lt y x ∨ σ.lt x y

lemma AC_insert (hS : S ⊆ l.toFinset) : σ.AC (insert x S) ↔ σ.AC S ∧ Disjoint (σ.rel l x) S := by
  constructor
  · intro h
    refine ⟨AC_mono (subset_insert _ _) h, disjoint_right.mpr fun y hy hy' => ?_⟩
    rcases (mem_filter.mp hy').2 with h' | h'
    · exact h y (mem_insert_of_mem hy) x (mem_insert_self _ _) h'
    · exact h x (mem_insert_self _ _) y (mem_insert_of_mem hy) h'
  · rintro ⟨h, h'⟩ p hp q hq hl
    have key : ∀ y ∈ S, ¬(σ.lt y x ∨ σ.lt x y) := fun y hy hy' =>
      disjoint_right.mp h' hy (mem_filter.mpr ⟨hS hy, hy'⟩)
    rcases mem_insert.mp hp with e | hp1 <;> rcases mem_insert.mp hq with e' | hq1
    · subst e; subst e'; exact σ.irrefl _ hl
    · subst e; exact key q hq1 (.inr hl)
    · subst e'; exact key p hp1 (.inl hl)
    · exact h p hp1 q hq1 hl

/-! ## The sums -/

/-- The term of a set, with the factor `2^K`. -/
def term (σ : Sys α κ) (K : ℕ) (S : Finset α) : ℕ := if σ.AC S then 2^(K - σ.d S) else 0

/-- The sum over all antichains that are not placed yet. -/
def rest (σ : Sys α κ) (K : ℕ) (l : List α) : ℕ := ∑ S ∈ σ.W.powerset \ l.toFinset.powerset, σ.term K S

lemma rest_cons {K : ℕ} (hl : ∀ p ∈ l, p ∈ σ.W) (hx : x ∈ σ.W) (hx' : x ∉ l) :
    σ.rest K l = ∑ S ∈ l.toFinset.powerset, σ.term K (insert x S) + σ.rest K (x :: l) := by
  have h1 : l.toFinset.powerset ⊆ σ.W.powerset := powerset_mono.mpr fun p hp => hl p (by simpa using hp)
  have h2 : (x :: l).toFinset.powerset ⊆ σ.W.powerset := powerset_mono.mpr fun p hp => by
    rcases List.mem_cons.mp (List.mem_toFinset.mp hp) with rfl | hp
    · exact hx
    · exact hl p hp
  have e1 := sum_sdiff (f := σ.term K) h1
  have e2 := sum_sdiff (f := σ.term K) h2
  rw [List.toFinset_cons, sum_powerset_insert (by simpa using hx'), ← List.toFinset_cons] at e2
  unfold rest
  omega

end Sys
end CliqueTopology.Search

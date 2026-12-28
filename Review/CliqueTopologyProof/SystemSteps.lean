module

public import Review.CliqueTopologyProof.Outside
public import Review.CliqueTopologyProof.Powers
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-! # Systems: an order with a core, and back

A largest antichain, the core, gives a system on the other points. Every system comes from an order on the
core and the further points. The definitions are those of the statement file. -/

noncomputable section
namespace CliqueTopology.Steps

open Finset CliqueCounts
open scoped Classical

/-- A system on the points `W` with core points in `K`. -/
structure System (W K : Type) where
  order : PartialOrder W
  upper : W → Prop
  N : W → Finset K
  nonempty : ∀ p, (N p).Nonempty
  above : ∀ p q, order.lt p q → upper p → upper q ∧ N p ⊆ N q
  below : ∀ p q, order.lt p q → ¬upper q → ¬upper p ∧ N q ⊆ N p
  across : ∀ p q, ¬upper p → upper q → (N p ∩ N q).Nonempty → order.lt p q

variable {W K : Type}

/-- The antichains of an order on a finite set, with the empty one. -/
def antichains {α : Type} [Fintype α] (P : PartialOrder α) : Finset (Finset α) :=
  univ.filter fun S => IsAntichain P.le (S : Set α)

/-- The number `d(S)` of core points in the union of the sets `N p` with `p` in `S`. -/
def System.d (σ : System W K) (S : Finset W) : ℕ := #(S.biUnion σ.N)

lemma mem_antichains {α : Type} [Fintype α] {P : PartialOrder α} {S : Finset α} :
    S ∈ antichains P ↔ ∀ p ∈ S, ∀ q ∈ S, ¬P.lt p q := by
  rw [antichains, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro h p hp q hq hl
    exact h hp hq (@ne_of_lt α P.toPreorder p q hl) (@le_of_lt α P.toPreorder p q hl)
  · intro h p hp q hq hne hle
    exact h p hp q hq (@lt_of_le_of_ne α P p q hle hne)

lemma empty_antichain {α : Type} [Fintype α] {P : PartialOrder α} : ∅ ∈ antichains P := by simp [mem_antichains]

lemma single_antichain {α : Type} [Fintype α] {P : PartialOrder α} {p : α} : {p} ∈ antichains P := by
  simp [mem_antichains]

lemma sub_antichain {α : Type} [Fintype α] {P : PartialOrder α} {S S' : Finset α} (h : S ∈ antichains P)
    (h' : S' ⊆ S) : S' ∈ antichains P :=
  mem_antichains.mpr fun p hp q hq => mem_antichains.mp h p (h' hp) q (h' hq)

lemma antichains_eq {α : Type} [Fintype α] [P : PartialOrder α] : antichains P = cliques (inc α) := by
  ext S
  rw [mem_cliques, inc_clique, antichains, mem_filter, and_iff_right (mem_univ _)]

lemma System.d_mono (σ : System W K) {S S' : Finset W} (h : S ⊆ S') : σ.d S ≤ σ.d S' :=
  card_le_card (biUnion_subset_biUnion_of_subset_left _ h)

/-- If a system is a part of an order with a core, then it counts the antichains of the order. -/
theorem count_system {α : Type} [Fintype α] [P : PartialOrder α] [Fintype W] {C : Finset α}
    (hC : IsAntichain (· ≤ ·) (C : Set α)) (σ : System W K) (f : W ↪ α) (g : K ↪ α)
    (hf : ∀ x, x ∉ C ↔ ∃ p, f p = x) (hN : ∀ p, near C (f p) = (σ.N p).map g)
    (lt : ∀ p q, f p < f q ↔ σ.order.lt p q) :
    (∀ S : Finset W, #(common (inc α) C (S.map f)) + σ.d S = #C) ∧
    (∀ S : Finset W, S ∈ antichains σ.order ↔ S.map f ∈ outside (inc α) C) ∧
    #(antichains P) = ∑ S ∈ antichains σ.order, 2^(#C - σ.d S) := by
  have dis (S : Finset W) : Disjoint (S.map f) C := by
    rw [disjoint_left]
    intro x hx
    obtain ⟨p, _, rfl⟩ := mem_map.mp hx
    exact (hf _).mpr ⟨p, rfl⟩
  have h1 (S : Finset W) : #(common (inc α) C (S.map f)) + σ.d S = #C := by
    rw [← common_near (dis S), System.d, ← card_map g]
    congr 2
    ext x
    simp only [mem_map, mem_biUnion]
    constructor
    · rintro ⟨c, ⟨p, hp, hc⟩, rfl⟩
      exact ⟨f p, ⟨p, hp, rfl⟩, by rw [hN]; exact mem_map_of_mem g hc⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
      rw [hN] at hx
      obtain ⟨c, hc, rfl⟩ := mem_map.mp hx
      exact ⟨c, ⟨p, hp, hc⟩, rfl⟩
  have h2 (S : Finset W) : S ∈ antichains σ.order ↔ S.map f ∈ outside (inc α) C := by
    rw [mem_outside, and_iff_left (dis S), ← mem_cliques, ← antichains_eq, mem_antichains, mem_antichains]
    simp only [mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun p _ => forall₂_congr fun q _ => not_congr (lt p q).symm
  refine ⟨h1, h2, ?_⟩
  rw [antichains_eq, core_sum (inc_clique.mpr hC)]
  symm
  refine sum_bij (fun S _ => S.map f) (fun S hS => (h2 S).mp hS) (fun S _ S' _ h => map_injective f h) ?_ ?_
  · intro T hT
    have hT' : ∀ x ∈ T, x ∈ Set.range f := fun x hx =>
      (hf x).mp (disjoint_left.mp (mem_outside.mp hT).2 hx)
    refine ⟨univ.filter fun p => f p ∈ T, ?_, ?_⟩
    all_goals
      have e : (univ.filter fun p => f p ∈ T).map f = T := by
        ext x
        simp only [mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact hp
        · intro hx
          obtain ⟨p, rfl⟩ := hT' x hx
          exact ⟨p, hx, rfl⟩
    · rw [h2, e]; exact hT
    · exact e
  · intro S _
    rw [← h1 S, Nat.add_sub_cancel]

theorem largest_antichain {α : Type} [Fintype α] [P : PartialOrder α] {C : Finset α}
    (hC : C ∈ antichains P) (most : ∀ S ∈ antichains P, #S ≤ #C) :
    ∃ σ : System {x // x ∉ C} {x // x ∈ C},
      (∀ p q, σ.order.lt p q ↔ p.val < q.val) ∧
      (∀ p c, c ∈ σ.N p ↔ c.val < p.val ∨ p.val < c.val) ∧
      (∀ p, (σ.upper p → ∀ c ∈ σ.N p, c.val < p.val) ∧ (¬σ.upper p → ∀ c ∈ σ.N p, p.val < c.val)) ∧
      (∀ S ∈ antichains σ.order, #S ≤ σ.d S ∧ σ.d S ≤ #C) ∧
      #(antichains P) = ∑ S ∈ antichains σ.order, 2^(#C - σ.d S) ∧
      (#(antichains P) : ℚ) ≤ 2^Fintype.card α * (3/4)^(Fintype.card α - #C) := by
  rw [antichains_eq] at hC most
  have hc := mem_cliques.mp hC
  have ha := inc_clique.mp hc
  have mem {p : {x // x ∉ C}} {c : {x // x ∈ C}} : c ∈ (near C p.val).subtype (· ∈ C) ↔ c.val ∈ near C p.val :=
    mem_subtype
  let σ : System {x // x ∉ C} {x // x ∈ C} :=
    { order := PartialOrder.lift Subtype.val Subtype.val_injective
      upper := fun p => up C p.val
      N := fun p => (near C p.val).subtype (· ∈ C)
      nonempty := fun p => by
        obtain ⟨c, hc⟩ := near_nonempty ha most p.2
        exact ⟨⟨c, near_sub hc⟩, mem.mpr hc⟩
      above := fun p q h hp => by
        have h1 := rule_above ha (p := p.val) (q := q.val) h hp
        exact ⟨h1.1, fun c hc => mem.mpr (h1.2 (mem.mp hc))⟩
      below := fun p q h hq => by
        have h1 := rule_below (C := C) (p := p.val) (q := q.val) h hq
        exact ⟨h1.1, fun c hc => mem.mpr (h1.2 (mem.mp hc))⟩
      across := fun p q hp hq h => by
        obtain ⟨c, hc⟩ := h
        obtain ⟨h1, h2⟩ := (@mem_inter _ (_) _ _ _).mp hc
        exact rule_across ha (p := p.val) (q := q.val) hp hq ⟨c.val, mem_inter.mpr ⟨mem.mp h1, mem.mp h2⟩⟩ }
  obtain ⟨h1, h2, h3⟩ := count_system (P := P) ha σ (Function.Embedding.subtype _) (Function.Embedding.subtype _)
    (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨p, rfl⟩; exact p.2⟩)
    (fun p => by
      ext x
      simp only [mem_map, Function.Embedding.subtype_apply]
      constructor
      · intro hx; exact ⟨⟨x, near_sub hx⟩, mem.mpr hx, rfl⟩
      · rintro ⟨c, hc, rfl⟩; exact mem.mp hc)
    (fun p q => Iff.rfl)
  refine ⟨σ, fun p q => Iff.rfl, fun p c => ?_, fun p => ⟨fun h c hc => up_all ha h (mem.mp hc),
    fun h c hc => low_all h (mem.mp hc)⟩, fun S hS => ?_, h3, ?_⟩
  · refine mem.trans (mem_near.trans (and_iff_right c.2))
  · have h4 := common_max hc most ((h2 S).mp hS)
    have h5 := h1 S
    rw [card_map] at h4
    omega
  · have h4 := largest_clique_bound hc most
    rw [antichains_eq]
    have h5 : #C + #(Cᶜ) = Fintype.card α := card_add_card_compl C
    rw [← h5, Nat.add_sub_cancel_left]
    have h6 : (#(cliques (inc α)) : ℚ) * 2^#(Cᶜ) ≤ 2^#C * 3^#(Cᶜ) := by exact_mod_cast h4
    have h7 : (0:ℚ) < 2^#(Cᶜ) := by positivity
    refine le_of_mul_le_mul_right (h6.trans (le_of_eq ?_)) h7
    have h8 : (3:ℚ)^#(Cᶜ) = 2^#(Cᶜ) * ((3/4)^#(Cᶜ) * 2^#(Cᶜ)) := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [pow_add, h8]; ring

/-- The strict order on the core and the further points. -/
def joined (σ : System W K) : K ⊕ W → K ⊕ W → Prop
  | .inl _, .inl _ => False
  | .inl c, .inr p => σ.upper p ∧ c ∈ σ.N p
  | .inr p, .inl c => ¬σ.upper p ∧ c ∈ σ.N p
  | .inr p, .inr q => σ.order.lt p q

lemma joined_strict (σ : System W K) : IsStrictOrder (K ⊕ W) (joined σ) where
  irrefl := by
    rintro (c | p) h
    · exact h
    · exact @lt_irrefl W σ.order.toPreorder p h
  trans := by
    rintro (a | a) (b | b) (c | c) h h'
    · exact h
    · exact h.elim
    · exact h'.1 h.1
    · have := σ.above _ _ h' h.1
      exact ⟨this.1, this.2 h.2⟩
    · exact h'.elim
    · exact σ.across a c h.1 h'.1 ⟨b, mem_inter.mpr ⟨h.2, h'.2⟩⟩
    · have := σ.below _ _ h h'.1
      exact ⟨this.1, this.2 h'.2⟩
    · exact @lt_trans W σ.order.toPreorder a b c h h'

theorem system_order [Fintype W] [Fintype K] (σ : System W K) :
    ∃ P : PartialOrder (K ⊕ W),
      (∀ c c', ¬P.lt (.inl c) (.inl c')) ∧
      (∀ c p, P.lt (.inl c) (.inr p) ↔ σ.upper p ∧ c ∈ σ.N p) ∧
      (∀ c p, P.lt (.inr p) (.inl c) ↔ ¬σ.upper p ∧ c ∈ σ.N p) ∧
      (∀ p q, P.lt (.inr p) (.inr q) ↔ σ.order.lt p q) ∧
      #(antichains P) = ∑ S ∈ antichains σ.order, 2^(Fintype.card K - σ.d S) := by
  have := joined_strict σ
  let P : PartialOrder (K ⊕ W) := partialOrderOfSO (joined σ)
  have lt {x y : K ⊕ W} : P.lt x y ↔ joined σ x y := Iff.rfl
  refine ⟨P, fun _ _ h => h, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, ?_⟩
  have h := (count_system (P := P) (C := univ.map (Function.Embedding.inl : K ↪ K ⊕ W)) ?_ σ
    Function.Embedding.inr Function.Embedding.inl ?_ ?_ fun p q => Iff.rfl).2.2
  · rw [card_map, card_univ] at h
    exact h
  · intro x hx y hy hne hle
    obtain ⟨c, _, rfl⟩ := mem_map.mp (mem_coe.mp hx)
    obtain ⟨c', _, rfl⟩ := mem_map.mp (mem_coe.mp hy)
    exact (lt_of_le_of_ne hle hne : P.lt _ _)
  · rintro (c | p)
    · simp
    · simp
  · intro p
    ext x
    rw [mem_near]
    rcases x with c | q
    · simp only [mem_map, mem_univ, true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
        Sum.inl.injEq, exists_eq_right, exists_eq]
      change (σ.upper p ∧ c ∈ σ.N p) ∨ (¬σ.upper p ∧ c ∈ σ.N p) ↔ _
      tauto
    · simp

theorem powers {r e : ℕ} (a : Fin r → ℕ) (sum : ∑ i, 2^a i = 2^e) (i : Fin r) :
    e + 1 ≤ a i + r ∧ a i ≤ e := by
  have h := powers_set sum (mem_univ i)
  rwa [card_univ, Fintype.card_fin] at h

theorem cut {r k a ℓ : ℕ} (hr : 1 ≤ r) (x : Fin r → ℕ) (sum : ∑ i, 2^x i = k) (long : r - 1 ≤ ℓ)
    (zero : ∀ j, a ≤ j → j < a + ℓ → k.testBit j = false) :
    ∃ p, a ≤ p ∧ p ≤ a + ℓ ∧ ∑ i with x i < p, 2^x i = k % 2^a := by
  subst sum
  exact cut_set (s := univ) (f := x) (by rw [card_univ, Fintype.card_fin]; omega) zero

end CliqueTopology.Steps

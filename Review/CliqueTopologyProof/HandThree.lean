module

public import Review.CliqueTopologyProof.HandFew

@[expose] public section

/-! # Three points outside the core

With three points outside the core there are at most seven low terms for five digits. For an order this
is impossible: the points would lie on one side of the core, and two of the sets that they see would
be disjoint and together too large. -/

noncomputable section
namespace CliqueTopology

open Finset CliqueCounts
open scoped Classical

variable {α : Type*}

lemma subsets_three {S : Finset α} {p q r : α} (h : S ⊆ {p, q, r}) : S = ∅ ∨ S = {p} ∨ S = {q} ∨
    S = {r} ∨ S = {p, q} ∨ S = {p, r} ∨ S = {q, r} ∨ S = {p, q, r} := by
  have e : S = ({p, q, r} : Finset α).filter (· ∈ S) := by
    ext x
    rw [mem_filter]
    exact ⟨fun hx => ⟨h hx, hx⟩, And.right⟩
  rw [filter_insert, filter_insert, filter_singleton] at e
  split_ifs at e <;> (try simp only [insert_empty_eq] at e) <;> tauto

lemma places_large {a₁ a₂ a₃ a₄ : ℕ} (h₃₄ : a₄ + 27 ≤ a₃) (h₂₃ : a₃ + 27 ≤ a₂) (h₁₂ : a₂ + 27 ≤ a₁)
    {j : Fin 5} (hj : j ≠ 0) : a₄ ≤ places a₁ a₂ a₃ a₄ j := by
  fin_cases j <;> simp [places] at hj ⊢ <;> omega

variable [PartialOrder α] {C : Finset α} {p q r : α}

/-- Comparable points on one side of the core have nested sets. -/
lemma nested (hC : IsAntichain (· ≤ ·) (C : Set α)) (hp : p ∉ C) (hq : q ∉ C) (h : p < q)
    (side : up C p ↔ up C q) :
    common (inc α) C {q} ⊆ common (inc α) C {p} ∨ common (inc α) C {p} ⊆ common (inc α) C {q} := by
  rw [common_eq (disjoint_singleton_left.mpr hp), common_eq (disjoint_singleton_left.mpr hq),
    singleton_biUnion, singleton_biUnion]
  by_cases hu : up C p
  · exact .inl (sdiff_subset_sdiff subset_rfl (rule_above hC h hu).2)
  · exact .inr (sdiff_subset_sdiff subset_rfl (rule_below h fun h' => hu (side.mpr h')).2)

variable [Fintype α]

theorem three_impossible {W₁ : Finset α} {m a₁ a₂ a₃ a₄ : ℕ} (h₄ : 27 ≤ a₄) (h₃₄ : a₄ + 27 ≤ a₃)
    (h₂₃ : a₃ + 27 ≤ a₂) (h₁₂ : a₂ + 27 ≤ a₁) (close : a₁ + 5 ≤ 2*a₄) (half : 2*a₁ < m)
    (hC : IsAntichain (· ≤ ·) (C : Set α)) (hW : W₁ = Cᶜ) (h3 : #W₁ = 3) (hm : #C = m)
    (low : ∑ S ∈ outside (inc α) C with ¬S ⊆ ∅, 2^#(common (inc α) C S) = 2^a₁+2^a₂+2^a₃+2^a₄+1)
    (small : ∀ p ∈ W₁, #(common (inc α) C {p}) ≤ a₁) : False := by
  have inW : ∀ S ∈ (outside (inc α) C).filter (fun S => ¬S ⊆ ∅), S ∈ W₁.powerset.erase ∅ := by
    intro S hS
    obtain ⟨hS, hS'⟩ := mem_filter.mp hS
    exact mem_erase.mpr ⟨fun h => hS' (h ▸ subset_rfl), mem_powerset.mpr (hW ▸ outside_subset hS)⟩
  have long : #((outside (inc α) C).filter fun S => ¬S ⊆ ∅) ≤ 6+1 := by
    refine (card_le_card inW).trans ?_
    rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, h3]
    decide
  have gap := places_gap h₄ h₃₄ h₂₃ h₁₂
  obtain ⟨c, sums, onto, close'⟩ := groups_near (r := 4) (places a₁ a₂ a₃ a₄)
    (fun i j h => by have := gap i j h; omega) long (low.trans places_sum.symm)
  have five : 5 ≤ #((outside (inc α) C).filter fun S => ¬S ⊆ ∅) := by
    have h : (univ : Finset (Fin 5)) ⊆ ((outside (inc α) C).filter fun S => ¬S ⊆ ∅).image c := by
      intro j _
      obtain ⟨S, hS, h⟩ := onto j
      exact mem_image.mpr ⟨S, hS, h⟩
    have h' := (card_le_card h).trans card_image_le
    rwa [card_univ, Fintype.card_fin] at h'
  -- one term is `2^0`, and the exponents of all others are large
  have zero : ∃ S ∈ (outside (inc α) C).filter (fun S => ¬S ⊆ ∅), #(common (inc α) C S) = 0 := by
    obtain ⟨S, hS, h⟩ := onto 0
    have h' := (close' S hS).1
    rw [h] at h'
    exact ⟨S, hS, Nat.le_zero.mp h'⟩
  have large : ∀ S ∈ (outside (inc α) C).filter (fun S => ¬S ⊆ ∅), #(common (inc α) C S) = 0 →
      ∀ S' ∈ (outside (inc α) C).filter (fun S => ¬S ⊆ ∅), S' ≠ S → a₄ ≤ #(common (inc α) C S') + 2 := by
    intro S hS h0 S' hS' hne
    have hc : c S = 0 := by
      by_contra h
      have := places_large h₃₄ h₂₃ h₁₂ h
      have := (close' S hS).2
      omega
    have hc' : c S' ≠ 0 := by
      intro h
      have h1 := sum_le_sum_of_subset (f := fun S => 2^#(common (inc α) C S))
        (show {S, S'} ⊆ ((outside (inc α) C).filter fun S => ¬S ⊆ ∅).filter fun S => c S = 0 by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_filter.mpr ⟨hS, hc⟩
          · rw [mem_singleton] at hx; subst hx; exact mem_filter.mpr ⟨hS', h⟩)
      rw [sums 0, sum_pair hne.symm, h0] at h1
      have := Nat.two_pow_pos #(common (inc α) C S')
      simp [places] at h1
    have := places_large h₃₄ h₂₃ h₁₂ hc'
    have := (close' S' hS').2
    omega
  -- incomparable points lie on one side
  have side : ∀ p ∈ W₁, ∀ q ∈ W₁, (inc α).Adj p q → (up C p ↔ up C q) := by
    have key : ∀ p ∈ W₁, ∀ q ∈ W₁, (inc α).Adj p q → ¬up C p → up C q → False := by
      intro p hp q hq h hu hu'
      have hp' : p ∉ C := by rw [hW] at hp; exact mem_compl.mp hp
      have hq' : q ∉ C := by rw [hW] at hq; exact mem_compl.mp hq
      have dis : Disjoint (near C p) (near C q) := by
        rw [disjoint_iff_inter_eq_empty]
        by_contra hne
        exact h.1 (rule_across hC hu hu' (ne_empty_iff_nonempty.mp hne)).le
      have h1 := card_le_card (union_subset (near_sub (C := C) (p := p)) (near_sub (C := C) (p := q)))
      rw [card_union_of_disjoint dis] at h1
      have h2 := common_near (S := {p}) (C := C) (disjoint_singleton_left.mpr hp')
      have h3 := common_near (S := {q}) (C := C) (disjoint_singleton_left.mpr hq')
      rw [singleton_biUnion] at h2 h3
      have := small p hp
      have := small q hq
      omega
    intro p hp q hq h
    by_cases h1 : up C p <;> by_cases h2 : up C q <;> simp only [h1, h2]
    · exact (key q hq p hp h.symm h2 h1).elim
    · exact (key p hp q hq h h1 h2).elim
  have mem {S : Finset α} (hS : S ⊆ W₁) (hne : S.Nonempty) (hc : (inc α).IsClique (S : Set α)) :
      S ∈ (outside (inc α) C).filter (fun S => ¬S ⊆ ∅) := by
    refine mem_filter.mpr ⟨mem_outside.mpr ⟨hc, ?_⟩, fun h => hne.ne_empty (subset_empty.mp h)⟩
    rw [hW] at hS
    exact disjoint_left.mpr fun x hx => mem_compl.mp (hS hx)
  have clique {S : Finset α} (hS : S ∈ (outside (inc α) C).filter (fun S => ¬S ⊆ ∅)) :
      (inc α).IsClique (S : Set α) := (mem_outside.mp (mem_filter.mp hS).1).1
  -- at most one pair is comparable
  have pairs : ∀ p q r, W₁ = {p, q, r} → p ≠ q → p ≠ r → ¬(inc α).Adj p q → ¬(inc α).Adj p r → False := by
    intro p q r hW₁ hpq hpr h1 h2
    have h : (outside (inc α) C).filter (fun S => ¬S ⊆ ∅) ⊆ {{p}, {q}, {r}, {q, r}} := by
      intro S hS
      have hS' := mem_erase.mp (inW S hS)
      have hc := clique hS
      rw [mem_powerset, hW₁] at hS'
      simp only [mem_insert, mem_singleton]
      rcases subsets_three hS'.2 with h | h | h | h | h | h | h | h
      · exact absurd h hS'.1
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact absurd (hc (by simp [h]) (by simp [h]) hpq) h1
      · exact absurd (hc (by simp [h]) (by simp [h]) hpr) h2
      · exact .inr (.inr (.inr h))
      · exact absurd (hc (by simp [h]) (by simp [h]) hpq) h1
    have := (card_le_card h).trans card_le_four
    omega
  have adj {p q : α} (h : (inc α).Adj p q) : (inc α).IsClique (({p, q} : Finset α) : Set α) := by
    rw [coe_pair, SimpleGraph.isClique_pair]; exact fun _ => h
  -- two sets that are disjoint inside the set of one point
  have room {p : α} {S S' : Finset α} (hp : p ∈ W₁) (h1 : a₄ ≤ #(common (inc α) C S) + 2)
      (h2 : a₄ ≤ #(common (inc α) C S') + 2) (h1' : common (inc α) C S ⊆ common (inc α) C {p})
      (h2' : common (inc α) C S' ⊆ common (inc α) C {p})
      (dis : #(common (inc α) C S ∩ common (inc α) C S') = 0) : False := by
    have h := card_le_card (union_subset h1' h2')
    have h' := card_inter_add_card_union (common (inc α) C S) (common (inc α) C S')
    have := small p hp
    omega
  -- no comparable pair
  have none : ∀ p q r, W₁ = {p, q, r} → p ≠ q → p ≠ r → q ≠ r → (inc α).Adj p q → (inc α).Adj p r →
      (inc α).Adj q r → False := by
    intro p q r hW₁ hpq hpr hqr h1 h2 h3
    have hU : ({p, q, r} : Finset α) ∈ (outside (inc α) C).filter (fun S => ¬S ⊆ ∅) := by
      refine mem hW₁.ge (by simp) ?_
      rw [coe_insert, SimpleGraph.isClique_insert]
      exact ⟨adj h3, fun b hb _ => by
        rcases mem_insert.mp (mem_coe.mp hb) with rfl | hb
        · exact h1
        · rw [mem_singleton.mp hb]; exact h2⟩
    have h0 : #(common (inc α) C {p, q, r}) = 0 := by
      obtain ⟨S, hS, h⟩ := zero
      have h' := card_le_card (common_anti (G := inc α) (C := C)
        (mem_powerset.mp (mem_erase.mp (inW S hS)).2))
      rw [hW₁, h] at h'
      exact Nat.le_zero.mp h'
    refine room (p := p) (S := {p, q}) (S' := {p, r}) (by simp [hW₁]) ?_ ?_
      (common_anti (by simp)) (common_anti (by simp)) ?_
    · refine large _ hU h0 _ (mem (by rw [hW₁]; intro x; simp; tauto) (by simp) (adj h1)) fun h => ?_
      have : r ∈ ({p, q} : Finset α) := by rw [h]; simp
      simp [hpr.symm, hqr.symm] at this
    · refine large _ hU h0 _ (mem (by rw [hW₁]; intro x; simp; tauto) (by simp) (adj h2)) fun h => ?_
      have : q ∈ ({p, r} : Finset α) := by rw [h]; simp
      simp [hpq.symm, hqr] at this
    · rw [← common_union, ← h0]
      congr 2
      ext x; simp
  -- one comparable pair
  have one : ∀ p q r, W₁ = {p, q, r} → p ≠ q → p ≠ r → q ≠ r → ¬(inc α).Adj p q → (inc α).Adj p r →
      (inc α).Adj q r → common (inc α) C {q} ⊆ common (inc α) C {p} → False := by
    intro p q r hW₁ hpq hpr hqr h1 h2 h3 sub
    have hU : ({q, r} : Finset α) ∈ (outside (inc α) C).filter (fun S => ¬S ⊆ ∅) :=
      mem (by rw [hW₁]; intro x; simp; tauto) (by simp) (adj h3)
    have pair (x : α) : common (inc α) C {x, r} = common (inc α) C {x} ∩ common (inc α) C {r} := by
      rw [← common_union]; rfl
    have h0 : #(common (inc α) C {q, r}) = 0 := by
      obtain ⟨S, hS, h⟩ := zero
      have hS' := mem_erase.mp (inW S hS)
      have hc := clique hS
      rw [mem_powerset, hW₁] at hS'
      rw [← Nat.le_zero, ← h]
      refine card_le_card ?_
      rcases subsets_three hS'.2 with h | h | h | h | h | h | h | h
      · exact absurd h hS'.1
      · rw [h, pair]; exact inter_subset_left.trans sub
      · rw [h, pair]; exact inter_subset_left
      · rw [h, pair]; exact inter_subset_right
      · exact absurd (hc (by simp [h]) (by simp [h]) hpq) h1
      · rw [h, pair, pair]; exact inter_subset_inter sub subset_rfl
      · rw [h]
      · exact absurd (hc (by simp [h]) (by simp [h]) hpq) h1
    refine room (p := p) (S := {q}) (S' := {p, r}) (by simp [hW₁]) ?_ ?_ sub (common_anti (by simp)) ?_
    · refine large _ hU h0 _ (mem (by rw [hW₁]; intro x; simp; tauto) (by simp) (by simp)) fun h => ?_
      have : r ∈ ({q} : Finset α) := by rw [h]; simp
      simp [hqr.symm] at this
    · refine large _ hU h0 _ (mem (by rw [hW₁]; intro x; simp; tauto) (by simp) (adj h2)) fun h => ?_
      have : q ∈ ({p, r} : Finset α) := by rw [h]; simp
      simp [hpq.symm, hqr] at this
    · rw [← Nat.le_zero, ← h0, pair, pair]
      exact card_le_card (inter_subset_inter subset_rfl inter_subset_right)
  have one' : ∀ p q r, W₁ = {p, q, r} → p ≠ q → p ≠ r → q ≠ r → ¬(inc α).Adj p q → (inc α).Adj p r →
      (inc α).Adj q r → False := by
    intro p q r hW₁ hpq hpr hqr h1 h2 h3
    have hp : p ∈ W₁ := by simp [hW₁]
    have hq : q ∈ W₁ := by simp [hW₁]
    have hr : r ∈ W₁ := by simp [hW₁]
    have hp' : p ∉ C := by rw [hW] at hp; exact mem_compl.mp hp
    have hq' : q ∉ C := by rw [hW] at hq; exact mem_compl.mp hq
    have hs := (side p hp r hr h2).trans (side q hq r hr h3).symm
    have hW₁' : W₁ = {q, p, r} := by rw [hW₁]; ext x; simp; tauto
    have h1' : ¬(inc α).Adj q p := fun h => h1 h.symm
    rcases (show p ≤ q ∨ q ≤ p by rw [inc_adj] at h1; tauto) with h | h
    · rcases nested hC hp' hq' (lt_of_le_of_ne h hpq) hs with h | h
      · exact one p q r hW₁ hpq hpr hqr h1 h2 h3 h
      · exact one q p r hW₁' hpq.symm hqr hpr h1' h3 h2 h
    · rcases nested hC hq' hp' (lt_of_le_of_ne h hpq.symm) hs.symm with h | h
      · exact one q p r hW₁' hpq.symm hqr hpr h1' h3 h2 h
      · exact one p q r hW₁ hpq hpr hqr h1 h2 h3 h
  obtain ⟨x, y, z, hxy, hxz, hyz, hW₁⟩ := card_eq_three.mp h3
  have e1 : W₁ = {y, x, z} := by rw [hW₁]; ext t; simp; tauto
  have e2 : W₁ = {z, x, y} := by rw [hW₁]; ext t; simp; tauto
  have e3 : W₁ = {x, z, y} := by rw [hW₁]; ext t; simp; tauto
  have e4 : W₁ = {y, z, x} := by rw [hW₁]; ext t; simp; tauto
  by_cases h1 : (inc α).Adj x y <;> by_cases h2 : (inc α).Adj x z <;> by_cases h3 : (inc α).Adj y z
  · exact none x y z hW₁ hxy hxz hyz h1 h2 h3
  · exact one' y z x e4 hyz hxy.symm hxz.symm h3 h1.symm h2.symm
  · exact one' x z y e3 hxz hxy hyz.symm h2 h1 h3.symm
  · exact pairs z x y e2 hxz.symm hyz.symm (fun h => h2 h.symm) fun h => h3 h.symm
  · exact one' x y z hW₁ hxy hxz hyz h1 h2 h3
  · exact pairs y x z e1 hxy.symm hyz (fun h => h1 h.symm) h3
  · exact pairs x y z hW₁ hxy hxz h1 h2
  · exact pairs x y z hW₁ hxy hxz h1 h2

end CliqueTopology

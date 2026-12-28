module

public import Review.CliqueTopologyProof.Outside
public import Review.CliqueTopologyProof.Powers
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # The terms of an order with one highest digit far above the others

This part holds for the cliques of any graph. Let the number of cliques be `R + 2^m` with a small `R`,
and let the graph have at most `m + 3` vertices. Then the vertices outside a largest clique are of two
kinds. Those in `W₀` see almost the whole core and give the sum `2^m`. All others see few core
vertices and give the sum `R`. There are at most three of them. -/

noncomputable section
namespace CliqueTopology

open Finset CliqueCounts
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {C : Finset V} {m a R : ℕ}

private lemma four_three (e : ℕ) : 3^e ≤ 4^e := Nat.pow_le_pow_left (by decide) e

/-- The size of the core and the number of points outside it. -/
theorem core_size (hc : G.IsClique (C : Set V)) (mx : ∀ T ∈ cliques G, #T ≤ #C)
    (hn : Fintype.card V ≤ m+3) (hk : #(cliques G) = R + 2^m) (hR : 1 ≤ R) (hR' : R < 2^m) :
    #C ≤ m ∧ m ≤ #C + 4 ∧ #Cᶜ ≤ 7 ∧ #C + #Cᶜ = Fintype.card V := by
  have hs : #C + #Cᶜ = Fintype.card V := card_add_card_compl C
  have hb := largest_clique_bound hc mx
  have hp := pow_core hc
  rw [hk] at hb hp
  have h1 : #C ≤ m := by
    have : 2^#C < 2^(m+1) := by rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by decide)).mp this
    omega
  have hb' : 2^m * 2^#Cᶜ < 2^#C * 3^#Cᶜ :=
    (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)).trans_le hb
  have h2 : #Cᶜ ≤ 7 := by
    by_contra! h
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
    have h3 : 2^m * 2^#Cᶜ * 2^#Cᶜ < 2^(m+3) * 3^#Cᶜ := by
      refine (Nat.mul_lt_mul_of_pos_right hb' (Nat.two_pow_pos _)).trans_le ?_
      rw [mul_right_comm, ← pow_add, hs]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn)
    rw [mul_assoc, ← mul_pow, pow_add 2 m 3, mul_assoc] at h3
    have h4 := Nat.lt_of_mul_lt_mul_left h3
    rw [he, pow_add, pow_add] at h4
    norm_num at h4
    have := four_three e
    omega
  refine ⟨h1, ?_, h2, hs⟩
  by_contra! h
  have h3 : 2^(#C+5) * 2^#Cᶜ < 2^#C * 3^#Cᶜ :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans_lt hb'
  rw [pow_add, mul_assoc] at h3
  have h4 := Nat.lt_of_mul_lt_mul_left h3
  generalize #Cᶜ = w at h2 h4
  interval_cases w <;> omega

/-- High and low terms, and the two kinds of points. -/
theorem two_sums (hc : G.IsClique (C : Set V)) (mx : ∀ T ∈ cliques G, #T ≤ #C)
    (hn : Fintype.card V ≤ m+3) (hk : #(cliques G) = R + 2^m) (hR : 1 ≤ R) (hR' : R < 2^(a+1))
    (far : a+896 ≤ m) :
    ∃ W₀ W₁ : Finset V, Disjoint W₀ W₁ ∧ W₀ ∪ W₁ = Cᶜ ∧
      ∑ S ∈ outside G C with S ⊆ W₀, 2^#(common G C S) = 2^m ∧
      ∑ S ∈ outside G C with ¬S ⊆ W₀, 2^#(common G C S) = R ∧
      (∀ p ∈ W₁, #(common G C {p}) ≤ a) ∧ 1 ≤ #W₁ ∧ 4^#W₀ * 2^#W₁ ≤ 8 * 3^#W₀ ∧ #C ≤ m := by
  obtain ⟨h1, h2, h3, h4⟩ := core_size hc mx hn hk hR
    (hR'.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have sum := core_sum hc
  rw [hk] at sum
  have few : #(outside G C) ≤ 2^7 := by
    refine (card_le_card (t := Cᶜ.powerset) fun S hS => mem_powerset.mpr (outside_subset hS)).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) h3
  obtain ⟨L, hL, low, high⟩ := cut_top (ℓ := 127) sum.symm hR' (by omega) few
  have low' : ∀ S ∈ L, #(common G C S) ≤ a := by
    intro S hS
    have h := single_le_sum (f := fun S => 2^#(common G C S)) (fun _ _ => Nat.zero_le _) hS
    rw [low] at h
    have := (Nat.pow_lt_pow_iff_right (by decide)).mp (h.trans_lt hR')
    omega
  have high' : ∀ S ∈ outside G C, S ∉ L → m ≤ #(common G C S) + 127 := by
    intro S hS hS'
    have h := (powers_set high (mem_sdiff.mpr ⟨hS, hS'⟩)).1
    have := card_le_card (sdiff_subset (s := outside G C) (t := L))
    omega
  have one : ∀ p ∈ Cᶜ.filter (fun p => a < #(common G C {p})), m ≤ #(common G C {p}) + 127 := by
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    refine high' _ (single_outside (mem_compl.mp hp)) fun h => ?_
    have := low' _ h
    omega
  have key : ∀ S ∈ outside G C, S ∈ L ↔ ¬S ⊆ Cᶜ.filter (fun p => a < #(common G C {p})) := by
    intro S hS
    constructor
    · intro h h'
      have h5 := low' S h
      have h6 := common_many (G := G) (C := C) (S := S) (q := 127) fun p hp => by
        have := one p (h' hp); omega
      have h7 := card_le_card (outside_subset hS)
      have h8 : #S * 127 ≤ 7*127 := Nat.mul_le_mul_right _ (h7.trans h3)
      omega
    · intro h
      obtain ⟨p, hp, hp'⟩ := not_subset.mp h
      by_contra hL
      have h5 := high' S hS hL
      have h6 : #(common G C S) ≤ #(common G C {p}) :=
        card_le_card (common_anti (singleton_subset_iff.mpr hp))
      have h7 : ¬a < #(common G C {p}) := fun h => hp' (mem_filter.mpr ⟨outside_subset hS hp, h⟩)
      omega
  have e1 : L = (outside G C).filter fun S => ¬S ⊆ Cᶜ.filter (fun p => a < #(common G C {p})) := by
    ext S
    rw [mem_filter]
    exact ⟨fun h => ⟨hL h, (key S (hL h)).mp h⟩, fun h => (key S h.1).mpr h.2⟩
  have e2 : outside G C \ L = (outside G C).filter fun S => S ⊆ Cᶜ.filter (fun p => a < #(common G C {p})) := by
    ext S
    rw [mem_filter, mem_sdiff]
    refine and_congr_right fun h => ?_
    rw [key S h, not_not]
  rw [e1] at low
  rw [e2] at high
  refine ⟨Cᶜ.filter (fun p => a < #(common G C {p})), Cᶜ.filter (fun p => ¬a < #(common G C {p})),
    disjoint_filter_filter_not _ _ _, filter_union_filter_not_eq _ _, high, low,
    fun p hp => not_lt.mp (mem_filter.mp hp).2, ?_, ?_, h1⟩
  · by_contra h
    have h0 := card_eq_zero.mp (Nat.lt_one_iff.mp (not_le.mp h))
    rw [sum_eq_zero] at low
    · omega
    · intro S hS
      obtain ⟨hS, hS'⟩ := mem_filter.mp hS
      obtain ⟨p, hp, hp'⟩ := not_subset.mp hS'
      have : p ∈ Cᶜ.filter (fun p => ¬a < #(common G C {p})) :=
        mem_filter.mpr ⟨outside_subset hS hp, fun h => hp' (mem_filter.mpr ⟨outside_subset hS hp, h⟩)⟩
      rw [h0] at this
      exact absurd this (notMem_empty p)
  · have h5 := part_bound (W₀ := Cᶜ.filter (fun p => a < #(common G C {p}))) hc mx
    rw [high] at h5
    have h6 := card_filter_add_card_filter_not (s := Cᶜ) (fun p => a < #(common G C {p}))
    generalize #(Cᶜ.filter (fun p => a < #(common G C {p}))) = w₀ at *
    generalize #(Cᶜ.filter (fun p => ¬a < #(common G C {p}))) = w₁ at *
    have h7 := Nat.mul_le_mul_right (2^(w₀+w₁)) h5
    rw [mul_right_comm (2^#C), ← pow_add 2 #C, show #C+(w₀+w₁) = Fintype.card V by omega] at h7
    have h8 := h7.trans (Nat.mul_le_mul_right (3^w₀) (Nat.pow_le_pow_right (by decide : 0 < 2) hn))
    refine Nat.le_of_mul_le_mul_left (?_ : 2^m * _ ≤ 2^m * _) (Nat.two_pow_pos m)
    calc 2^m * (4^w₀*2^w₁) = 2^m*2^w₀*2^(w₀+w₁) := by
          rw [show (4:ℕ) = 2*2 by rfl, mul_pow, pow_add]; ring
      _ ≤ _ := h8
      _ = _ := by rw [pow_add]; ring

end CliqueTopology

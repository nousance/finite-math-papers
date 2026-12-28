module

public import Review.CliqueTopologyProof.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.WithBot

@[expose] public section

/-! # Small targets

A point above all others adds one antichain, and a point incomparable to all others doubles their
number. With these two steps every `y` is reached on every number of points between two bounds. -/

noncomputable section
namespace CliqueTopology

open scoped Classical

/-- A new greatest point adds one antichain. -/
theorem anti_top (α : Type*) [PartialOrder α] [Finite α] : anti (WithTop α) = anti α + 1 := by
  have h : {S : Set (WithTop α) | IsAntichain (· ≤ ·) S} =
      insert {⊤} ((fun S : Set α => ((↑) '' S : Set (WithTop α))) '' {S | IsAntichain (· ≤ ·) S}) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
    constructor
    · intro hS
      by_cases ht : ⊤ ∈ S
      · refine .inl (Set.eq_singleton_iff_unique_mem.mpr ⟨ht, fun y hy => ?_⟩)
        exact hS.eq hy ht le_top
      · refine .inr ⟨(↑) ⁻¹' S, ?_, ?_⟩
        · intro a ha b hb hab hle
          exact hS ha hb (fun e => hab (WithTop.coe_injective e)) (WithTop.coe_le_coe.mpr hle)
        · refine Set.image_preimage_eq_of_subset fun x hx => ?_
          induction x with
          | top => exact absurd hx ht
          | coe a => exact ⟨a, rfl⟩
    · rintro (rfl | ⟨A, hA, rfl⟩)
      · exact IsAntichain.singleton
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hle
        exact hA ha hb (fun e => hab (e ▸ rfl)) (WithTop.coe_le_coe.mp hle)
  have hinj : Function.Injective (fun S : Set α => ((↑) '' S : Set (WithTop α))) :=
    WithTop.coe_injective.image_injective
  unfold anti
  rw [h, Set.ncard_insert_of_notMem, Set.ncard_image_of_injective _ hinj]
  rintro ⟨A, -, hA⟩
  obtain ⟨a, -, ha⟩ : (⊤ : WithTop α) ∈ ((↑) '' A : Set (WithTop α)) := by
    change WithTop.some '' A = _ at hA
    rw [hA]
    rfl
  exact WithTop.coe_ne_top ha

/-- Two orders side by side. -/
theorem anti_sum (α β : Type*) [PartialOrder α] [PartialOrder β] :
    anti (α ⊕ β) = anti α * anti β := by
  unfold anti
  rw [← Set.ncard_prod]
  symm
  refine Set.ncard_congr (fun a _ => {z | z.elim (· ∈ a.1) (· ∈ a.2)}) ?_ ?_ ?_
  · rintro ⟨A, B⟩ ⟨hA, hB⟩ (a | b) ha (a' | b') hb hab hle
    · exact hA ha hb (fun e => hab (e ▸ rfl)) (Sum.inl_le_inl_iff.mp hle)
    · exact absurd hle Sum.not_inl_le_inr
    · exact absurd hle Sum.not_inr_le_inl
    · exact hB ha hb (fun e => hab (e ▸ rfl)) (Sum.inr_le_inr_iff.mp hle)
  · rintro ⟨A, B⟩ ⟨A', B'⟩ _ _ h
    refine Prod.ext (Set.ext fun a => ?_) (Set.ext fun b => ?_)
    · exact Set.ext_iff.mp h (.inl a)
    · exact Set.ext_iff.mp h (.inr b)
  · intro S hS
    refine ⟨(Sum.inl ⁻¹' S, Sum.inr ⁻¹' S), ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab hle
      exact hS ha hb (fun e => hab (Sum.inl.inj e)) (Sum.inl_le_inl_iff.mpr hle)
    · intro a ha b hb hab hle
      exact hS ha hb (fun e => hab (Sum.inr.inj e)) (Sum.inr_le_inr_iff.mpr hle)
    · ext (a | b) <;> rfl

/-- An order on `n` points with `y` antichains exists. -/
def Has (n y : ℕ) : Prop := ∃ P : PartialOrder (Fin n), antichainCount P = y

theorem has_top {n y : ℕ} (h : Has n y) : Has (n+1) (y+1) := by
  obtain ⟨P, rfl⟩ := h
  obtain ⟨Q, hQ⟩ := anti_mem (n := n+1) (WithTop (Fin n)) (by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_option (α := Fin n)).trans (by simp))
  exact ⟨Q, hQ.trans (anti_top (Fin n))⟩

theorem has_double {n y : ℕ} (h : Has n y) : Has (n+1) (2*y) := by
  obtain ⟨P, rfl⟩ := h
  obtain ⟨Q, hQ⟩ := anti_mem (n := n+1) (Fin n ⊕ Fin 1) (by simp)
  refine ⟨Q, hQ.trans ((anti_sum (Fin n) (Fin 1)).trans ?_)⟩
  rw [show anti (Fin 1) = 2 from chain_count 1, mul_comm]
  rfl

/-- The number `⌊log₂ y⌋ + w` with the number `w` of binary digits one. -/
def cost (y : ℕ) : ℕ := Nat.log 2 y + (Nat.digits 2 y).count 1

theorem cost_even {m : ℕ} (hm : 1 ≤ m) : cost (2*m) = cost m + 1 := by
  unfold cost
  rw [Nat.digits_def' one_lt_two (by omega), show 2*m % 2 = 0 by omega, show 2*m/2 = m by omega,
    mul_comm, Nat.log_mul_base one_lt_two (by omega)]
  simp
  omega

theorem cost_odd {m : ℕ} (hm : 1 ≤ m) : cost (2*m+1) = cost m + 2 := by
  unfold cost
  rw [Nat.digits_def' one_lt_two (by omega), show (2*m+1) % 2 = 1 by omega,
    show (2*m+1)/2 = m by omega, Nat.log_of_one_lt_of_le one_lt_two (by omega : 2 ≤ 2*m+1),
    show (2*m+1)/2 = m by omega]
  simp
  omega

theorem cost_le {y : ℕ} (hy : 1 ≤ y) : cost y ≤ 2*Nat.log 2 y + 1 := by
  have h1 := List.count_le_length (a := 1) (l := Nat.digits 2 y)
  rw [Nat.length_digits 2 y one_lt_two (by omega)] at h1
  unfold cost
  omega

/-- The number before an even one is not too costly. -/
theorem cost_before {m : ℕ} (hm : 2 ≤ m) : cost (2*m-1) ≤ m+1 := by
  by_cases h8 : m < 8
  · interval_cases m <;> decide +kernel
  · have h1 := cost_le (y := 2*m-1) (by omega)
    have h2 := Nat.pow_log_le_self 2 (x := 2*m-1) (by omega)
    have h3 : ∀ L, 4 ≤ L → 4*L ≤ 2^L := by
      intro L hL
      induction L, hL using Nat.le_induction with
      | base => norm_num
      | succ L hL ih => rw [pow_succ]; omega
    by_cases h4 : 4 ≤ Nat.log 2 (2*m-1)
    · have := h3 _ h4
      omega
    · omega

/-- The proposition on small targets. -/
theorem has_small {y : ℕ} (hy : 1 ≤ y) : ∀ n, cost y ≤ n+1 → n+1 ≤ y → Has n y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro n h1 h2
    rcases Nat.lt_or_ge y 3 with h3 | h3
    · have h0 : ∀ i, Has i (i+1) := fun i => ⟨_, chain_count i⟩
      have : cost 2 = 2 := by decide +kernel
      obtain rfl | rfl : y = 1 ∨ y = 2 := by omega
      · obtain rfl : n = 0 := by omega
        exact h0 0
      · obtain rfl : n = 1 := by omega
        exact h0 1
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' y
    · have hc := cost_even (m := m) (by omega)
      have hp : 1 ≤ Nat.log 2 m := Nat.log_pos one_lt_two (by omega)
      have hq : Nat.log 2 m ≤ cost m := Nat.le_add_right _ _
      obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
      by_cases hn : n+1 ≤ m
      · exact has_double (ih m (by omega) (by omega) n (by omega) hn)
      · have := cost_before (m := m) (by omega)
        have h := has_top (ih (2*m-1) (by omega) (by omega) n (by omega) (by omega))
        rwa [Nat.sub_add_cancel (by omega)] at h
    · have hc := cost_odd (m := m) (by omega)
      have hc' := cost_even (m := m) (by omega)
      obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
      exact has_top (ih (2*m) (by omega) (by omega) n (by omega) (by omega))

/-- The proposition on small targets, as in the paper. -/
theorem small_orders {y : ℕ} (hy : 1 ≤ y) :
    (∀ n, Nat.log 2 y + (Nat.digits 2 y).count 1 ≤ n + 1 → n + 1 ≤ y →
      ∃ P : PartialOrder (Fin n), antichainCount P = y) ∧
    ∀ n, 2*Nat.log 2 y ≤ n → n < y → ∃ P : PartialOrder (Fin n), antichainCount P = y :=
  ⟨has_small hy, fun n h1 h2 => has_small hy n (by have := cost_le hy; omega) h2⟩

end CliqueTopology

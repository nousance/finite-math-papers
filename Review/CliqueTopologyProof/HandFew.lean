module

public import Review.CliqueTopologyProof.HandTerms
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Five digits need three points

The sum `R` of the low terms has five digits one with long gaps between them. If there are at most two
points in `W₁`, then the low terms are close to at most three numbers, and this is not enough. -/

noncomputable section
namespace CliqueTopology

open Finset CliqueCounts
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {C W₀ W₁ : Finset V} {m a₁ a₂ a₃ a₄ : ℕ}

/-- The five places, in increasing order. -/
def places (a₁ a₂ a₃ a₄ : ℕ) : Fin 5 → ℕ := ![0, a₄, a₃, a₂, a₁]

lemma places_gap (h₄ : 27 ≤ a₄) (h₃₄ : a₄ + 27 ≤ a₃) (h₂₃ : a₃ + 27 ≤ a₂) (h₁₂ : a₂ + 27 ≤ a₁) :
    ∀ i j, i < j → places a₁ a₂ a₃ a₄ i + 27 ≤ places a₁ a₂ a₃ a₄ j := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [places] at h ⊢ <;> omega

lemma places_sum : ∑ j, 2^places a₁ a₂ a₃ a₄ j = 2^a₁+2^a₂+2^a₃+2^a₄+1 := by
  rw [Fin.sum_univ_five]; simp [places]; ring

/-- A set outside the core splits into its parts in `W₀` and in `W₁`. -/
lemma parts {S : Finset V} (hW : W₀ ∪ W₁ = Cᶜ) (hS : S ∈ outside G C) : (S ∩ W₀) ∪ (S ∩ W₁) = S := by
  rw [← inter_union_distrib_left, hW, inter_eq_left]
  exact outside_subset hS

theorem few_impossible (h₄ : 27 ≤ a₄) (h₃₄ : a₄ + 27 ≤ a₃) (h₂₃ : a₃ + 27 ≤ a₂)
    (h₁₂ : a₂ + 27 ≤ a₁) (hW : W₀ ∪ W₁ = Cᶜ)
    (high : ∑ S ∈ outside G C with S ⊆ W₀, 2^#(common G C S) = 2^m)
    (low : ∑ S ∈ outside G C with ¬S ⊆ W₀, 2^#(common G C S) = 2^a₁+2^a₂+2^a₃+2^a₄+1)
    (h1 : 1 ≤ #W₁) (h2 : #W₁ ≤ 2) (few : 4^#W₀ * 2^#W₁ ≤ 8 * 3^#W₀) (hC : #C ≤ m) : False := by
  have count : 2^#W₀ ≤ 16 ∧ 2^#W₀ * (2^#W₁-1) ≤ 16 := by
    have four (e : ℕ) : 3^e ≤ 4^e := Nat.pow_le_pow_left (by decide) e
    generalize #W₀ = w₀ at *
    generalize #W₁ = w₁ at *
    rcases (show w₁ = 1 ∨ w₁ = 2 by omega) with rfl | rfl
    · have : w₀ ≤ 4 := by
        by_contra! h
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [pow_add, pow_add] at few
        have := four e
        have := Nat.pow_pos (n := e) (show 0 < 3 by decide)
        norm_num at few
        omega
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) this
      omega
    · have : w₀ ≤ 2 := by
        by_contra! h
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [pow_add, pow_add] at few
        have := four e
        have := Nat.pow_pos (n := e) (show 0 < 3 by decide)
        norm_num at few
        omega
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) this
      omega
  -- the sets in `W₀` see almost the whole core
  have near₀ : ∀ S ∈ outside G C, S ⊆ W₀ → m ≤ #(common G C S) + 15 := by
    intro S hS hS'
    have h := (powers_set high (mem_filter.mpr ⟨hS, hS'⟩)).1
    have h3 : #((outside G C).filter fun S => S ⊆ W₀) ≤ 2^#W₀ := by
      rw [← card_powerset]
      exact card_le_card fun S hS => mem_powerset.mpr (mem_filter.mp hS).2
    omega
  -- so a low term is close to that of its part in `W₁`
  have near₁ : ∀ S ∈ outside G C, #(common G C S) ≤ #(common G C (S ∩ W₁)) ∧
      #(common G C (S ∩ W₁)) ≤ #(common G C S) + 15 := by
    intro S hS
    refine ⟨card_le_card (common_anti inter_subset_left), ?_⟩
    have h := near₀ _ (sub_outside hS inter_subset_left) (inter_subset_right (s₁ := S))
    have h' := common_two (G := G) (C := C) (S := S ∩ W₀) (S' := S ∩ W₁)
    rw [parts hW hS] at h'
    omega
  have inW₁ : ∀ S ∈ (outside G C).filter (fun S => ¬S ⊆ W₀), S ∩ W₁ ∈ W₁.powerset.erase ∅ := by
    intro S hS
    obtain ⟨hS, hS'⟩ := mem_filter.mp hS
    refine mem_erase.mpr ⟨fun h => hS' ?_, mem_powerset.mpr inter_subset_right⟩
    have := parts hW hS
    rw [h, union_empty] at this
    exact inter_eq_left.mp this
  have cardW₁ : #(W₁.powerset.erase ∅) = 2^#W₁-1 := by
    rw [card_erase_of_mem (empty_mem_powerset _), card_powerset]
  have long : #((outside G C).filter fun S => ¬S ⊆ W₀) ≤ 15+1 := by
    refine le_trans ?_ count.2
    rw [← cardW₁, ← card_powerset, ← card_product]
    refine card_le_card_of_injOn (fun S => (S ∩ W₀, S ∩ W₁)) ?_ ?_
    · intro S hS
      exact mem_coe.mpr (mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, inW₁ S (mem_coe.mp hS)⟩)
    · intro S hS S' hS' h
      obtain ⟨h, h'⟩ := Prod.mk.inj h
      rw [← parts hW (mem_filter.mp (mem_coe.mp hS)).1, ← parts hW (mem_filter.mp (mem_coe.mp hS')).1, h, h']
  have gap := places_gap h₄ h₃₄ h₂₃ h₁₂
  obtain ⟨c, -, onto, near⟩ := groups_near (r := 4) (places a₁ a₂ a₃ a₄)
    (fun i j h => by have := gap i j h; omega) long (low.trans places_sum.symm)
  choose S hS hc using onto
  obtain ⟨i, -, j, -, hij, same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := univ)
    (t := W₁.powerset.erase ∅) (f := fun i => S i ∩ W₁) (by
      rw [cardW₁, card_univ, Fintype.card_fin]
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) h2
      omega) fun i _ => mem_coe.mpr (inW₁ _ (hS i))
  have main : ∀ i j, i < j → S i ∩ W₁ = S j ∩ W₁ → False := by
    intro i j hij same
    have h3 := gap i j hij
    have h4 := near _ (hS i)
    have h5 := near _ (hS j)
    have h6 := near₁ _ (mem_filter.mp (hS i)).1
    have h7 := near₁ _ (mem_filter.mp (hS j)).1
    rw [hc] at h4 h5
    rw [same] at h6
    omega
  rcases lt_or_gt_of_ne hij with h | h
  · exact main i j h same
  · exact main j i h same.symm

end CliqueTopology

module

public import Review.CliqueTopologyProof.HandGraph
public import Review.CliqueTopologyProof.HandThree

@[expose] public section

/-! # Numbers with six binary digits one that are no numbers of open sets -/

noncomputable section
namespace CliqueTopology

open Finset CliqueCounts
open scoped Classical

/-- The number is not the number of antichains of an order on at most `m + 3` points. -/
theorem hand_order {α : Type*} [Fintype α] [PartialOrder α] {m a₁ a₂ a₃ a₄ : ℕ} (h₄ : 27 ≤ a₄)
    (h₃₄ : a₄ + 27 ≤ a₃) (h₂₃ : a₃ + 27 ≤ a₂) (h₁₂ : a₂ + 27 ≤ a₁) (close : a₁ + 5 ≤ 2*a₄)
    (far : a₁ + 896 ≤ m) (half : 2*a₁ < m) (hn : Fintype.card α ≤ m+3) :
    #(cliques (inc α)) ≠ 2^m + 2^a₁ + 2^a₂ + 2^a₃ + 2^a₄ + 1 := by
  intro hk
  obtain ⟨C, hc, mx⟩ := largest (inc α)
  have hR : 2^a₁+2^a₂+2^a₃+2^a₄+1 < 2^(a₁+1) := by
    have h := sum_lt (places a₁ a₂ a₃ a₄) fun i j h => by
      have := places_gap h₄ h₃₄ h₂₃ h₁₂ i j h; omega
    rw [places_sum] at h
    exact h
  obtain ⟨W₀, W₁, dis, hW, high, low, small, h1, few, hC⟩ :=
    two_sums hc mx hn (hk.trans (by ring)) (Nat.le_add_left 1 _) hR far
  by_cases h2 : #W₁ ≤ 2
  · exact few_impossible h₄ h₃₄ h₂₃ h₁₂ hW high low h1 h2 few hC
  have h3 : #W₁ = 3 ∧ #W₀ = 0 := by
    have pos := Nat.pow_pos (n := #W₀) (show 0 < 3 by decide)
    have le : 3^#W₀ ≤ 4^#W₀ := Nat.pow_le_pow_left (by decide) _
    have h4 : 2^#W₁ ≤ 2^3 := by
      refine Nat.le_of_mul_le_mul_left (?_ : 3^#W₀ * _ ≤ 3^#W₀ * _) pos
      calc _ ≤ 4^#W₀ * 2^#W₁ := Nat.mul_le_mul_right _ le
        _ ≤ _ := by rw [mul_comm (3^_)]; exact few
    have h5 := (Nat.pow_le_pow_iff_right (by decide)).mp h4
    have h6 : #W₁ = 3 := by omega
    refine ⟨h6, ?_⟩
    by_contra h0
    have := Nat.pow_lt_pow_left (show 3 < 4 by decide) h0
    rw [h6] at few
    omega
  have h0 := card_eq_zero.mp h3.2
  subst h0
  rw [empty_union] at hW
  have hm : #C = m := by
    have e : (outside (inc α) C).filter (fun S => S ⊆ ∅) = {∅} := by
      ext S
      rw [mem_filter, subset_empty, mem_singleton]
      exact ⟨And.right, fun h => ⟨h ▸ empty_outside, h⟩⟩
    rw [e, sum_singleton, common_empty] at high
    exact Nat.pow_right_injective le_rfl high
  exact three_impossible h₄ h₃₄ h₂₃ h₁₂ close half (inc_clique.mp hc) hW h3.1 hm low small

theorem hand_not {m a₁ a₂ a₃ a₄ : ℕ} (h₄ : 27 ≤ a₄) (h₃₄ : a₄ + 27 ≤ a₃) (h₂₃ : a₃ + 27 ≤ a₂)
    (h₁₂ : a₂ + 27 ≤ a₁) (close : a₁ + 5 ≤ 2*a₄) (far : a₁ + 896 ≤ m) (half : 2*a₁ < m) :
    2^m + 2^a₁ + 2^a₂ + 2^a₃ + 2^a₄ + 1 ∉ T (m+3) := by
  intro h
  rw [T_eq (by omega)] at h
  obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp h
  rw [T₀_eq] at h
  obtain ⟨P, h⟩ := h
  rw [inc_count] at h
  exact @hand_order (Fin i) _ P _ _ _ _ _ h₄ h₃₄ h₂₃ h₁₂ close far half
    ((Fintype.card_fin i).trans_le hi.2) h

theorem hand_size {m a₁ a₂ a₃ a₄ : ℕ} (h₄ : 27 ≤ a₄) (h₃₄ : a₄ + 27 ≤ a₃) (h₂₃ : a₃ + 27 ≤ a₂)
    (h₁₂ : a₂ + 27 ≤ a₁) (far : a₁ + 896 ≤ m) :
    2^(m+3-3) < 2^m + 2^a₁ + 2^a₂ + 2^a₃ + 2^a₄ + 1 ∧
      2^m + 2^a₁ + 2^a₂ + 2^a₃ + 2^a₄ + 1 < 2^(m+3-2) := by
  have hR : 2^a₁+2^a₂+2^a₃+2^a₄+1 < 2^(a₁+1) := by
    have h := sum_lt (places a₁ a₂ a₃ a₄) fun i j h => by
      have := places_gap h₄ h₃₄ h₂₃ h₁₂ i j h; omega
    rw [places_sum] at h
    exact h
  have h : 2^(a₁+1) ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show m+3-3 = m by omega, show m+3-2 = m+1 by omega, pow_succ 2 m]
  generalize 2^a₁ = x₁ at *
  generalize 2^a₂ = x₂ at *
  generalize 2^a₃ = x₃ at *
  generalize 2^a₄ = x₄ at *
  omega

end CliqueTopology

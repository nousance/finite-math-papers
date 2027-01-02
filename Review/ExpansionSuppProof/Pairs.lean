module

public import Review.ExpansionProof.Window
public import Review.ExpansionProof.Finite

@[expose] public section

/-! # Two different witnesses

A pair of strict spaces of the same defect meets in a copy system or in a space of
strictly smaller mass. Copy systems lie below the leading families, so all pairs
together are negligible compared with the leading sum.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Filter Real Core Correction Window
open scoped Classical

variable {m n d j : ℕ} {V V' W : Space m} {ρ δ X : ℝ}

theorem inf_cases (hv : V ∈ strict m d) (hv' : V' ∈ strict m d) (hne : V ≠ V') :
    V ⊓ V' ∈ copies m d ∨ fair (V ⊓ V') < cutoff d := by
  obtain ⟨-, hd, -⟩ := mem_strict.mp hv
  obtain ⟨-, hd', -⟩ := mem_strict.mp hv'
  have hl : finrank ℝ ↥(V ⊓ V') < finrank ℝ V := by
    by_contra h
    have h1 : V ⊓ V' = V := Submodule.eq_of_le_of_finrank_le inf_le_left (not_lt.mp h)
    have h2 : V = V' := Submodule.eq_of_le_of_finrank_le (inf_eq_left.mp h1) (by omega)
    exact hne h2
  rw [copies_iff]
  by_cases hf : cutoff d ≤ fair (V ⊓ V')
  · have := defect_le hf
    exact Or.inl ⟨by omega, hf⟩
  · exact Or.inr (not_le.mp hf)

theorem fiber_card (hW : W ∈ copies m d) :
    (((strict m d).offDiag).filter fun p => p.1 ⊓ p.2 = W).card ≤ r W ^ 2 := by
  have hd := (copies_iff.mp hW).1
  rw [r, sq, ← card_product]
  refine card_le_card fun p hp => ?_
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  obtain ⟨h1, h2, -⟩ := mem_offDiag.mp hp
  have aux : ∀ V ∈ strict m d, W ≤ V →
      V ∈ (pool false m).filter fun V => W ≤ V ∧ finrank ℝ V = finrank ℝ W + 1 := by
    intro V hV hl
    obtain ⟨hs, hd', -⟩ := mem_strict.mp hV
    exact mem_filter.mpr ⟨mem_sign_pool.mpr hs, hl, by omega⟩
  exact mem_product.mpr ⟨aux _ h1 (he ▸ inf_le_left), aux _ h2 (he ▸ inf_le_right)⟩

theorem power_nonneg (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (n : ℕ) (V : Space m) :
    0 ≤ power n ρ δ V :=
  pow_nonneg (Strips.mass_nonneg h0 (pos_nonneg h1 hδ) (neg_nonneg h1 hδ) V) n

/-- The expected number of ordered pairs of different left witnesses. -/
def pairs (m d n : ℕ) (ρ δ : ℝ) : ℝ := ∑ p ∈ (strict m d).offDiag, power n ρ δ (p.1 ⊓ p.2)

theorem pairs_le (hm : m ≤ n) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (hX : UpperBounds.FamilyBound false d n ρ δ X) {c : ℝ}
    (hc : ∀ V ∈ strict m d, ∀ V' ∈ strict m d, fair (V ⊓ V') < cutoff d →
      power n ρ δ (V ⊓ V') ≤ c) (hc0 : 0 ≤ c) :
    pairs m d n ρ δ ≤ UpperBounds.coeffCap d * X + ((strict m d).card : ℝ)^2 * c := by
  have hcap : 0 < UpperBounds.coeffCap d := by unfold UpperBounds.coeffCap; positivity
  have key : ∀ V ∈ copies m d, UpperBounds.eligible false d V ∧
      |(r V : ℝ)^2 / UpperBounds.coeffCap d| ≤ UpperBounds.coeffCap d := by
    intro V hV
    refine ⟨UpperBounds.copies_eligible hV, ?_⟩
    have hr : (r V : ℝ) ≤ UpperBounds.coeffCap d := by
      have h := coefficient_le hV (Or.inl rfl : (0:ℝ) = 0 ∨ (0:ℝ) = 1)
      change _ ≤ UpperBounds.coeffCap d at h
      have := (abs_le.mp h).1
      linarith [Nat.cast_nonneg (α := ℝ) (extra V).card]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hcap, sq]
    exact mul_le_mul hr hr (Nat.cast_nonneg _) hcap.le
  have hf := (le_abs_self _).trans (hX hm (copies m d) (fun V => (r V : ℝ)^2 / UpperBounds.coeffCap d) key
    n (Nat.sub_le n 1) le_rfl)
  have hs : ∑ V ∈ copies m d, (r V : ℝ)^2 / UpperBounds.coeffCap d * power n ρ δ V =
      (∑ V ∈ copies m d, (r V : ℝ)^2 * power n ρ δ V) / UpperBounds.coeffCap d := by
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs, div_le_iff₀ hcap] at hf
  unfold pairs
  rw [← sum_filter_add_sum_filter_not _ (fun p => p.1 ⊓ p.2 ∈ copies m d)]
  refine add_le_add ?_ ?_
  · rw [← sum_fiberwise_of_maps_to (t := copies m d) (g := fun p : Space m × Space m => p.1 ⊓ p.2)
      (fun p hp => (mem_filter.mp hp).2), mul_comm]
    refine (sum_le_sum fun W hW => ?_).trans hf
    rw [sum_congr rfl fun p hp => congrArg (power n ρ δ) (mem_filter.mp hp).2, sum_const,
      nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (power_nonneg h0 h1 hδ n W)
    refine le_trans ?_ (show ((r W ^ 2 : ℕ) : ℝ) ≤ _ by push_cast; exact le_rfl)
    refine Nat.cast_le.mpr ((card_le_card ?_).trans (fiber_card hW))
    exact filter_subset_filter _ (filter_subset _ _)
  · refine (sum_le_card_nsmul _ _ c fun p hp => ?_).trans ?_
    · obtain ⟨hp, hn⟩ := mem_filter.mp hp
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hp
      exact hc _ h1 _ h2 ((inf_cases h1 h2 h3).resolve_left hn)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hc0
      rw [← Nat.cast_pow]
      refine Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans ?_)
      rw [offDiag_card, sq]
      exact Nat.sub_le _ _

end FiniteMath.Boundary.Expansion.Supp
end

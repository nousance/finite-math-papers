module

public import Review.ExpansionProof.WindowLowerBounds
public import Review.ExpansionProof.Leaders
public import Review.ExpansionProof.WindowMarkedPlace

@[expose] public section

/-! # Locating each leading scale in the actual positive sum -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window.LowerBound

open Finset Filter Real Core Correction
open scoped Classical

variable {d j n s : ℕ} {ρ δ g : ℝ}

/-- The marked family at one support size is counted once. Its parent is
the span of the accepted signs. -/
theorem marked_le (d s : ℕ) (hp : ∀ V : Space (n - j), 0 ≤ power n ρ δ V) :
    ∑ V ∈ markedAt (n - j) d s, power n ρ δ V ≤ markedSum (n - j) d n ρ δ := by
  rw [← sum_markedAt, markedSum]
  exact sum_le_sum fun W _ =>
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun V _ _ => hp V)

/-- A leading scale is realized by a family with at least one member
per choice of active labels. Its contribution is bounded by the whole
leading sum, which includes the principal-side multiplicity. -/
theorem realize (hd : 0 < d)
    (hcount : ∀ s, d + 2 ≤ s → s ≤ 2*d + 2 → 0 < Marked.count d s)
    (hl : leader d s g) (hp : ∀ V : Space (n - j), 0 ≤ power n ρ δ V) :
    ∃ F : Finset (Space (n - j)), (n - j).choose s ≤ F.card ∧
      (∀ V ∈ F, fair V = cutoff d ∧ (active V).card = s ∧ gain V = g) ∧
      ∑ V ∈ F, power n ρ δ V ≤ main d j n ρ δ := by
  have hL : 0 ≤ ∑ V ∈ Leaders.large (n - j) d, power n ρ δ V :=
    sum_nonneg fun V _ => hp V
  have hU : 0 ≤ ∑ V ∈ Leaders.middle (n - j) d, power n ρ δ V :=
    sum_nonneg fun V _ => hp V
  have hM : 0 ≤ markedSum (n - j) d n ρ δ :=
    sum_nonneg fun _ _ => sum_nonneg fun V _ => hp V
  have hc : 1 ≤ c j := by unfold c; split <;> norm_num
  have hsum := le_mul_of_one_le_left (add_nonneg (add_nonneg hL hU) hM) hc
  rcases hl with ⟨hd', rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hs, hs', rfl⟩
  · refine ⟨_, Leaders.large_lower (n - j) hd', ?_, le_trans ?_ hsum⟩
    · intro V hv
      obtain ⟨hsp, ha⟩ := Leaders.mem_large.mp hv
      exact ⟨(mem_spanned.mp hsp).2.2, ha, Leaders.gain_large hv⟩
    · exact (le_add_of_nonneg_right hU).trans (le_add_of_nonneg_right hM)
  · refine ⟨_, Leaders.middle_lower (n - j) hd, ?_, le_trans ?_ hsum⟩
    · intro V hv
      obtain ⟨hsp, ha, hg⟩ := Leaders.mem_middle.mp hv
      exact ⟨(mem_spanned.mp hsp).2.2, ha, hg⟩
    · exact (le_add_of_nonneg_left hL).trans (le_add_of_nonneg_right hM)
  · refine ⟨markedAt (n - j) d s, ?_, ?_,
      (marked_le d s hp).trans ((le_add_of_nonneg_left (add_nonneg hL hU)).trans hsum)⟩
    · rw [card_markedAt]
      exact Nat.le_mul_of_pos_right _ (hcount s hs hs')
    · intro V hv
      obtain ⟨_, _, hg, ha⟩ := mem_markedAt.mp hv
      exact ⟨markedAt_fair hv, ha, hg⟩

theorem of_counts
    (hcount : ∀ d s, 1 ≤ d → d + 2 ≤ s → s ≤ 2*d + 2 → 0 < Marked.count d s) :
    Lower := by
  intro d j hd _ T
  obtain ⟨C, w, hC, hw, h⟩ := family d j (2*d + 4) T
  refine ⟨C, w, hC, hw, ?_⟩
  filter_upwards [h] with n hn
  intro ρ δ hr hr' hδ s g hl
  obtain ⟨hp, hb⟩ := hn ρ δ hr hr' hδ
  obtain ⟨F, hc, hv, ht⟩ := realize hd (fun k => hcount d k hd) hl hp
  have hs : s ≤ 2*d + 4 := by
    rcases hl with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  exact (hb s g F hs hc hv).trans (mul_le_mul_of_nonneg_left ht hC.le)

end FiniteMath.Boundary.Expansion.Window.LowerBound
end

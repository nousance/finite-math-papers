module

public import Review.ExpansionProof.WindowDefs

@[expose] public section

/-! # Finite maximum over the discarded support and gain bounds -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window.UpperBounds

open Finset Filter Real Core Correction
open scoped Classical

variable {n d s : ℕ} {ρ g : ℝ} {sharp : Bool}

theorem support_cap (h : discarded sharp d s g) : s ≤ 2*d+3 := by
  rcases h.2.2 with h | h <;> omega

private def gains : Finset ℝ := {0, 1, 3/2}

/-- Enlarging the gain to the appropriate endpoint leaves only three
possible numerical gains. In the sharpness calculation the six-label
endpoint becomes one after the gain 3/2 lifts have been extracted. -/
private theorem endpoint (h : discarded sharp d s g) :
    ∃ u ∈ gains, discarded sharp d s u ∧ g ≤ u := by
  by_cases hz : g = 0
  · exact ⟨g, by simp [hz, gains], h, le_rfl⟩
  have hd : d ≠ 1 := fun hd => hz (h.2.1 hd)
  rcases h with ⟨hs, _, ⟨hs', hg, hsharp⟩ | ⟨_, _, he⟩⟩
  · by_cases ht : sharp = true ∧ s = 6
    · exact ⟨1, by simp [gains],
        ⟨hs, fun he => (hd he).elim, Or.inl ⟨hs', by norm_num, fun _ _ => le_rfl⟩⟩,
        hsharp ht.1 ht.2⟩
    · exact ⟨3/2, by simp [gains], ⟨hs, fun he => (hd he).elim,
        Or.inl ⟨hs', le_rfl, fun h₁ h₂ => (ht ⟨h₁, h₂⟩).elim⟩⟩, hg⟩
  · exact (hz he).elim

/-- This maximum also exists if no discarded spaces occur in a particular
dimension. The comparison set contains the zero-gain lower endpoint. -/
theorem maximum (sharp : Bool) (d n : ℕ) (hρ : 0 ≤ ρ) :
    ∃ s : ℕ, ∃ g : ℝ, discarded sharp d s g ∧
      ∀ i : ℕ, ∀ u : ℝ, discarded sharp d i u → scale d n ρ i u ≤ scale d n ρ s g := by
  let F := ((range (2*d+4)) ×ˢ gains).filter fun z => discarded sharp d z.1 z.2
  have hm {i : ℕ} {u : ℝ} (hu : u ∈ gains) (hd : discarded sharp d i u) : (i, u) ∈ F :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (support_cap hd)), hu⟩, hd⟩
  have hF : F.Nonempty :=
    ⟨(d+2, 0), hm (by simp [gains])
      ⟨le_rfl, fun _ => rfl, Or.inl ⟨by omega, by norm_num, fun _ _ => zero_le_one⟩⟩⟩
  obtain ⟨z, hz, hmax⟩ := F.exists_max_image (fun z => scale d n ρ z.1 z.2) hF
  refine ⟨z.1, z.2, (mem_filter.mp hz).2, ?_⟩
  intro i u hd
  obtain ⟨v, hv, hd', huv⟩ := endpoint hd
  refine le_trans ?_ (hmax (i, v) (hm hv hd'))
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add le_rfl ?_))
    (by unfold cutoff; positivity)
  exact mul_le_mul_of_nonneg_right (sub_le_sub huv le_rfl) (by positivity)

end FiniteMath.Boundary.Expansion.Window.UpperBounds
end

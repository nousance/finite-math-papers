module

public import Review.ExpansionProof.WindowMarkedPlace

@[expose] public section

/-! # The maximal-gain term grouped by its active support -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Finset Core Correction
open scoped Classical

variable {B : Type*} [AddCommMonoid B]

theorem sum_marked_sizes (m d : ℕ) (f : Space m → B) :
    (∑ W ∈ copies m d, ∑ V ∈ marked W, f V) =
      ∑ s ∈ Profile.sizes d, ∑ V ∈ markedAt m d s, f V := by
  have ht : ∀ W ∈ copies m d, (active W).card ∈ Profile.sizes d :=
    fun _ hW => Profile.mem_sizes.mpr (copies_support hW)
  rw [← sum_fiberwise_of_maps_to ht]
  exact sum_congr rfl fun s _ => sum_parentsAt m d s f

theorem total_marked (m d : ℕ) :
    (∑ W ∈ copies m d, (marked W).card) =
      ∑ s ∈ Profile.sizes d, m.choose s * Marked.count d s := by
  simpa only [sum_const, smul_eq_mul, mul_one, card_markedAt] using
    sum_marked_sizes m d (fun _ => (1 : ℕ))

theorem markedSum_sizes (m d n : ℕ) (ρ δ : ℝ) :
    markedSum m d n ρ δ =
      ∑ s ∈ Profile.sizes d, ∑ V ∈ markedAt m d s, power n ρ δ V :=
  sum_marked_sizes m d (power n ρ δ)

/-- In the transition polynomial the exponent is written d+2+i, for 0 ≤ i ≤ d. -/
theorem sizes_sum_range (d : ℕ) (f : ℕ → B) :
    (∑ s ∈ Profile.sizes d, f s) = ∑ i ∈ range (d+1), f (d+2+i) := by
  symm
  refine sum_bij (fun i _ => d+2+i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_range] at hi
    exact Profile.mem_sizes.mpr (by omega)
  · exact fun _ _ _ _ h => Nat.add_left_cancel h
  · intro s hs
    obtain ⟨h₁, h₂⟩ := Profile.mem_sizes.mp hs
    exact ⟨s-(d+2), mem_range.mpr (by omega), by omega⟩

theorem markedSum_eq (m d n : ℕ) (ρ δ : ℝ) :
    markedSum m d n ρ δ =
      ∑ i ∈ range (d+1), ∑ V ∈ markedAt m d (d+2+i), power n ρ δ V := by
  rw [markedSum_sizes, sizes_sum_range]

theorem markedSum_choose (m d n : ℕ) (ρ δ : ℝ) :
    markedSum m d n ρ δ =
      ∑ i ∈ range (d+1), (m.choose (d+2+i) : ℝ) *
        ∑ V ∈ markedAt (d+2+i) d (d+2+i), power n ρ δ V := by
  rw [markedSum_eq]
  exact sum_congr rfl fun i _ => power_markedAt m d (d+2+i) n ρ δ

/-- A coefficient can be nonzero only on the indicated support interval. -/
theorem count_eq_zero_of_outside {d s : ℕ} (hs : s ∉ Profile.sizes d) :
    Marked.count d s = 0 := by
  rw [← card_markedAt_full, card_eq_zero, eq_empty_iff_forall_notMem]
  exact fun _ hv => hs (markedAt_support hv)

/-- Positivity on fixed labels is sufficient for each admissible placement. -/
theorem markedAt_nonempty {m d s : ℕ} (hm : s ≤ m) (hs : 0 < Marked.count d s) :
    (markedAt m d s).Nonempty := by
  rw [← card_pos, card_markedAt]
  exact Nat.mul_pos (Nat.choose_pos hm) hs

theorem exists_marked {m d s : ℕ} (hm : s ≤ m) (hs : 0 < Marked.count d s) :
    ∃ W ∈ copies m d, (active W).card = s ∧ (marked W).Nonempty := by
  obtain ⟨V, hv⟩ := markedAt_nonempty hm hs
  obtain ⟨W, hw, hv, ha⟩ := markedAt_iff.mp hv
  exact ⟨W, hw, ha, V, hv⟩

end FiniteMath.Boundary.Expansion.Window
end

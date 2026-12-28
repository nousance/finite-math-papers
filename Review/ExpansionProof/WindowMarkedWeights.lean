module

public import Review.ExpansionProof.WindowMarked
public import Review.ExpansionProof.Marked

@[expose] public section

/-!
# Counting the marked family with weights on the parent support

Restriction to an active set preserves the actual probability for any
normalized entry law. This permits summing with arbitrary support weights,
including indicator functions selecting just one end of the support range.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Finset Core Correction
open scoped Classical

variable {B : Type*} [AddCommMonoid B]

theorem weighted_marked_count (m d : ℕ) (w : ℕ → B) :
    (∑ W ∈ copies m d, (marked W).card • w (active W).card) =
      ∑ s ∈ Profile.sizes d, (m.choose s * Marked.count d s) • w s := by
  have ht : ∀ W ∈ copies m d, (active W).card ∈ Profile.sizes d :=
    fun _ hW => Profile.mem_sizes.mpr (copies_support hW)
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun s _ => ?_
  rw [← card_parentsAt, sum_smul]
  exact sum_congr rfl fun W hw => by rw [(mem_filter.mp hw).2]

theorem weighted_marked_sum (m d : ℕ) (w : ℕ → ℝ) (f : Space m → ℝ) :
    (∑ W ∈ copies m d, w (active W).card * ∑ V ∈ marked W, f V) =
      ∑ s ∈ Profile.sizes d, w s * ∑ V ∈ markedAt m d s, f V := by
  have ht : ∀ W ∈ copies m d, (active W).card ∈ Profile.sizes d :=
    fun _ hW => Profile.mem_sizes.mpr (copies_support hW)
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_parentsAt, mul_sum]
  exact sum_congr rfl fun W hw => by rw [(mem_filter.mp hw).2]

/-- All original orientations are retained through the probability calculation. -/
theorem weighted_marked_power (m d n : ℕ) (ρ δ : ℝ) (w : ℕ → ℝ) :
    (∑ W ∈ copies m d, w (active W).card * ∑ V ∈ marked W, power n ρ δ V) =
      ∑ s ∈ Profile.sizes d, w s *
        ((m.choose s : ℝ) * ∑ W ∈ Partition.fullFamily s (d+1),
          ∑ V ∈ marked W, power n ρ δ V) := by
  rw [weighted_marked_sum]
  refine sum_congr rfl fun s _ => ?_
  have he : (copies s d).filter (fun W => (active W).card = s) =
      Partition.fullFamily s (d+1) := by
    ext W
    rw [mem_filter, Partition.fullFamily, mem_filter, Partition.family_succ]
    exact and_congr_right fun _ => ⟨fun h => eq_univ_of_card _ (by rwa [Fintype.card_fin]),
      fun h => by rw [h, card_fin]⟩
  rw [power_markedAt, ← sum_parentsAt, he]

theorem markedAt_choose_le (m : ℕ) {d s : ℕ} (hp : 0 < Marked.count d s) :
    m.choose s ≤ (markedAt m d s).card := by
  rw [card_markedAt]
  exact Nat.le_mul_of_pos_right _ hp

/-- There is at least one placement for every admissible set of labels. -/
theorem markedAt_set_nonempty {m d s : ℕ} {I : Finset (Fin m)} (h : I.card = s)
    (hp : 0 < Marked.count d s) : ∃ V ∈ markedAt m d s, active V = I := by
  obtain ⟨V, hv⟩ := markedAt_nonempty le_rfl hp
  exact ⟨_, (markedAt_inflate h V).mpr hv⟩

/-- Each size in the range occurs on every possible choice of its labels. -/
theorem marked_support_iff {m d : ℕ} (hd : 1 ≤ d) (I : Finset (Fin m)) :
    (∃ W ∈ copies m d, active W = I ∧ (marked W).Nonempty) ↔ I.card ∈ Profile.sizes d := by
  constructor
  · rintro ⟨W, hw, rfl, -⟩
    exact Profile.mem_sizes.mpr (copies_support hw)
  · intro hs
    obtain ⟨hl, hu⟩ := Profile.mem_sizes.mp hs
    obtain ⟨V, hv, ha⟩ := markedAt_set_nonempty (I := I) rfl (Marked.count_pos hd hl hu)
    obtain ⟨W, hw, hv, -⟩ := markedAt_iff.mp hv
    exact ⟨W, hw, (marked_active hw hv).symm.trans ha, V, hv⟩

theorem markedAt_nonempty_iff {m d s : ℕ} (hd : 1 ≤ d) :
    (markedAt m d s).Nonempty ↔ s ∈ Profile.sizes d ∧ s ≤ m := by
  constructor
  · rintro ⟨V, hv⟩
    have h := card_le_univ (active V)
    rw [(mem_markedAt.mp hv).2.2.2, Fintype.card_fin] at h
    exact ⟨markedAt_support hv, h⟩
  · rintro ⟨hs, hm⟩
    obtain ⟨hl, hu⟩ := Profile.mem_sizes.mp hs
    exact markedAt_nonempty hm (Marked.count_pos hd hl hu)

theorem markedAt_normalized (m d s : ℕ) :
    ((markedAt m d s).card : ℝ) / s.factorial = (m.choose s : ℝ) * Marked.coeff d s := by
  rw [card_markedAt, Nat.cast_mul, Marked.coeff, mul_div_assoc]

theorem markedAt_bottom (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((markedAt m d (d+2)).card : ℝ) / (d+2).factorial =
      (m.choose (d+2) : ℝ) * (2^(d+1) * (2^d-1) / (d+1).factorial) := by
  rw [markedAt_normalized, Marked.coeff_bottom hd]

theorem markedAt_top (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((markedAt m d (2*d+2)).card : ℝ) / (2*d+2).factorial =
      (m.choose (2*d+2) : ℝ) * (2 / (d-1).factorial) := by
  rw [markedAt_normalized, Marked.coeff_top hd]

end FiniteMath.Boundary.Expansion.Window
end

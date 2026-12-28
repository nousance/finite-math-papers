module

public import Review.ExpansionProof.WindowDefs
public import Review.ExpansionProof.GainCorrection

@[expose] public section

/-! # The marked extra spaces as a family of actual subspaces -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Finset Core Correction
open scoped Classical

variable {m d s : ℕ} {W V : Space m} {B : Type*} [AddCommMonoid B]

theorem mem_marked : V ∈ marked W ↔ V ∈ extra W ∧ gain V = 2 := mem_filter

theorem marked_fair (hW : W ∈ copies m d) (hV : V ∈ marked W) :
    fair V = cutoff d :=
  extra_fair hW (mem_marked.mp hV).1

theorem marked_active (hW : W ∈ copies m d) (hV : V ∈ marked W) :
    active V = active W :=
  extra_active hW (mem_marked.mp hV).1

theorem marked_support (hW : W ∈ copies m d) (hV : V ∈ marked W) :
    d+2 ≤ (active V).card ∧ (active V).card ≤ 2*d+2 :=
  extra_support hW (mem_marked.mp hV).1

/-- The span of the accepted signs recovers the unique parent. -/
theorem sum_extra (m d : ℕ) (f : Space m → B) :
    (∑ W ∈ copies m d, ∑ V ∈ extra W, f V) =
      ∑ V ∈ (principal m d).filter (fun V => signSpan V ≠ V), f V := by
  let N := (principal m d).filter (fun V => signSpan V ≠ V)
  have ht : ∀ V ∈ N, signSpan V ∈ copies m d :=
    fun _ h => copies_of_nonspanning (mem_filter.mp h).1 (mem_filter.mp h).2
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun W hW => ?_
  congr 1
  ext V
  rw [extra_iff hW, mem_filter, show N = _ from rfl, mem_filter]
  tauto

def markedAt (m d s : ℕ) : Finset (Space m) :=
  (principal m d).filter fun V => signSpan V ≠ V ∧ gain V = 2 ∧ (active V).card = s

theorem mem_markedAt :
    V ∈ markedAt m d s ↔
      V ∈ principal m d ∧ signSpan V ≠ V ∧ gain V = 2 ∧ (active V).card = s := mem_filter

theorem markedAt_iff :
    V ∈ markedAt m d s ↔
      ∃ W ∈ copies m d, V ∈ marked W ∧ (active W).card = s := by
  rw [mem_markedAt]
  constructor
  · rintro ⟨hp, hn, hg, hs⟩
    have hw := copies_of_nonspanning hp hn
    have hv := (extra_iff hw).mpr ⟨hp, hn, rfl⟩
    exact ⟨_, hw, mem_marked.mpr ⟨hv, hg⟩, by rw [← extra_active hw hv, hs]⟩
  · rintro ⟨W, hw, hv, hs⟩
    obtain ⟨he, hg⟩ := mem_marked.mp hv
    obtain ⟨hp, hn, -⟩ := (extra_iff hw).mp he
    exact ⟨hp, hn, hg, by rw [extra_active hw he, hs]⟩

theorem markedAt_fair (hV : V ∈ markedAt m d s) : fair V = cutoff d := by
  obtain ⟨_, hw, hv, -⟩ := markedAt_iff.mp hV
  exact marked_fair hw hv

theorem markedAt_support (hV : V ∈ markedAt m d s) : s ∈ Profile.sizes d := by
  obtain ⟨_, hw, _, rfl⟩ := markedAt_iff.mp hV
  exact Profile.mem_sizes.mpr (copies_support hw)

/-- Group the marked spaces either by their own support or that of the parent. -/
theorem sum_markedAt (m d s : ℕ) (f : Space m → B) :
    (∑ W ∈ copies m d, ∑ V ∈ (marked W).filter (fun V => (active V).card = s), f V) =
      ∑ V ∈ markedAt m d s, f V := by
  have ht : ∀ V ∈ markedAt m d s, signSpan V ∈ copies m d := fun V h =>
    copies_of_nonspanning (mem_markedAt.mp h).1 (mem_markedAt.mp h).2.1
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun W hW => ?_
  congr 1
  ext V
  rw [mem_filter, mem_marked, extra_iff hW, mem_filter, mem_markedAt]
  tauto

theorem sum_parentsAt (m d s : ℕ) (f : Space m → B) :
    (∑ W ∈ (copies m d).filter (fun W => (active W).card = s), ∑ V ∈ marked W, f V) =
      ∑ V ∈ markedAt m d s, f V := by
  rw [← sum_markedAt, sum_filter]
  refine sum_congr rfl fun W hw => ?_
  rw [sum_filter, ite_sum_zero]
  refine sum_congr rfl fun V hv => ?_
  rw [marked_active hw hv]

end FiniteMath.Boundary.Expansion.Window
end

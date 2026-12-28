module

public import Review.CliqueWindowProof.Excluded
public import Review.CliqueWindowProof.Reduced

@[expose] public section

/-! # The lemma on windows, inside a larger frame -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

/-- Points of a window added on one side of a frame. -/
theorem window_added {κ j w v ν : ℕ} {X : Type} [Fintype X] (F : Frame (Fin κ) X) (side : Prop)
    (hκ : j + w ≤ κ) (low : ∀ x, (0 < F.level x ↔ side) → ∀ c ∈ F.sees x, c.val < j) (hv : v < 2^w)
    (few : min (Windows.cap w) (ones v) ≤ ν) (many : ν ≤ ones v) :
    ∃ F' : Frame (Fin κ) (X ⊕ Fin ν),
      (∀ x, F'.level (.inl x) = F.level x ∧ F'.sees (.inl x) = F.sees x) ∧
      (∀ i, (0 < F'.level (.inr i) ↔ side) ∧ (∀ c : Fin κ, c.val < j → c ∈ F'.sees (.inr i)) ∧
        ∀ c ∈ F'.sees (.inr i), c.val < j+w) ∧ F'.count = F.count + 2^j*v := by
  obtain ⟨G, g1, g2, g3, g4⟩ := Windows.window hκ hv few many
  obtain ⟨F', f1, f2, f3⟩ := F.merge side G g1 fun x hx y c hc => g2 y c (low x hx c hc)
  refine ⟨F', f1, fun i => ⟨(f2 i).1, ?_, ?_⟩, ?_⟩
  · rw [(f2 i).2]
    exact g2 i
  · rw [(f2 i).2]
    exact g3 i
  · rw [Frame.count, Frame.count, f3, g4, add_assoc]

/-- The same frame seen from the other side. -/
theorem Frame.flip {C X : Type} [Fintype C] [Fintype X] (F : Frame C X) :
    ∃ G : Frame C X, (∀ x, G.level x = -F.level x) ∧ G.meeting = F.meeting := by
  let G : Frame C X :=
    { level := fun x => -F.level x
      sees := F.sees
      level_ne := fun x => neg_ne_zero.mpr (F.level_ne x)
      nested := fun x y side near => by
        rw [abs_neg, abs_neg] at near
        refine F.nested x y ?_ near
        have h1 := F.level_ne x
        have h2 := F.level_ne y
        constructor
        · intro h
          by_contra hy
          have := side.mpr (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hy) h2))
          linarith
        · intro h
          by_contra hx
          have := side.mp (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hx) h1))
          linarith }
  refine ⟨G, fun _ => rfl, ?_⟩
  rw [G.meeting_eq, F.meeting_eq]
  have : G.Flat = F.Flat := by
    funext S
    refine propext (forall₂_congr fun x _ => forall₂_congr fun y _ => ?_)
    exact neg_inj
  rw [this]
  rfl

/-- The only value below 512 that four points on one side of nine core points do not reach. -/
theorem missing_value : {v : ℕ | v < 512 ∧ ¬∃ ν ≤ 4, ∃ F : Frame (Fin 9) (Fin ν),
    (∀ x y, 0 < F.level x ↔ 0 < F.level y) ∧ F.meeting = v} = {507} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h7
    refine h2 ⟨min 4 (ones v), min_le_left _ _, ?_⟩
    obtain ⟨G, g1, -, -, g4⟩ : Fits 9 0 9 v (min 4 (ones v)) := by
      rcases Nat.lt_or_ge (ones v) 4 with h | h
      · rw [min_eq_right h.le]
        exact Fits.singles le_rfl h1
      · rw [min_eq_left h]
        exact Windows.short le_rfl le_rfl h1 h (by rw [ite_eq_left ⟨rfl, h7⟩])
    exact ⟨G, fun x y => ⟨fun _ => g1 y, fun _ => g1 x⟩, by rw [g4]; simp⟩
  · rintro rfl
    refine ⟨by decide, ?_⟩
    rintro ⟨ν, hν, F, side, hF⟩
    by_cases up : ∀ x, 0 < F.level x
    · exact Windows.excluded hν F up hF
    · push Not at up
      obtain ⟨x, hx⟩ := up
      obtain ⟨G, g1, g2⟩ := F.flip
      refine Windows.excluded hν G (fun y => ?_) (g2.trans hF)
      rw [g1]
      refine neg_pos.mpr (lt_of_le_of_ne (not_lt.mp fun h => ?_) (F.level_ne y))
      exact absurd ((side y x).mp h) (not_lt.mpr hx)

end CliqueTopology

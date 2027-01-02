module

public import Review.ProductBoundaryProof.Final
public import Review.ProductSupportProof.Area

@[expose] public section

/-! # The example at rank six -/

noncomputable section
namespace SignProjection.Boundary

open Set SignProjection.Quota

/-- All words of a length. -/
def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).flatMap fun w => [true :: w, false :: w]

theorem mem_allWords : ∀ w : List Bool, w ∈ allWords w.length
  | [] => List.mem_singleton.2 rfl
  | x :: w => List.mem_flatMap.2 ⟨w, mem_allWords w, by cases x <;> simp⟩

theorem six_check : ∀ w ∈ allWords 6, run w (1,1) = (18, 20) →
    w = [true, true, true, true, false, false] ∨ w = [false, true, true, true, false, false] := by
  decide +kernel

theorem six_words : words 6 (18, 20) = {[true, true, true, true, false, false]} := by
  ext w
  constructor
  · rintro ⟨hw, n, r⟩
    rcases six_check w (hw ▸ mem_allWords w) r with h | h
    · exact h
    · exact absurd (n.1 _ _ _ h) (by decide)
  · rintro rfl
    exact ⟨rfl, ⟨fun x y u e => by simp at e; rw [e.1, e.2.1], by decide⟩, by decide⟩

/-- There are at least as many stable sets as columns that may be omitted. -/
theorem first_le {w : List Bool} {k e q : ℕ} (n : Norm w) (hq : (run w (1,1)).2 = q)
    (f : First w k e) : k ≤ q := by
  have l := (least_first _ le_rfl n.1 f).1
  have := (l.1 (1, 0) (.inl one_ne_zero)).trans (Finset.card_le_card (support_sub w _))
  have b := stables_bij (w := w) rfl
  have i := b.injOn.ncard_image
  rw [b.image_eq, ncard_coe_finset, ncard_coe_finset] at i
  have r := run_wordOf (places w) w.length
  rw [wordOf_places] at r
  rw [← hq, r]
  exact this.trans i.le

end SignProjection.Boundary

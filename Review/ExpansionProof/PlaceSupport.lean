module

public import Review.ExpansionProof.PlaceProduct

@[expose] public section

/-! # Restriction to the active coordinates

Fix a set of labels `I` and a numbering by `Fin s`. Extension imposes no
conditions on its complement. Every subspace supported inside `I` is
recovered exactly from the restriction, including its sign count, fair
mass, and defect. Closure lifts when the sign section is nonempty.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Place

open Module Finset Core
open scoped Classical

variable {m s : ℕ} {I : Finset (Fin m)} (h : I.card = s)
  (U : Space s) (V : Space m)

def outside : Fin (m - s) ≃ {i : Fin m // i ∉ I} :=
  (Fintype.equivFinOfCardEq (show Fintype.card {i : Fin m // i ∉ I} = m - s by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, h])).symm

/-- Fix one numbering of the selected coordinates and one of their complement.
No choice of numbering is counted as part of a placement. -/
def labels : Fin s ⊕ Fin (m - s) ≃ Fin m :=
  (Equiv.sumCongr (equivFinOfCardEq h).symm (outside h)).trans (Equiv.sumCompl (· ∈ I))

theorem labels_inl (i : Fin s) : labels h (.inl i) ∈ I :=
  ((equivFinOfCardEq h).symm i).property

theorem labels_inr (i : Fin (m - s)) : labels h (.inr i) ∉ I := by
  exact (outside h i).property

theorem mem_iff_inl {i : Fin m} : i ∈ I ↔ ∃ j, labels h (.inl j) = i := by
  constructor
  · intro hi
    obtain ⟨j, rfl⟩ := (labels h).surjective i
    cases j with
    | inl j => exact ⟨j, rfl⟩
    | inr j => exact (labels_inr h j hi).elim
  · rintro ⟨j, rfl⟩
    exact labels_inl h j

def inflate : Space m := join (labels h) U ⊤

def shrink : Space s := left (labels h) V

theorem mem_inflate {x : Fin m → ℝ} :
    x ∈ inflate h U ↔ projLeft (labels h) x ∈ U := by
  rw [inflate, mem_join]
  simp

@[simp] theorem shrink_inflate : shrink h (inflate h U) = U :=
  left_join _ _ _

theorem inflate_shrink (ha : active V ⊆ I) : inflate h (shrink h V) = V := by
  ext x
  rw [mem_inflate]
  constructor
  · rintro ⟨y, hy, he⟩
    refine (mem_iff_of_active_eq (V := V) (x := y) ?_).mp hy
    intro i hi
    obtain ⟨j, rfl⟩ := (mem_iff_inl h).mp (ha hi)
    exact congrFun he j
  · exact fun hx => ⟨x, hx, rfl⟩

theorem active_inflate : active (inflate h U) = I ↔ active U = univ := by
  constructor
  · intro ha
    refine eq_univ_of_forall fun i => (active_inl (labels h) U ⊤ i).mp ?_
    change labels h (.inl i) ∈ active (inflate h U)
    rw [ha]
    exact labels_inl h i
  · intro ha
    ext i
    obtain ⟨j, rfl⟩ := (labels h).surjective i
    rw [inflate]
    cases j with
    | inl j => rw [active_inl, ha]; exact iff_of_true (mem_univ _) (labels_inl h _)
    | inr j => rw [active_inr]; exact iff_of_false (by simp) (labels_inr h _)

theorem active_shrink (ha : active V = I) : active (shrink h V) = univ := by
  rw [← active_inflate h, inflate_shrink h V ha.le, ha]

theorem dim_inflate : finrank ℝ (inflate h U) = finrank ℝ U + (m - s) := by
  rw [inflate, dim_join, finrank_top, finrank_pi, Fintype.card_fin]

theorem defect_inflate (d : ℕ) :
    finrank ℝ (inflate h U) + d = m ↔ finrank ℝ U + d = s := by
  rw [dim_inflate]
  have := size (labels h)
  omega

theorem dim_shrink (ha : active V ⊆ I) :
    finrank ℝ V = finrank ℝ (shrink h V) + (m - s) := by
  rw [← dim_inflate h, inflate_shrink h V ha]

theorem defect_shrink (ha : active V ⊆ I) (d : ℕ) :
    finrank ℝ (shrink h V) + d = s ↔ finrank ℝ V + d = m := by
  rw [← defect_inflate h, inflate_shrink h V ha]

theorem card_top (n : ℕ) : (accepted (⊤ : Space n)).card = 2 ^ n := by
  simp [accepted]

theorem card_inflate : (accepted (inflate h U)).card = (accepted U).card * 2 ^ (m - s) := by
  rw [inflate, card_join, card_top]

theorem card_shrink (ha : active V ⊆ I) :
    (accepted V).card = (accepted (shrink h V)).card * 2 ^ (m - s) := by
  rw [← card_inflate h, inflate_shrink h V ha]

@[simp] theorem fair_inflate : fair (inflate h U) = fair U := by
  have ht (n : ℕ) : fair (⊤ : Space n) = 1 := by
    rw [fair, card_top]
    push_cast
    exact div_self (by positivity)
  rw [inflate, fair_join, ht, mul_one]

theorem fair_shrink (ha : active V ⊆ I) : fair (shrink h V) = fair V := by
  rw [← fair_inflate h, inflate_shrink h V ha]

theorem span_top (n : ℕ) : signSpan (⊤ : Space n) = ⊤ := by
  apply span_eq_of_strict
  rw [finrank_top, finrank_pi, Fintype.card_fin, card_top]
  have : 0 < (2 : ℕ) ^ n := by positivity
  omega

theorem span_inflate (hu : (accepted U).Nonempty) :
    signSpan (inflate h U) = inflate h (signSpan U) := by
  have ht : (accepted (⊤ : Space (m - s))).Nonempty := by
    rw [← card_pos, card_top]
    positivity
  rw [inflate, span_join _ _ _ hu ht, span_top, inflate]

theorem closed_inflate (hu : (accepted U).Nonempty) :
    closed false (inflate h U) ↔ closed false U := by
  rw [closed, gridSpan_sign, closed, gridSpan_sign, span_inflate h U hu,
    inflate, inflate, join_eq_join, and_iff_left rfl]

theorem span_shrink (ha : active V ⊆ I) :
    shrink h (signSpan V) = signSpan (shrink h V) := by
  by_cases hu : (accepted (shrink h V)).Nonempty
  · rw [← shrink_inflate h (signSpan (shrink h V)), ← span_inflate h _ hu,
      inflate_shrink h V ha]
  · have hv : accepted V = ∅ := by
      rw [← card_eq_zero, card_shrink h V ha, not_nonempty_iff_eq_empty.mp hu, card_empty,
        zero_mul]
    simp [signSpan, hv, not_nonempty_iff_eq_empty.mp hu]
    exact Submodule.map_bot _

theorem closed_shrink (ha : active V ⊆ I) (hc : closed false V) :
    closed false (shrink h V) := by
  rw [closed, gridSpan_sign] at hc ⊢
  rw [← span_shrink h V ha, hc]

end FiniteMath.Boundary.Expansion.Place
end

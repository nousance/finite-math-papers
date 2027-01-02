module

public import Review.ProductBoundaryProof.Omit
public import Review.ProductSupportProof.Support

@[expose] public section

/-! # The counts with all columns, and the words -/

noncomputable section
namespace SignProjection.Boundary

open Set SignProjection.Front SignProjection.Reconstruct SignProjection.Spanning SignProjection.Quota
open scoped Classical Nat

variable {d a q : ℕ}

/-- Every graph with these two counts comes from exactly one word. -/
theorem unique_word {G : SimpleGraph (Fin d)} (pair : (a, q) ∈ front d)
    (hG : (cl G Finset.univ, cl Gᶜ Finset.univ) = (a, q)) :
    ∃! w : List Bool, w ∈ words d (a, q) ∧ Nonempty (G ≃g fin w d) := by
  have t : Threshold G := graph_threshold G (by rw [Fintype.card_fin, hG]; exact pair)
  obtain ⟨w, hw, n, ⟨e⟩⟩ := exists_norm t
  refine ⟨w, ⟨⟨hw, n, ?_⟩, ⟨e⟩⟩, ?_⟩
  · have r := run_wordOf (places w) d
    rw [← hw, wordOf_places, hw] at r
    rw [r, ← hG, cl_iso e, cl_iso (isoCompl e)]
  · rintro w' ⟨⟨hw', n', -⟩, ⟨e'⟩⟩
    exact norm_eq hw' hw n' n (letters_of_iso (e'.symm.trans e))

/-- At a maximal pair with all columns the capacity is `q`. -/
theorem all_columns (pair : (a, q) ∈ front d) : basics d (a-1) (q-1) = J d a q q := by
  have ha : 1 ≤ a := by have := (front_reach pair).swap.lower; omega
  have hq : 1 ≤ q := by have := (front_reach pair).lower; omega
  unfold basics J
  congr 1
  ext M
  refine ⟨fun h => ⟨h.1, h.2, ?_⟩, fun h => ⟨h.1, h.2.1⟩⟩
  have low := capacity_ge h.1
  have up := Support.capacity_below h.1
  rw [h.2, Nat.sub_add_cancel ha] at up
  have := antichain pair (q := (a, capacity M)) ⟨le_rfl, by simp only; omega⟩ up
  exact (Prod.mk.inj this).2

theorem spanning_all {w : List Bool} (hd : 1 ≤ d) (h : w ∈ words d (a, q)) :
    (spanning (fin w d) q).ncard = 1 := by
  obtain ⟨hw, n, hr⟩ := h
  obtain ⟨k, e, f⟩ := exists_first (w := w) (by rintro rfl; simp at hw; omega)
  have pos : k ≠ 0 := by
    rcases f with ⟨t, -, rfl, -⟩ | ⟨u, r, t, -, -, rfl, -⟩ <;> positivity
  have := omit_count hw n (by rw [hr]) f (Nat.zero_le k)
  rw [if_neg (Ne.symm pos)] at this
  simpa using this

/-- The second formula. -/
theorem C_formula (hd : 1 ≤ d) (pair : (a, q) ∈ front d) :
    (basics d (a-1) (q-1) : ℚ) = a ! * q ! * ∑ w ∈ (words_finite d (a, q)).toFinset,
      (1 : ℚ) / weight w := by
  have hq : 1 ≤ q := by have := (front_reach pair).lower; omega
  rw [all_columns pair, J_formula pair hq]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [spanning_all hd ((words_finite _ _).mem_toFinset.1 hw), Nat.cast_one]

end SignProjection.Boundary

module

public import Review.ExpansionProof.LinkFiberPosRank
public import Review.ExpansionProof.LinkFiberSum

@[expose] public section

/-! # When can a full-rank board avoid all signed column copies?

The rows and their negatives give 2d distinct sign points in the row
span. For d equal to 1 or 2 this attains the pivot bound. In dimension
at least 3 the all-ones column and its flips give a strict example as
soon as one column beyond the rank is available.
-/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Module Expansion
open scoped Classical Matrix

variable {d n k : ℕ}

/-- Full row rank gives distinct sign points from both choices of sign
on each row. -/
theorem rowSpan_sign_lower {x : SignArray d n} (hr : (signMatrix x).rank = d) :
    2*d ≤ (Core.accepted (Submodule.span ℝ (Set.range (signMatrix x).row))).card := by
  let A := signMatrix x
  let V := Submodule.span ℝ (Set.range A.row)
  have hli : LinearIndependent ℝ A.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
      Matrix.finrank_span_range_row]
    exact hr.symm
  let g := fun q : Bool × Fin d => fun j => if q.1 then x q.2 j else !(x q.2 j)
  have hs (q : Bool × Fin d) : Core.signs (g q) = Core.sign q.1 • A.row q.2 := by
    funext j
    cases hq : q.1 <;> cases hx : x q.2 j <;>
      simp [g, A, Core.signs, Core.sign, Review.ExpansionGeometry.sign, signMatrix, hq, hx]
  have hi : Function.Injective g := by
    intro a b he
    have h : Core.sign a.1 • A.row a.2 = Core.sign b.1 • A.row b.2 := by
      rw [← hs, ← hs, he]
    have h₂ := hli.eq_of_smul_apply_eq_smul_apply _ _ _ _ (Core.sign_ne_zero _) h
    rw [h₂] at h
    exact Prod.ext (Review.ExpansionGeometry.sign_injective
      ((smul_left_inj (hli.ne_zero _)).mp h)) h₂
  have hc : univ.image g ⊆ Core.accepted V := by
    intro z hz
    obtain ⟨q, _, rfl⟩ := mem_image.mp hz
    rw [Core.mem_accepted, hs]
    exact V.smul_mem _ (Submodule.subset_span ⟨q.2, rfl⟩)
  simpa only [card_image_of_injective _ hi, card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] using card_le_card hc

theorem hits_of_low_rank (hd : d+k=n) (hsmall : d = 1 ∨ d = 2)
    {x : SignArray d n} (hr : (signMatrix x).rank = d) :
    hits (Partition.family n k) (signMatrix x)ᵀ := by
  let V := Submodule.span ℝ (Set.range (signMatrix x).row)
  have hv : finrank ℝ V = d := (Matrix.finrank_span_range_row _).trans hr
  refine ⟨V, Partition.family_iff.mpr ⟨by rw [hv, hd], ?_⟩,
    fun i => Submodule.subset_span ⟨i, rfl⟩⟩
  refine le_antisymm (Core.card_le V) ?_
  have he : 2 ^ d = 2*d := by rcases hsmall with rfl | rfl <;> decide
  rw [hv, he]
  exact rowSpan_sign_lower hr

/-- The empty row set leaves no block representatives when n is
positive. With zero column defect even the full ambient space is a hit. -/
theorem exists_full_avoiding_iff (hd : d+k=n) :
    (∃ x : SignArray d n, (signMatrix x).rank = d ∧
      ¬hits (Partition.family n k) (signMatrix x)ᵀ) ↔ 0 < k ∧ (d = 0 ∨ 3 ≤ d) := by
  constructor
  · rintro ⟨x, hr, hn⟩
    constructor
    · by_contra! hk
      have hk' : k = 0 := by omega
      have ht : (⊤ : Core.Space n) ∈ Partition.family n k := by
        rw [Partition.family_iff]
        simp [hk', Core.accepted]
      exact hn ⟨_, ht, fun _ => Submodule.mem_top⟩
    · by_contra! hs
      exact hn (hits_of_low_rank hd (by omega) hr)
  · rintro ⟨hk, h | h⟩
    · subst d
      obtain ⟨x, hx⟩ := card_pos.mp (fullCount_pos (Nat.zero_le n))
      refine ⟨x, (mem_filter.mp hx).2, ?_⟩
      rintro ⟨V, hV, _⟩
      obtain ⟨t, C, ht, _⟩ := Partition.mem_family.mp hV
      have hi := (C.block ⟨0, by omega⟩).isLt
      omega
    · exact exists_full_avoiding hd hk h

/-- The difference counts the complementary set exactly. -/
theorem fullCount_sub_eq (hd : d+k=n) :
    fullCount d n - (Partition.family n k).card * fullCount d d =
      count d n d (fun A => ¬hits (Partition.family n k) Aᵀ) := by
  rw [← col_count (m := d) hd (Subset.refl _)]
  let S := (univ : Finset (SignArray d n)).filter fun x => (signMatrix x).rank = d
  let E := fun x : SignArray d n => hits (Partition.family n k) (signMatrix x)ᵀ
  have hs := card_filter_add_card_filter_not (s := S) E
  dsimp only [S, E] at hs
  rw [filter_filter, filter_filter] at hs
  unfold count fullCount
  rw [← hs, Nat.add_sub_cancel_left]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter]

/-- The full criterion includes the exceptional zero-row board. -/
theorem fullCount_sub_pos_iff (hd : d+k=n) :
    0 < fullCount d n - (Partition.family n k).card * fullCount d d ↔
      0 < k ∧ (d = 0 ∨ 3 ≤ d) := by
  rw [fullCount_sub_eq hd, count, card_pos, ← exists_full_avoiding_iff hd]
  simp only [Finset.Nonempty, mem_filter, mem_univ, true_and]

theorem fullCount_sub_pos (hd : d+k=n) (hk : 0 < k) (h3 : 3 ≤ d) :
    0 < fullCount d n - (Partition.family n k).card * fullCount d d :=
  (fullCount_sub_pos_iff hd).mpr ⟨hk, Or.inr h3⟩

theorem fullCount_sub_zero (hd : d+k=n) (hsmall : d = 1 ∨ d = 2) :
    fullCount d n - (Partition.family n k).card * fullCount d d = 0 := by
  have h := fullCount_sub_pos_iff hd
  omega

end FiniteMath.Boundary.Links.Fiber
end

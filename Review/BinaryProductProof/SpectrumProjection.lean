module

public import Review.BinaryProductProof.SpectrumSizes
public import Review.BinaryProductProof.SpectrumArithmetic

@[expose] public section

/-! # Rank and column types after deleting at most two rows

The retained row types already force the projected rank to be h.
Keeping a single representative of each column type then makes the
level-one bound applicable if there are more than h such types.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℝ} {h : ℕ} {E : Finset I}

private lemma column_count [Nonempty I] [Nonempty J] (X : Matrix I J ℝ)
    (hs : ∀ i j, IsSign (X i j)) (hr : Reduced X.row) (size : 5 ≤ h)
    (rank : X.rank = h) (rows : h < Fintype.card I)
    (large : (h-1)*(H h+2) < Fintype.card I * (h+1)) :
    Labels.count X.transpose = h := by
  have row_count : Fintype.card (Labels.Types X) = Fintype.card I :=
    Labels.observed_size (f := fun i => (false, i)) (g := fun j => (false, j))
      hr (fun i => ⟨i, rfl⟩) (fun j => ⟨j, rfl⟩)
  have rank' := (Labels.reps_rank X).trans rank
  change Fintype.card (Labels.Types X.transpose) = h
  refine le_antisymm ?_ (rank'.ge.trans (Matrix.rank_le_card_width _))
  by_contra! extra
  have bound := sign_hierarchy (Labels.reps X) (fun i j => hs i.out j.out)
    (Labels.reps_reduced hs) (Labels.reps_reduced (X := X.transpose) (fun j i => hs i j))
    h 1 (by omega) rank'.le (by rw [row_count]; omega) (by omega)
  have level : (h-1)*(2^(h-1-1)+1)*2^1 = (h-1)*(H h+2) := by
    rw [pow_one, H, pow_step (show 1 ≤ h-1 by omega)]
    ring
  rw [row_count, level] at bound
  exact large.not_ge ((Nat.mul_le_mul_left _ extra).trans bound)

/-- Every rank-lowering deletion of size one or two leaves exactly
h column types, and any representatives of those types span rank h. -/
theorem High.projection (p : High A h) (small : E.card ≤ 2) (drop : Drops A E) :
    (remaining A E).rank = h ∧ Labels.count (remaining A E).transpose = h := by
  have cols := p.sizes.1
  obtain ⟨many, dense⟩ := abundant p.size (by omega) p.above
  let N := remaining A E
  have hs : ∀ i j, IsSign (N i j) := fun i j => p.signs i.val j
  have hr : Reduced N.row :=
    ⟨fun i j he => Subtype.ext (p.row.1 _ _ he), fun i j => p.row.2 i.val j.val⟩
  have amount := card_compl_add_card E
  have rows : h < Fintype.card ↥(Eᶜ : Finset I) := by
    rw [Fintype.card_coe]
    have := Boundary.growth p.size
    omega
  have rank : N.rank = h := by
    have cap := retained_signs N hs hr univ
    rw [card_univ, Fintype.card_coe, dim, space, coe_image, coe_univ,
      Set.image_univ, Matrix.finrank_span_range_row] at cap
    have upper : N.rank < h+1 := drop.trans_eq p.rank
    by_contra ne
    have low := Nat.pow_le_pow_right (show 0 < 2 by decide) (show N.rank ≤ h-1 by omega)
    unfold H at many
    omega
  have : Nonempty ↥(Eᶜ : Finset I) := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt rows)
  have : Nonempty J := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt p.large)
  refine ⟨rank, column_count N hs hr p.size rank rows (dense.trans_le ?_)⟩
  apply Nat.mul_le_mul_right
  rw [Fintype.card_coe]
  omega

end SignProjection.Spectrum
end

module

public import Review.BinaryProductProof.SlabBound
public import Review.BinaryProductProof.SlabRows
public import Review.BinaryProductProof.SlabCentroid

@[expose] public section

/-!
# Opposite rows at equality

Balanced levels put the table in rank at most d. Every projective row
type contains at most two of its distinct rows. The sign bound on
representatives forces equality in that count, so every opposite row
is present and the representatives attain the sign bound.
-/

noncomputable section
namespace SignProjection.Slab

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
    {M : Matrix I J ℝ} {P : Finset J} {d l : ℕ}

theorem Table.symmetric (T : Table M P d)
    (test : Eligible d l (Fintype.card I) (2*Fintype.card J))
    (bal : ∀ j, 2*Fintype.card (Side M j false) = Fintype.card I)
    (eq : Fintype.card I * (2*Fintype.card J) = 4*value d l) :
    (∀ i, ∃ t, ∀ j, M t j = -M i j) ∧ Labels.count M * Fintype.card J = value d l := by
  have rows := (augment M).rank_le_card_height
  have cols := (augment M).rank_le_card_width
  rw [T.rank] at rows
  rw [T.rank, Fintype.card_option] at cols
  have hj : 0 < Fintype.card J := by have := T.pos; omega
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp hj
  obtain ⟨le,opposite⟩ := row_pairs T.signs T.rows
  have col := col_types T.cols
  have eligible : Eligible d l (2*Labels.count M) (2*Labels.count M.transpose) := by
    rw [col]
    exact ⟨test.1,test.2.imp_right fun e => ⟨e.1.trans_le le,e.2⟩⟩
  have cap : Labels.count M * Labels.count M.transpose ≤ value d l :=
    bound (M := Labels.reps M) (fun i j => T.signs i.out j.out)
      (Labels.reps_reduced T.signs)
      (Labels.reps_reduced (X := M.transpose) (fun i j => T.signs j i))
      ((Labels.reps_rank M).trans_le (T.centered bal)) eligible
  rw [col] at cap
  have total : Fintype.card I * Fintype.card J = 2*value d l := by
    rw [Nat.mul_left_comm] at eq
    omega
  have full : Fintype.card I = 2*Labels.count M := by
    refine le.antisymm (Nat.le_of_mul_le_mul_right ?_ hj)
    rw [Nat.mul_assoc, total]
    exact Nat.mul_le_mul_left 2 cap
  refine ⟨opposite full, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
  rw [← Nat.mul_assoc, ← full, total]

end SignProjection.Slab
end

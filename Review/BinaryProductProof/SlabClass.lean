module

public import Review.BinaryProductProof.SlabSymmetry
public import Review.BinaryProductProof.SlabSharp

@[expose] public section

/-! # Equality gives a complete signed model on every side -/

noncomputable section
namespace SignProjection.Slab

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
    {M : Matrix I J ℝ} {P : Finset J} {d l : ℕ}

theorem Table.equality (T : Table M P d)
    (test : Eligible d l (Fintype.card I) (Fintype.card J + P.card))
    (eq : Fintype.card I * (Fintype.card J + P.card) = 4 * value d l) :
    P = univ ∧ (∀ j, 2 * Fintype.card (Side M j false) = Fintype.card I) ∧
    (∀ i, ∃ t, ∀ j, M t j = -M i j) := by
  obtain ⟨all,bal⟩ := (T.sharp test).2 eq
  rw [all,card_univ,← two_mul] at test eq
  exact ⟨all,bal,(T.symmetric test bal eq).1⟩

theorem Table.shape (T : Table M P d) (two : 2 ≤ d)
    (test : Eligible d l (Fintype.card I) (Fintype.card J + P.card))
    (eq : Fintype.card I * (Fintype.card J + P.card) = 4 * value d l)
    (j : J) (b : Bool) :
    Model.Classified (Model.signedTable (face M j b)) (d-l) l := by
  obtain ⟨all,bal,_⟩ := T.equality test eq
  have hj : j ∈ P := by rw [all]; exact mem_univ _
  have size : 2 * Fintype.card (Side M j b) = Fintype.card I := by
    have := side_total M T.signs j
    specialize bal j
    cases b <;> omega
  have rank := T.faces j hj b
  have lsmall := test.1
  rw [all,card_univ,← two_mul] at test eq
  have rows : Reduced (face M j b).row := by
    constructor
    · exact fun x y h => Subtype.ext (T.rows (funext h))
    · intro x y neg
      have e : M x.val j = -M y.val j := neg j
      rw [y.property.trans x.property.symm] at e
      exact (T.signs _ _).ne_neg e
  have both : (d-l+1)*2^l < 2*Fintype.card (Side M j b) ∧
      (d-l+1)*2^l < 2*Fintype.card J := by
    rcases test.2 with rfl|⟨u,v⟩
    · have left := (face M j b).rank_le_card_height
      have right := (face M j b).rank_le_card_width
      simp only [pow_zero,mul_one,tsub_zero]
      omega
    · exact ⟨by omega,v⟩
  refine Model.equality_sign (face M j b) (fun x y => T.signs x.val y) rows (T.projected hj b)
    (by omega) (by omega) both.1 both.2 ?_
  rw [← size] at eq
  change _ = value d l
  nlinarith only [eq]

end SignProjection.Slab

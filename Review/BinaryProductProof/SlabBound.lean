module

public import Review.BinaryProductProof.Slab

@[expose] public section

/-!
# The sign bound for slabs and for the full augmented table

At level zero the sign product is unconditional. Adding the constant
column separates opposite rows, and every direction takes both signs
so the new column is distinct up to sign from every old one.
-/

noncomputable section
namespace SignProjection.Slab

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
    {M : Matrix I J ℝ} {P : Finset J} {d l : ℕ}

/-- Apply the hierarchy at the unshifted rank, including the unconditional
level-zero case. -/
lemma bound (sg : ∀ i j, IsSign (M i j)) (hr : Reduced M.row) (hc : Reduced M.col)
    (rank : M.rank ≤ d) (test : Eligible d l (2*Fintype.card I) (2*Fintype.card J)) :
    Fintype.card I * Fintype.card J ≤ value d l := by
  obtain ⟨hl, zero | ⟨ha, hb⟩⟩ := test
  · subst l
    have prod := sign_product M sg hr hc d rank
    rw [Hierarchy.pow_step hl] at prod
    simp only [value, Nat.sub_zero, Nat.add_zero, pow_zero, Nat.mul_one]
    nlinarith only [prod]
  · exact sign_hierarchy M sg hr hc d l hl rank ha hb

omit [Fintype J] in
private lemma augmented_reduced (T : Table M P d) :
    Reduced (augment M).row ∧ Reduced (augment M).col := by
  have never : (1 : ℝ) ≠ -1 := by norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i k same
    exact T.rows (funext fun j => same (some j))
  · exact fun i k opp => never (opp none)
  · rintro (_ | j) (_ | k) same
    · rfl
    · obtain ⟨i⟩ := T.both k true
      exact (never ((same i.val).trans i.property)).elim
    · obtain ⟨i⟩ := T.both j true
      exact (never ((same i.val).symm.trans i.property)).elim
    · exact congrArg some (T.cols.1 j k same)
  · rintro (_ | j) (_ | k) opp
    · have h := T.rank.ge.trans (augment M).rank_le_card_height
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((Nat.succ_pos d).trans_le h)
      exact never (opp i)
    · obtain ⟨i⟩ := T.both k false
      exact never ((opp i.val).trans (congrArg Neg.neg i.property))
    · obtain ⟨i⟩ := T.both j false
      exact never (i.property.symm.trans (opp i.val))
    · exact T.cols.2 j k opp

private lemma augmented_test {a b : ℕ} (test : Eligible d l a b) :
    Eligible (d+1) l (2*a) (2*(b+1)) := by
  refine ⟨test.1.trans (Nat.lt_succ_self _), test.2.imp_right ?_⟩
  rintro ⟨ha, hb⟩
  have h := Nat.mul_le_mul_right (2^l) (show d+1-l+1 ≤ 2*(d-l+1) by omega)
  rw [Nat.mul_assoc] at h
  omega

private lemma value_step (hl : l < d) : value (d+1) l ≤ 4*value d l := by
  have one : d+1-l ≤ 2*(d-l) := by omega
  have two : 2^(d+1-l-1)+l ≤ 2*(2^(d-l-1)+l) := by
    rw [show d+1-l-1 = d-l by omega, Hierarchy.pow_step (by omega : 1 ≤ d-l)]
    omega
  unfold value
  refine (Nat.mul_le_mul_right (2^l) (Nat.mul_le_mul one two)).trans_eq ?_
  ring

/-- The augmented estimate applies for any set of paired directions. -/
lemma Table.alone (T : Table M P d) (test : Eligible d l (Fintype.card I) (Fintype.card J)) :
    Fintype.card I * (Fintype.card J+1) ≤ value (d+1) l ∧
      value (d+1) l ≤ 4*value d l := by
  have sg (i : I) : ∀ j, IsSign (augment M i j)
    | none => Or.inl rfl
    | some j => T.signs i j
  obtain ⟨hr, hc⟩ := augmented_reduced T
  refine ⟨?_, value_step test.1⟩
  rw [← Fintype.card_option]
  exact bound sg hr hc T.rank.le (by rw [Fintype.card_option]; exact augmented_test test)

end SignProjection.Slab

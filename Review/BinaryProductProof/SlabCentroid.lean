module

public import Review.BinaryProductProof.Slab

@[expose] public section

/-! # The centroid of a balanced two-level table

Balance puts each column, hence the entire column span, in the
zero-sum hyperplane. The added constant column lies outside that
hyperplane, so removing it lowers the rank.
-/

noncomputable section
namespace SignProjection.Slab

open Finset
open scoped Classical

variable {I J : Type} [Fintype I]
    {M : Matrix I J ℝ} {P : Finset J} {d : ℕ}

private lemma column_sum (T : Table M P d) (j : J)
    (balance : 2*Fintype.card (Side M j false) = Fintype.card I) :
    ∑ i, M.col j i = 0 := by
  have count : 2*#{i | M i j = turn false 1} = Fintype.card I := by
    simpa only [Side, Fintype.card_subtype] using balance
  calc
    _ = ∑ i, (2*(if M i j = turn false 1 then (1 : ℝ) else 0) - 1) := by
      apply sum_congr rfl
      intro i _
      rcases T.signs i j with e | e <;> norm_num [e, turn]
    _ = 0 := by
      rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
        nsmul_eq_mul, mul_one, sub_eq_zero]
      exact_mod_cast count

/-- Balanced opposite levels remove the constant direction. -/
lemma Table.centered (T : Table M P d)
    (balanced : ∀ j, 2*Fintype.card (Side M j false) = Fintype.card I) : M.rank ≤ d := by
  have zero (x : I → ℝ) (hx : x ∈ Submodule.span ℝ (Set.range M.col)) :
      ∑ i, x i = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact column_sum T j (balanced j)
    | zero => simp
    | add y z _ _ hy hz => simp [sum_add_distrib, hy, hz]
    | smul c y _ hy => simp [← mul_sum, hy]
  have strict : Submodule.span ℝ (Set.range M.col) <
      Submodule.span ℝ (Set.range (augment M).col) := by
    apply lt_of_le_of_ne
    · apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨some j, rfl⟩
    · intro eq
      have one : (fun _ : I => (1 : ℝ)) ∈ Submodule.span ℝ (Set.range M.col) := by
        rw [eq]
        exact Submodule.subset_span ⟨none, rfl⟩
      have empty := zero _ one
      simp at empty
      have size := (augment M).rank_le_card_height
      rw [T.rank] at size
      omega
  have rank := Submodule.finrank_lt_finrank_of_lt strict
  rw [Matrix.finrank_span_range_col, Matrix.finrank_span_range_col, T.rank] at rank
  exact Nat.le_of_lt_succ rank

end SignProjection.Slab
end

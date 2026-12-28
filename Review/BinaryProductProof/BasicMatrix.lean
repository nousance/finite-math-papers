module

public import Review.BinaryProductProof.BinaryProducts

@[expose] public section

/-! # Product bounds for basic zero-one matrices

Adjoin a zero row and column before sending x to 1 − 2x. The new
all-ones border rules out opposite rows and columns. The rank cost
is at most one, since only the constant coordinate is new.
-/

noncomputable section
namespace SignProjection.Model

open Module

variable {I J : Type}

private def bordered (M : Matrix I J ℝ) : Matrix (Option I) (Option J) ℝ :=
  Matrix.of fun i j => 1 - 2 * j.elim 0 (i.elim 0 M.row)

private lemma bordered_rows (M : Matrix I J ℝ) (inj : Function.Injective M.row)
    (nz : ∀ i, M.row i ≠ 0) : Reduced (bordered M).row := by
  constructor
  · intro i i' e
    have same : i.elim 0 M.row = i'.elim 0 M.row := by
      funext j
      have eq : 1 - 2 * i.elim 0 M.row j = 1 - 2 * i'.elim 0 M.row j := e (some j)
      linarith
    rcases i with _ | i <;> rcases i' with _ | i'
    · rfl
    · exact (nz i' same.symm).elim
    · exact (nz i same).elim
    · exact congrArg some (inj same)
  · intro i i' e
    have eq : 1 - 2 * (0 : ℝ) = -(1 - 2 * 0) := e none
    norm_num at eq

private lemma bordered_rank [Fintype I] (M : Matrix I J ℝ) :
    (bordered M).rank ≤ M.rank + 1 := by
  let V := Submodule.span ℝ (Set.range M.col)
  let L : V × ℝ →ₗ[ℝ] (Option I → ℝ) := {
    toFun := fun p i => p.2 - 2 * i.elim 0 p.1.val
    map_add' := by
      intro x y
      funext i
      cases i <;> simp
      ring
    map_smul' := by
      intro c x
      funext i
      cases i <;> simp
      ring
  }
  have le : Submodule.span ℝ (Set.range (bordered M).col) ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    cases j with
    | none =>
      refine ⟨(0, 1), ?_⟩
      funext i
      cases i <;> rfl
    | some j =>
      refine ⟨(⟨M.col j, Submodule.subset_span (Set.mem_range_self _)⟩, 1), ?_⟩
      funext i
      cases i <;> rfl
  rw [← Matrix.finrank_span_range_col]
  refine (Submodule.finrank_mono le).trans ((LinearMap.finrank_range_le L).trans ?_)
  rw [finrank_prod, finrank_self, show finrank ℝ V = M.rank from M.finrank_span_range_col]

/-- A basic zero-one matrix has nonzero distinct rows and nonzero
distinct columns. The two strict size conditions select level k. -/
theorem basic_matrix {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (binary : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (nzRow : ∀ i, M.row i ≠ 0) (nzCol : ∀ j, M.col j ≠ 0)
    (d k : ℕ) (hk : k ≤ d) (rank : M.rank ≤ d)
    (a : 2^k*(d-k+2) < 2*(Fintype.card I+1))
    (b : 2^k*(d-k+2) < 2*(Fintype.card J+1)) :
    (Fintype.card I+1)*(Fintype.card J+1) ≤ (2^(d-k)+k)*2^k*(d-k+1) := by
  have signed : ∀ i j, IsSign (bordered M i j) := by
    rintro (_ | i) (_ | j)
    · left; norm_num [bordered]
    · left; norm_num [bordered]
    · left; norm_num [bordered]
    · rcases binary i j with h | h <;> norm_num [bordered, IsSign, h]
  have reduced : Reduced (bordered M).col := by
    have tr : (bordered M).transpose = bordered M.transpose := by
      ext i j
      cases i <;> cases j <;> rfl
    change Reduced (bordered M).transpose.row
    rw [tr]
    exact bordered_rows M.transpose cols nzCol
  have e : d+1-k = d-k+1 := by omega
  have threshold : (d+1-k+1)*2^k = 2^k*(d-k+2) := by rw [e, Nat.mul_comm]
  have bound := sign_hierarchy (bordered M) signed (bordered_rows M rows nzRow) reduced
    (d+1) k (by omega) ((bordered_rank M).trans (Nat.add_le_add_right rank 1))
    (by rwa [threshold, Fintype.card_option]) (by rwa [threshold, Fintype.card_option])
  rw [Fintype.card_option, Fintype.card_option, e, Nat.add_sub_cancel] at bound
  rwa [Nat.mul_comm _ (d-k+1), ← Nat.mul_assoc]

end SignProjection.Model
end

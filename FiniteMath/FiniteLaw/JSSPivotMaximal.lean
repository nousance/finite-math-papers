module

public import FiniteMath.FiniteLaw.JSSPivotSupport
public import FiniteMath.FiniteLaw.JSSPivotSchur

@[expose] public section

/-!
# Covering a selected set of rows and columns by a common pivot

Order the rows and columns of a nonsingular minor in pairs. Require
each pair to touch a selected row in S or a selected column in T.
A minor of maximal order for this condition leaves a remainder zero on
all of S and T, since any offending entry could be appended. Enlarging
S and T by the pivot indices therefore preserves the same rank on
both exposed sides, with each size at most |S| + |T|.
-/

noncomputable section
namespace JSS

open Matrix

variable {K : Type} [Field K] {n r : ℕ}

theorem pivot_injections (A : Matrix (Fin n) (Fin n) K) (i j : Fin r → Fin n)
    (h : (A.submatrix i j).det ≠ 0) :
    Function.Injective i ∧ Function.Injective j ∧ r ≤ n := by
  have hu := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hi : Function.Injective i := by
    intro x y hxy
    apply (linearIndependent_row_iff_isUnit.mpr hu).injective
    funext z
    exact congrArg (fun t => A t (j z)) hxy
  have hj : Function.Injective j := by
    intro x y hxy
    apply (linearIndependent_col_iff_isUnit.mpr hu).injective
    funext z
    exact congrArg (fun t => A (i z) t) hxy
  exact ⟨hi, hj, by simpa using Fintype.card_le_of_injective i hi⟩

theorem maximal_pivot (A : Matrix (Fin n) (Fin n) K) (S T : Finset (Fin n)) :
    ∃ (r : ℕ) (i j : Fin r ↪ Fin n), (A.submatrix i j).det ≠ 0 ∧
      (∀ t, i t ∈ S ∨ j t ∈ T) ∧
      ∀ x y, x ∈ S ∨ y ∈ T → pivotRemainder A i j x y = 0 := by
  classical
  let good (a : ℕ) := ∃ (i j : Fin a → Fin n), (A.submatrix i j).det ≠ 0 ∧
    ∀ t, i t ∈ S ∨ j t ∈ T
  let orders := (Finset.range (n+1)).filter good
  have hn : orders.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n),
      Fin.elim0, Fin.elim0, ?_, fun t => Fin.elim0 t⟩⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image orders id hn
  obtain ⟨i, j, hdet, hp⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hi, hj, _⟩ := pivot_injections A i j hdet
  refine ⟨a, ⟨i, hi⟩, ⟨j, hj⟩, hdet, hp, ?_⟩
  intro x y hxy
  by_contra hz
  let e := fun _ : Unit => x
  let f := fun _ : Unit => y
  have hs : ((pivotRemainder A i j).submatrix e f).det ≠ 0 := by
    rw [Matrix.det_unique]
    exact hz
  have hbig := pivotRemainder_append A i j e f hdet hs
  let p : Fin (a+1) ≃ Fin a ⊕ Unit := Fintype.equivOfCardEq (by simp)
  let i' := (Sum.elim i e) ∘ p
  let j' := (Sum.elim j f) ∘ p
  have hd : (A.submatrix i' j').det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self p] at hbig
    exact hbig
  have hpair (t : Fin (a+1)) : i' t ∈ S ∨ j' t ∈ T := by
    simp only [i', j', Function.comp_apply]
    cases p t with
    | inl u => exact hp u
    | inr u => exact hxy
  have hle := (pivot_injections A i' j' hd).2.2
  have hmem : a + 1 ∈ orders := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_lt_succ hle), i', j', hd, hpair⟩
  exact Nat.not_succ_le_self _ (hm _ hmem)

theorem pivot_side_card_le (i j : Fin r ↪ Fin n) (S T : Finset (Fin n))
    (hp : ∀ t, i t ∈ S ∨ j t ∈ T) :
    (S ∪ Finset.univ.image i).card ≤ S.card + T.card := by
  let U := Finset.univ.filter (fun t => j t ∈ T)
  have hu : U.card ≤ T.card :=
    Finset.card_le_card_of_injOn j
      (fun _ h => (Finset.mem_filter.mp h).2) j.injective.injOn
  have hsub : S ∪ Finset.univ.image i ⊆ S ∪ U.image i := by
    intro x hx
    rcases Finset.mem_union.mp hx with hs | h
    · exact Finset.mem_union_left _ hs
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
    rcases hp t with hs | ht
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_image_le.trans hu) _))

theorem covering_pivot (A : Matrix (Fin n) (Fin n) K) (S T : Finset (Fin n)) :
    ∃ (R C : Finset (Fin n)) (r : ℕ) (i j : Fin r ↪ Fin n),
      (A.submatrix i j).det ≠ 0 ∧ S ⊆ R ∧ T ⊆ C ∧
      R.card ≤ S.card + T.card ∧ C.card ≤ S.card + T.card ∧
      (∀ t, i t ∈ R) ∧ (∀ t, j t ∈ C) ∧
      ∀ x y, x ∈ R ∨ y ∈ C → pivotRemainder A i j x y = 0 := by
  obtain ⟨r, i, j, hd, hp, hz⟩ := maximal_pivot A S T
  let R := S ∪ Finset.univ.image i
  let C := T ∪ Finset.univ.image j
  refine ⟨R, C, r, i, j, hd, Finset.subset_union_left, Finset.subset_union_left,
    pivot_side_card_le i j S T hp, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_comm]
    exact pivot_side_card_le j i T S (fun t => (hp t).symm)
  · exact fun t => Finset.mem_union_right _ (Finset.mem_image_of_mem i (Finset.mem_univ t))
  · exact fun t => Finset.mem_union_right _ (Finset.mem_image_of_mem j (Finset.mem_univ t))
  · intro x y hxy
    rcases hxy with hx | hy
    · rcases Finset.mem_union.mp hx with hs | h
      · exact hz x y (.inl hs)
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
      exact Matrix.ext_iff.mpr (pivotRemainder_rows A i j hd) t y
    · rcases Finset.mem_union.mp hy with ht | h
      · exact hz x y (.inr ht)
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
      exact Matrix.ext_iff.mpr (pivotRemainder_cols A i j hd) x t

variable {q : ℕ} [Fact q.Prime]

/-- The exposed row set has exactly the pivot rank, even when it
strictly enlarges the initially selected rows. Its deficit thus
bounds the dimension of every dependency supported on those rows. -/
theorem pivot_side_rank (A : Matrix (Fin n) (Fin n) (ZMod q))
    (S R : Finset (Fin n)) (i j : Fin r → Fin n)
    (hsub : S ⊆ R) (hi : ∀ t, i t ∈ R)
    (hd : (A.submatrix i j).det ≠ 0)
    (hz : ∀ x ∈ R, ∀ y, pivotRemainder A i j x y = 0) :
    (A.submatrix (fun x : R => x.val) id).rank = r ∧
      r + localDim Aᵀ S ≤ R.card := by
  let M := A.submatrix (fun x : R => x.val) id
  have hle : M.rank ≤ r := pivotRows_rank_le A i j _ (fun x => hz _ x.property)
  have hge : r ≤ M.rank := by
    have h := rank_submatrix_le M (fun t => (⟨i t, hi t⟩ : R)) j
    change (A.submatrix i j).rank ≤ M.rank at h
    rw [rank_of_det_ne_zero hd, Fintype.card_fin] at h
    exact h
  have hm := le_antisymm hle hge
  have hmono : localDim Aᵀ S ≤ localDim Aᵀ R := by
    apply Submodule.finrank_mono
    intro x hx
    exact ⟨hx.1, fun t ht => hx.2 t (fun h => ht (hsub h))⟩
  have hbound := rank_add_localDim_le Aᵀ R
  rw [← Matrix.transpose_submatrix, Matrix.rank_transpose, hm] at hbound
  exact ⟨hm, (Nat.add_le_add_left hmono _).trans hbound⟩

end JSS

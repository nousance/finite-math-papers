module

public import Review.BinaryProductProof.ClosestPair

@[expose] public section

/-! Kupavskii and Weltge, Theorem 1, for a binary table with distinct rows and distinct columns. It
follows from the product bound for sign tables of Paper 5 after adding a zero row and a zero column. -/

noncomputable section
namespace BallsSigns
open Finset Matrix
open scoped Classical

theorem add_rank {I J : Type} [Fintype I] [Fintype J] (M N : Matrix I J ℝ) :
    (M + N).rank ≤ M.rank + N.rank := by
  simp only [← finrank_range_mulVecLin]
  rw [Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans ?_
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- A zero row can be added without raising the rank. -/
theorem adjoin {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (bin : ∀ i j, M i j = 0 ∨ M i j = 1) (rows : Function.Injective M) (cols : Function.Injective Mᵀ) :
    ∃ (I' : Type) (_ : Fintype I') (M' : Matrix I' J ℝ), (∀ i j, M' i j = 0 ∨ M' i j = 1) ∧
      Function.Injective M' ∧ Function.Injective M'ᵀ ∧ (∃ i, M' i = 0) ∧ M'.rank ≤ M.rank ∧
      Fintype.card I ≤ Fintype.card I' ∧ ((∃ j, Mᵀ j = 0) → ∃ j, M'ᵀ j = 0) := by
  by_cases z : ∃ i, M i = 0
  · exact ⟨I, inferInstance, M, bin, rows, cols, z, le_rfl, le_rfl, id⟩
  · refine ⟨Option I, inferInstance, fun o j => o.elim 0 (fun i => M i j), ?_, ?_, ?_, ⟨none, rfl⟩, ?_,
      by simp, ?_⟩
    · rintro (_ | i) j
      · exact .inl rfl
      · exact bin i j
    · rintro (_ | i) (_ | i') h
      · rfl
      · exact (z ⟨i', h.symm⟩).elim
      · exact (z ⟨i, h⟩).elim
      · exact congrArg some (rows h)
    · intro j j' h
      apply cols; funext i; exact congrFun h (some i)
    · have e : (fun (o : Option I) j => o.elim 0 (fun i => M i j) : Matrix (Option I) J ℝ) =
          (Matrix.of fun (o : Option I) (i : I) => if o = some i then (1 : ℝ) else 0) * M := by
        ext o j
        rw [Matrix.mul_apply]
        rcases o with _ | i <;> simp [Finset.sum_ite_eq]
      rw [e]; exact rank_mul_le_right _ _
    · rintro ⟨j, h⟩
      refine ⟨j, ?_⟩
      funext o
      rcases o with _ | i
      · rfl
      · exact congrFun h i

theorem table {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (bin : ∀ i j, M i j = 0 ∨ M i j = 1) (rows : Function.Injective M) (cols : Function.Injective Mᵀ)
    {u : ℕ} (rank : M.rank ≤ u) :
    Fintype.card I * Fintype.card J ≤ (u + 1) * 2 ^ u := by
  obtain ⟨I', _, M₁, b₁, r₁, c₁, z₁, k₁, l₁, -⟩ := adjoin M bin rows cols
  obtain ⟨J', _, M₂, b₂, r₂, c₂, ⟨j, z₂⟩, k₂, l₂, w⟩ := adjoin M₁ᵀ (fun j i => b₁ i j) c₁ r₁
  obtain ⟨i, z₃⟩ := w z₁
  have rk : (Matrix.of fun a b => 1 - 2 * M₂ a b).rank ≤ u + 1 := by
    have e : (Matrix.of fun a b => 1 - 2 * M₂ a b) =
        Matrix.vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) + M₂ * (-2 : ℝ) • (1 : Matrix I' I' ℝ) := by
      ext a b; simp [Matrix.vecMulVec_apply]; try ring
    rw [e]
    refine (add_rank _ _).trans ?_
    have h1 := Matrix.rank_vecMulVec_le (fun _ : J' => (1 : ℝ)) (fun _ : I' => (1 : ℝ))
    have h2 := rank_mul_le_left M₂ ((-2 : ℝ) • (1 : Matrix I' I' ℝ))
    rw [rank_transpose] at k₂
    omega
  have key := SignProjection.sign_product (Matrix.of fun a b => 1 - 2 * M₂ a b)
    (fun a b => by rcases b₂ a b with h | h <;> simp [h, SignProjection.IsSign]; norm_num) ⟨?_, ?_⟩ ⟨?_, ?_⟩ (u + 1) rk
  · have := Nat.mul_le_mul l₁ l₂
    rw [pow_succ] at key
    rw [mul_comm (Fintype.card J')] at key
    nlinarith
  · intro a a' h
    apply r₂; funext b
    have := h b; simp at this; linarith
  · intro a a' h
    have := h i
    have p := congrFun z₃ a; have q := congrFun z₃ a'
    simp only [Matrix.transpose_apply, Pi.zero_apply] at p q
    simp [Matrix.row, p, q] at this; norm_num at this
  · intro b b' h
    apply c₂; funext a
    have := h a; simp at this; simp only [Matrix.transpose_apply]; linarith
  · intro b b' h
    have := h j
    simp [Matrix.col, z₂] at this; norm_num at this

end BallsSigns

module

public import Review.LawSquareProof.Exposure

/-! Rank and support in the doubled strip. Rank is checked over the
original field before specialization, since specialization could lower
the rank of the exposed square. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset JSS.Sparse
open scoped Classical

variable {q m n k W : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ}
  {A : ι → ℤ_[q]} {F : Type*} [Field F] {a : ι → F}

theorem noShort_addRow {B : Matrix (Fin m) (Fin n) ι} {b : ι → ZMod q}
    (h : NoShortRight W (B.map b)) (y : Fin n → ι) :
    NoShortRight W ((addRow y B).map b) := by
  intro v hv he
  apply h v hv
  funext i
  simpa only [mulVec,dotProduct,map_apply,addRow_succ,Pi.zero_apply] using congrFun he i.succ

theorem rank_stack {B : Matrix (Fin m) (Fin n) ι} {x y : Fin n → ι} {r : ℕ}
    (hB : r ≤ (B.map a).rank)
    (hx : ((addRow x B).map a).rank ≤ r)
    (hy : ((addRow y B).map a).rank ≤ r) :
    ((addRow y (addRow x B)).map a).rank ≤ r := by
  have he (z : Fin n → ι) (h : ((addRow z B).map a).rank ≤ r) :
      Submodule.span F (Set.range (B.map a).row) =
        Submodule.span F (Set.range ((addRow z B).map a).row) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.succ,by funext j; simp⟩
    · rw [Matrix.finrank_span_range_row,Matrix.finrank_span_range_row]
      exact h.trans hB
  refine le_trans ?_ hx
  rw [← Matrix.finrank_span_range_row,← Matrix.finrank_span_range_row]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  cases i using Fin.cases with
  | zero =>
    rw [← he x hx,he y hy]
    apply Submodule.subset_span
    exact ⟨0,by funext j; simp⟩
  | succ i =>
    apply Submodule.subset_span
    exact ⟨i,by funext j; simp⟩

/-- A fixed submatrix spanning the desired number of dimensions. -/
theorem rank_at_least {t r : ℕ} (hr : r ≤ t) (e : Fin t ↪o Fin n)
    {Y : Matrix (Fin n) (Fin n) F} (h : ¬Minor r Y) :
    r ≤ (Y.submatrix e e).rank := by
  let f := Fin.castLEOrderEmb hr
  have hd : (Y.submatrix (f.trans e) (f.trans e)).det ≠ 0 :=
    fun hz => h ⟨_,_,hz⟩
  have hfull := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  rw [Fintype.card_fin] at hfull
  exact hfull.ge.trans (Matrix.rank_submatrix_le (Y.submatrix e e) f f)

/-- The remaining event after the search for short relations and the
vanishing-minor theorem. -/
def residual (a : ι → F) (k W : ℕ) (b : ι → ZMod q)
    (X : Matrix (Fin n) (Fin n) ι) : Prop :=
  NoShortRight W (X.map b) ∧ NoShortRight W (X.map b)ᵀ ∧
  (X.map a).rank + k ≤ n ∧ ¬Minor (n-k) (X.map a)

theorem residual_transpose {b : ι → ZMod q} {X : Matrix (Fin n) (Fin n) ι}
    (h : residual a k W b X) : residual a k W b Xᵀ := by
  simp only [residual,transpose_map,transpose_transpose,rank_transpose]
  exact ⟨h.2.1,h.1,h.2.2.1,fun hm => h.2.2.2 (by simpa using hm.transpose)⟩

theorem residual_le_rectangle (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : ∀ m n (M : Matrix (Fin m) (Fin n) ι),
      (M.map (fun i ↦ (A i : ℚ_[q]))).rank ≤ (M.map a).rank) (hk : 2 ≤ k) (hn : k ≤ n+1) :
    mass w (fun X : Matrix (Fin (n+1)) (Fin (n+1)) ι =>
      residual a k W (fun i => PadicInt.toZMod (A i)) X) ≤
    mass w (fun Y : Matrix (Fin (n+2)) (Fin n) ι => Sided 0 W (k-1) (Y.map A)) := by
  let b := fun i => PadicInt.toZMod (A i)
  let P (B : Matrix (Fin n) (Fin n) ι) (x : Fin n → ι) :=
    n+1-k ≤ (B.map a).rank ∧ ((addRow x B).map a).rank ≤ n+1-k ∧
    NoShortRight W ((addRow x B).map b)
  have step (X : Matrix (Fin (n+1)) (Fin (n+1)) ι) (h : residual a k W b X)
      (B : Matrix (Fin n) (Fin n) ι) (x : Fin n → ι)
      (e : X.submatrix id Fin.succ = addRow x B) : P B x := by
    have eb : X.submatrix Fin.succ Fin.succ = B := by
      ext i j
      have := congrArg (fun Y => Y i.succ j) e
      simpa using this
    have h1 := rank_at_least (show n+1-k ≤ n by omega)
      (OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ) h.2.2.2
    have h2 := Matrix.rank_submatrix_le (X.map a) id Fin.succ
    refine ⟨?_,?_,?_⟩
    · rw [← eb]
      exact h1
    · rw [← e]
      exact h2.trans (by have := h.2.2.1; omega)
    · rw [← e]
      exact noShort_cols (m := n) h.1 (Fin.succEmb n)
  refine strip_bound hw hs _ P _ ?_ ?_
  · intro B x y c h
    refine ⟨step _ h B x ?_,step _ (residual_transpose h) Bᵀ y ?_⟩
    · ext i j
      cases i using Fin.cases <;> simp
    · ext i j
      simp
  · intro B x y hx hy
    refine ⟨?_,noShort_addRow hx.2.2 y,noShort_zero _⟩
    have hr := (ha _ _ _).trans (rank_stack hx.1 hx.2.1 hy.2.1)
    rw [Matrix.map_map]
    exact (Nat.add_le_add_right hr (k-1)).trans (by omega)

end JSS.Proper.SquareProof

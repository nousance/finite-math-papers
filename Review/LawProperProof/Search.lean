module

public import Review.LawProperProof.Cover
public import FiniteMath.FiniteLaw.JSSPivots
public import FiniteMath.FiniteLaw.JSSSparseEvents
public import FiniteMath.FiniteLaw.JSSShannonResidual

/-! The search for short relations, with the counts on both sides kept. A
rectangle with fewer rows is completed to a square by zero rows. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Matrix Finset JSS.Sparse
open scoped Classical

variable {q m n W K r : ℕ} [Fact q.Prime]

/-- Complete the rows by zero. -/
def pad {S : Type} [Zero S] (X : Matrix (Fin m) (Fin n) S) : Matrix (Fin n) (Fin n) S :=
  fun i j => if h : i.val < m then X ⟨i.val,h⟩ j else 0

theorem pad_map {S T : Type} [Zero S] [Zero T] (φ : S → T) (h0 : φ 0 = 0)
    (X : Matrix (Fin m) (Fin n) S) : (pad X).map φ = pad (X.map φ) := by
  ext i j
  simp only [pad,Matrix.map_apply]
  split <;> simp [h0]

theorem pad_rank {S : Type} [Field S] (X : Matrix (Fin m) (Fin n) S) : (pad X).rank ≤ X.rank := by
  rw [← Matrix.finrank_span_range_row,← Matrix.finrank_span_range_row]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  by_cases h : i.val < m
  · have : (pad X).row i = X.row ⟨i.val,h⟩ := by
      funext j
      simp [Matrix.row,pad,h]
    rw [this]
    exact Submodule.subset_span ⟨_,rfl⟩
  · have : (pad X).row i = 0 := by
      funext j
      simp [Matrix.row,pad,h]
    rw [this]
    exact Submodule.zero_mem _

/-- The residual test: the rank leaves `K` dimensions beyond the pivot, and no
short relation remains on either side. -/
def Rest {M N : ℕ} (W ρ : ℕ) (Y : Matrix (Fin M) (Fin N) ℤ_[q]) : Prop :=
  (Y.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank ≤ ρ ∧
  NoShortRight W (Y.map PadicInt.toZMod) ∧ NoShortRight W (Y.map PadicInt.toZMod)ᵀ

/-- Every kernel vector of weight at most `W` is supported in `C`. -/
def Confined (W : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod q)) (C : Finset (Fin n)) : Prop :=
  ∀ x : Fin n → ZMod q, A *ᵥ x = 0 → (pivotSupport x).card ≤ W → ∀ i ∉ C, x i = 0

theorem split_claim (W K : ℕ) (X : Matrix (Fin n) (Fin n) ℤ_[q])
    (hX : (X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + K ≤ n) :
    ∃ (R C : Finset (Fin n)) (r : ℕ) (i j : Fin r ↪ Fin n),
      R.card + C.card ≤ pivotBound W K ∧ (∀ t, i t ∈ R) ∧ (∀ t, j t ∈ C) ∧
      ((X.map PadicInt.toZMod).submatrix (fun x : R => x.val) id).rank = r ∧
      ((X.map PadicInt.toZMod).submatrix id (fun x : C => x.val)).rank = r ∧
      K + r ≤ n ∧
      (R.card - r < K → C.card - r < K →
        Confined W (X.map PadicInt.toZMod) C ∧ Confined W (X.map PadicInt.toZMod)ᵀ R ∧
        Rest W (n - K - r) (X.submatrix (keep R) (keep C) + pivotShift X i j (keep R) (keep C))) := by
  let A := X.map PadicInt.toZMod
  obtain ⟨S, T, hb, hS, hT⟩ := choose_pivot_supports W K A
  obtain ⟨R, C, r, i, j, hd, hs, ht, hR, hC, hi, hj, hz⟩ := covering_pivot A S T
  have hd' : (Aᵀ.submatrix j i).det ≠ 0 := by
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
    exact hd
  have hzR (x) (hx : x ∈ R) (y) : pivotRemainder A i j x y = 0 :=
    hz x y (.inl hx)
  have hzC (y) (hy : y ∈ C) (x) : pivotRemainder Aᵀ j i y x = 0 := by
    rw [← pivotRemainder_transpose]
    exact hz x y (.inr hy)
  obtain ⟨hrow, hls⟩ := pivot_side_rank A S R i j hs hi hd hzR
  obtain ⟨hcol, hlt⟩ := pivot_side_rank Aᵀ T C j i ht hj hd' hzC
  rw [Matrix.transpose_transpose] at hlt
  have hu := pivot_unit X i j hd
  have hrank := pivotShift_rank_le X i j (keep R) (keep C) hu
  rw [← Matrix.transpose_submatrix, Matrix.rank_transpose] at hcol
  refine ⟨R, C, r, i, j, ?_, hi, hj, hrow, hcol, by omega, ?_⟩
  · unfold pivotBound
    rw [Nat.mul_assoc]
    omega
  · intro hkR hkC
    have hr : W + r ≤ W + S.card + T.card := by omega
    have hcS := hS (by omega)
    have hcT := hT (by omega)
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx hw y hy
      exact hcT x hx (by omega) y (fun h => hy (ht h))
    · intro x hx hw y hy
      exact hcS x hx (by omega) y (fun h => hy (hs h))
    · omega
    · change NoShortRight W ((X.submatrix (outside (complementEquiv R)) (outside (complementEquiv C)) +
        pivotShift X i j (outside (complementEquiv R)) (outside (complementEquiv C))).map PadicInt.toZMod) ∧
        NoShortRight W ((X.submatrix (outside (complementEquiv R)) (outside (complementEquiv C)) +
        pivotShift X i j (outside (complementEquiv R)) (outside (complementEquiv C))).map PadicInt.toZMod)ᵀ
      rw [pivotShift_map X i j _ _ hu PadicInt.toZMod,
        Matrix.transpose_submatrix, pivotRemainder_transpose]
      exact ⟨pivot_no_short A R C T i j _ _ W _ hr hcT hzR ht hj,
        pivot_no_short Aᵀ C R S j i _ _ W _ hr hcS hzC hs hi⟩

/-- If the exposed columns are independent, no short relation is left at all. -/
theorem no_short_of_confined {X : Matrix (Fin n) (Fin n) ℤ_[q]} {C : Finset (Fin n)}
    (hC : (((X.map PadicInt.toZMod).submatrix id (fun x : C => x.val)).rank = C.card))
    (h : Confined W (X.map PadicInt.toZMod) C) : NoShortRight W (X.map PadicInt.toZMod) := by
  intro x hx hker
  by_contra! hle
  have hsup := h x hker hle
  have hmem : x ∈ LocalNull (X.map PadicInt.toZMod) C := ⟨hker,hsup⟩
  have hdim := rank_add_localDim_le (X.map PadicInt.toZMod) C
  rw [hC] at hdim
  have h0 : localDim (X.map PadicInt.toZMod) C = 0 := by omega
  have hbot : LocalNull (X.map PadicInt.toZMod) C = ⊥ := Submodule.finrank_eq_zero.mp h0
  rw [hbot] at hmem
  exact hx ((Submodule.mem_bot _).mp hmem)

end JSS.Proper

module

public import FiniteMath.FiniteLaw.JSSPivotMaximal
public import FiniteMath.FiniteLaw.JSSPivotLift
public import FiniteMath.FiniteLaw.JSSPivotTransport

@[expose] public section

/-!
# Deterministic sparse reduction

For an integral matrix of q-adic rank at most n − k, expose a bounded
number of rows and columns. The larger of the two exposed rank deficits,
capped at k, pays for d missing dimensions. Unless d = k, the remaining
rectangle retains at least k − d missing dimensions from its shorter
side and has no relation supported on at most W indices on either side.
-/

noncomputable section
namespace JSS

open Matrix

private theorem pivot_arithmetic {k n a b r d y z : ℕ}
    (hd : d = min k (max (a - r) (b - r))) (hk : d < k)
    (hy : r + y ≤ z) (hz : z + k ≤ n) :
    y + (k - d) ≤ min (n - a) (n - b) := by
  omega

theorem sparse_matrix_pivots {q n : ℕ} [Fact q.Prime] (W k : ℕ)
    (X : Matrix (Fin n) (Fin n) ℤ_[q])
    (hX : (X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n) :
    SparsePivotClaim W k X := by
  let A := X.map PadicInt.toZMod
  obtain ⟨S, T, hb, hS, hT⟩ := choose_pivot_supports W k A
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
  let d := min k (max (R.card - r) (C.card - r))
  refine ⟨R, C, r, d, i, j, ?_, min_le_left _ _, hi, hj, ?_, ?_⟩
  · unfold pivotBound
    rw [Nat.mul_assoc]
    omega
  · unfold SparseRows
    rw [Matrix.transpose_map]
    change (A.submatrix (fun x : R => x.val) id).rank + d ≤ R.card ∨
      (Aᵀ.submatrix (fun x : C => x.val) id).rank + d ≤ C.card
    rw [hrow, hcol]
    omega
  · intro hk e f
    have hu := pivot_unit X i j hd
    have hr : W + r ≤ W + S.card + T.card := by omega
    have hcS := hS (by omega)
    have hcT := hT (by omega)
    unfold DenseResidual
    refine ⟨?_, ?_⟩
    · exact pivot_arithmetic rfl hk (pivotShift_rank_le X i j _ _ hu) hX
    · rw [pivotShift_map X i j _ _ hu PadicInt.toZMod,
        Matrix.transpose_submatrix, pivotRemainder_transpose]
      exact ⟨pivot_no_short A R C T i j e f W _ hr hcT hzR ht hj,
        pivot_no_short Aᵀ C R S j i f e W _ hr hcS hzC hs hi⟩

end JSS

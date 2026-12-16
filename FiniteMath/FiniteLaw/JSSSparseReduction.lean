module

public import FiniteMath.FiniteLaw.JSSSparseCombine
public import FiniteMath.FiniteLaw.JSSPivots

@[expose] public section

/-!
# Fixed-corank reduction to translated matrices without short relations

The deterministic pivot construction and the single-column subspace
inequality are both supplied by the imported theorems. The only remaining
probabilistic hypothesis concerns translated dense residuals.
-/

noncomputable section
open Finset Matrix
open scoped Classical
namespace JSS

/-- Sparse reduction, without an asymptotic assumption on n. -/
theorem sparse_reduction {q W k n : ℕ} [Fact q.Prime]
    {ι : Type} [Fintype ι] {a : ι → ℤ_[q]} {w : ι → ℝ} {β : ℝ}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (a i)))
    (hk : 0 < k) (hβ : 0 ≤ β)
    (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k)
    (hz : (∑ i, if PadicInt.toZMod (a i) = 0 then w i else 0) ≤ β)
    (F : ℕ → ℕ → ℝ) (hF : ∀ r, 0 ≤ F r n)
    (hdense : ∀ r : ℕ, 0 < r → r ≤ k →
      ∀ m h : ℕ, m ≤ n → h ≤ n →
        n ≤ m + pivotBound W k → n ≤ h + pivotBound W k →
        ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
          (∑ X : Matrix (Fin m) (Fin h) ι,
            if DenseResidual W r (X.map a + U) then
              ∏ i, ∏ j, w (X i j) else 0) ≤ F r n) :
    (∑ X : Matrix (Fin n) (Fin n) ι,
      if ((X.map a).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n then
        ∏ i, ∏ j, w (X i j) else 0) ≤
    (sparseFactor q W k : ℝ) * ((n : ℝ) + 1) ^ (4 * pivotBound W k) *
    ((β ^ k) ^ n + ∑ d ∈ range k, (β ^ d) ^ n * F (k - d) n) :=
  sparse_reduction_of_pivots (sparse_matrix_pivots W k)
    hpos hsum ha hk hβ hm hz F hF hdense

lemma denseResidual_transpose {q W r m h : ℕ} [Fact q.Prime]
    (X : Matrix (Fin m) (Fin h) ℤ_[q]) :
    DenseResidual W r Xᵀ ↔ DenseResidual W r X := by
  unfold DenseResidual
  rw [Matrix.transpose_map, Matrix.rank_transpose, Matrix.transpose_map,
    Matrix.transpose_transpose, min_comm h m]
  exact and_congr Iff.rfl and_comm

lemma denseMass_transpose {q W r m h : ℕ} [Fact q.Prime]
    {ι : Type} [Fintype ι] (a : ι → ℤ_[q]) (w : ι → ℝ) (U : Matrix (Fin m) (Fin h) ℤ_[q]) :
    (∑ X : Matrix (Fin m) (Fin h) ι,
      if DenseResidual W r (X.map a + U) then ∏ i, ∏ j, w (X i j) else 0) =
    (∑ X : Matrix (Fin h) (Fin m) ι,
      if DenseResidual W r (X.map a + Uᵀ) then ∏ i, ∏ j, w (X i j) else 0) := by
  let E (X : Matrix (Fin h) (Fin m) ι) := DenseResidual W r (X.map a + Uᵀ)
  have hm := Sparse.mass_transpose (w := w) E
  unfold E at hm
  simp only [Matrix.transpose_map, ← Matrix.transpose_add, denseResidual_transpose] at hm
  rw [Sparse.mass_eq, Sparse.mass_eq] at hm
  exact hm

/-- It suffices to work with arrays whose first dimension is the longer one. -/
theorem denseInput_of_tall {q W k n : ℕ} [Fact q.Prime]
    {ι : Type} [Fintype ι] {a : ι → ℤ_[q]} {w : ι → ℝ}
    (hn : 2 * pivotBound W k ≤ n) (F : ℕ → ℕ → ℝ)
    (htall : ∀ r : ℕ, 0 < r → r ≤ k →
      ∀ m h : ℕ, h ≤ m → m ≤ 2*h →
        m ≤ n → n ≤ h + pivotBound W k →
        ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
          (∑ X : Matrix (Fin m) (Fin h) ι,
            if DenseResidual W r (X.map a + U) then
              ∏ i, ∏ j, w (X i j) else 0) ≤ F r n) :
    ∀ r : ℕ, 0 < r → r ≤ k →
      ∀ m h : ℕ, m ≤ n → h ≤ n →
        n ≤ m + pivotBound W k → n ≤ h + pivotBound W k →
        ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
          (∑ X : Matrix (Fin m) (Fin h) ι,
            if DenseResidual W r (X.map a + U) then
              ∏ i, ∏ j, w (X i j) else 0) ≤ F r n := by
  intro r hr hrk m h hm hh hm' hh' U
  rcases le_total h m with hle | hle
  · exact htall r hr hrk m h hle (by omega) hm hh' U
  · rw [denseMass_transpose]
    exact htall r hr hrk h m hle (by omega) hh hm' Uᵀ

end JSS

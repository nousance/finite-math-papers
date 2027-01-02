module

public import FiniteMath.ExactWalk.Trace
public import Review.WalkRangeProof.Flow
public import Review.WalkRangeProof.Rational

@[expose] public section

/-!
# The projection onto the row space of integer columns

Choose independent rows of the rational matrix with the given columns. They span its
row space, so the orthogonal projection onto their real span has trace equal to the
rational rank. Each of its columns pairs the given columns with a fixed direction.
-/

noncomputable section
namespace LazyWalk.Range

open Finset Matrix
open scoped Classical

/-- The columns as rational vectors. -/
def rat {ι : Type} {n : ℕ} (c : ι → Fin n → ℤ) (i : ι) : Fin n → ℚ := fun l => (c i l : ℚ)

theorem exists_rowSpace {ι : Type} [Fintype ι] {n : ℕ} (c : ι → Fin n → ℤ) :
    ∃ (P : Matrix ι ι ℝ) (U : ι → Fin n → ℝ),
      RowSpace c P U (Module.finrank ℚ (Submodule.span ℚ (Set.range (rat c)))) := by
  let A : Matrix (Fin n) ι ℚ := Matrix.of fun l i => (c i l : ℚ)
  have hA : Module.finrank ℚ (Submodule.span ℚ (Set.range (rat c))) = A.rank :=
    A.finrank_span_range_col
  rw [hA]
  obtain ⟨κ, f, hf, hspan, hi⟩ := exists_linearIndependent' ℚ Aᵀ.col
  have : Fintype κ := Fintype.ofInjective f hf
  have hc : Fintype.card κ = A.rank := by
    rw [← finrank_span_eq_card hi, hspan, Aᵀ.finrank_span_range_col, A.rank_transpose]
  let e : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  let g : Fin A.rank → Fin n := f ∘ e
  let B : Matrix (Fin A.rank) ι ℚ := A.submatrix g id
  have hB : B.rank = A.rank := by
    have h₁ : LinearIndependent ℚ Bᵀ.col := hi.comp e e.injective
    rw [← B.rank_transpose, ← Bᵀ.finrank_span_range_col, finrank_span_eq_card h₁, Fintype.card_fin]
  obtain ⟨u, hu⟩ := exists_column_basis B hB
  have hr := Exact.rank_eq_of_goodBasis _ (basis_real B u hu)
  set C : Matrix (Fin A.rank) ι ℝ := B.map (Rat.castHom ℝ) with hC
  let M := (C * Cᵀ)⁻¹ * C
  refine ⟨Exact.rowProj C, fun j l => ∑ s, if g s = l then M s j else 0,
    Exact.rowProj_symmetric C, Exact.rowProj_idempotent_of_rank C hr, Exact.trace_rowProj C hr, ?_⟩
  intro i j
  have h₁ : Exact.rowProj C i j = ∑ s, (c i (g s) : ℝ) * M s j := by
    rw [Exact.rowProj, Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  rw [h₁, pair]
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by simp

end LazyWalk.Range

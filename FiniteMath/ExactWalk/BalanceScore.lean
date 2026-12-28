module

public import FiniteMath.ExactWalk.BalanceBound
public import FiniteMath.ExactWalk.BalanceScale

@[expose] public section

/-!
# A bounded quantity for balancing two bases

The product of the two principal projection minors stays positive under
positive column scalings. The determinant expansion gives an upper bound
depending only on the number of rows.
-/

noncomputable section
namespace LazyWalk.Exact
open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}
  {C : Matrix (Fin t) J ℝ} {u v : Fin t ↪ J}

/-- The squared volume product normalized by the squared Gram determinant. -/
def balanceScore (C : Matrix (Fin t) J ℝ) (u v : Fin t ↪ J) : ℝ :=
  ((C.submatrix id u).det * (C.submatrix id v).det) ^ 2 / (C * Cᵀ).det ^ 2

theorem balanceScore_pos (hu : goodBasis C u) (hv : goodBasis C v) :
    0 < balanceScore C u v :=
  div_pos (sq_pos_of_ne_zero (mul_ne_zero hu hv)) (sq_pos_of_ne_zero (gram_det_ne_zero C hu))

theorem balanceScore_eq (C : Matrix (Fin t) J ℝ) (u v : Fin t ↪ J) :
    balanceScore C u v = ((rowProj C).submatrix u u).det * ((rowProj C).submatrix v v).det := by
  rw [balanceScore, rowProj_minor, rowProj_minor, mul_pow, div_mul_div_comm, sq (C * Cᵀ).det]

private theorem det_bound {M : Matrix (Fin t) (Fin t) ℝ} (h : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ Fintype.card (Equiv.Perm (Fin t)) := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin t), (1 : ℝ) := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul, Finset.abs_prod]
      have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
      rw [hs, one_mul]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => h _ i)
    _ = _ := by simp

theorem balanceScore_le (hu : goodBasis C u) (v : Fin t ↪ J) :
    balanceScore C u v ≤ (Fintype.card (Equiv.Perm (Fin t)) : ℝ) ^ 2 := by
  have he := projector_entry_abs (rowProj_symmetric C) (rowProj_idempotent C hu)
  rw [balanceScore_eq, sq]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (det_bound fun i j => he (u i) (u j)) (det_bound fun i j => he (v i) (v j))
    (abs_nonneg _) (Nat.cast_nonneg _)

end LazyWalk.Exact

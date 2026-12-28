module

public import FiniteMath.ExactWalk.BalanceStep
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

/-!
# Balancing by powers of two

An unbalanced entry can be improved by doubling or halving one column. Each such move
raises a bounded positive quantity by more than 16/9, so the moves must end.
-/

noncomputable section
namespace FiniteMath.WalkExtra

open Finset Matrix LazyWalk.Exact
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ} {C : Matrix (Fin t) J ℝ} {u v : Fin t ↪ J}

def twos (z : J → ℤ) : J → ℝ := fun i => (2:ℝ)^(z i)

omit [Fintype J] in
theorem twos_pos (z : J → ℤ) (i : J) : 0 < twos z i := zpow_pos two_pos _

private theorem unit_gain {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hbad : ¬ (1/6 ≤ x ∧ x ≤ 5/6)) :
    ∃ e : ℤ, 16/9 * (1 + (((2:ℝ)^e)^2 - 1) * x)^2 < ((2:ℝ)^e)^2 := by
  rcases lt_or_ge x (1/6) with h | h
  · refine ⟨1, ?_⟩
    rw [zpow_one]
    nlinarith [hx.1]
  · have h' : 5/6 < x := lt_of_not_ge fun he => hbad ⟨h, he⟩
    refine ⟨-1, ?_⟩
    rw [_root_.zpow_neg_one]
    norm_num
    nlinarith [hx.2]

private theorem twos_step (C : Matrix (Fin t) J ℝ) (z : J → ℤ) (j : J) (e : ℤ) :
    C * diagonal (twos z) * diagonal (stretch j ((2:ℝ)^e)) =
      C * diagonal (twos fun i => z i + if i = j then e else 0) := by
  rw [Matrix.mul_assoc, diagonal_mul_diagonal]
  congr 2
  funext i
  simp only [twos, stretch]
  split
  · rw [zpow_add₀ two_ne_zero]
  · rw [mul_one, add_zero]

theorem dyadic_balance (hu : goodBasis C u) (hv : goodBasis C v) :
    ∃ z : J → ℤ, ∀ i ∈ exposed u v,
      1/6 ≤ rowProj (C * diagonal (twos z)) i i ∧ rowProj (C * diagonal (twos z)) i i ≤ 5/6 := by
  by_contra! h
  have step (z : J → ℤ) : ∃ z' : J → ℤ,
      16/9 * balanceScore (C * diagonal (twos z)) u v <
        balanceScore (C * diagonal (twos z')) u v := by
    obtain ⟨j, hj, hbad⟩ := h z
    have hu' := goodBasis_scaled hu (twos_pos z)
    have hv' := goodBasis_scaled hv (twos_pos z)
    obtain ⟨e, he⟩ := unit_gain
      (projector_diag_bounds (rowProj_symmetric _) (rowProj_idempotent _ hu') j)
      (fun hb => (hbad hb.1).not_ge hb.2)
    refine ⟨fun i => z i + if i = j then e else 0, ?_⟩
    rw [← twos_step]
    refine lt_of_mul_lt_mul_right ?_ (sq_nonneg
      (1 + (((2:ℝ)^e)^2 - 1) * rowProj (C * diagonal (twos z)) j j))
    rw [balanceScore_stretch hu' hj (zpow_pos two_pos e), mul_comm (16/9 : ℝ), mul_assoc]
    exact mul_lt_mul_of_pos_left he (balanceScore_pos hu' hv')
  have grow (n : ℕ) : ∃ z : J → ℤ,
      (16/9:ℝ)^n * balanceScore C u v ≤ balanceScore (C * diagonal (twos z)) u v := by
    induction n with
    | zero =>
      have h1 : twos (fun _ : J => 0) = fun _ => 1 := by funext i; simp [twos]
      exact ⟨fun _ => 0, by rw [h1]; simp⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨z', hz'⟩ := step z
      refine ⟨z', ?_⟩
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hz (by norm_num)).trans hz'.le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((Fintype.card (Equiv.Perm (Fin t)) : ℝ)^2 / balanceScore C u v)
    (by norm_num : (1:ℝ) < 16/9)
  obtain ⟨z, hz⟩ := grow n
  exact ((div_lt_iff₀ (balanceScore_pos hu hv)).mp hn).not_ge
    (hz.trans (balanceScore_le (goodBasis_scaled hu (twos_pos z)) v))

omit [Fintype J] in
/-- An index set of t independent columns, listed as an embedding. -/
theorem basis_embedding {B : Finset J} (card : B.card = t)
    (indep : LinearIndependent ℝ (fun j : B => C.col j)) :
    ∃ u : Fin t ↪ J, goodBasis C u ∧ ∀ j, j ∈ Set.range u ↔ j ∈ B := by
  let e : Fin t ≃ B := (B.equivFinOfCardEq card).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_, fun j => ?_⟩
  · have h := indep.comp e e.injective
    have h2 : IsUnit (C.submatrix id (e.toEmbedding.trans (Function.Embedding.subtype _))) :=
      Matrix.linearIndependent_col_iff_isUnit.mp h
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h2).ne_zero
  · constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hj
      exact ⟨e.symm ⟨j, hj⟩, by simp⟩

def rowSpace (A : Matrix (Fin t) J ℝ) : Submodule ℝ (EuclideanSpace ℝ J) :=
  Submodule.span ℝ (Set.range fun i => WithLp.toLp 2 (A i))

/-- For full row rank the formula gives the orthogonal projection onto the row space. -/
theorem rowProj_eq (A : Matrix (Fin t) J ℝ) (h : A.rank = t) (i j : J) :
    (rowSpace A).starProjection (EuclideanSpace.single j 1) i = rowProj A i j := by
  let w : EuclideanSpace ℝ J := WithLp.toLp 2 fun i => rowProj A i j
  suffices (rowSpace A).starProjection (EuclideanSpace.single j 1) = w by rw [this]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · have hw : w = ∑ r, ((A * Aᵀ)⁻¹ * A) r j • WithLp.toLp 2 (A r) := by
      ext i
      simp only [w, rowProj, Matrix.mul_assoc]
      rw [Matrix.mul_apply]
      simp [Matrix.transpose_apply, mul_comm]
    rw [hw]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      have h1 := congrFun (congrFun (mul_rowProj A h) r) j
      rw [Matrix.mul_apply] at h1
      rw [inner_sub_left, sub_eq_zero]
      simp only [w, PiLp.inner_apply]
      simp [h1]
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

end FiniteMath.WalkExtra

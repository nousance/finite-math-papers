module

public import FiniteMath.ExactWalk.VolumeBase

@[expose] public section

/-!
# Scaling columns in two selected bases

A rescaling of a single exposed column changes exactly one of the two
basis determinants. Positive rescalings preserve both bases.
-/

noncomputable section
namespace LazyWalk.Exact
open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}
  {C : Matrix (Fin t) J ℝ} {u v : Fin t ↪ J} {w : J → ℝ}

/-- Restriction to a chosen column set commutes with diagonal scaling. -/
theorem det_scaled_columns (C : Matrix (Fin t) J ℝ) (u : Fin t ↪ J) (w : J → ℝ) :
    ((C * diagonal w).submatrix id u).det = (C.submatrix id u).det * ∏ i, w (u i) := by
  have h : (C * diagonal w).submatrix id u =
      C.submatrix id u * diagonal (fun i => w (u i)) := by
    ext i j
    simp only [submatrix_apply, mul_diagonal]
  rw [h, det_mul, det_diagonal]

theorem goodBasis_scaled (hu : goodBasis C u) (hw : ∀ i, 0 < w i) :
    goodBasis (C * diagonal w) u := by
  unfold goodBasis
  rw [det_scaled_columns]
  exact mul_ne_zero hu (prod_pos fun i _ => hw (u i)).ne'

omit [Fintype J] in
theorem stretch_pos (j : J) {c : ℝ} (hc : 0 < c) (i : J) : 0 < stretch j c i := by
  unfold stretch
  split
  · exact hc
  · exact zero_lt_one

omit [Fintype J] in
private theorem prod_stretch (u : Fin t ↪ J) (j : J) (c : ℝ) :
    ∏ i, stretch j c (u i) = if j ∈ Set.range u then c else 1 := by
  split
  · rename_i hj
    obtain ⟨k, rfl⟩ := hj
    rw [prod_eq_single k]
    · simp [stretch]
    · intro i _ hi
      simp [stretch, u.injective.ne hi]
    · simp
  · rename_i hj
    apply prod_eq_one
    intro i _
    have he : u i ≠ j := fun h => hj ⟨i, h⟩
    simp [stretch, he]

/-- On the symmetric difference of the two bases the determinant
product picks up one factor of c. -/
theorem det_stretch_pair (C : Matrix (Fin t) J ℝ) {j : J}
    (hj : j ∈ exposed u v) (c : ℝ) :
    ((C * diagonal (stretch j c)).submatrix id u).det *
      ((C * diagonal (stretch j c)).submatrix id v).det =
      (C.submatrix id u).det * (C.submatrix id v).det * c := by
  have hdiff := (mem_filter.mp hj).2
  rw [det_scaled_columns, det_scaled_columns, prod_stretch, prod_stretch]
  by_cases hu : j ∈ Set.range u
  · have hv : j ∉ Set.range v := fun h => hdiff (iff_of_true hu h)
    rw [ite_eq_left hu, ite_eq_right hv, mul_one, mul_right_comm]
  · have hv : j ∈ Set.range v := by
      by_contra h
      exact hdiff (iff_of_false hu h)
    rw [ite_eq_right hu, ite_eq_left hv, mul_one, mul_assoc]

end LazyWalk.Exact

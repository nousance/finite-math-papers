module

public import Review.LawOneProof.SmallBall

/-! Maximal-determinant interpolation. For any complex matrix one
can bound the maximum of a vector in its range by the sum of absolute
values at a fixed set of at most rank-many coordinates. -/

@[expose] public section
noncomputable section
namespace JSS.Proper.SquareProof

open Matrix Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem interpolate_aux (N : Matrix I J ℂ) (r : J → I)
    (hd : (N.submatrix r id).det ≠ 0)
    (hm : ∀ r' : J → I, ‖(N.submatrix r' id).det‖ ≤ ‖(N.submatrix r id).det‖)
    (x : J → ℂ) (i : I) :
    ‖(N *ᵥ x) i‖ ≤ ∑ j, ‖(N *ᵥ x) (r j)‖ := by
  let B := (N.submatrix r id)ᵀ
  let d := B.det
  let v := B.cramer (N i)
  have hd' : d ≠ 0 := by simpa [d,B] using hd
  have hv : ∀ j, ‖v j‖ ≤ ‖d‖ := by
    intro j
    have he : B.updateCol j (N i) = (N.submatrix (Function.update r j i) id)ᵀ := by
      ext u l
      simp [Matrix.updateCol_apply,B,Function.update_apply]
      split <;> simp_all
    unfold v d
    rw [cramer_apply,he,det_transpose]
    exact (hm _).trans_eq (by rw [show B = (N.submatrix r id)ᵀ from rfl,det_transpose])
  have he : d * (N *ᵥ x) i = v ⬝ᵥ ((N.submatrix r id) *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
    change d * (N i ⬝ᵥ x) = B *ᵥ B.cramer (N i) ⬝ᵥ x
    rw [mulVec_cramer,smul_dotProduct]
    rfl
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hd')
  rw [← norm_mul,he,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _)

theorem interpolate (M : Matrix I J ℂ) :
    ∃ S : Finset I, #S ≤ Fintype.card J ∧ ∀ u ∈ LinearMap.range M.mulVecLin, ∀ R : ℝ, 0 ≤ R →
      (∀ i ∈ S, ‖u i‖ ≤ R) → ∀ i, ‖u i‖ ≤ (Fintype.card I : ℝ) * R := by
  obtain ⟨κ,c,hc,hsc,hlic⟩ := exists_linearIndependent' ℂ M.col
  let := Fintype.ofInjective c hc
  have hcard : Fintype.card κ = M.rank := by
    rw [← M.finrank_span_range_col,← hsc]
    exact linearIndependent_iff_card_eq_finrank_span.mp hlic
  let N := M.submatrix id c
  have hN : N.rank = M.rank := by
    rw [← N.finrank_span_range_col,← M.finrank_span_range_col,← hsc]
    rfl
  obtain ⟨ρ,r,hr,hsr,hlir⟩ := exists_linearIndependent' ℂ N.row
  let := Fintype.ofInjective r hr
  have heq : Fintype.card κ = Fintype.card ρ := by
    rw [hcard,← hN,← N.finrank_span_range_row,← hsr]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hlir).symm
  let e := Fintype.equivOfCardEq heq
  have hli : LinearIndependent ℂ (N.submatrix (r ∘ e) id).row := hlir.comp e e.injective
  have hd : (N.submatrix (r ∘ e) id).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hli)).ne_zero
  obtain ⟨p,_,hm⟩ := exists_max_image (univ : Finset (κ → I))
    (fun p => ‖(N.submatrix p id).det‖) ⟨r ∘ e,mem_univ _⟩
  have hp : (N.submatrix p id).det ≠ 0 :=
    norm_pos_iff.mp ((norm_pos_iff.mpr hd).trans_le (hm _ (mem_univ _)))
  have hk := M.rank_le_card_width
  have hj := M.rank_le_card_height
  refine ⟨univ.image p,card_image_le.trans (by rw [card_univ,hcard]; exact hk),?_⟩
  intro u hu R hR hS i
  have hrange : LinearMap.range M.mulVecLin = LinearMap.range N.mulVecLin := by
    rw [range_mulVecLin,range_mulVecLin,← hsc]
    rfl
  rw [hrange] at hu
  obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hu
  refine (interpolate_aux N p hp (fun r => hm r (mem_univ _)) x i).trans ?_
  refine (sum_le_sum (s := univ) (g := fun _ => R)
    (fun j _ => hS (p j) (mem_image_of_mem p (mem_univ j)))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,hcard]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hR

end JSS.Proper.SquareProof

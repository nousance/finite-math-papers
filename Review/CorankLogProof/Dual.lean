module

public import FiniteMath.Corank.Corner

@[expose] public section

/-!
# Simultaneous pivots

Fix one auxiliary field for the whole count. First choose a maximal minor in that field.
Over the reals, it remains nonsingular, so we can extend it to a real pivot. The resulting
pivot has full real rank and captures all the auxiliary rank. A row or column along the
real pivot is then determined by its restriction to the smaller minor.
-/

noncomputable section
namespace CorankLog
open Matrix Finset Corner
open scoped Classical

variable {F : Type*} [Field F] {n t : ℕ}

private lemma det_of_rank {M : Matrix (Fin t) (Fin t) F} (h : t ≤ M.rank) : M.det ≠ 0 := by
  obtain ⟨r, c, hu⟩ := exists_minor M h
  have hr : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact hu (det_zero_of_row_eq hne (by ext; simp [hij]))
  have hc : Function.Injective c := by
    intro i j hij
    by_contra hne
    exact hu (det_zero_of_column_eq hne (by intro; simp [hij]))
  let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
  let f := Equiv.ofBijective c (Finite.injective_iff_bijective.mp hc)
  change (M.submatrix e f).det ≠ 0 at hu
  rwa [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    isUnit_submatrix_equiv, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu

private lemma extend_minor (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin n) F)
    (ht : t ≤ M.rank) (r c : Fin t → Fin n) (hu : (M.submatrix r c).det ≠ 0)
    (hN : N.rank ≤ (N.submatrix r c).rank) :
    ∃ r c : Fin M.rank → Fin n, (M.submatrix r c).det ≠ 0 ∧
      N.rank ≤ (N.submatrix r c).rank := by
  induction ht using Nat.decreasingInduction with
  | self => exact ⟨r, c, hu, hN⟩
  | of_succ t hlt ih =>
    have h : ∃ i j, M i j ≠ completion M r c i j := by
      by_contra! he
      have he' : M = completion M r c := by ext i j; exact he i j
      have hle : M.rank ≤ t := calc
        _ = (completion M r c).rank := congrArg Matrix.rank he'
        _ ≤ (M.submatrix id c * (M.submatrix r c)⁻¹).rank := rank_mul_le_left _ _
        _ ≤ t := rank_le_width _
      omega
    obtain ⟨i, j, hne⟩ := h
    let e : Fin (t+1) ≃ Fin t ⊕ Unit := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ih (extend r i ∘ e) (extend c j ∘ e) ?_ ?_
    · rw [← submatrix_submatrix, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
        isUnit_submatrix_equiv, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        det_extend M r c hu]
      exact mul_ne_zero hu (sub_ne_zero.mpr hne)
    · rw [← submatrix_submatrix, rank_submatrix]
      exact hN.trans ((N.submatrix (extend r i) (extend c j)).rank_submatrix_le
        Sum.inl Sum.inl)

private lemma positions_of_map {r : Fin t → Fin n} (hr : Function.Injective r) :
    ∃ (s : Positions n t) (g : Fin t → Fin t), r = pick s ∘ g := by
  let s : Positions n t := ⟨univ.image r, by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]⟩
  have h (i : Fin t) : ∃ j, pick s j = r i := by
    change r i ∈ Set.range (pick s)
    rw [pick, range_orderEmbOfFin, mem_coe]
    exact mem_image_of_mem r (mem_univ i)
  choose g hg using h
  exact ⟨s, g, funext fun i => (hg i).symm⟩

theorem simultaneous (F : Type*) [Field F] (W : Square n) (ht : (bits ℝ W).rank = t) :
    ∃ r c : Positions n t, (bits ℝ (pivot r c W)).det ≠ 0 ∧
      (bits F W).rank ≤ (bits F (pivot r c W)).rank := by
  subst t
  obtain ⟨u, v, hv⟩ := exists_minor (bits F W) (le_refl _)
  let V : Square (bits F W).rank := fun i j => W (u i) (v j)
  have hb : (bits F W).rank ≤ (bits F V).rank := by
    rw [rank_of_det_ne_zero (show (bits F V).det ≠ 0 from hv), Fintype.card_fin]
  have hV : ((bits ℝ W).submatrix u v).det ≠ 0 :=
    det_of_rank (hb.trans (reduction_le F ℝ V))
  obtain ⟨r, c, hu, hN⟩ := extend_minor (bits ℝ W) (bits F W) (reduction_le F ℝ W) u v hV hb
  have hr : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact hu (det_zero_of_row_eq hne (by ext; simp [hij]))
  have hc : Function.Injective c := by
    intro i j hij
    by_contra hne
    exact hu (det_zero_of_column_eq hne (by intro; simp [hij]))
  obtain ⟨s, a, rfl⟩ := positions_of_map hr
  obtain ⟨w, b, rfl⟩ := positions_of_map hc
  have hM := ((bits ℝ W).submatrix (pick s) (pick w)).rank_submatrix_le a b
  rw [submatrix_submatrix, rank_of_det_ne_zero hu, Fintype.card_fin] at hM
  exact ⟨s, w, det_of_rank hM, hN.trans
    (((bits F W).submatrix (pick s) (pick w)).rank_submatrix_le a b)⟩

end CorankLog

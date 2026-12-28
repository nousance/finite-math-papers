module

public import Review.ExpansionProof.DeletionDefs
public import Review.ExpansionProof.Law

@[expose] public section

/-!
# Normals and rank under deletion

Full row rank is defined over the rationals. We transfer injectivity to the reals
using rational preimages of the coordinate vectors, then work with real normals.
-/

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset
open scoped Classical

variable {m l : ℕ}

/-- Rational row independence of an integer array is equivalent to real row independence. -/
theorem full_iff_real_vecMul_injective (A : ZMatrix m l) :
    full A ↔ Function.Injective fun u : Fin m → ℝ => u ᵥ* A.map (Int.castRingHom ℝ) := by
  let f := Rat.castHom ℝ
  have hcast : (A.map (Int.castRingHom ℚ)).map f = A.map (Int.castRingHom ℝ) := by
    ext i j
    exact Rat.cast_intCast (α := ℝ) (A i j)
  constructor
  · intro h x y hxy
    dsimp only at hxy
    funext i
    obtain ⟨u, hu⟩ := (Matrix.vecMul_injective_iff.mp h).mulVec_surjective (Pi.single i 1)
    have hu' : A.map (Int.castRingHom ℝ) *ᵥ (f ∘ u) = Pi.single i 1 := by
      funext j
      rw [← hcast, ← RingHom.map_mulVec, hu]
      by_cases hj : j = i <;> simp [hj]
    have he : x ⬝ᵥ Pi.single i 1 = y ⬝ᵥ Pi.single i 1 := by
      rw [← hu', dotProduct_mulVec, dotProduct_mulVec, hxy]
    simpa using he
  · intro h x y hxy
    have he : f ∘ x = f ∘ y := by
      apply h
      funext j
      dsimp only at hxy ⊢
      rw [← hcast, ← RingHom.map_vecMul, ← RingHom.map_vecMul, hxy]
    funext i
    exact Rat.cast_injective (α := ℝ) (congrFun he i)

/-- The rank and unit-normal tests below use the real matrix of the sample. -/
theorem full_iff_real_rank_eq (A : ZMatrix m l) :
    full A ↔ (A.map (Int.castRingHom ℝ)).rank = m := by
  rw [full_iff_real_vecMul_injective, vecMul_injective_iff,
    linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    finrank_span_range_row, eq_comm]

theorem full_iff_full_transpose (x : Sample m m) :
    full (mat x) ↔ full (mat (transpose x)) := by
  rw [full_iff_real_rank_eq, full_iff_real_rank_eq, mat_transpose, transpose_map, rank_transpose]

theorem normal_iff_vecMul_eq_zero (x : Sample m l) (u : Fin m → ℝ) :
    normal x u ↔ u ᵥ* (mat x).map (Int.castRingHom ℝ) = 0 := by
  simp [normal, funext_iff, vecMul, dotProduct, mat, mul_comm]

theorem not_full_iff_exists_normal (x : Sample m l) :
    ¬ full (mat x) ↔ ∃ u : Fin m → ℝ, (∑ i, u i ^ 2) = 1 ∧ normal x u := by
  rw [full_iff_real_vecMul_injective]
  constructor
  · intro h
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp h
    let u := a - b
    have hu : u ᵥ* (mat x).map (Int.castRingHom ℝ) = 0 := by
      rw [show u = a - b from rfl, sub_vecMul, hab, sub_self]
    have hs : 0 < ∑ i, u i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne)
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
    refine ⟨(Real.sqrt (∑ i, u i ^ 2))⁻¹ • u, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hs.le,
        ← mul_sum, inv_mul_cancel₀ hs.ne']
    · rw [normal_iff_vecMul_eq_zero, smul_vecMul, hu, smul_zero]
  · rintro ⟨u, hu, hn⟩ h
    have he := h ((normal_iff_vecMul_eq_zero x u).mp hn |>.trans (zero_vecMul _).symm)
    simp [he] at hu

theorem normal_transpose_iff_mulVec_eq_zero (x : Sample m l) (v : Fin l → ℝ) :
    normal (transpose x) v ↔ (mat x).map (Int.castRingHom ℝ) *ᵥ v = 0 := by
  rw [normal_iff_vecMul_eq_zero, mat_transpose, transpose_map, vecMul_transpose]

/-- Deleting a row with a nonzero coefficient in a relation preserves the right kernel. -/
theorem normal_transpose_of_dropRow (x : Sample (m+1) l) (u : Fin (m+1) → ℝ)
    (i : Fin (m+1)) (hu : normal x u) (hi : u i ≠ 0) :
    ∀ v, normal (transpose (dropRow i x)) v → normal (transpose x) v := by
  intro v hv
  rw [normal_iff_vecMul_eq_zero] at hu
  rw [normal_transpose_iff_mulVec_eq_zero] at hv ⊢
  let A := (mat x).map (Int.castRingHom ℝ)
  have hret : ∀ k, (A *ᵥ v) (i.succAbove k) = 0 := fun k => congrFun hv k
  have hdot : u ⬝ᵥ A *ᵥ v = 0 := by
    rw [dotProduct_mulVec, show u ᵥ* A = 0 from hu, zero_dotProduct]
  rw [dotProduct, Fin.sum_univ_succAbove _ i] at hdot
  simp only [hret, mul_zero, sum_const_zero, add_zero] at hdot
  funext k
  by_cases hk : k = i
  · subst k
    exact (mul_eq_zero.mp hdot).resolve_left hi
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    exact hret j

/-- Rank is unchanged because the right kernels agree. -/
theorem dropRow_rank_eq_of_normal (x : Sample (m+1) l) (u : Fin (m+1) → ℝ)
    (i : Fin (m+1)) (hu : normal x u) (hi : u i ≠ 0) :
    ((mat (dropRow i x)).map (Int.castRingHom ℝ)).rank =
      ((mat x).map (Int.castRingHom ℝ)).rank := by
  let A := (mat (dropRow i x)).map (Int.castRingHom ℝ)
  let B := (mat x).map (Int.castRingHom ℝ)
  have hker : A.mulVecLin.ker = B.mulVecLin.ker := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply]
    constructor
    · intro hv
      exact (normal_transpose_iff_mulVec_eq_zero x v).mp
        (normal_transpose_of_dropRow x u i hu hi v
          ((normal_transpose_iff_mulVec_eq_zero (dropRow i x) v).mpr hv))
    · intro hv
      exact funext fun j => congrFun hv (i.succAbove j)
  have he := A.mulVecLin.finrank_range_add_finrank_ker.trans
    B.mulVecLin.finrank_range_add_finrank_ker.symm
  rw [finrank_range_mulVecLin, finrank_range_mulVecLin, hker] at he
  exact Nat.add_right_cancel he

/-- Below full column rank one can delete a column while preserving rank and all left normals. -/
private theorem exists_redundant_column (x : Sample m (l+1))
    (hl : ((mat x).map (Int.castRingHom ℝ)).rank < l+1) :
    ∃ j : Fin (l+1),
      ((mat (dropCol j x)).map (Int.castRingHom ℝ)).rank =
        ((mat x).map (Int.castRingHom ℝ)).rank ∧
      ∀ v, normal (dropCol j x) v → normal x v := by
  have hn : ¬ full (mat (transpose x)) := by
    rw [full_iff_real_rank_eq, mat_transpose, transpose_map, rank_transpose]
    exact hl.ne
  obtain ⟨u, hu, hnu⟩ := (not_full_iff_exists_normal (transpose x)).mp hn
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! hz
    simp [hz] at hu
  refine ⟨j, ?_, normal_transpose_of_dropRow (transpose x) u j hnu hj⟩
  have hr := dropRow_rank_eq_of_normal (transpose x) u j hnu hj
  rw [show dropRow j (transpose x) = transpose (dropCol j x) from rfl,
    mat_transpose, mat_transpose, transpose_map, transpose_map, rank_transpose,
    rank_transpose] at hr
  exact hr

/-- Either the selected row deletion leaves full row rank or two redundant columns
can be removed. In each branch every normal of the retained block on the tested
side extends to a normal of the original square. -/
theorem deletion_cases (x : Sample (m+2) (m+2)) (u : Fin (m+2) → ℝ)
    (i : Fin (m+2)) (hu : normal x u) (hi : u i ≠ 0) :
    (full (mat (dropRow i x)) ∧
      ∀ v, normal (transpose (dropRow i x)) v → normal (transpose x) v) ∨
    (∃ j : Fin (m+2), ∃ k : Fin (m+1),
      ∀ w, normal (dropCol k (dropCol j x)) w → normal x w) := by
  by_cases h : full (mat (dropRow i x))
  · exact Or.inl ⟨h, normal_transpose_of_dropRow x u i hu hi⟩
  right
  have hr : ((mat x).map (Int.castRingHom ℝ)).rank < m+1 := by
    rw [← dropRow_rank_eq_of_normal x u i hu hi]
    rw [full_iff_real_rank_eq] at h
    exact lt_of_le_of_ne (rank_le_height _) h
  obtain ⟨j, hj, he⟩ := exists_redundant_column x (hr.trans (Nat.lt_succ_self _))
  obtain ⟨k, _, hk⟩ := exists_redundant_column (dropCol j x) (hj.trans_lt hr)
  exact ⟨j, k, fun w hw => he w (hk w hw)⟩

end FiniteMath.Boundary
end

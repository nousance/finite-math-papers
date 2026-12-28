module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # Rank factorisation on a row basis and a column basis -/

noncomputable section
namespace FiniteMath.SymmCount
open Matrix

theorem rank_factor {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (B : Matrix m n K) (f : a → m) (g : b → n)
    (hI : Set.range B.row ⊆ Submodule.span K (Set.range (B.row ∘ f)))
    (hJ : Set.range B.col ⊆ Submodule.span K (Set.range (B.col ∘ g)))
    (cI : Fintype.card a = B.rank) (cJ : Fintype.card b = B.rank) :
    ∃ P : Matrix b a K, B.submatrix f g * P = 1 ∧ P * B.submatrix f g = 1 ∧
      B = B.submatrix id g * P * B.submatrix f id := by
  have hx : ∀ i, ∃ c : a → K, ∑ k, c k • (B.row ∘ f) k = B.row i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun K).1 (hI ⟨i, rfl⟩)
  have hy : ∀ j, ∃ c : b → K, ∑ k, c k • (B.col ∘ g) k = B.col j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun K).1 (hJ ⟨j, rfl⟩)
  choose X hX using hx
  choose Y hY using hy
  have eX : B = Matrix.of X * B.submatrix f id := by
    ext i j
    have := congrFun (hX i) j
    simpa [Matrix.mul_apply, Finset.sum_apply] using this.symm
  have eY : B = B.submatrix id g * (Matrix.of Y)ᵀ := by
    ext i j
    have := congrFun (hY j) i
    simpa [Matrix.mul_apply, Finset.sum_apply, mul_comm] using this.symm
  have e1 : B.submatrix f id = B.submatrix f g * (Matrix.of Y)ᵀ := by
    conv_lhs => rw [eY]
    rfl
  have e2 : B.submatrix id g = Matrix.of X * B.submatrix f g := by
    conv_lhs => rw [eX]
    rfl
  have hr : B.rank ≤ (B.submatrix f g).rank := by
    calc B.rank = (Matrix.of X * (B.submatrix f g * (Matrix.of Y)ᵀ)).rank := by rw [← e1, ← eX]
      _ ≤ (B.submatrix f g * (Matrix.of Y)ᵀ).rank := rank_mul_le_right _ _
      _ ≤ _ := rank_mul_le_left _ _
  have e : a ≃ b := Fintype.equivOfCardEq (cI.trans cJ.symm)
  let S : Matrix a a K := (B.submatrix f g).submatrix id e
  have hS : IsUnit S := by
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    have : (B.submatrix f g).mulVec.Surjective := by
      rw [mulVec_surjective_iff_rank_eq_card]
      refine le_antisymm (rank_le_card_height _) (cI ▸ hr)
    intro v
    obtain ⟨w, hw⟩ := this v
    refine ⟨w ∘ e, ?_⟩
    rw [← hw]
    ext i
    simp only [S, mulVec, dotProduct, submatrix_apply, id, Function.comp]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hd := (Matrix.isUnit_iff_isUnit_det S).1 hS
  have s1 : S * S⁻¹ = 1 := mul_nonsing_inv S hd
  have s2 : S⁻¹ * S = 1 := nonsing_inv_mul S hd
  let P : Matrix b a K := S⁻¹.submatrix e.symm id
  have hB : B.submatrix f g = S.submatrix id e.symm := by
    ext i j; simp [S]
  have p1 : B.submatrix f g * P = 1 := by
    rw [hB, Matrix.submatrix_mul_equiv, s1, Matrix.submatrix_id_id]
  have p2 : P * B.submatrix f g = 1 := by
    have h : P * B.submatrix f g = (S⁻¹ * S).submatrix e.symm e.symm := by
      rw [hB]; exact (Matrix.submatrix_mul _ _ _ id _ Function.bijective_id).symm
    rw [h, s2, submatrix_one_equiv]
  refine ⟨P, p1, p2, ?_⟩
  calc B = Matrix.of X * B.submatrix f id := eX
    _ = Matrix.of X * (B.submatrix f g * P) * B.submatrix f id := by rw [p1, Matrix.mul_one]
    _ = _ := by rw [e2]; simp only [Matrix.mul_assoc]

/-- A symmetric matrix has a nonsingular principal block of full rank. -/
theorem principal {K : Type} [Field K] {m : Type} [Fintype m] [DecidableEq m]
    (B : Matrix m m K) (hB : Bᵀ = B) :
    ∃ I : Finset m, I.card = B.rank ∧
      IsUnit (B.submatrix (fun i : I => i.1) (fun i : I => i.1)) ∧
      B = B.submatrix id (fun i : I => i.1) *
        (B.submatrix (fun i : I => i.1) (fun i : I => i.1))⁻¹ * B.submatrix (fun i : I => i.1) id := by
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' K B.row
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  classical
  let I : Finset m := Finset.univ.image a
  have hr : Set.range (B.row ∘ fun i : I => i.1) = Set.range (B.row ∘ a) := by
    ext v; simp [I]
  have hc : Fintype.card I = B.rank := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ ha, ← finrank_span_range_row, ← hs,
      finrank_span_eq_card hl, Finset.card_univ]
  have hrow : Set.range B.row ⊆ Submodule.span K (Set.range (B.row ∘ fun i : I => i.1)) := by
    rw [hr, hs]; exact Submodule.subset_span
  have hcol : B.col = B.row := by
    funext i; ext j; exact congrFun (congrFun hB i) j
  obtain ⟨P, p1, p2, p3⟩ := rank_factor B (fun i : I => i.1) (fun i : I => i.1) hrow
    (by rw [hcol]; exact hrow) hc hc
  have hu : IsUnit (B.submatrix (fun i : I => i.1) (fun i : I => i.1)) :=
    ⟨⟨_, P, p1, p2⟩, rfl⟩
  refine ⟨I, by simpa using hc, hu, ?_⟩
  rw [Matrix.inv_eq_right_inv p1]; exact p3

end FiniteMath.SymmCount

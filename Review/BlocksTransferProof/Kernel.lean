module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Near solutions of integer equations are near solutions -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace ChangingBlocks
namespace Transfer

/-- Cramer's rule for an integer matrix with entries of size at most one. -/
theorem cramer_le {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) (hM : ∀ i j, |M i j| ≤ 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (ρ : κ → ℝ) (hρ : ∀ i, |ρ i| ≤ δ) (j : κ) :
    |cramer M ρ j| ≤ (Fintype.card κ).factorial * δ := by
  rcases hδ.eq_or_lt with rfl | pos
  · have : ρ = 0 := funext fun i => abs_nonpos_iff.mp (hρ i)
    rw [this, map_zero]; simp
  · have e : ρ = δ • fun i => ρ i / δ := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    rw [e, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos pos, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ pos.le
    have := Matrix.det_le (A := M.updateCol j fun i => ρ i / δ) (abv := AbsoluteValue.abs) (x := (1:ℝ))
      fun i k => by
        change |_| ≤ (1:ℝ)
        rw [Matrix.updateCol_apply]
        split_ifs
        · rw [abs_div, abs_of_pos pos, div_le_one pos]; exact hρ i
        · exact hM i k
    rw [one_pow, nsmul_eq_mul, mul_one] at this
    exact this

/-- If an integer matrix with entries 0, 1, -1 takes x to a vector with entries of size at
most δ, some y near x lies in its kernel. -/
theorem near_kernel {R C : Type*} [Fintype R] [Fintype C] (A : R → C → ℤ) (hA : ∀ r c, |A r c| ≤ 1)
    (x : C → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hx : ∀ r, |∑ c, (A r c : ℝ) * x c| ≤ δ) :
    ∃ y : C → ℝ, (∀ r, ∑ c, (A r c : ℝ) * y c = 0) ∧
      ∀ c, |x c - y c| ≤ (Fintype.card C).factorial * δ := by
  -- independent rows
  obtain ⟨κ, a, injA, spanA, indA⟩ := exists_linearIndependent' ℝ (fun r => fun c => (A r c : ℝ))
  have : Finite κ := Finite.of_injective a injA
  have : Fintype κ := Fintype.ofFinite κ
  let N : Matrix κ C ℝ := fun i c => A (a i) c
  have rankN : N.rank = Fintype.card κ := LinearIndependent.rank_matrix (M := N) indA
  -- independent columns
  obtain ⟨κ', b, injB, spanB, indB⟩ := exists_linearIndependent' ℝ (fun c => fun i => N i c)
  have : Finite κ' := Finite.of_injective b injB
  have : Fintype κ' := Fintype.ofFinite κ'
  have card : Fintype.card κ' = Fintype.card κ := by
    rw [← finrank_span_eq_card indB, spanB, ← rankN]
    exact Matrix.finrank_span_range_col N
  let e : κ ≃ κ' := (Fintype.equivOfCardEq card).symm
  have small : Fintype.card κ ≤ Fintype.card C := card ▸ Fintype.card_le_of_injective b injB
  let Z : Matrix κ κ ℤ := fun i j => A (a i) (b (e j))
  let M : Matrix κ κ ℝ := fun i j => N i (b (e j))
  have ZM : M = Z.map (Int.castRingHom ℝ) := rfl
  have unit : IsUnit M := by
    rw [← Matrix.linearIndependent_col_iff_isUnit]
    exact indB.comp e e.injective
  have detZ : M.det = (Z.det : ℝ) := by
    rw [ZM]; exact (RingHom.map_det (Int.castRingHom ℝ) Z).symm
  have det0 : M.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M).mp unit |>.ne_zero
  have det1 : 1 ≤ |M.det| := by
    rw [detZ] at det0 ⊢
    have : Z.det ≠ 0 := fun h => det0 (by rw [h]; exact Int.cast_zero)
    exact_mod_cast Int.one_le_abs this
  let ρ : κ → ℝ := fun i => ∑ c, N i c * x c
  let Δ : κ → ℝ := M.det⁻¹ • cramer M ρ
  have sol : M *ᵥ Δ = ρ := by
    simp only [Δ]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ det0, one_smul]
  have Δle : ∀ j, |Δ j| ≤ (Fintype.card C).factorial * δ := by
    intro j
    have h1 := cramer_le M (fun i j => by
      change |((A (a i) (b (e j)) : ℤ) : ℝ)| ≤ 1
      exact_mod_cast hA (a i) (b (e j))) hδ ρ (fun i => hx (a i)) j
    simp only [Δ, Pi.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_inv]
    have h2 : |M.det|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ det1
    refine (mul_le_of_le_one_left (abs_nonneg _) h2).trans (h1.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hδ
    exact_mod_cast Nat.factorial_le small
  let D : C → ℝ := fun c => if h : ∃ j, b (e j) = c then Δ h.choose else 0
  have Db : ∀ j, D (b (e j)) = Δ j := by
    intro j
    have h : ∃ k, b (e k) = b (e j) := ⟨j, rfl⟩
    have : h.choose = j := e.injective (injB h.choose_spec)
    simp only [D, dite_eq_left h, this]
  refine ⟨fun c => x c - D c, ?_, fun c => ?_⟩
  · have rows : ∀ i, ∑ c, (A (a i) c : ℝ) * (x c - D c) = 0 := by
      intro i
      simp only [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ c, (A (a i) c : ℝ) * D c = ∑ j, M i j * Δ j := by
        symm
        refine Fintype.sum_of_injective (fun j => b (e j)) (injB.comp e.injective) _ _ ?_ ?_
        · intro c hc
          have : ¬ ∃ j, b (e j) = c := hc
          simp only [D, dite_eq_right this, mul_zero]
        · intro j; rw [Db]
      rw [h1, sub_eq_zero]
      exact (congrFun sol i).symm
    intro r
    let φ : (C → ℝ) →ₗ[ℝ] ℝ := ∑ c, (x c - D c) • LinearMap.proj c
    have φv : ∀ v, φ v = ∑ c, v c * (x c - D c) := fun v => by
      simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    have le : Submodule.span ℝ (Set.range fun r => fun c => (A r c : ℝ)) ≤ LinearMap.ker φ := by
      rw [← spanA, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (φv _).trans (rows i)
    have := le (Submodule.subset_span ⟨r, rfl⟩)
    exact (φv _).symm.trans this
  · rw [sub_sub_cancel]
    by_cases h : ∃ j, b (e j) = c
    · obtain ⟨j, rfl⟩ := h
      rw [Db]; exact Δle j
    · simp only [D, dite_eq_right h, abs_zero]; positivity

end Transfer
end ChangingBlocks

module

public import Review.NearFair.Coarse
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-! # The literal row-space and singularity forms of the coarse bound -/

namespace NearFair

open Tikhomirov Finset Matrix

noncomputable section

def RowSpanMeets {m n i : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (g : Fin i → Fin n → ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧
    v ∈ Submodule.span ℝ (Set.range W) ∧ v ∈ Submodule.span ℝ (Set.range g)

theorem rowSpanMeets_augmentedRelation {m n i : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (g : Fin i → Fin n → ℝ) (h : RowSpanMeets W g) : AugmentedRelation W g := by
  obtain ⟨v, hv, hW, hg⟩ := h
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hW
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg
  have he : z ᵥ* W = ∑ k, z k • W k := by
    funext j
    simp [vecMul, dotProduct, Finset.sum_apply]
  refine ⟨z, c, by rw [he, hz, hc], Or.inl ?_⟩
  intro hz0
  rw [hz0] at hz
  simp only [Pi.zero_apply, zero_smul, sum_const_zero] at hz
  exact hv hz.symm

theorem exists_row_span_bound :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∀ d : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ n m i : ℕ, m + i < n → n - m ≤ d →
        ∀ p : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 →
        ∀ g : Fin i → Fin n → ℝ, LinearIndependent ℝ g →
          prob (bernMat p (Fin (m + 1)) (Fin n))
            (fun W => RowSpanMeets (signMatrixRect W) g) ≤ C * ((63 : ℝ) / 100) ^ n := by
  obtain ⟨w, hw, hwcap, h⟩ := exists_fixed_span_bound
  refine ⟨w, hw, hwcap, ?_⟩
  intro d
  obtain ⟨C, hC, hbound⟩ := h d
  refine ⟨C, hC, ?_⟩
  intro n m i hsize hdef p hp0 hp1 g hg
  have hmono := prob_mono (isLaw_bernMat (p := p) (by linarith : 0 ≤ p)
    (by linarith : p ≤ 1) (Fin (m + 1)) (Fin n)).nonneg
    (fun (W : Fin (m + 1) → Fin n → Bool) (hW : RowSpanMeets (signMatrixRect W) g) =>
      rowSpanMeets_augmentedRelation (signMatrixRect W) g hW)
  exact hmono.trans (hbound n m i hsize hdef p hp0 hp1 g hg)

/-- Corollary 4.4: actual square-matrix singularity, for all dimensions. -/
theorem exists_coarse_singularity_bound :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧ ∀ n : ℕ,
      ∀ p : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 →
        prob (bernMat p (Fin n) (Fin n)) (fun W => (signMatrixRect W).det = 0) ≤
          C * ((63 : ℝ) / 100) ^ n := by
  obtain ⟨w, hw, hwcap, h⟩ := exists_fixed_span_bound
  obtain ⟨C, hC, hbound⟩ := h 1
  refine ⟨w, C, hw, hwcap, hC, ?_⟩
  intro n p hp0 hp1
  cases n with
  | zero =>
    have hz : prob (bernMat p (Fin 0) (Fin 0)) (fun W => (signMatrixRect W).det = 0) = 0 := by
      simp [prob, ind]
    rw [hz]
    positivity
  | succ n =>
    let g : Fin 0 → Fin (n + 1) → ℝ := fun l => Fin.elim0 l
    have hg : LinearIndependent ℝ g := by
      apply Fintype.linearIndependent_iff.mpr
      intro c _ l
      exact Fin.elim0 l
    have hsub : ∀ W : Fin (n + 1) → Fin (n + 1) → Bool,
        (signMatrixRect W).det = 0 → AugmentedRelation (signMatrixRect W) g := by
      intro W hW
      obtain ⟨z, hz, hker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hW
      refine ⟨z, 0, ?_, Or.inl hz⟩
      simpa using hker
    exact (prob_mono (isLaw_bernMat (by linarith : 0 ≤ p) (by linarith : p ≤ 1) _ _).nonneg hsub).trans
      (hbound (n + 1) n 0 (by omega) (by omega) p hp0 hp1 g hg)

end

end NearFair

module
public import Review.NearFair.General.Reflection
public import Review.NearFair.General.UniformRates
public import Review.NearFair.RefinedCompressible.FixedSpan
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem exists_refined_singularity_bound :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧ ∀ n : ℕ,
      ∀ p : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 →
        prob (bernMat p (Fin n) (Fin n)) (fun W => (signMatrixRect W).det = 0) ≤
          C * ((103 : ℝ) / 200) ^ n := by
  obtain ⟨w, hw, hwcap, h⟩ := RefinedCompressible.exists_fixed_span_bound_515
  obtain ⟨C, hC, hbound⟩ := h 1
  refine ⟨w, C, hw, hwcap.trans (by norm_num), hC, ?_⟩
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

theorem exists_R_one_refined_bound :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧ ∀ n : ℕ, ∀ p : ℝ,
      |p - 1 / 2| ≤ w → R p 1 n ≤ C * ((103 : ℝ) / 200) ^ n := by
  obtain ⟨w, C, hw, hwcap, hC, h⟩ := exists_refined_singularity_bound
  have hside (n : ℕ) (p : ℝ) (hp0 : 1 / 2 - w ≤ p) (hp1 : p ≤ 1 / 2) :
      R p 1 n ≤ C * ((103 : ℝ) / 200) ^ n := by
    have hc : ∀ W : Fin n → Fin n → Bool,
        UnrestrictedRankDefect 1 W → (signMatrixRect W).det = 0 := by
      intro W hW
      by_contra hne
      have hr : (signMatrixRect W).rank = n := by
        simpa only [Fintype.card_fin] using rank_of_det_ne_zero hne
      have ht : (signMatrixRect W).rank + 1 ≤ n := hW
      omega
    exact (prob_mono (isLaw_bernMat (by linarith) (by linarith) (Fin n) (Fin n)).nonneg hc).trans
      (h n p hp0 hp1)
  refine ⟨w, C, hw, hwcap, hC, ?_⟩
  intro n p hp
  obtain ⟨hlo, hhi⟩ := abs_le.mp hp
  by_cases hhalf : p ≤ 1 / 2
  · exact hside n p (by linarith) hhalf
  · rw [R_flip]
    exact hside n (1 - p) (by linarith) (by linarith)


theorem uniformExp_R_one_refined : UniformExp (fun n p => R p 1 n) (103 / 200) := by
  obtain ⟨w, C, hw, hwc, hC, hN⟩ := exists_R_one_refined_bound
  exact ⟨w, C, hw, hwc, hC, 0, fun n _ p hp => hN n p hp⟩

end
end NearFair.General

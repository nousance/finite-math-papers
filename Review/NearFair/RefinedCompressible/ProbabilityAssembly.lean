module
public import Review.NearFair.RefinedCompressible.RectangularCover
public import Review.NearFair.CopyRelative
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov Compressible FiniteMath.NearFair.Analytic
noncomputable section

theorem prob_six_cover_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (E A B C D F G : Ω → Prop)
    (hcover : ∀ ω, E ω → A ω ∨ B ω ∨ C ω ∨ D ω ∨ F ω ∨ G ω)
    {r : ℝ} (hA : prob μ A ≤ r) (hB : prob μ B ≤ r)
    (hC : prob μ C ≤ r) (hD : prob μ D ≤ r)
    (hF : prob μ F ≤ r) (hG : prob μ G ≤ r) : prob μ E ≤ 6 * r := by
  have h₁ := prob_or_le hμ A (fun ω => B ω ∨ C ω ∨ D ω ∨ F ω ∨ G ω)
  have h₂ := prob_or_le hμ B (fun ω => C ω ∨ D ω ∨ F ω ∨ G ω)
  have h₃ := prob_or_le hμ C (fun ω => D ω ∨ F ω ∨ G ω)
  have h₄ := prob_or_le hμ D (fun ω => F ω ∨ G ω)
  have h₅ := prob_or_le hμ F G
  have h := prob_mono hμ hcover
  linarith

theorem twenty_seven_pred_le {n : ℕ} (hn : 1 ≤ n) :
    ((27 : ℝ) / 100) ^ (n - 1) ≤ 4 * ((27 : ℝ) / 100) ^ n := by
  have he : n = n - 1 + 1 := by omega
  conv_rhs => rw [he, pow_succ]
  have hp : 0 ≤ ((27 : ℝ) / 100) ^ (n - 1) := by positivity
  nlinarith only [hp]

theorem eventual_rectangular_of_parts {M k : ℕ} {Q : Finset ℕ} {a β D : ℝ}
    (hM : M ≤ 9) (ha : (137 : ℝ) / 500 < a)
    (hβ : 0 < β) (hβa : β < a) (hD : 0 ≤ D)
    (hcover : ∀ (p K δ : ℝ), 64 ≤ K → ∀ (m n : ℕ), 0 < n →
      ∀ W : Fin m → Fin n → Bool, CircuitFreeRowDependence Q W →
      HasIncompressibleLeftKernel δ (scaleNu K M) W ∨ HasScaleABLeftKernel M K δ W ∨
        ¬CenteredNormEvent p K (fun j i => W i j) ∨ IndependentHeads M W ∨
          UnequalHeads M W ∨ HasBalancedCircuit k W)
    (hAB : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p δ : ℝ,
      (499 : ℝ) / 1000 ≤ p → p ≤ (501 : ℝ) / 1000 → δ ≤ sparsity (scaleNu 64 M) →
      prob (bernMat p (Fin (n - 1)) (Fin n)) (HasScaleABLeftKernel M 64 δ) ≤ a ^ n)
    (hcir : ∀ p : ℝ, (499 : ℝ) / 1000 ≤ p → p ≤ (501 : ℝ) / 1000 → ∀ n : ℕ,
      prob (bernMat p (Fin (n - 1)) (Fin n)) (HasBalancedCircuit k) ≤
        D * (n : ℝ) ^ k * β ^ n) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ,
      1 / 2 - w ≤ p → p ≤ 1 / 2 →
      prob (bernMat p (Fin (n - 1)) (Fin n)) (CircuitFreeRowDependence Q) ≤ 6 * a ^ n := by
  let ν := scaleNu 64 M
  let δ := min (sparsity ν) (1 / 4)
  have hν : 0 < ν := scaleNu_pos (by norm_num) M
  have hν1 : ν ≤ 1 := scaleNu_le_one (by norm_num) M
  have hδ : 0 < δ := lt_min (sparsity_pos hν) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hδs : δ ≤ sparsity ν := min_le_left _ _
  obtain ⟨wH, hwH, hwH1, hH⟩ := exists_independent_heads_bound
  obtain ⟨CH, hCH, hH⟩ := hH M
  obtain ⟨wI, hwI, _, NI, _, hI⟩ := two_spare_columns_twenty_seven hδ hδ1 hν hν1
  obtain ⟨NA, hAB⟩ := hAB
  obtain ⟨NH, hPH⟩ := exists_polynomial_geometric_bound
    (by norm_num : (0 : ℝ) < 137 / 500) ha hCH.le M
  obtain ⟨NU, hPU⟩ := exists_polynomial_geometric_bound
    (b := a) (B := (M : ℝ) * (2 : ℝ) ^ 256)
    (by norm_num : (0 : ℝ) < 51 / 200) (by linarith) (by positivity) M
  obtain ⟨NC, hPC⟩ := exists_polynomial_geometric_bound hβ hβa hD k
  obtain ⟨NP, hPI⟩ := exists_polynomial_geometric_bound
    (b := a) (B := 4) (by norm_num : (0 : ℝ) < 27 / 100) (by linarith) (by norm_num) 0
  let w := min wH wI
  have hw : 0 < w := lt_min hwH hwI
  have hw1 : w ≤ 1 / 1000 := (min_le_left _ _).trans hwH1
  refine ⟨w, hw, hw1, NI + NA + NH + NU + NC + NP + M + 3, ?_⟩
  intro n hn p hpw hp1
  have hn2 : 2 ≤ n := by omega
  have hp0 : 0 ≤ p := by linarith
  have hpone : p ≤ 1 := by linarith
  have hplo : (499 : ℝ) / 1000 ≤ p := by linarith
  have hphi : p ≤ (501 : ℝ) / 1000 := by linarith
  have hpabs : |p - 1 / 2| ≤ wI := by
    have hww : w ≤ wI := min_le_right _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hinc : prob (bernMat p (Fin (n - 1)) (Fin n))
      (HasIncompressibleLeftKernel δ ν) ≤ a ^ n := by
    have h := hI (n - 2) (by omega) p hpabs
    have he1 : n - 2 + 1 = n - 1 := by omega
    have he2 : n - 2 + 2 = n := by omega
    rw [he1, he2] at h
    have hh := hPI n (by omega)
    simp only [pow_zero, mul_one] at hh
    exact h.trans ((twenty_seven_pred_le (by omega)).trans hh)
  have hab := hAB n (by omega) p δ hplo hphi hδs
  have hnorm : prob (bernMat p (Fin (n - 1)) (Fin n))
      (fun W => ¬CenteredNormEvent p 64 (fun j i => W i j)) ≤ a ^ n := by
    have he := Reduction.prob_bernMat_swap p
      (fun A : Fin n → Fin (n - 1) → Bool => ¬CenteredNormEvent p 64 A)
    exact he.le.trans ((centeredNorm_failure_le_quarter_of_ge hp0 hpone (by norm_num : (64 : ℝ) ≤ 64)
      n (n - 1) (by omega)).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) n))
  have hheads : prob (bernMat p (Fin (n - 1)) (Fin n)) (IndependentHeads M) ≤ a ^ n := by
    have hww : w ≤ wH := min_le_left _ _
    exact (hH n (by omega) p (by linarith) hp1).trans (hPH n (by omega))
  have huneq : prob (bernMat p (Fin (n - 1)) (Fin n)) (UnequalHeads M) ≤ a ^ n := by
    have h := prob_unequal_heads_le hplo hphi hM (by omega : 1 ≤ n)
    have hh := hPU n (by omega)
    exact h.trans (by nlinarith only [hh])
  have hcir' := (hcir p hplo hphi n).trans (hPC n (by omega))
  exact prob_six_cover_le (isLaw_bernMat hp0 hpone (Fin (n - 1)) (Fin n)).nonneg
    (CircuitFreeRowDependence Q) (HasIncompressibleLeftKernel δ ν)
    (HasScaleABLeftKernel M 64 δ) (fun W => ¬CenteredNormEvent p 64 (fun j i => W i j))
    (IndependentHeads M) (UnequalHeads M) (HasBalancedCircuit k)
    (hcover p 64 δ (by norm_num) (n - 1) n (by omega)) hinc hab hnorm hheads huneq hcir'

end
end NearFair.RefinedCompressible

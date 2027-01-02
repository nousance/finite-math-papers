module

public import Review.NearFair.Pairless.Deterministic

@[expose] public section

/-!
# Theorem R: pairless dependence in a rectangular near-fair sign matrix

This is a closed theorem about the actual Bernoulli matrix law, rank, and
absence of proportional rows. The three parts of the kernel trichotomy are
bounded by the proved incompressible, compressible and nearly-sparse results.
-/

namespace NearFair.Pairless

open Tikhomirov Matrix Finset Compressible NearSparse
open FiniteMath.NearFair.Analytic

noncomputable section

theorem eventual_rowDependence_one_sided :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ m₀ : ℕ,
      ∀ m : ℕ, m₀ ≤ m → ∀ p : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 →
        prob (bernMat p (Fin (m + 3)) (Fin (m + 4))) RowDependence ≤
          5 * ((9 : ℝ) / 20) ^ (m + 4) := by
  let κ : ℝ := 1 / (200 * 64)
  let ν : ℝ := κ / (4000 * 64)
  let δ : ℝ := min (sparsity ν) (1 / 4)
  have hκ : 0 < κ := by norm_num [κ]
  have hκ1 : κ ≤ 1 := by norm_num [κ]
  have hν : 0 < ν := by norm_num [ν, κ]
  have hν1 : ν ≤ 1 := by norm_num [ν, κ]
  have hδ : 0 < δ := lt_min (sparsity_pos hν) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hδs : δ ≤ sparsity ν := min_le_left _ _
  obtain ⟨wS, CS, hwS, hwS200, hCS, hnear⟩ := exists_near_sparse_bound
  obtain ⟨wI, hwI, _, mI, _, hincomp⟩ := two_spare_columns_two_fifths hδ hδ1 hν hν1
  obtain ⟨mC, hcomp⟩ := exists_compressible_kernel_bounds 0
  obtain ⟨mP, hpoly⟩ := Tikhomirov.TheoremA.exists_poly_mul_pow_le
    (by norm_num : (0 : ℝ) < 17 / 50) (by norm_num : (17 : ℝ) / 50 < 2 / 5) CS
  let w := min wS wI
  have hw : 0 < w := lt_min hwS hwI
  have hw200 : w ≤ 1 / 200 := (min_le_left _ _).trans hwS200
  refine ⟨w, hw, hw200, mI + mC + mP, ?_⟩
  intro m hm p hp0 hp1
  have hp0' : 0 ≤ p := by linarith
  have hp1' : p ≤ 1 := by linarith
  have hpabs : |p - 1 / 2| ≤ wI := by
    have hww : w ≤ wI := min_le_right _ _
    apply abs_le.mpr
    constructor <;> linarith
  have hplo : (99 : ℝ) / 200 ≤ p := by linarith
  have hphi : p ≤ (101 : ℝ) / 200 := by linarith
  have hinc := hincomp (m + 2) (by omega) p hpabs
  change prob (bernMat p (Fin (m + 3)) (Fin (m + 4)))
    (HasIncompressibleLeftKernel δ ν) ≤ (2 / 5 : ℝ) ^ (m + 3) at hinc
  have hclass : prob (bernMat p (Fin (m + 3)) (Fin (m + 4)))
      (HasClassLeftKernel 64 κ δ ν) ≤ ((9 : ℝ) / 20) ^ (m + 4) := by
    rw [prob_classLeft_transpose]
    exact (hcomp (m + 4) (m + 3) (by omega) (by omega) p 64 κ ν δ
      hplo hphi (by norm_num) hκ hκ1 rfl hδs).2
  have hnear' := hnear m p 64 κ
    (by have hww : w ≤ wS := min_le_left _ _; linarith) hp1 (by norm_num) (by rfl)
  have hnearB : prob (bernMat p (Fin (m + 3)) (Fin (m + 4)))
      (fun W => NearSparse.Pairless W ∧ NearlyTwoSparseKernel κ W) ≤ (2 / 5 : ℝ) ^ (m + 4) := by
    have hP := hpoly (m + 4) (by omega)
    have hdim : ((m : ℝ) + 4) ^ 2 ≤ (((m + 4 : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdim hCS.le)
      (by positivity : (0 : ℝ) ≤ ((17 : ℝ) / 50) ^ (m + 4))
    exact hnear'.trans (hmul.trans hP)
  have hlaw := isLaw_bernMat hp0' hp1' (Fin (m + 3)) (Fin (m + 4))
  have hu := (prob_mono hlaw.nonneg (fun W hW => rowDependence_cover 64 κ δ ν W hW)).trans
    (prob_or_le hlaw.nonneg _ _)
  have hv := prob_or_le hlaw.nonneg (HasClassLeftKernel 64 κ δ ν)
    (fun W => NearSparse.Pairless W ∧ NearlyTwoSparseKernel κ W)
  have hb : (2 / 5 : ℝ) ^ (m + 3) ≤ 3 * ((9 : ℝ) / 20) ^ (m + 4) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 5)
      (by norm_num : (2 : ℝ) / 5 ≤ 9 / 20) (m + 3)
    have he : ((9 : ℝ) / 20) ^ (m + 4) = ((9 : ℝ) / 20) ^ (m + 3) * (9 / 20) := by
      exact pow_succ _ _
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20) (m + 3)]
  have hb' : (2 / 5 : ℝ) ^ (m + 4) ≤ ((9 : ℝ) / 20) ^ (m + 4) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hall := hu.trans (add_le_add (le_refl _) hv)
  have hbound := hall.trans (add_le_add hinc (add_le_add hclass hnearB))
  exact hbound.trans ((add_le_add hb (add_le_add (le_refl _) hb')).trans_eq (by ring))

theorem rowDependence_one_sided :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 →
        prob (bernMat p (Fin (n - 1)) (Fin n)) RowDependence ≤ C * ((9 : ℝ) / 20) ^ n := by
  obtain ⟨w, hw, hw200, m₀, h⟩ := eventual_rowDependence_one_sided
  let C : ℝ := 5 + (((9 : ℝ) / 20) ^ (m₀ + 4))⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  have hC5 : 5 ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨w, C, hw, hw200, hC, ?_⟩
  intro n p hp0 hp1
  have hp0' : 0 ≤ p := by linarith
  have hp1' : p ≤ 1 := by linarith
  by_cases hn : m₀ + 4 ≤ n
  · have hh := h (n - 4) (by omega) p hp0 hp1
    have he1 : n - 4 + 3 = n - 1 := by omega
    have he2 : n - 4 + 4 = n := by omega
    rw [he1, he2] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hC5 (by positivity))
  · have hpow : ((9 : ℝ) / 20) ^ (m₀ + 4) ≤ ((9 : ℝ) / 20) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc prob (bernMat p (Fin (n - 1)) (Fin n)) RowDependence ≤ 1 :=
        (isLaw_bernMat hp0' hp1' (Fin (n - 1)) (Fin n)).prob_le_one _
      _ = (((9 : ℝ) / 20) ^ (m₀ + 4))⁻¹ * ((9 : ℝ) / 20) ^ (m₀ + 4) := by
        rw [inv_mul_cancel₀ (by positivity)]
      _ ≤ (((9 : ℝ) / 20) ^ (m₀ + 4))⁻¹ * ((9 : ℝ) / 20) ^ n :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ C * ((9 : ℝ) / 20) ^ n :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)

/-- **Theorem R, a fixed symmetric bias window and every dimension.** -/
theorem theoremR :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        prob (bernMat p (Fin (n - 1)) (Fin n)) RowDependence ≤ C * ((9 : ℝ) / 20) ^ n := by
  obtain ⟨w, C, hw, hw200, hC, h⟩ := rowDependence_one_sided
  refine ⟨w, C, hw, hw200, hC, ?_⟩
  intro n p hp
  obtain ⟨hlo, hhi⟩ := abs_le.mp hp
  by_cases hhalf : p ≤ 1 / 2
  · exact h n p (by linarith) hhalf
  · rw [prob_rowDependence_flip]
    exact h n (1 - p) (by linarith) (by linarith)

theorem theoremR_paper_form :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        prob (bernMat p (Fin (n - 1)) (Fin n)) RowDependence ≤
          C * ((1 : ℝ) / 2) ^ n * ((9 : ℝ) / 10) ^ n := by
  obtain ⟨w, C, hw, hw200, hC, h⟩ := theoremR
  refine ⟨w, C, hw, hw200, hC, ?_⟩
  intro n p hp
  have he : C * ((1 : ℝ) / 2) ^ n * ((9 : ℝ) / 10) ^ n = C * ((9 : ℝ) / 20) ^ n := by
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [he]
  exact h n p hp

end

end NearFair.Pairless

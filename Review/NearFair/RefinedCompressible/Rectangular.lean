module
public import Review.NearFair.RefinedCompressible.ProbabilityAssembly
public import Review.NearFair.RefinedCompressible.Reflection
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov Compressible FiniteMath.NearFair.Analytic
noncomputable section

theorem eventual_second_rectangular :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ,
      1 / 2 - w ≤ p → p ≤ 1 / 2 →
      prob (bernMat p (Fin (n - 1)) (Fin n)) (CircuitFreeRowDependence {4}) ≤
        6 * ((67 : ℝ) / 200) ^ n := by
  apply eventual_rectangular_of_parts (M := 7) (k := 6) (β := 317 / 1000) (D := 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro p K δ hK m n hn W hW
    exact second_rectangular_cover hK hn W hW
  · obtain ⟨N, hN⟩ := exists_second_scale_kernel_bound 0
    refine ⟨N, ?_⟩
    intro n hn p δ hp0 hp1 hδ
    rw [prob_scaleABLeft_transpose]
    exact hN n (n - 1) hn (by omega) p 64 δ (by linarith) (by linarith) (by norm_num) hδ
  · exact fun p hp0 hp1 n => prob_six_circuit_le hp0 hp1 n

theorem eventual_third_rectangular :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ,
      1 / 2 - w ≤ p → p ≤ 1 / 2 →
      prob (bernMat p (Fin (n - 1)) (Fin n)) (CircuitFreeRowDependence {4, 6}) ≤
        6 * ((279 : ℝ) / 1000) ^ n := by
  apply eventual_rectangular_of_parts (M := 9) (k := 8) (β := 139 / 500) (D := 256)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro p K δ hK m n hn W hW
    exact third_rectangular_cover hK hn W hW
  · obtain ⟨N, hN⟩ := exists_third_scale_kernel_bound 0
    refine ⟨N, ?_⟩
    intro n hn p δ hp0 hp1 hδ
    rw [prob_scaleABLeft_transpose]
    exact (hN n (n - 1) hn (by omega) p 64 δ hp0 hp1 (by norm_num) hδ).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  · exact fun p hp0 hp1 n => prob_eight_circuit_le hp0 hp1 n

theorem all_dimensions_symmetric {Q : Finset ℕ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (h : ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ,
      1 / 2 - w ≤ p → p ≤ 1 / 2 →
      prob (bernMat p (Fin (n - 1)) (Fin n)) (CircuitFreeRowDependence Q) ≤ 6 * a ^ n) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ 0 < C ∧ ∀ n : ℕ, ∀ p : ℝ,
      |p - 1 / 2| ≤ w →
      prob (bernMat p (Fin (n - 1)) (Fin n)) (CircuitFreeRowDependence Q) ≤ C * a ^ n := by
  obtain ⟨w, hw, hw1000, N, h⟩ := h
  let C : ℝ := 6 + (a ^ N)⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  have hC6 : 6 ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  have hside (n : ℕ) (p : ℝ) (hp0 : 1 / 2 - w ≤ p) (hp1 : p ≤ 1 / 2) :
      prob (bernMat p (Fin (n - 1)) (Fin n)) (CircuitFreeRowDependence Q) ≤ C * a ^ n := by
    by_cases hn : N ≤ n
    · exact (h n hn p hp0 hp1).trans (mul_le_mul_of_nonneg_right hC6 (pow_nonneg ha.le n))
    · have hpow : a ^ N ≤ a ^ n := pow_le_pow_of_le_one ha.le ha1 (by omega)
      calc _ ≤ 1 := (isLaw_bernMat (by linarith) (by linarith) (Fin (n - 1)) (Fin n)).prob_le_one _
        _ = (a ^ N)⁻¹ * a ^ N := by rw [inv_mul_cancel₀ (pow_ne_zero N ha.ne')]
        _ ≤ (a ^ N)⁻¹ * a ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ C * a ^ n := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (pow_nonneg ha.le n)
  refine ⟨w, C, hw, hw1000, hC, ?_⟩
  intro n p hp
  obtain ⟨hlo, hhi⟩ := abs_le.mp hp
  by_cases hhalf : p ≤ 1 / 2
  · exact hside n p (by linarith) hhalf
  · rw [prob_circuitFreeRowDependence_flip]
    exact hside n (1 - p) (by linarith) (by linarith)

/-- R2, for the actual rectangular sign law on a fixed symmetric bias window. -/
theorem theoremR2 :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ 0 < C ∧ ∀ n : ℕ, ∀ p : ℝ,
      |p - 1 / 2| ≤ w →
      prob (bernMat p (Fin (n - 1)) (Fin n)) (CircuitFreeRowDependence {4}) ≤
        C * ((17 : ℝ) / 50) ^ n := by
  obtain ⟨w, C, hw, hw1000, hC, h⟩ := all_dimensions_symmetric
    (by norm_num : (0 : ℝ) < 67 / 200) (by norm_num) eventual_second_rectangular
  refine ⟨w, C, hw, hw1000, hC, ?_⟩
  intro n p hp
  exact (h n p hp).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) n) hC.le)

/-- R3, excluding proportional pairs, four-circuits and six-circuits. -/
theorem theoremR3 :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ 0 < C ∧ ∀ n : ℕ, ∀ p : ℝ,
      |p - 1 / 2| ≤ w →
      prob (bernMat p (Fin (n - 1)) (Fin n)) (CircuitFreeRowDependence {4, 6}) ≤
        C * ((7 : ℝ) / 25) ^ n := by
  obtain ⟨w, C, hw, hw1000, hC, h⟩ := all_dimensions_symmetric
    (by norm_num : (0 : ℝ) < 279 / 1000) (by norm_num) eventual_third_rectangular
  refine ⟨w, C, hw, hw1000, hC, ?_⟩
  intro n p hp
  exact (h n p hp).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) n) hC.le)

end
end NearFair.RefinedCompressible

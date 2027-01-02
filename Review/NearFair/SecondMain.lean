module

public import Review.NearFair.RectangularScales
public import Review.NearFair.SecondRemainder
public import Review.NearFair.Fidelity
public import Review.NearFair.CircuitMoments

@[expose] public section

/-! # The completed second-scale corank-two theorem -/

namespace NearFair
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

theorem theoremS_eventual :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ, 8 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n)) (fun W => (signMatrixRect W).rank + 2 ≤ n) -
          (FirstMoment n p + secondSquareFirstMoment p n)| ≤ ((9 : ℝ) / 50) ^ n := by
  obtain ⟨w, hw, hwcap, NR, hNR, hR⟩ :=
    exists_second_remainder_of_rectangular rectangular_second_bound
  obtain ⟨NS, hS⟩ := secondStructured_uniform_exponential_error
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := (89 : ℝ) / 500) (b := (9 : ℝ) / 50) (B := 2)
    (by norm_num) (by norm_num) (by norm_num) 0
  refine ⟨w, hw, hwcap, NR + NS + NP, by omega, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hpS : |p - 1 / 2| ≤ 1 / 100 := hp.trans (hwcap.trans (by norm_num))
  let μ := bernMat p (Fin n) (Fin n)
  let E := fun W : Fin n → Fin n → Bool => (signMatrixRect W).rank + 2 ≤ n
  let U := secondStructuredEvent n
  let R := fun W => E W ∧ ¬U W
  let F := copy2SquareFirstMoment p n + secondSquareFirstMoment p n
  have hR0 : 0 ≤ prob μ R := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).prob_nonneg R
  have hRR := hR n (by omega) p hp
  have hSS := hS n (by omega) p hpS
  change prob μ R ≤ ((89 : ℝ) / 500) ^ n at hRR
  change |prob μ U - F| ≤ ((14 : ℝ) / 100) ^ n at hSS
  have hsplit : prob μ E = prob μ U + prob μ R :=
    prob_decompose_of_sub μ E U secondStructuredEvent_forces_rank_defect
  have he : prob μ E - F = (prob μ U - F) + prob μ R := by rw [hsplit]; ring
  rw [firstMoment_eq_labels]
  change |prob μ E - F| ≤ ((9 : ℝ) / 50) ^ n
  rw [he]
  have hP := hpoly n (by omega)
  simp only [pow_zero, mul_one] at hP
  calc _ ≤ |prob μ U - F| + |prob μ R| := abs_add_le _ _
       _ = |prob μ U - F| + prob μ R := by rw [abs_of_nonneg hR0]
       _ ≤ ((14 : ℝ) / 100) ^ n + ((89 : ℝ) / 500) ^ n := add_le_add hSS hRR
       _ ≤ ((89 : ℝ) / 500) ^ n + ((89 : ℝ) / 500) ^ n :=
         add_le_add (pow_le_pow_left₀ (by norm_num) (by norm_num) n) le_rfl
       _ = 2 * ((89 : ℝ) / 500) ^ n := by ring
       _ ≤ _ := hP

end
end NearFair

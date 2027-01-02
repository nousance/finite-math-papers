module

public import Review.NearFair.RectangularScales
public import Review.NearFair.ThirdPairBounds
public import Review.NearFair.ThirdUnion
public import Review.NearFair.Fidelity
public import Review.NearFair.CircuitMoments

@[expose] public section

/-! # The completed third-scale corank-two theorem -/

namespace NearFair
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

theorem theoremT_eventual :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ ∃ N : ℕ, 12 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n)) (fun W => (signMatrixRect W).rank + 2 ≤ n) -
          (FirstMoment n p + secondSquareFirstMoment p n + thirdSquareFirstMoment p n)| ≤ ((29 : ℝ) / 200) ^ n := by
  obtain ⟨w, hw, hwcap, NR, hNR, hR⟩ :=
    exists_third_remainder_of_pair_bounds thirdPairProbabilityBounds
  obtain ⟨NS, hS⟩ := thirdStructured_uniform_exponential_error
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := (289 : ℝ) / 2000) (b := (29 : ℝ) / 200) (B := 2)
    (by norm_num) (by norm_num) (by norm_num) 0
  refine ⟨w, hw, hwcap, NR + NS + NP, by omega, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hpS : |p - 1 / 2| ≤ 1 / 100 := hp.trans (hwcap.trans (by norm_num))
  let μ := bernMat p (Fin n) (Fin n)
  let E := fun W : Fin n → Fin n → Bool => (signMatrixRect W).rank + 2 ≤ n
  let U := thirdStructuredEvent n
  let R := fun W => E W ∧ ¬U W
  let F := copy2SquareFirstMoment p n + secondSquareFirstMoment p n + thirdSquareFirstMoment p n
  have hR0 : 0 ≤ prob μ R := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).prob_nonneg R
  have hRR := hR n (by omega) p hp
  have hSS := hS n (by omega) p hpS
  change prob μ R ≤ ((289 : ℝ) / 2000) ^ n at hRR
  change |prob μ U - F| ≤ ((14 : ℝ) / 100) ^ n at hSS
  have hsplit : prob μ E = prob μ U + prob μ R :=
    prob_decompose_of_sub μ E U thirdStructuredEvent_forces_rank_defect
  have he : prob μ E - F = (prob μ U - F) + prob μ R := by rw [hsplit]; ring
  rw [firstMoment_eq_labels]
  change |prob μ E - F| ≤ ((29 : ℝ) / 200) ^ n
  rw [he]
  have hP := hpoly n (by omega)
  simp only [pow_zero, mul_one] at hP
  calc _ ≤ |prob μ U - F| + |prob μ R| := abs_add_le _ _
       _ = |prob μ U - F| + prob μ R := by rw [abs_of_nonneg hR0]
       _ ≤ ((14 : ℝ) / 100) ^ n + ((289 : ℝ) / 2000) ^ n := add_le_add hSS hRR
       _ ≤ ((289 : ℝ) / 2000) ^ n + ((289 : ℝ) / 2000) ^ n :=
         add_le_add (pow_le_pow_left₀ (by norm_num) (by norm_num) n) le_rfl
       _ = 2 * ((289 : ℝ) / 2000) ^ n := by ring
       _ ≤ _ := hP

end
end NearFair

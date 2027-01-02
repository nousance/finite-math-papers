module

public import Review.NearFair.CorankTwoStructureProbability
public import Review.NearFair.Pairless.Main

@[expose] public section

/-!
# Closed exponential cost of elementary pairs outside the structured union

Theorem R is invoked here, not assumed. The deleted row contributes its
independent atom probability, leaving base `0.22725`; the polynomial index
count is then absorbed into base `0.24`, strictly below `1/4`.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic

noncomputable section

theorem rowPairlessDefect_one_eq {m n : ℕ} :
    (RowPairlessDefect 1 : (Fin m → Fin n → Bool) → Prop) = Pairless.RowDependence := by
  funext A
  apply propext
  constructor
  · rintro ⟨hrank, hrows⟩
    exact ⟨by omega, hrows⟩
  · rintro ⟨hrank, hrows⟩
    exact ⟨by omega, hrows⟩

/-- Uniform fixed-window bounds for both the explicit elementary-pair
union and the entire unstructured corank-two event after removing it. -/
theorem exists_elementary_remainder_bounds :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ,
      ∀ m : ℕ, N ≤ m + 1 → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        (prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) RowPairReduction +
          prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
            (fun A => RowPairReduction (fun i j => A j i)) ≤ (6 / 25 : ℝ) ^ (m + 1)) ∧
        (prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
            (fun A => (signMatrixRect A).rank + 2 ≤ m + 1 ∧ ¬copy2StructuredEvent (m + 1) A) ≤
          prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (PairlessRankDefect 2) +
            (6 / 25 : ℝ) ^ (m + 1)) := by
  obtain ⟨w, C, hw, hw200, hC, hR⟩ := Pairless.theoremR
  obtain ⟨N, hN⟩ := exists_polynomial_geometric_bound
    (a := (909 / 4000 : ℝ)) (b := (6 / 25 : ℝ)) (B := 4 * C)
    (by norm_num) (by norm_num) (by positivity) 2
  refine ⟨w, hw, hw200, N, fun m hm p hp => ?_⟩
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hph : p ≤ (101 : ℝ) / 200 := by linarith [(abs_le.mp hp).2]
  have hpc : 1 - p ≤ (101 : ℝ) / 200 := by linarith [(abs_le.mp hp).1]
  have hrect : prob (bernMat p (Fin m) (Fin (m + 1))) (RowPairlessDefect 1) ≤
      C * (9 / 20 : ℝ) ^ (m + 1) := by
    rw [rowPairlessDefect_one_eq]
    have hR' := hR (m + 1) p hp
    have hdim : m + 1 - 1 = m := by omega
    rw [hdim] at hR'
    exact hR'
  have hpoly := hN (m + 1) hm
  simp only [Nat.cast_add, Nat.cast_one] at hpoly
  have hterm : 4 * ((m : ℝ) + 1) * m * (101 / 200 : ℝ) ^ (m + 1) *
      prob (bernMat p (Fin m) (Fin (m + 1))) (RowPairlessDefect 1) ≤
        (6 / 25 : ℝ) ^ (m + 1) := by
    have hmm : ((m : ℝ) + 1) * m ≤ ((m : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    calc
      4 * ((m : ℝ) + 1) * m * (101 / 200 : ℝ) ^ (m + 1) *
          prob (bernMat p (Fin m) (Fin (m + 1))) (RowPairlessDefect 1)
        ≤ 4 * ((m : ℝ) + 1) * m * (101 / 200 : ℝ) ^ (m + 1) *
            (C * (9 / 20 : ℝ) ^ (m + 1)) := mul_le_mul_of_nonneg_left hrect (by positivity)
      _ = 4 * C * (((m : ℝ) + 1) * m) * ((101 / 200 : ℝ) * (9 / 20 : ℝ)) ^ (m + 1) := by
        rw [mul_pow]
        ring
      _ = 4 * C * (((m : ℝ) + 1) * m) * (909 / 4000 : ℝ) ^ (m + 1) := by norm_num
      _ ≤ (4 * C) * ((m : ℝ) + 1) ^ 2 * (909 / 4000 : ℝ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmm (by positivity)) (by positivity)
      _ ≤ _ := hpoly
  have hrow := prob_rowPairReduction_le (m := m) (n := m + 1)
    hp0 hp1 (by norm_num : (0 : ℝ) ≤ 101 / 200) hph hpc
  have hswap := Tikhomirov.Reduction.prob_bernMat_swap p
    (RowPairReduction (m := m) (n := m + 1))
  have helem : prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) RowPairReduction +
      prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
        (fun A => RowPairReduction (fun i j => A j i)) ≤
      4 * ((m : ℝ) + 1) * m * (101 / 200 : ℝ) ^ (m + 1) *
        prob (bernMat p (Fin m) (Fin (m + 1))) (RowPairlessDefect 1) := by linarith
  have hcover := prob_corankTwo_unstructured_le (m := m)
    hp0 hp1 (by norm_num : (0 : ℝ) ≤ 101 / 200) hph hpc
  exact ⟨helem.trans hterm, hcover.trans (add_le_add (le_refl _) hterm)⟩

end

end NearFair

module

public import Review.SquaresRouteProof.ClassRate

@[expose] public section

/-! # Every residue modulo every prime misses log^8 n positions -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain MarginMatch
open scoped Classical

theorem classes_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (fun X => Core p X ∧ ∃ u, SquaresLn.Rel X u ∧ ¬ ∀ P : ℕ, P.Prime → ∀ r : ℤ, Real.log n ^ 8 ≤ #{i | ¬ (P : ℤ) ∣ u i - r}) ≤
        Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨n₁, H1⟩ := SquaresRt.log_scale 1
  refine SquaresRt.negl_mono (SquaresRt.spread_rare hη hη1) (max n₁ 1) fun n hn p p1 p2 a ha X reg core hE => ?_
  obtain ⟨u, hu, h⟩ := hE
  refine ⟨u, hu, fun sp => h fun P hP r => le_trans ?_ (sp P hP r)⟩
  obtain ⟨l1, l2⟩ := H1 n (by omega)
  rw [one_mul] at l2
  calc Real.log n ^ 8 ≤ Real.log n ^ 30 := pow_le_pow_right₀ l1 (by norm_num)
    _ = (Real.log n ^ 6) ^ 5 := by ring
    _ ≤ _ := by gcongr

end SquaresCt

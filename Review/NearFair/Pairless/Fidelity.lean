module

public import Review.NearFair.Pairless.Main

@[expose] public section

namespace NearFair.Pairless

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

/-- The rank formulation in Theorem R is exactly linear dependence of the
family of rows, together with the literal absence of proportional rows. -/
theorem rowDependence_iff {m n : ℕ} (W : Fin m → Fin n → Bool) :
    RowDependence W ↔
      ¬LinearIndependent ℝ (signMatrixRect W).row ∧ NoProportionalRows (signMatrixRect W) := by
  have hrank : LinearIndependent ℝ (signMatrixRect W).row ↔ (signMatrixRect W).rank = m := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    rw [Fintype.card_fin, Set.finrank, finrank_span_range_row]
    exact eq_comm
  have hle := rank_le_height (signMatrixRect W)
  rw [hrank]
  unfold RowDependence
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨by omega, hp⟩

theorem theoremR_dependent_rows :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        prob (bernMat p (Fin (n - 1)) (Fin n))
          (fun W => ¬LinearIndependent ℝ (signMatrixRect W).row ∧
            NoProportionalRows (signMatrixRect W)) ≤ C * ((9 : ℝ) / 20) ^ n := by
  obtain ⟨w, C, hw, hw200, hC, h⟩ := theoremR
  refine ⟨w, C, hw, hw200, hC, ?_⟩
  intro n p hp
  have he := prob_congr (bernMat p (Fin (n - 1)) (Fin n)) (fun W => rowDependence_iff W)
  rw [← he]
  exact h n p hp

end

end NearFair.Pairless

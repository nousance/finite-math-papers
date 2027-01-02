module
public import Review.NearFair.General.RectangularProbability
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

theorem unrestrictedRankDefect_iff_corank {d m n : ℕ} (W : Fin m → Fin n → Bool) :
    UnrestrictedRankDefect d W ↔ d ≤ m - (signMatrixRect W).rank := by
  have h := rank_le_height (signMatrixRect W)
  unfold UnrestrictedRankDefect
  omega

theorem pairlessRankDefect_iff_corank {d m n : ℕ} (W : Fin m → Fin n → Bool) :
    PairlessRankDefect d W ↔
      d ≤ m - (signMatrixRect W).rank ∧ NoProportionalRows (signMatrixRect W) ∧
        NoProportionalCols (signMatrixRect W) := by
  change (UnrestrictedRankDefect d W ∧ _) ↔ _
  rw [unrestrictedRankDefect_iff_corank]

theorem R_eq_corank_probability (p : ℝ) (d m : ℕ) :
    R p d m = prob (bernMat p (Fin m) (Fin m))
      (fun W => d ≤ m - (signMatrixRect W).rank) :=
  prob_congr _ (fun W => unrestrictedRankDefect_iff_corank W)

end
end NearFair.General

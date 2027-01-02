module

public import Review.NearFair.CopyAssembly

@[expose] public section

namespace NearFair.Profiles
open Tikhomirov Matrix
noncomputable section

/-- Real corank under the independent sign-entry law. -/
def signCorankProbability (p : ℝ) (k n : ℕ) : ℝ :=
  prob (bernMat p (Fin n) (Fin n))
    (fun W => k ≤ n - (signMatrixRect W).rank)

theorem signCorankProbability_eq_rank_add (p : ℝ) (k n : ℕ) :
    signCorankProbability p k n = prob (bernMat p (Fin n) (Fin n))
      (fun W => (signMatrixRect W).rank + k ≤ n) := by
  apply prob_congr
  intro W
  have h := rank_le_height (signMatrixRect W)
  omega

end
end NearFair.Profiles

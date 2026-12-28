module

public import FiniteMath.ExactWalk.PairEnergyLower
public import FiniteMath.ExactWalk.Trace
public import FiniteMath.ExactWalk.Balance

@[expose] public section

/-!
# Two column bases force an average rank increment

Balance the row projection using positive column weights. The weighted
matrix is used only for the trace estimate. The sign law and the rank
increment in the conclusion both refer to the original coordinates.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}

/-- Every coordinate belonging to exactly one basis contributes at least
5(1 − ρ²)/36 to the bound on the expected number of extra equations. -/
theorem pair_energy_general (C : Matrix (Fin t) J ℝ) (u v : Fin t ↪ J)
    (μ : (J → Bit) → ℝ) (hu : goodBasis C u) (hv : goodBasis C v)
    (hμ : ∀ x, 0 ≤ μ x) (h1 : (∑ x, μ x) = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hc : ∀ i j : J, i ≠ j → |corr μ i j| ≤ ρ) :
    (1 - ρ^2) * (5 / 36) * ((exposed u v).card : ℝ) ≤
      ∑ x, ∑ y, μ x * μ y * (extra C (x+y) : ℝ) := by
  obtain ⟨w, hw, hbal⟩ := exists_balanced hu hv
  have hu' := goodBasis_scaled hu hw
  exact pair_energy_from_projection C (rowProj_symmetric _)
    (rowProj_idempotent _ hu') hμ h1 hρ hρ' hc (exposed u v) hbal
    (trace_scaled_le_extra C w hw hu')

/-- In particular, correlations of magnitude at most 0.14 give an average
rank increment of at least one sixteenth of the size of the symmetric
difference of the two bases. -/
theorem pair_energy (C : Matrix (Fin t) J ℝ) (u v : Fin t ↪ J)
    (μ : (J → Bit) → ℝ) (hu : goodBasis C u) (hv : goodBasis C v)
    (hμ : ∀ x, 0 ≤ μ x) (h1 : (∑ x, μ x) = 1)
    (hc : ∀ i j : J, i ≠ j → |corr μ i j| ≤ 14 / 100) :
    ((exposed u v).card : ℝ) / 16 ≤ ∑ x, ∑ y, μ x * μ y * (extra C (x+y) : ℝ) := by
  refine le_trans ?_ (pair_energy_general C u v μ hu hv hμ h1
    (by norm_num) (by norm_num) hc)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end LazyWalk.Exact

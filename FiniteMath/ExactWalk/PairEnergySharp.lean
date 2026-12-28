module

public import FiniteMath.ExactWalk.PairEnergy
public import FiniteMath.ExactWalk.BalanceTolerance

@[expose] public section

/-!
# The limiting pair-energy coefficient

Balancing to tolerance ε leaves squared off-diagonal mass at least
1/4 − ε² on each exposed row. The expected rank increment is independent
of the scaling, so taking arbitrarily small tolerances yields 1/4.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}

private theorem quarter_limit {A B : ℝ} (ha : 0 ≤ A)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → A * (1 / 4 - ε^2) ≤ B) :
    A / 4 ≤ B := by
  by_contra! hlt
  let ε := min ((A / 4 - B) / (A + 1)) (1 / 4)
  have hpos : 0 < ε :=
    lt_min (div_pos (sub_pos.mpr hlt) (by positivity)) (by norm_num)
  have hsmall : ε ≤ 1 / 4 := min_le_right _ _
  have hε : ε * (A + 1) ≤ A / 4 - B :=
    (le_div_iff₀ (by positivity : 0 < A + 1)).mp (min_le_left _ _)
  have hs : A * ε^2 ≤ A * ε :=
    mul_le_mul_of_nonneg_left (by nlinarith) ha
  linarith [h ε hpos (by linarith)]

/-- Arbitrarily accurate diagonal balancing gives the limiting coefficient.
The projection itself need not attain exact balance. -/
theorem pair_energy_sharp (C : Matrix (Fin t) J ℝ) (u v : Fin t ↪ J)
    (μ : (J → Bit) → ℝ) (hu : goodBasis C u) (hv : goodBasis C v)
    (hμ : ∀ x, 0 ≤ μ x) (h1 : (∑ x, μ x) = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hc : ∀ i j : J, i ≠ j → |corr μ i j| ≤ ρ) :
    (1 - ρ^2) * ((exposed u v).card : ℝ) / 4 ≤
      ∑ x, ∑ y, μ x * μ y * (extra C (x+y) : ℝ) := by
  apply quarter_limit (mul_nonneg (by nlinarith) (by positivity))
  intro ε he he'
  obtain ⟨w, hw, hbal⟩ := exists_balanced_tolerance hu hv he he'
  have hu' := goodBasis_scaled hu hw
  rw [mul_right_comm]
  refine pair_energy_from_diagonal C (rowProj_symmetric _)
    (rowProj_idempotent _ hu') hμ h1 hρ hρ' hc (exposed u v) ?_
    (trace_scaled_le_extra C w hw hu')
  intro i hmem
  obtain ⟨hlo, hhi⟩ := hbal i hmem
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

end LazyWalk.Exact

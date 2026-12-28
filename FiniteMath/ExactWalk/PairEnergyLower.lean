module

public import FiniteMath.ExactWalk.PairEnergyAverage
public import FiniteMath.ExactWalk.BalanceBound

@[expose] public section

/-!
# Pair correlation and the mean number of extra equations

Each balanced entry of the projection contributes at least 5/36 to the
sum of squared off-diagonal entries. Each such square contributes at
least a factor 1 − ρ² to the mean loss for two independent sign patterns.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {P : Matrix J J ℝ} {ρ : ℝ}
  {μ : (J → Bit) → ℝ} {t : ℕ}

/-- Rowwise trace loss. Removing the diagonal leaves squared mass
Pᵢᵢ(1 − Pᵢᵢ), since the projector is symmetric and idempotent. -/
theorem pair_row_lower (hs : Pᵀ = P) (hi : P * P = P)
    (h1 : (∑ x, μ x) = 1) (hc : ∀ i j, i ≠ j → |corr μ i j| ≤ ρ) (i : J) :
    (1 - ρ^2) * (P i i * (1 - P i i)) ≤
      ∑ j, (P i j)^2 * (1 - (corr μ i j)^2) := by
  calc
    _ = ∑ j, ((P i j)^2 - (if j = i then (P i i)^2 else 0)) * (1 - ρ^2) := by
      rw [← sum_mul, sum_sub_distrib, projector_row_sum hs hi i]
      simp
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      by_cases hji : j = i
      · subst j
        simp [corr_self μ h1]
      · rw [ite_eq_right hji, sub_zero]
        have h := abs_le.mp (hc i j (Ne.symm hji))
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (sq_le_sq' h.1 h.2) 1) (sq_nonneg _)

/-- Sum the row bounds on any set of coordinates for which the
off-diagonal squared mass is bounded below by a common constant. -/
theorem pair_loss_lower (hs : Pᵀ = P) (hi : P * P = P)
    (h1 : (∑ x, μ x) = 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hc : ∀ i j, i ≠ j → |corr μ i j| ≤ ρ) (S : Finset J)
    {L : ℝ} (hP : ∀ i ∈ S, L ≤ P i i * (1 - P i i)) :
    (1 - ρ^2) * L * (S.card : ℝ) ≤
      ∑ x, ∑ y, μ x * μ y *
        (Matrix.trace P - Matrix.trace (P * mask (x+y) * P * mask (x+y))) := by
  rw [average_mask_trace_loss hs hi μ h1]
  have hcoef : 0 ≤ 1 - ρ^2 := by nlinarith
  calc
    _ = ∑ _i ∈ S, (1 - ρ^2) * L := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, (1 - ρ^2) * (P i i * (1 - P i i)) := by
      apply sum_le_sum
      intro i hmem
      exact mul_le_mul_of_nonneg_left (hP i hmem) hcoef
    _ ≤ ∑ i, (1 - ρ^2) * (P i i * (1 - P i i)) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
      intro i _ _
      obtain ⟨hlo, hhi⟩ := projector_diag_bounds hs hi i
      exact mul_nonneg hcoef (mul_nonneg hlo (sub_nonneg.mpr hhi))
    _ ≤ _ := sum_le_sum fun i _ => pair_row_lower hs hi h1 hc i

/-- A pointwise comparison between trace loss and rank increment turns
the pair estimate into a lower bound on the expected rank increment. -/
theorem pair_energy_from_diagonal (C : Matrix (Fin t) J ℝ)
    (hs : Pᵀ = P) (hi : P * P = P)
    (hμ : ∀ x, 0 ≤ μ x) (h1 : (∑ x, μ x) = 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hc : ∀ i j, i ≠ j → |corr μ i j| ≤ ρ)
    (S : Finset J) {L : ℝ} (hP : ∀ i ∈ S, L ≤ P i i * (1 - P i i))
    (htr : ∀ s, Matrix.trace P - Matrix.trace (P * mask s * P * mask s) ≤
      (extra C s : ℝ)) :
    (1 - ρ^2) * L * (S.card : ℝ) ≤
      ∑ x, ∑ y, μ x * μ y * (extra C (x+y) : ℝ) := by
  refine (pair_loss_lower hs hi h1 hρ hρ' hc S hP).trans ?_
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (htr (x+y)) (mul_nonneg (hμ x) (hμ y))

/-- Projection entries in [1/6, 5/6] give squared off-diagonal mass
at least 5/36. This finite level of accuracy already suffices for the
pair comparison. -/
theorem pair_energy_from_projection (C : Matrix (Fin t) J ℝ)
    (hs : Pᵀ = P) (hi : P * P = P)
    (hμ : ∀ x, 0 ≤ μ x) (h1 : (∑ x, μ x) = 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hc : ∀ i j, i ≠ j → |corr μ i j| ≤ ρ)
    (S : Finset J) (hP : ∀ i ∈ S, 1 / 6 ≤ P i i ∧ P i i ≤ 5 / 6)
    (htr : ∀ s, Matrix.trace P - Matrix.trace (P * mask s * P * mask s) ≤
      (extra C s : ℝ)) :
    (1 - ρ^2) * (5 / 36) * (S.card : ℝ) ≤
      ∑ x, ∑ y, μ x * μ y * (extra C (x+y) : ℝ) := by
  refine pair_energy_from_diagonal C hs hi hμ h1 hρ hρ' hc S ?_ htr
  intro i hmem
  obtain ⟨hlo, hhi⟩ := hP i hmem
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

end LazyWalk.Exact

module

public import FiniteMath.ExactWalk.Balance
public import FiniteMath.ExactWalk.VolumeTolerance

@[expose] public section

/-!
# Simultaneous approximation to one half

The product of principal minors also gives a positive diagonal scaling
with every exposed projection entry as close to one half as desired.
-/

noncomputable section
namespace LazyWalk.Exact
open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}
  {C : Matrix (Fin t) J ℝ} {u v : Fin t ↪ J} {ε : ℝ}

/-- Any positive tolerance below one half can be imposed on the
symmetric difference of the bases. No attainment at zero is assumed. -/
theorem exists_balanced_tolerance (hu : goodBasis C u) (hv : goodBasis C v)
    (he : 0 < ε) (he' : ε < 1/2) :
    ∃ w : J → ℝ, (∀ i, 0 < w i) ∧ ∀ i ∈ exposed u v,
      1/2 - ε ≤ rowProj (C * diagonal w) i i ∧ rowProj (C * diagonal w) i i ≤ 1/2 + ε := by
  obtain ⟨g, hg, hgain⟩ := tolerance_gain he he'
  obtain ⟨w, hw, hstable⟩ := exists_stable_scaling hu hv hg
  have hu' := goodBasis_scaled hu hw
  have hv' := goodBasis_scaled hv hw
  refine ⟨w, hw, ?_⟩
  intro i hi
  by_contra hbad
  have hdiag := projector_diag_bounds (rowProj_symmetric _) (rowProj_idempotent _ hu') i
  obtain ⟨c, hc, hmul⟩ := hgain _ hdiag hbad
  have hs := mul_le_mul_of_nonneg_right (hstable i c hc)
    (sq_nonneg (1 + (c^2 - 1) * rowProj (C * diagonal w) i i))
  rw [balanceScore_stretch hu' hi hc, mul_comm g, mul_assoc] at hs
  exact (mul_lt_mul_of_pos_left hmul (balanceScore_pos hu' hv')).not_ge hs

end LazyWalk.Exact

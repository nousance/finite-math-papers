module

public import Review.DiagonalWideDensityProof.Gam
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! # The chi-square law has the usual density -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRare
open MeasureTheory Set
open DiagonalWide (chi gau_mass)

theorem polar {k : ℕ} (hk : 1 ≤ k) : ∃ K : ℝ, ∀ ψ : ℝ → ℝ,
    chi k ψ = K * ∫ y in Ioi (0 : ℝ), y ^ ((k : ℝ) / 2 - 1) * Real.exp (-(y / 2)) * ψ y := by
  have ne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set V : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin k))).real (Metric.ball 0 1)
  refine ⟨(√(2 * Real.pi) ^ k)⁻¹ * (k * (V * 2⁻¹)), fun ψ => ?_⟩
  have h1 : ∫ g : Fin k → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g i ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin k), Real.exp (-(1 / 2 * ‖x‖ ^ 2)) * ψ (‖x‖ ^ 2) := by
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).integral_comp' (g := fun g : Fin k → ℝ => Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g i ^ 2))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    simp only [this]; rfl
  have h2 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin k))) fun r : ℝ => Real.exp (-(1 / 2 * r ^ 2)) * ψ (r ^ 2)
  have h3 := integral_comp_rpow_Ioi (fun r : ℝ => r ^ (k - 1) • (Real.exp (-(1 / 2 * r ^ 2)) * ψ (r ^ 2))) (p := 1 / 2) (by norm_num)
  rw [finrank_euclideanSpace, Fintype.card_fin, ← h3] at h2
  have h4 : ∫ y in Ioi (0 : ℝ), (|(1 / 2 : ℝ)| * y ^ ((1 / 2 : ℝ) - 1)) • ((y ^ (1 / 2 : ℝ)) ^ (k - 1) • (Real.exp (-(1 / 2 * (y ^ (1 / 2 : ℝ)) ^ 2)) * ψ ((y ^ (1 / 2 : ℝ)) ^ 2))) =
      2⁻¹ * ∫ y in Ioi (0 : ℝ), y ^ ((k : ℝ) / 2 - 1) * Real.exp (-(y / 2)) * ψ y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have y0 : (0 : ℝ) < y := hy
    have a : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt y0.le]
    have b : y ^ ((1 / 2 : ℝ) - 1) * (y ^ (1 / 2 : ℝ)) ^ (k - 1) = y ^ ((k : ℝ) / 2 - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul y0.le, ← Real.rpow_add y0, Nat.cast_sub hk]; congr 1; push_cast; ring
    have c : |(1 / 2 : ℝ)| = 2⁻¹ := by norm_num
    have e : Real.exp (-(1 / 2 * y)) = Real.exp (-(y / 2)) := by congr 1; ring
    simp only [smul_eq_mul, a, c]
    rw [← b, e]; ring
  rw [h4] at h2
  unfold chi
  rw [h1, h2]
  simp only [nsmul_eq_mul, smul_eq_mul]; ring

/-- The mean of ψ under the chi-square law is its integral against the density. -/
theorem chi_dens {k : ℕ} (hk : 1 ≤ k) (ψ : ℝ → ℝ) : chi k ψ = ∫ y in Ioi (0 : ℝ), dens k y * ψ y := by
  obtain ⟨K, h⟩ := polar hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have G := Real.Gamma_pos_of_pos (half_pos k0)
  have one : chi k (fun _ => 1) = 1 := by
    simp only [chi, mul_one]; rw [gau_mass, Fintype.card_fin, inv_mul_cancel₀ root_pos.ne']
  have g := Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos k0) (r := 1 / 2) (by norm_num)
  have e : ∀ y : ℝ, y ^ ((k : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * y)) = y ^ ((k : ℝ) / 2 - 1) * Real.exp (-(y / 2)) * 1 := fun y => by
    rw [mul_one]; congr 2; ring
  simp only [e] at g
  rw [h, g, show (1 : ℝ) / (1 / 2) = 2 by norm_num] at one
  have p : (0 : ℝ) < 2 ^ ((k : ℝ) / 2) * Real.Gamma (k / 2) := by positivity
  have K1 : K = (2 ^ ((k : ℝ) / 2) * Real.Gamma (k / 2))⁻¹ := eq_inv_of_mul_eq_one_left one
  rw [h, K1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  simp only [dens]; ring

end DiagonalRare

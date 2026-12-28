module

public import Review.NearFair.Profiles.AnalysisLogWindow

@[expose] public section

/-!
# Analysis of the rare-zero logarithmic window

The window `n * ρ n - log n → y` forces the density and its accumulated
quadratic error to vanish. A local quadratic remainder for `log f`
then gives the normalized variable-power limit for `f (ρ n) ^ n`.
The argument concerns real functions only and assumes no matrix estimate.
-/

namespace RareZero.Window

open Filter Topology

noncomputable section

theorem density_tendsto_zero {ρ : ℕ → ℝ} {y : ℝ}
    (hwindow : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log (n : ℝ))
      atTop (𝓝 y)) :
    Tendsto ρ atTop (𝓝 0) := by
  have h := (hwindow.mul NearFair.Profiles.tendsto_nat_inv).add
    NearFair.Profiles.tendsto_log_nat_div_nat
  have he :
      (fun n : ℕ => ((n : ℝ) * ρ n - Real.log (n : ℝ)) * (n : ℝ)⁻¹ +
        Real.log (n : ℝ) / (n : ℝ)) =ᶠ[atTop] ρ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn0]
    ring
  simpa only [mul_zero, zero_add] using h.congr' he

theorem nat_mul_density_sq_tendsto_zero {ρ : ℕ → ℝ} {y : ℝ}
    (hwindow : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log (n : ℝ))
      atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ρ n ^ 2) atTop (𝓝 0) := by
  have h := (((hwindow.pow 2).mul NearFair.Profiles.tendsto_nat_inv).add
    ((hwindow.mul NearFair.Profiles.tendsto_log_nat_div_nat).const_mul 2)).add
      NearFair.Profiles.tendsto_log_sq_nat_div_nat
  have he :
      (fun n : ℕ =>
        ((n : ℝ) * ρ n - Real.log (n : ℝ)) ^ 2 * (n : ℝ)⁻¹ +
          2 * (((n : ℝ) * ρ n - Real.log (n : ℝ)) *
            (Real.log (n : ℝ) / (n : ℝ))) +
          Real.log (n : ℝ) ^ 2 / (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => (n : ℝ) * ρ n ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn0]
    ring
  simpa only [mul_zero, zero_mul, zero_add] using h.congr' he

/-- Every finite centered window eventually has a strictly positive density. -/
theorem density_eventually_pos {ρ : ℕ → ℝ} {y : ℝ}
    (hwindow : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log (n : ℝ))
      atTop (𝓝 y)) :
    ∀ᶠ n in atTop, 0 < ρ n := by
  have herror : ∀ᶠ n : ℕ in atTop,
      y - 1 < (n : ℝ) * ρ n - Real.log (n : ℝ) :=
    hwindow.eventually (lt_mem_nhds (by linarith : y - 1 < y))
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglarge : ∀ᶠ n : ℕ in atTop, 1 - y < Real.log (n : ℝ) :=
    hlog.eventually (eventually_gt_atTop (1 - y))
  filter_upwards [herror, hloglarge] with n hnerror hnlog
  have hprod : 0 < (n : ℝ) * ρ n := by linarith
  by_contra hρ
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (le_of_not_gt hρ)
  linarith

/-- A centered rare-zero sequence eventually belongs to every fixed
positive density window, with no separate sign hypothesis. -/
theorem density_eventually_in_window {ρ : ℕ → ℝ} {y w : ℝ}
    (hwindow : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log (n : ℝ))
      atTop (𝓝 y)) (hw : 0 < w) :
    ∀ᶠ n in atTop, 0 ≤ ρ n ∧ ρ n ≤ w := by
  filter_upwards [density_eventually_pos hwindow,
    (density_tendsto_zero hwindow).eventually (gt_mem_nhds hw)] with n hn0 hnw
  exact ⟨hn0.le, hnw.le⟩

/-- A local quadratic logarithm remainder yields the normalized block
limit on every nonnegative rare-zero window sequence. -/
theorem normalized_power_tendsto_of_log_bound {f : ℝ → ℝ} {s : ℕ}
    {ρ : ℕ → ℝ} {y : ℝ}
    (hwindow : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log (n : ℝ))
      atTop (𝓝 y))
    (hρ0 : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hlog : ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ x : ℝ,
      0 ≤ x → x ≤ ε → 0 < f x ∧ |Real.log (f x) + (s : ℝ) * x| ≤ C * x ^ 2) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ s * (f (ρ n)) ^ n)
      atTop (𝓝 (Real.exp (-(s : ℝ) * y))) := by
  obtain ⟨ε, C, hε, _hC, hlog⟩ := hlog
  have hρ := density_tendsto_zero hwindow
  have hρ2 := nat_mul_density_sq_tendsto_zero hwindow
  have hsmall : ∀ᶠ n in atTop,
      0 < f (ρ n) ∧ |Real.log (f (ρ n)) + (s : ℝ) * ρ n| ≤ C * ρ n ^ 2 := by
    filter_upwards [hρ0, hρ.eventually (gt_mem_nhds hε)] with n hn0 hnε
    exact hlog (ρ n) hn0 hnε.le
  have hzero : Tendsto
      (fun n : ℕ => (n : ℝ) * (Real.log (f (ρ n)) + (s : ℝ) * ρ n))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => C * ((n : ℝ) * ρ n ^ 2))
    · filter_upwards [hsmall] with n hn
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      calc
        (n : ℝ) * |Real.log (f (ρ n)) + (s : ℝ) * ρ n| ≤
            (n : ℝ) * (C * ρ n ^ 2) :=
          mul_le_mul_of_nonneg_left hn.2 (Nat.cast_nonneg n)
        _ = C * ((n : ℝ) * ρ n ^ 2) := by ring
    · simpa only [mul_zero] using hρ2.const_mul C
  have hexponent : Tendsto
      (fun n : ℕ => (s : ℝ) * Real.log (n : ℝ) + (n : ℝ) * Real.log (f (ρ n)))
      atTop (𝓝 (-(s : ℝ) * y)) := by
    have h := hzero.sub (hwindow.const_mul (s : ℝ))
    have he (n : ℕ) :
        (n : ℝ) * (Real.log (f (ρ n)) + (s : ℝ) * ρ n) -
          (s : ℝ) * ((n : ℝ) * ρ n - Real.log (n : ℝ)) =
            (s : ℝ) * Real.log (n : ℝ) + (n : ℝ) * Real.log (f (ρ n)) := by ring
    simpa only [he, zero_sub, neg_mul] using h
  apply ((Real.continuous_exp.tendsto _).comp hexponent).congr'
  filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hnsize
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : Real.exp ((s : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ s := by
    rw [mul_comm, Real.exp_mul_natCast, Real.exp_log hnpos]
  have hf : Real.exp ((n : ℝ) * Real.log (f (ρ n))) = f (ρ n) ^ n := by
    rw [mul_comm, Real.exp_mul_natCast, Real.exp_log hn.1]
  simp only [Function.comp_apply, Real.exp_add, hs, hf]

end
end RareZero.Window

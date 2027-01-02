module

public import Review.NearFair.Profiles.AnalysisLogWindow
public import Review.NearFair.Profiles.AnalysisPolynomial

@[expose] public section

namespace NearFair.Profiles
open Filter Topology
noncomputable section

/-- A bounded quartic remainder does not change a finite quadratic crossover. -/
theorem tendsto_pow_of_quadratic_remainder {δ u : ℕ → ℝ} {t A C : ℝ}
    (hδ : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t))
    (hu : ∀ᶠ n in atTop, |u n - 1 - A * δ n ^ 2| ≤ C * δ n ^ 4) :
    Tendsto (fun n : ℕ => u n ^ n) atTop (𝓝 (Real.exp (A * t))) := by
  have herr : Tendsto (fun n : ℕ => (n : ℝ) * (u n - 1 - A * δ n ^ 2))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => C * ((n : ℝ) * δ n ^ 4))
    · filter_upwards [hu] with n hn
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      calc
        (n : ℝ) * |u n - 1 - A * δ n ^ 2| ≤ (n : ℝ) * (C * δ n ^ 4) :=
          mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)
        _ = C * ((n : ℝ) * δ n ^ 4) := by ring
    · simpa only [mul_zero] using (tendsto_nat_mul_fourth hδ).const_mul C
  apply tendsto_pow_of_nat_mul_sub_one
  have hh := herr.add (hδ.const_mul A)
  have heq (n : ℕ) :
      (n : ℝ) * (u n - 1 - A * δ n ^ 2) + A * ((n : ℝ) * δ n ^ 2) =
        (n : ℝ) * (u n - 1) := by ring
  simpa only [heq, zero_add] using hh

/-- A convergent coefficient of the quartic term suffices; all finite even
polynomials in the bias are instances. -/
theorem tendsto_quadratic_polynomial_pow {δ r : ℕ → ℝ} {t A r₀ : ℝ}
    (hδ : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t))
    (hr : Tendsto r atTop (𝓝 r₀)) :
    Tendsto (fun n : ℕ => (1 + A * δ n ^ 2 + δ n ^ 4 * r n) ^ n)
      atTop (𝓝 (Real.exp (A * t))) := by
  apply tendsto_pow_of_nat_mul_sub_one
  have hh := (hδ.const_mul A).add ((tendsto_nat_mul_fourth hδ).mul hr)
  have he (n : ℕ) :
      A * ((n : ℝ) * δ n ^ 2) + ((n : ℝ) * δ n ^ 4) * r n =
        (n : ℝ) * (1 + A * δ n ^ 2 + δ n ^ 4 * r n - 1) := by ring
  simpa only [zero_mul, add_zero, he] using hh

/-- Exact degree-six even-polynomial form used by the four- and six-circuits. -/
theorem tendsto_even_polynomial_pow {δ : ℕ → ℝ} {t A B D : ℝ}
    (hδ : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => (1 + A * δ n ^ 2 + B * δ n ^ 4 + D * δ n ^ 6) ^ n)
      atTop (𝓝 (Real.exp (A * t))) := by
  have hr : Tendsto (fun n : ℕ => B + D * δ n ^ 2) atTop (𝓝 B) := by
    simpa only [mul_zero, add_zero] using (tendsto_sq_zero hδ).const_mul D |>.const_add B
  have heq (n : ℕ) :
      1 + A * δ n ^ 2 + δ n ^ 4 * (B + D * δ n ^ 2) =
        1 + A * δ n ^ 2 + B * δ n ^ 4 + D * δ n ^ 6 := by ring
  simpa only [heq] using tendsto_quadratic_polynomial_pow (A := A) hδ hr

/-- A bounded quartic remainder also suffices at a logarithmic crossover;
the linear exponent is allowed to diverge. -/
theorem tendsto_pow_div_rpow_of_quadratic_remainder_log_window
    {δ u : ℕ → ℝ} {b x A C : ℝ}
    (hδ : Tendsto (fun n : ℕ => 4 * (n : ℝ) * δ n ^ 2 - b * Real.log (n : ℝ))
      atTop (𝓝 x))
    (hu : ∀ᶠ n in atTop, |u n - 1 - A * δ n ^ 2| ≤ C * δ n ^ 4) :
    Tendsto (fun n : ℕ => u n ^ n / (n : ℝ) ^ (A * b / 4))
      atTop (𝓝 (Real.exp (A * x / 4))) := by
  let e : ℕ → ℝ := fun n => u n - 1 - A * δ n ^ 2
  have hd0 := tendsto_delta_zero_of_log_window hδ
  have hd4 := tendsto_nat_mul_fourth_of_log_window hδ
  have he : Tendsto (fun n : ℕ => (n : ℝ) * e n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => C * ((n : ℝ) * δ n ^ 4))
    · filter_upwards [hu] with n hn
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)).trans_eq (by ring)
    · simpa only [mul_zero] using hd4.const_mul C
  have he0 := tendsto_zero_of_nat_mul he
  have hz : Tendsto (fun n => u n - 1) atTop (𝓝 0) := by
    have hh := ((hd0.pow 2).const_mul A).add he0
    have heq (n : ℕ) : A * δ n ^ 2 + e n = u n - 1 := by dsimp [e]; ring
    simpa only [heq, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] using hh
  have hz2 : Tendsto (fun n : ℕ => (n : ℝ) * (u n - 1) ^ 2) atTop (𝓝 0) := by
    have hh := ((hd4.const_mul (A ^ 2)).add
      (((hd0.pow 2).mul he).const_mul (2 * A))).add (he.mul he0)
    have heq (n : ℕ) :
        A ^ 2 * ((n : ℝ) * δ n ^ 4) + 2 * A * (δ n ^ 2 * ((n : ℝ) * e n)) +
          ((n : ℝ) * e n) * e n = (n : ℝ) * (u n - 1) ^ 2 := by dsimp [e]; ring
    simpa only [heq, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add] using hh
  have hc : Tendsto (fun n : ℕ => (n : ℝ) * (u n - 1) -
      (A * b / 4) * Real.log (n : ℝ)) atTop (𝓝 (A * x / 4)) := by
    have hh := (hδ.const_mul (A / 4)).add he
    have heq (n : ℕ) :
        (A / 4) * (4 * (n : ℝ) * δ n ^ 2 - b * Real.log (n : ℝ)) + (n : ℝ) * e n =
          (n : ℝ) * (u n - 1) - (A * b / 4) * Real.log (n : ℝ) := by dsimp [e]; ring
    have hL : (A / 4) * x + 0 = A * x / 4 := by ring
    simpa only [heq, hL] using hh
  have heq (n : ℕ) : 1 + (u n - 1) = u n := by ring
  simpa only [heq] using tendsto_pow_div_rpow hz hz2 hc

/-- The same polynomial expansion, now at the logarithmic crossover. -/
theorem tendsto_quadratic_polynomial_pow_log_window {δ r : ℕ → ℝ} {b x A r₀ : ℝ}
    (hδ : Tendsto (fun n : ℕ => 4 * (n : ℝ) * δ n ^ 2 - b * Real.log (n : ℝ))
      atTop (𝓝 x))
    (hr : Tendsto r atTop (𝓝 r₀)) :
    Tendsto (fun n : ℕ => (1 + A * δ n ^ 2 + δ n ^ 4 * r n) ^ n /
        (n : ℝ) ^ (A * b / 4)) atTop (𝓝 (Real.exp (A * x / 4))) := by
  have hd0 := tendsto_delta_zero_of_log_window hδ
  have hd4 := tendsto_nat_mul_fourth_of_log_window hδ
  have hfactor : Tendsto (fun n : ℕ => A + δ n ^ 2 * r n) atTop (𝓝 A) := by
    simpa using ((hd0.pow 2).mul hr).const_add A
  let z : ℕ → ℝ := fun n => A * δ n ^ 2 + δ n ^ 4 * r n
  have hz : Tendsto z atTop (𝓝 0) := by
    have hh := (hd0.pow 2).mul hfactor
    have heq (n : ℕ) : δ n ^ 2 * (A + δ n ^ 2 * r n) = z n := by dsimp [z]; ring
    simpa only [heq, zero_pow (by decide : 2 ≠ 0), zero_mul] using hh
  have hz2 : Tendsto (fun n : ℕ => (n : ℝ) * z n ^ 2) atTop (𝓝 0) := by
    have hh := hd4.mul (hfactor.pow 2)
    have heq (n : ℕ) :
        ((n : ℝ) * δ n ^ 4) * (A + δ n ^ 2 * r n) ^ 2 = (n : ℝ) * z n ^ 2 := by
      dsimp [z]; ring
    simpa only [heq, zero_mul] using hh
  have hc : Tendsto (fun n : ℕ => (n : ℝ) * z n - (A * b / 4) * Real.log (n : ℝ))
      atTop (𝓝 (A * x / 4)) := by
    have hh := (hδ.const_mul (A / 4)).add (hd4.mul hr)
    have heq (n : ℕ) :
        (A / 4) * (4 * (n : ℝ) * δ n ^ 2 - b * Real.log (n : ℝ)) +
          ((n : ℝ) * δ n ^ 4) * r n =
            (n : ℝ) * z n - (A * b / 4) * Real.log (n : ℝ) := by dsimp [z]; ring
    have hL : (A / 4) * x + 0 * r₀ = A * x / 4 := by ring
    simpa only [heq, hL] using hh
  have heq (n : ℕ) : 1 + z n = 1 + A * δ n ^ 2 + δ n ^ 4 * r n := by dsimp [z]; ring
  simpa only [heq] using tendsto_pow_div_rpow hz hz2 hc

/-- The pair orientation sum gives the hyperbolic cosine. -/
theorem tendsto_pair_orientation_profile {δ : ℕ → ℝ} {t : ℝ}
    (hδ : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ =>
      (((1 / 2 + δ n) ^ 2 + (1 - (1 / 2 + δ n)) ^ 2) ^ n +
        (2 * (1 / 2 + δ n) * (1 - (1 / 2 + δ n))) ^ n) / (1 / 2 : ℝ) ^ n)
      atTop (𝓝 (2 * Real.cosh (4 * t))) := by
  have hp := tendsto_even_polynomial_pow (A := 4) (B := 0) (D := 0) hδ
  have hm := tendsto_even_polynomial_pow (A := -4) (B := 0) (D := 0) hδ
  have hlim : Real.exp (4 * t) + Real.exp (-4 * t) = 2 * Real.cosh (4 * t) := by
    rw [Real.cosh_eq, show -(4 * t) = -4 * t by ring]
    ring
  rw [← hlim]
  convert hp.add hm using 1
  ext n
  simp only [zero_mul, add_zero]
  rw [add_div, ← div_pow, ← div_pow]
  congr 2 <;> ring


/-- Lower-degree label families vanish after the leading polynomial and
exponential normalization in every finite quadratic crossover. -/
theorem tendsto_normalized_lower_degree {δ E : ℕ → ℝ} {t C b A : ℝ}
    {d D : ℕ} (hb : 0 < b) (hdD : d < D)
    (hδ : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t))
    (hE : ∀ᶠ n in atTop, |E n| ≤ C * (n : ℝ) ^ d * (b * (1 + A * δ n ^ 2)) ^ n) :
    Tendsto (fun n : ℕ => E n / ((n : ℝ) ^ D * b ^ n)) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (1 + A * δ n ^ 2) ^ n)
      atTop (𝓝 (Real.exp (A * t))) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_even_polynomial_pow (A := A) (B := 0) (D := 0) hδ)
  apply squeeze_zero_norm' (a := fun n : ℕ =>
    C * ((n : ℝ) ^ d / (n : ℝ) ^ D) * (1 + A * δ n ^ 2) ^ n)
  · filter_upwards [hE, eventually_ge_atTop 1] with n hnE hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hden : 0 < (n : ℝ) ^ D * b ^ n := mul_pos (pow_pos hnpos _) (pow_pos hb _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
    calc
      |E n| / ((n : ℝ) ^ D * b ^ n) ≤
          (C * (n : ℝ) ^ d * (b * (1 + A * δ n ^ 2)) ^ n) /
            ((n : ℝ) ^ D * b ^ n) := (div_le_div_iff_of_pos_right hden).mpr hnE
      _ = C * ((n : ℝ) ^ d / (n : ℝ) ^ D) * (1 + A * δ n ^ 2) ^ n := by
        rw [mul_pow]
        field_simp
  · simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_ratio_zero hdD).const_mul C).mul hp

end
end NearFair.Profiles

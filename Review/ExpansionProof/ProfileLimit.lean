module

public import Review.ExpansionProof.ProfileDefs

@[expose] public section

/-! # The full profile in the window centered at log n -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Finset Real Filter Topology

variable {P : ℕ → ℕ → ℝ} {d : ℕ} {l R : ℕ → ℝ} {y c b : ℝ}

theorem log_nat : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem poly_limit {z : ℕ → ℝ} {a : ℝ} (P : ℕ → ℕ → ℝ) (d : ℕ)
    (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun n => poly P d (z n)) atTop (𝓝 (poly P d a)) := by
  unfold poly
  exact tendsto_finsetSum _ fun s _ => (hz.pow s).const_mul (P d s)

theorem x_limit (hw : Tendsto (fun n : ℕ => l n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => x n (l n)) atTop (𝓝 (exp (-y))) := by
  refine hw.neg.rexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [x_eq_exp hn, neg_sub]

theorem exp_div_sq {n : ℕ} (hn : 0 < n) (a : ℝ) :
    exp a / (n:ℝ)^2 = exp (a - 2 * log n) := by
  rw [exp_sub, two_mul, exp_add, exp_log (by positivity), sq]

private theorem middle_scale (hw : Tendsto (fun n : ℕ => l n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => exp (3*l n/2) / (n:ℝ)^2) atTop (𝓝 0) := by
  have hs := Real.tendsto_exp_atBot.comp
    (log_nat.const_mul_atTop_of_neg (by norm_num : (-1/2:ℝ) < 0))
  have h := (hw.const_mul (3/2)).rexp.mul hs
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, exp_div_sq hn, ← exp_add]
  congr 1
  ring

theorem last_scale (hw : Tendsto (fun n : ℕ => l n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => exp (2*l n) / (n:ℝ)^2) atTop (𝓝 (exp (2*y))) := by
  refine (hw.const_mul 2).rexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [exp_div_sq hn, mul_sub]

/-- Each individual active size has a nonzero limiting share of the
normalization whenever its coefficient is positive. -/
theorem piece_limit (P : ℕ → ℕ → ℝ) (d s : ℕ)
    (hw : Tendsto (fun n : ℕ => l n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => piece P d s n (l n) / (n:ℝ)^2)
      atTop (𝓝 (P d s * exp ((2-(s:ℝ))*y))) := by
  have h := (last_scale hw).mul (((x_limit hw).pow s).const_mul (P d s))
  have he : exp (2*y) * (P d s * exp (-y)^s) = P d s * exp ((2-(s:ℝ))*y) := by
    rw [mul_left_comm, ← Real.exp_natCast_mul, ← exp_add]
    congr 2
    ring
  rw [he] at h
  simpa only [piece, div_mul_eq_mul_div] using h

/-- The large and middle terms vanish after division by n², while
the finite sum over all active sizes of the last family remains. -/
theorem value_limit (P : ℕ → ℕ → ℝ) (d : ℕ)
    (hw : Tendsto (fun n : ℕ => l n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => value P d n (l n) / (n:ℝ)^2)
      atTop (𝓝 (exp (2*y) * poly P d (exp (-y)))) := by
  have hx := x_limit hw
  have hn : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hL := ((hx.pow (2*d+4)).const_mul (L d)).div_atTop hn
  have hU := ((hx.pow (2*d+3)).const_mul (U d)).mul (middle_scale hw)
  have hV := (last_scale hw).mul (poly_limit P d hx)
  simpa only [value, large, middle, last, add_div, div_mul_eq_mul_div, mul_div_assoc,
    mul_zero, zero_add] using (hL.add hU).add hV

/-- Transfer a normalized limit through a relative equivalent. The
equivalent is necessarily nonzero eventually. -/
theorem transfer {F G D : ℕ → ℝ} {a : ℝ}
    (he : Tendsto (fun n => F n / G n) atTop (𝓝 1))
    (hl : Tendsto (fun n => G n / D n) atTop (𝓝 a)) :
    Tendsto (fun n => F n / D n) atTop (𝓝 a) := by
  have h := he.mul hl
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [he.eventually (lt_mem_nhds zero_lt_one)] with n hn
  have hg : G n ≠ 0 := fun h => by rw [h, div_zero] at hn; exact lt_irrefl _ hn
  exact div_mul_div_cancel₀ hg

theorem normalized_limit
    (he : Tendsto (fun n => (R n / (c * b^n)) / value P d n (l n)) atTop (𝓝 1))
    (hw : Tendsto (fun n : ℕ => l n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => R n / (c * b^n * (n:ℝ)^2))
      atTop (𝓝 (exp (2*y) * poly P d (exp (-y)))) := by
  simpa only [div_div] using transfer he (value_limit P d hw)

theorem profile_two (hP : ∀ z, poly P 2 z = 4*z^4 + 6*z^5 + 2*z^6) (y : ℝ) :
    exp (2*y) * poly P 2 (exp (-y)) = 4*exp (-2*y) + 6*exp (-3*y) + 2*exp (-4*y) := by
  have h (s : ℕ) : exp (2*y) * exp (-y)^s = exp ((2-(s:ℝ))*y) := by
    rw [← Real.exp_natCast_mul, ← exp_add]
    congr 1
    ring
  rw [hP, mul_add, mul_add, mul_left_comm _ (4:ℝ), mul_left_comm _ (6:ℝ),
    mul_left_comm _ (2:ℝ), h, h, h]
  norm_num

theorem normalized_limit_two (hP : ∀ z, poly P 2 z = 4*z^4 + 6*z^5 + 2*z^6)
    (he : Tendsto (fun n => (R n / (c * b^n)) / value P 2 n (l n)) atTop (𝓝 1))
    (hw : Tendsto (fun n : ℕ => l n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => R n / (c * b^n * (n:ℝ)^2))
      atTop (𝓝 (4*exp (-2*y) + 6*exp (-3*y) + 2*exp (-4*y))) := by
  rw [← profile_two hP]
  exact normalized_limit he hw

end FiniteMath.Boundary.Expansion.Profile
end

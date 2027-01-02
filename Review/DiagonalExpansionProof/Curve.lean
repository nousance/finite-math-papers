module

public import Review.DiagonalExpansionProof.Det
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! # G, G' and G'' at z = 1 from the coefficients and from the determinant -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset
open scoped Nat Classical

variable {n : ℕ}

theorem tl_Bd {a r l : ℝ} (a0 : 0 ≤ a) (hr : 0 ≤ r) (ha : a ≤ r ^ 2) (l1 : 0 ≤ l) (h : l * r < 1) : Bd l (tl a) (1 / (1 - l * r)) := by
  intro K
  have h1 : ∀ k ∈ range (K + 1), |PowerSeries.coeff k (tl a)| * l ^ k ≤ (l * r) ^ k := by
    intro k _
    rw [tl, PowerSeries.coeff_mk, mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with h
    · simp; positivity
    · rw [abs_of_nonneg (by positivity)]
      push Not at h
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp (by simpa using h.2)
      rw [show k / 2 = j by omega, hj, ← two_mul, pow_mul]
      exact pow_le_pow_left₀ a0 ha j
  refine (sum_le_sum h1).trans ?_
  have h5 := mul_neg_geom_sum (l * r) (K + 1)
  have h6 : 0 ≤ (l * r) ^ (K + 1) := by positivity
  rw [le_div_iff₀ (by linarith), mul_comm]; linarith

theorem fl_Bd (a l : ℝ) (hl : 0 ≤ l) : ∃ c, Bd l (fl a) c := by
  refine ⟨1 + |a| * l ^ 2, Bd.sub hl Bd.one (Bd.smul a fun K => ?_)⟩
  rw [nrm]
  by_cases h : 2 ∈ range (K + 1)
  · rw [sum_eq_single_of_mem 2 h (fun k _ hk => by rw [PowerSeries.coeff_X_pow, if_neg hk]; simp)]; simp [PowerSeries.coeff_X_pow]
  · rw [sum_eq_zero (fun k hk => by rw [PowerSeries.coeff_X_pow, if_neg (show ¬ k = 2 by rintro rfl; exact h hk)]; simp)]; positivity

theorem ev_X2 : ev (PowerSeries.X ^ 2) = 1 := by
  rw [ev, tsum_eq_single 2 (fun k hk => by rw [PowerSeries.coeff_X_pow, if_neg hk])]; simp [PowerSeries.coeff_X_pow]

theorem ev_fl (a : ℝ) : ev (fl a) = 1 - a := by
  have h : Bd 1 (PowerSeries.X ^ 2 : PowerSeries ℝ) 1 := fun K => by
    rw [nrm]
    by_cases h : 2 ∈ range (K + 1)
    · rw [sum_eq_single_of_mem 2 h (fun k _ hk => by rw [PowerSeries.coeff_X_pow, if_neg hk]; simp)]; simp [PowerSeries.coeff_X_pow]
    · rw [sum_eq_zero (fun k hk => by rw [PowerSeries.coeff_X_pow, if_neg (show ¬ k = 2 by rintro rfl; exact h hk)]; simp)]; norm_num
  rw [fl, sub_eq_add_neg, ← neg_smul, ev_add le_rfl Bd.one (Bd.smul _ h), ev_one, ev_smul, ev_X2]; ring

variable {a r q : ℝ} (a0 : 0 ≤ a) (hr : 0 ≤ r) (ha : a ≤ r ^ 2) (hq : 1 < q) (h : q * q * r < 1)
include a0 hr ha hq h

theorem a_lt : a < 1 := by
  have : r < 1 := by nlinarith
  nlinarith

theorem ev_tl : ev (tl a) = a / (1 - a) := by
  have h1 := a_lt a0 hr ha hq h
  obtain ⟨c, hc⟩ := fl_Bd a (q * q) (by positivity)
  have h2 := congrArg ev (tl_mul a)
  rw [ev_mul (by nlinarith) (tl_Bd a0 hr ha (by positivity) h) hc, ev_fl, ev_smul, ev_X2] at h2
  rw [eq_div_iff (by linarith)]; linarith

theorem ev_Dtl : ev (D (tl a)) = 2 * a / (1 - a) ^ 2 := by
  have h1 := a_lt a0 hr ha hq h
  obtain ⟨c, hc⟩ := fl_Bd a (q * q) (by positivity)
  obtain ⟨c', hc'⟩ := fl_Bd a q (by positivity)
  obtain ⟨c0, _, hD⟩ := Bd.D hq
  have q1 : 1 ≤ q := hq.le
  have tb := tl_Bd a0 hr ha (by positivity) h
  have tb' : Bd q (tl a) (1 / (1 - q * r)) := tl_Bd a0 hr ha (by positivity) (by nlinarith)
  have h2 := congrArg (fun f => ev (D f)) (tl_mul a)
  have hx : D (a • PowerSeries.X ^ 2) = (2 : ℝ) • (a • PowerSeries.X ^ 2) := by
    have := D_fl a
    rw [fl, D_sub, D_one, zero_sub, neg_inj] at this; exact this
  replace h2 : ev (D (tl a * fl a)) = ev (D (a • PowerSeries.X ^ 2)) := h2
  rw [D_mul, ev_add q1 ((hD _ _ tb).mul (by positivity) hc') (tb'.mul (by positivity) (hD _ _ hc)),
    ev_mul q1 (hD _ _ tb) hc', ev_mul q1 tb' (hD _ _ hc), ev_fl, D_fl, hx, ev_tl a0 hr ha hq h] at h2
  have e : ev (-((2 : ℝ) • (a • PowerSeries.X ^ 2))) = -(2 * a) := by
    rw [← neg_smul, ev_smul, ev_smul, ev_X2]; ring
  rw [e, ev_smul, ev_smul, ev_X2] at h2
  have h3 : 1 - a ≠ 0 := by linarith
  rw [eq_div_iff (by positivity)]
  field_simp at h2
  linarith

omit a0 hr ha hq h

/-- The function side. -/
theorem curve {μ : Fin n → ℝ} (r0 : 0 ≤ r) (hμ : ∀ l, 0 ≤ μ l ∧ μ l ≤ r ^ 2) (hq : 1 < q) (hqr : q * r < 1)
    {f : ℝ → ℝ} (hf : ∀ z, f z = (∏ l, (1 - z ^ 2 * μ l)) ^ (-(1 / 2) : ℝ)) :
    0 < f 1 ∧ f 1 ^ 2 * ∏ l, (1 - μ l) = 1 ∧
      deriv (deriv f) 1 = f 1 * ((∑ l, μ l / (1 - μ l)) ^ 2 + ∑ l, μ l * (1 + μ l) / (1 - μ l) ^ 2) := by
  have pos : ∀ z ∈ Set.Ioo 0 q, ∀ l, 0 < 1 - z ^ 2 * μ l := by
    intro z hz l
    have h1 : z ^ 2 * μ l ≤ z ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left (hμ l).2 (by positivity)
    have h2 : z * r ≤ q * r := mul_le_mul_of_nonneg_right hz.2.le r0
    have h3 : 0 ≤ z * r := mul_nonneg hz.1.le r0
    have h4 : (z * r) ^ 2 < 1 := by nlinarith
    nlinarith
  have one : (1 : ℝ) ∈ Set.Ioo 0 q := ⟨one_pos, hq⟩
  have fe : ∀ z ∈ Set.Ioo 0 q, f z = Real.exp (-(1 / 2) * ∑ l, Real.log (1 - z ^ 2 * μ l)) := by
    intro z hz
    rw [hf, Real.rpow_def_of_pos (prod_pos fun l _ => pos z hz l), Real.log_prod fun l _ => (pos z hz l).ne']
    congr 1; ring
  have d1 : ∀ z ∈ Set.Ioo 0 q, HasDerivAt f (f z * ∑ l, z * μ l / (1 - z ^ 2 * μ l)) z := by
    intro z hz
    have h1 : ∀ l, HasDerivAt (fun z => Real.log (1 - z ^ 2 * μ l)) (-(2 * z * μ l) / (1 - z ^ 2 * μ l)) z := by
      intro l
      have : HasDerivAt (fun z : ℝ => 1 - z ^ 2 * μ l) (-(2 * z * μ l)) z := by
        have := ((hasDerivAt_pow 2 z).mul_const (μ l)).const_sub 1
        simpa using this
      exact this.log (pos z hz l).ne'
    have h2 : HasDerivAt (fun z => ∑ l, Real.log (1 - z ^ 2 * μ l)) (∑ l, -(2 * z * μ l) / (1 - z ^ 2 * μ l)) z :=
      HasDerivAt.fun_sum fun l _ => h1 l
    have h3 := (h2.const_mul (-(1 / 2) : ℝ)).exp
    rw [← fe z hz] at h3
    have h4 := h3.congr_of_eventuallyEq (f₁ := f) (by filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw using fe w hw)
    convert h4 using 2
    rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  have d2 : HasDerivAt (fun z => f z * ∑ l, z * μ l / (1 - z ^ 2 * μ l))
      (f 1 * (∑ l, 1 * μ l / (1 - 1 ^ 2 * μ l)) * (∑ l, 1 * μ l / (1 - 1 ^ 2 * μ l)) + f 1 * ∑ l, μ l * (1 + μ l) / (1 - μ l) ^ 2) 1 := by
    refine (d1 1 one).mul (HasDerivAt.fun_sum fun l _ => ?_)
    have p1 := pos 1 one l
    have h1 : HasDerivAt (fun z : ℝ => z * μ l) (μ l) 1 := by simpa using (hasDerivAt_id (1 : ℝ)).mul_const (μ l)
    have h2 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 * μ l) (-(2 * μ l)) 1 := by
      have := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (μ l)).const_sub 1
      simpa using this
    have h3 := h1.div h2 p1.ne'
    convert h3 using 1
    simp only [one_pow, one_mul]; ring
  refine ⟨by rw [fe 1 one]; exact Real.exp_pos _, ?_, ?_⟩
  · have p0 : 0 < ∏ l, (1 - μ l) := prod_pos fun l _ => by simpa using pos 1 one l
    have : f 1 = (∏ l, (1 - μ l)) ^ (-(1 / 2) : ℝ) := by rw [hf]; simp
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul p0.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ p0.ne']
  · have e : deriv f =ᶠ[nhds 1] fun z => f z * ∑ l, z * μ l / (1 - z ^ 2 * μ l) := by
      filter_upwards [Ioo_mem_nhds one.1 one.2] with w hw using (d1 w hw).deriv
    rw [e.deriv_eq, d2.deriv]
    simp only [one_pow, one_mul]; ring

end DiagonalExpansion

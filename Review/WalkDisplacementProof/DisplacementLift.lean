module

public import Review.WalkDisplacementProof.Displacement

@[expose] public section

/-!
Appendix B.1, increasing the bias parameter.
Hold the polynomial R fixed while varying both b and λ together. The derivative
of the logarithmic term divided by b is at least t²/8. This covers the entire
derivative of the penalty divided by b.
-/

namespace FiniteMath.WalkDisplacement
open Real
noncomputable section

private theorem interval_mono {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x, a ≤ x → x ≤ b → ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  have h (x : ℝ) (hx : x ∈ Set.Icc a b) := hf x hx.1 hx.2
  have hm : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact continuousOn_of_forall_continuousAt fun x hx => (h x hx).choose_spec.1.continuousAt
    · intro x hx
      exact (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, hd, hd'⟩ := h x (interior_subset hx)
      rwa [hd.deriv]
  exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

private theorem one_sub_pos {b t : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 10/13) (ht' : t ≤ 1) :
    0 < 1-b*t :=
  sub_pos.mpr ((mul_le_of_le_one_right hb ht').trans_lt (by linarith))

private theorem G_lower {c b t : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hb' : b ≤ 10/13) (ht' : t ≤ 1) :
    6/5*(1+c) ≤ G c b t := by
  unfold G
  nlinarith [mul_le_of_le_one_right hb ht', sq_nonneg c]

private theorem G_lift_pos {c b t : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hb' : b ≤ 10/13) (ht' : t ≤ 1) : 0 < G c b t :=
  lt_of_lt_of_le (by positivity) (G_lower hc hb hb' ht')

private theorem one_sub_deriv (t b : ℝ) :
    HasDerivAt (fun x => 1-x*t) (-t) b := by
  simpa using ((hasDerivAt_id' b).mul_const t).const_sub 1

private theorem G_deriv (c t b : ℝ) :
    HasDerivAt (fun x => G c x t) (-t) b := by
  simpa [G] using ((hasDerivAt_id' b).mul_const t).const_sub (2*(1+c)^2)

private def logTerm (c t b : ℝ) :=
  log (G c b t) - log (2*(1+c)^2) - log (1-b*t)/2

private def logSlope (c t b : ℝ) :=
  -t/G c b t - (-t/(1-b*t))/2

private theorem logTerm_deriv {c t b : ℝ} (hg : 0 < G c b t) (hl : 0 < 1-b*t) :
    HasDerivAt (logTerm c t) (logSlope c t b) b := by
  exact (((G_deriv c t b).log hg.ne').sub_const (log (2*(1+c)^2))).sub
    (((one_sub_deriv t b).log hl.ne').div_const 2)

private theorem logSlope_deriv {c t b : ℝ} (hg : 0 < G c b t) (hl : 0 < 1-b*t) :
    HasDerivAt (logSlope c t) (t^2/(2*(1-b*t)^2) - t^2/G c b t^2) b := by
  have dk := hasDerivAt_const b (-t)
  apply ((dk.div (G_deriv c t b) hg.ne').sub
    ((dk.div (one_sub_deriv t b) hl.ne').div_const 2)).congr_deriv
  field_simp
  ring

/-- Since G ≥ 2(1-bt), the second derivative of the logarithmic term is at least t²/4. -/
private theorem curvature {c t b : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hl : 0 < 1-b*t) :
    t^2/4 ≤ t^2/(2*(1-b*t)^2) - t^2/G c b t^2 := by
  have h : 2*(1-b*t) ≤ G c b t := by
    unfold G
    nlinarith [mul_nonneg hb ht, sq_nonneg c]
  have h₁ : (1-b*t)^2 ≤ 1 := by
    nlinarith [mul_nonneg hb ht, mul_nonneg hl.le (mul_nonneg hb ht)]
  calc
    _ ≤ t^2/(4*(1-b*t)^2) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
    _ = t^2/(2*(1-b*t)^2) - t^2/(2*(1-b*t))^2 := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg t)
      (by positivity) (sq_le_sq' (by linarith) h)) _

/-- Differentiate bL' - L - b²t²/8 starting at zero. Its nonnegativity gives
the lower bound on the derivative of L/b without a singularity at zero. -/
private theorem logQuot_deriv {c t b : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 10/13) :
    ∃ d, HasDerivAt (fun x => logTerm c t x / x) d b ∧ t^2/8 ≤ d := by
  let f (x : ℝ) := x * logSlope c t x - logTerm c t x - x^2*t^2/8
  have h : f 0 ≤ f b := by
    apply interval_mono hb.le
    intro x hx hx'
    have hg : 0 < G c x t := G_lift_pos hc hx (hx'.trans hb') ht'
    have hl := one_sub_pos hx (hx'.trans hb') ht'
    have dx := hasDerivAt_id' x
    have df := (((dx.mul (logSlope_deriv hg hl)).sub (logTerm_deriv hg hl)).sub
      (((dx.pow 2).mul_const (t^2)).div_const 8))
    refine ⟨_, df, ?_⟩
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linarith only [mul_le_mul_of_nonneg_left (curvature hc ht hx hl) hx]
  have h₀ : f 0 = 0 := by simp [f, logTerm, G]
  rw [h₀] at h
  have hg : 0 < G c b t := G_lift_pos hc hb.le hb' ht'
  refine ⟨_, (logTerm_deriv hg (one_sub_pos hb.le hb' ht')).div (hasDerivAt_id' b) hb.ne', ?_⟩
  rw [le_div_iff₀ (by positivity)]
  unfold f at h
  linarith

private def penalty (c t R b : ℝ) :=
  c*t*(1-t)/(2*((1+c)+1)) * (R + 2*(1+c)/G c b t)^2

/-- Clear the positive denominators in the derivative estimate. -/
private theorem penalty_bound {s c t g r : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    (ht' : t ≤ 1) (hg : 0 < g) (hr : r ≤ 4)
    (hsc : 16*c ≤ (s+1)*s^3) (hq : 4*s^4*(1-t) ≤ g^2) :
    2*s*c*t^2*(1-t)/((s+1)*g^2)*r ≤ t^2/8 := by
  have ht₁ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ = 16*c*r * (s*t^2*(1-t)) := by ring
    _ ≤ (s+1)*s^3*4 * (s*t^2*(1-t)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans
        (mul_le_mul_of_nonneg_right hsc (by norm_num))
    _ = t^2 * ((s+1) * (4*s^4*(1-t))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity))
      (sq_nonneg t)

private theorem penalty_deriv {c t R b : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 2/9)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : R ≤ 13/6) (hb : 0 ≤ b) (hb' : b ≤ 10/13) :
    ∃ d, HasDerivAt (penalty c t R) d b ∧ d ≤ t^2/8 := by
  have hs : 0 < 1+c := by positivity
  have hg : 0 < G c b t := G_lift_pos hc hb hb' ht'
  -- The weaker bounds R ≤ 13/6 and 2s/G ≤ 5/3 still give a sum below four.
  have hr' : R + 2*(1+c)/G c b t ≤ 4 := by
    have h : 2*(1+c)/G c b t ≤ 5/3 := by
      rw [div_le_iff₀ hg]
      linarith only [G_lower hc hb hb' ht']
    linarith
  have hsc : 16*c ≤ ((1+c)+1)*(1+c)^3 := by
    linarith only [hc', sq_nonneg c, pow_nonneg hc 3, pow_nonneg hc 4]
  have hq : 4*(1+c)^4*(1-t) ≤ G c b t^2 := by
    have h₁ : b ≤ (1+c)^2 := by nlinarith [sq_nonneg c]
    have h₂ : (1+c)^2*(2-t) ≤ G c b t := by
      unfold G
      linarith only [mul_le_mul_of_nonneg_right h₁ ht]
    have h₃ : 0 ≤ 2-t := by linarith
    calc
      _ ≤ ((1+c)^2*(2-t))^2 := by
        linarith only [mul_nonneg (pow_nonneg hs.le 4) (sq_nonneg t)]
      _ ≤ _ := (sq_le_sq₀ (by positivity) hg.le).mpr h₂
  refine ⟨_, ?_, penalty_bound hs hc ht' hg hr' hsc hq⟩
  have dg := (hasDerivAt_const b (2*(1+c))).div (G_deriv c t b) hg.ne'
  apply (((dg.const_add R).pow 2).const_mul (c*t*(1-t)/(2*((1+c)+1)))).congr_deriv
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

private theorem D_div_eq {c t b : ℝ} (R : ℝ → ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hb : 0 < b) (hb' : b ≤ 10/13) :
    D c b b R t / b = logTerm c t b / b - penalty c t (R t) b := by
  have hg : 0 < G c b t := G_lift_pos hc hb.le hb' ht'
  rw [D_eq R t hc (by linarith) hb (by linarith) ht ht']
  unfold expandedD T logTerm penalty
  field_simp

private theorem D_div_mono {c t r b : ℝ} {R : ℝ → ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 2/9) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hR : R t ≤ 13/6) (hr : 0 < r) (hrb : r ≤ b) (hb : b ≤ 10/13) :
    D c r r R t / r ≤ D c b b R t / b := by
  rw [D_div_eq R hc ht ht' hr (hrb.trans hb), D_div_eq R hc ht ht' (hr.trans_le hrb) hb]
  apply interval_mono (f := fun x => logTerm c t x / x - penalty c t (R t) x) hrb
  intro x hx hx'
  obtain ⟨d, hd, h⟩ := logQuot_deriv hc ht ht' (hr.trans_le hx) (hx'.trans hb)
  obtain ⟨e, he, h'⟩ := penalty_deriv hc hc' ht ht' hR (hr.le.trans hx) (hx'.trans hb)
  exact ⟨d-e, hd.sub he, sub_nonneg.mpr (h'.trans h)⟩

/-- The biased scalar inequality of Appendix B.1 at λ = b, including b = ρ.
Equality holds exactly at t = 0. -/
theorem biased_scalar_lift {y b t : ℝ} (hy : 0 < y) (hy' : y ≤ 5/11)
    (hrb : bias y ≤ b) (hb : b ≤ 10/13) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    scalarBound (y^2) b b (3/2+3*y^2) (biasedR y) t := by
  have hr : 0 < bias y := by unfold bias; positivity
  have hc : y^2 ≤ 2/9 := by nlinarith
  have hR : biasedR y t ≤ 13/6 := by
    have h : bias y*t^2 ≤ t^2 := mul_le_of_le_one_left (sq_nonneg t) (by linarith)
    unfold biasedR
    nlinarith
  -- The endpoint gives D(r) ≥ 0, so increasing D/b also preserves the bound on D.
  obtain ⟨hj, hj', hd, he⟩ := biased_scalar hy (by linarith) ht ht'
  have hlog : log (J (y^2) (biasedR y) t) / (3/2+3*y^2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (log_nonpos hj.le hj') (by positivity)
  have hd₀ : 0 ≤ D (y^2) (bias y) (bias y) (biasedR y) t := by linarith only [hd, hlog]
  have hle : D (y^2) (bias y) (bias y) (biasedR y) t ≤ D (y^2) b b (biasedR y) t := by
    apply (div_le_div_iff_of_pos_right (hr.trans_le hrb)).mp
    exact (div_le_div_of_nonneg_left hd₀ hr hrb).trans
      (D_div_mono (sq_nonneg y) hc ht ht' hR hr hrb hb)
  refine ⟨hj, hj', hd.trans (add_le_add hle le_rfl), ?_⟩
  constructor
  · intro h
    exact he.mp (le_antisymm ((add_le_add hle le_rfl).trans_eq h) hd)
  · rintro rfl
    simpa [D] using he.mpr rfl

end
end FiniteMath.WalkDisplacement

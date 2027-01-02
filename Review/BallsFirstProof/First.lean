module

public import Review.BallsTypicalProof.Core

@[expose] public section

/-! # The leading scale of the ball, and a prescribed index -/

noncomputable section
namespace BallsTypical
open Finset Filter Topology BallsGumbel
open scoped Classical

variable {η : ℝ} {r h : ℕ}

def lead (n : ℕ) : ℝ := Real.sqrt (Real.log n)

lemma lead_top : Tendsto lead atTop atTop := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma lead_sq {n : ℕ} (hn : 1 ≤ n) : lead n ^ 2 = Real.log n := Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hn))

/-- The centering is sqrt(2 h log n) to leading order. -/
lemma scale_lead (h0 : 0 < h) : Tendsto (fun n : ℕ => scale (number univ h n) / lead n) atTop (𝓝 (Real.sqrt (2 * h))) := by
  have hs : (univ : Finset Bool).Nonempty := univ_nonempty
  have t1 : Tendsto (fun n : ℕ => Real.log (number univ h n) / Real.log n) atTop (𝓝 h) := by
    have lg : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have a : Tendsto (fun n : ℕ => (h : ℝ) + Real.log (cst h) / Real.log n) atTop (𝓝 h) := by simpa using (tendsto_const_nhds.div_atTop lg).const_add (h : ℝ)
    have b : Tendsto (fun n : ℕ => (h : ℝ) + Real.log 2 / Real.log n) atTop (𝓝 h) := by simpa using (tendsto_const_nhds.div_atTop lg).const_add (h : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
    · filter_upwards [number_ge (h := h) hs, lg.eventually_gt_atTop 0, eventually_gt_atTop 0] with n n1 l0 n0
      have n0 : (0 : ℝ) < n := by exact_mod_cast n0
      have cp := cst_pos (h := h)
      have := Real.log_le_log (by positivity) n1
      rw [Real.log_mul cp.ne' (by positivity), Real.log_pow] at this
      rw [le_div_iff₀ l0, add_mul, div_mul_cancel₀ _ l0.ne']; linarith
    · filter_upwards [(number_top (h := h) h0 hs).eventually_gt_atTop 0, lg.eventually_gt_atTop 0, eventually_gt_atTop 0] with n N0 l0 n0
      have n0 : (0 : ℝ) < n := by exact_mod_cast n0
      have := Real.log_le_log N0 (number_le (sides := univ) (h := h) n)
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at this
      rw [div_le_iff₀ l0, add_mul, div_mul_cancel₀ _ l0.ne']; linarith
  have t2 : Tendsto (fun n : ℕ => rad (number univ h n) / lead n) atTop (𝓝 (Real.sqrt (2 * h))) := by
    refine ((Real.continuous_sqrt.tendsto _).comp (t1.const_mul 2)).congr' ?_
    filter_upwards [(number_top (h := h) h0 hs).eventually_gt_atTop 1, eventually_ge_atTop 1] with n N1 n1
    have := Real.log_pos N1
    unfold rad lead
    rw [Function.comp_apply, ← Real.sqrt_div (by positivity)]; congr 1; ring
  have t3 : Tendsto (fun n : ℕ => shift (rad (number univ h n)) / lead n) atTop (𝓝 0) := (shift_top.comp (rad_top (number_top (h := h) h0 hs))).div_atTop lead_top
  have := t2.sub t3
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [(number_top (h := h) h0 hs).eventually_gt_atTop 1] with n N1
  rw [scale_eq N1, sub_div]

lemma log_root : Tendsto (fun n : ℕ => Real.log n / (Real.sqrt n * lead n)) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  refine (a.div_atTop lead_top).congr fun n => ?_
  rw [← Real.sqrt_eq_rpow, div_div]

lemma factor_bound (h2 : 2 ≤ h) (hη : 0 < η) : ∃ K : ℝ, ∀ᶠ a : ℕ × ℕ in reg η, 0 < factorC h a ∧ |Real.log (factorC h a)| ≤ K + h * Real.log a.1 := by
  refine ⟨h * Real.log (2 * Real.pi) + h * |Real.log (2 * Real.pi * (η * η))| + Real.log h, ?_⟩
  filter_upwards [facts hη, (err_small (h := h) h2 hη one_pos one_pos).mono fun _ q => q.1] with a fa C0
  obtain ⟨n0, d0, dn, p0, p1, q0, q1, ne⟩ := fa
  refine ⟨C0, ?_⟩
  have n1 : (1 : ℝ) ≤ a.1 := by exact_mod_cast n0
  have pp := Real.pi_pos
  set p : ℝ := (a.2 : ℝ) / a.1
  have s0 : 0 < p * (1 - p) := mul_pos q0 (by linarith)
  have s1 : p * (1 - p) ≤ 1 := by nlinarith
  have s2 : η * η ≤ p * (1 - p) := mul_le_mul p0 (by linarith) hη.le q0.le
  have hh : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have l1 : 0 ≤ Real.log a.1 := Real.log_nonneg n1
  have lh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have lp : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have x0 : 0 < 2 * Real.pi * (a.1 * (p * (1 - p))) := by positivity
  have e : Real.log (factorC h a) = Real.log h / 2 - ((h - 1 : ℕ) : ℝ) * (Real.log (2 * Real.pi * (a.1 * (p * (1 - p)))) / 2) := by
    change Real.log (Real.sqrt h / Real.sqrt (2 * Real.pi * (a.1 * (p * (1 - p)))) ^ (h - 1)) = _
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (by positivity), Real.log_sqrt x0.le]
  have up : Real.log (2 * Real.pi * (a.1 * (p * (1 - p)))) ≤ Real.log (2 * Real.pi) + Real.log a.1 := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log x0 ?_
    have : (a.1 : ℝ) * (p * (1 - p)) ≤ a.1 * 1 := mul_le_mul_of_nonneg_left s1 (by linarith)
    nlinarith
  have lo : Real.log (2 * Real.pi * (η * η)) ≤ Real.log (2 * Real.pi * (a.1 * (p * (1 - p)))) := by
    refine Real.log_le_log (by positivity) ?_
    have : 1 * (η * η) ≤ a.1 * (p * (1 - p)) := mul_le_mul n1 s2 (by positivity) (by linarith)
    nlinarith
  have A := neg_abs_le (Real.log (2 * Real.pi * (η * η)))
  have A0 := abs_nonneg (Real.log (2 * Real.pi * (η * η)))
  set Y := Real.log (2 * Real.pi * (a.1 * (p * (1 - p))))
  have aY : |Y| ≤ Real.log (2 * Real.pi) + |Real.log (2 * Real.pi * (η * η))| + Real.log a.1 := by rw [abs_le]; constructor <;> linarith
  have m : |((h - 1 : ℕ) : ℝ) * (Y / 2)| ≤ h * |Y| := by
    rw [abs_mul, abs_div, abs_two, Nat.abs_cast]
    refine mul_le_mul (by exact_mod_cast Nat.sub_le _ _) (by linarith [abs_nonneg Y]) (by positivity) (by positivity)
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.log h / 2)]
  have := mul_le_mul_of_nonneg_left aY (by linarith : (0 : ℝ) ≤ h)
  linarith

/-- The size of the ball to leading order beyond n mu. -/
theorem first (hη : 0 < η) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => ¬ |Real.log (bal r a X) - (a.1 * BallsNormal.bern (r + 1) (a.2 / a.1) (flog (r + 1)) +
      BallsNormal.tau (r + 1) (a.2 / a.1) (flog (r + 1)) * Real.sqrt (2 * (r + 1 : ℕ)) * (Real.sqrt a.1 * lead a.1))| ≤ ε * (Real.sqrt a.1 * lead a.1)) (reg η) (𝓝 0) := by
  have h2 : 2 ≤ r + 1 := by omega
  have h0 : 0 < r + 1 := by omega
  obtain ⟨sl, pos⟩ := small_log (h := r + 1) hη h2
  obtain ⟨K, fb⟩ := factor_bound (h := r + 1) h2 hη
  set T := tauMax (r + 1) (flog (r + 1)) with hT
  have T0 : 0 < T := by rw [hT]; unfold tauMax; positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨x, x1, x0⟩ := ((G_top.eventually_const_lt (show 1 - δ / 2 < 1 by linarith)).and (eventually_gt_atTop 0)).exists
  have gb : Tendsto G atBot (𝓝 0) := by
    unfold G
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  obtain ⟨y, y1, y0⟩ := ((gb.eventually_lt_const (show 0 < δ / 2 by linarith)).and (eventually_lt_atBot 0)).exists
  have u := (size_limit hη hr x).eventually_const_lt (show 1 - δ / 2 < _ from x1)
  have v := (size_limit hη hr y).eventually_lt_const (show _ < δ / 2 from y1)
  have hs : (univ : Finset Bool).Nonempty := univ_nonempty
  have l1 := (reg_fst (η := η)).eventually ((Metric.tendsto_nhds.1 (scale_lead h0)) (ε / (4 * T)) (by positivity))
  have bt := scale_top (number_top (h := r + 1) (sides := univ) h0 hs)
  have l2 : ∀ᶠ a : ℕ × ℕ in reg η, T * (x + -y) / scale (number univ (r + 1) a.1) / lead a.1 < ε / 4 := by
    have := ((tendsto_const_nhds (x := T * (x + -y))).div_atTop bt).div_atTop lead_top
    exact (reg_fst (η := η)).eventually (this.eventually_lt_const (by positivity))
  have l3 : ∀ᶠ a : ℕ × ℕ in reg η, |K| / (Real.sqrt a.1 * lead a.1) + (r + 1 : ℕ) * (Real.log a.1 / (Real.sqrt a.1 * lead a.1)) < ε / 4 := by
    have a := ((tendsto_const_nhds (x := |K|)).div_atTop ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_atTop₀ lead_top)).add (log_root.const_mul ((r + 1 : ℕ) : ℝ))
    rw [mul_zero, add_zero] at a
    exact (reg_fst (η := η)).eventually (a.eventually_lt_const (by positivity))
  filter_upwards [u, v, l1, l2, l3, fb, pos, facts hη, (reg_fst (η := η)).eventually (bt.eventually_gt_atTop 0), (reg_fst (η := η)).eventually (lead_top.eventually_gt_atTop 0)]
    with a u v l1 l2 l3 fb ap fa b0 ld
  obtain ⟨n0, d0, dn, p0, p1, q0, q1, ne⟩ := fa
  have n0r : (0 : ℝ) < a.1 := by exact_mod_cast n0
  have sn : 0 < Real.sqrt a.1 := Real.sqrt_pos.2 n0r
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prb_nonneg _ _)]
  set Λ := Real.sqrt a.1 * lead a.1 with hΛ
  have Λ0 : 0 < Λ := mul_pos sn ld
  set τ := BallsNormal.tau (r + 1) (a.2 / a.1) (flog (r + 1)) with hτ
  have t0 : 0 < τ := BallsNormal.tau_pos q0 q1 (nonaffine_log h2)
  have t1 : τ ≤ T := tau_le q0 q1 h0 _
  set b := scale (number univ (r + 1) a.1)
  have key : prb (tab a) (fun X => ¬ |Real.log (bal r a X) - (a.1 * BallsNormal.bern (r + 1) (a.2 / a.1) (flog (r + 1)) + τ * Real.sqrt (2 * (r + 1 : ℕ)) * Λ)| ≤ ε * Λ) ≤
      prb (tab a) (fun X => ¬ (Real.log (bal r a X) - (mid (r + 1) a + Real.log (factorC (r + 1) a))) / an (r + 1) a ≤ x) +
        prb (tab a) (fun X => (Real.log (bal r a X) - (mid (r + 1) a + Real.log (factorC (r + 1) a))) / an (r + 1) a ≤ y) := by
    refine prb_le_add fun X _ q => ?_
    by_contra w
    push Not at w
    refine q ?_
    obtain ⟨w1, w2⟩ := w
    rw [div_le_iff₀ ap] at w1
    rw [lt_div_iff₀ ap] at w2
    have m : mid (r + 1) a = a.1 * BallsNormal.bern (r + 1) (a.2 / a.1) (flog (r + 1)) + τ * Real.sqrt a.1 * b := rfl
    have an' : an (r + 1) a = τ * Real.sqrt a.1 / b := rfl
    have a1 : (x + -y) * an (r + 1) a ≤ ε / 4 * Λ := by
      rw [div_lt_iff₀ ld, div_lt_iff₀ b0] at l2
      rw [an', mul_div_assoc', div_le_iff₀ b0]
      have : (x + -y) * (τ * Real.sqrt a.1) ≤ (T * (x + -y)) * Real.sqrt a.1 := by
        have xy : 0 < x + -y := by linarith
        have := mul_le_mul_of_nonneg_right t1 (by positivity : 0 ≤ (x + -y) * Real.sqrt a.1)
        linarith
      have := mul_le_mul_of_nonneg_right l2.le sn.le
      rw [hΛ]; linarith
    have a2 : |τ * Real.sqrt a.1 * b - τ * Real.sqrt (2 * (r + 1 : ℕ)) * Λ| ≤ ε / 4 * Λ := by
      rw [Real.dist_eq, lt_div_iff₀ (by positivity)] at l1
      have e : τ * Real.sqrt a.1 * b - τ * Real.sqrt (2 * (r + 1 : ℕ)) * Λ = τ * (b / lead a.1 - Real.sqrt (2 * (r + 1 : ℕ))) * Λ := by rw [hΛ]; field_simp
      rw [e, abs_mul, abs_mul, abs_of_pos t0, abs_of_pos Λ0]
      refine mul_le_mul_of_nonneg_right ?_ Λ0.le
      have := mul_le_mul_of_nonneg_right t1 (abs_nonneg (b / lead a.1 - Real.sqrt (2 * (r + 1 : ℕ))))
      linarith
    have a3 : |Real.log (factorC (r + 1) a)| ≤ ε / 4 * Λ := by
      refine fb.2.trans ?_
      rw [mul_div_assoc', ← add_div, div_lt_iff₀ Λ0] at l3
      linarith [le_abs_self K]
    rw [m] at w1 w2
    have a2 := abs_le.1 a2
    have a3 := abs_le.1 a3
    have xp : x * an (r + 1) a ≤ ε / 4 * Λ := by nlinarith
    have yp : -(ε / 4 * Λ) ≤ y * an (r + 1) a := by nlinarith
    rw [abs_le]; constructor <;> linarith [a2.1, a2.2, a3.1, a3.2, mul_pos hε Λ0]
  have cx := prb_compl ne fun X => (Real.log (bal r a X) - (mid (r + 1) a + Real.log (factorC (r + 1) a))) / an (r + 1) a ≤ x
  refine lt_of_le_of_lt key ?_
  have u' : 1 - δ / 2 < prb (tab a) (fun X => (Real.log (bal r a X) - (mid (r + 1) a + Real.log (factorC (r + 1) a))) / an (r + 1) a ≤ x) := u
  have v' : prb (tab a) (fun X => (Real.log (bal r a X) - (mid (r + 1) a + Real.log (factorC (r + 1) a))) / an (r + 1) a ≤ y) < δ / 2 := v
  linarith

/-- The largest fiber is almost the whole ball. -/
theorem covered (hη : 0 < η) (hr : 1 ≤ r) (M : ∀ a : ℕ × ℕ, BallsStrip.Table a.1 → ℝ)
    (hM : ∀ a X K, (∀ I : Idx univ (r + 1) a.1, I ≠ K → (fiber a.2 X I.1 : ℝ) < fiber a.2 X K.1) → M a X = fiber a.2 X K.1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => ¬ |M a X / bal r a X - 1| ≤ ε) (reg η) (𝓝 0) := by
  have h2 : 2 ≤ r + 1 := by omega
  have h0 : 0 < r + 1 := by omega
  have hs : (univ : Finset Bool).Nonempty := univ_nonempty
  obtain ⟨sl, pos⟩ := small_log (h := r + 1) hη h2
  have t := (core hη hr (show (0 : ℝ) < 1 / 4 by norm_num) le_rfl).add (gap_whp hη h2 sl)
  rw [add_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => prb_nonneg _ _) ?_ t
  have bigN : Tendsto (fun n : ℕ => 1 / (number univ (r + 1) n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (number_top h0 hs)
  filter_upwards [pos, (reg_fst (η := η)).eventually (bigN.eventually_lt_const hε), (reg_fst (η := η)).eventually ((number_top (h := r + 1) (sides := univ) h0 hs).eventually_gt_atTop 1)] with a ap bN N1
  refine prb_le_add fun X _ q => ?_
  by_contra w
  push Not at w
  refine q ?_
  obtain ⟨⟨K, k1, _, k3, k4, k5, _⟩, g⟩ := w
  rw [hM a X K fun I hI => (k1 I hI).2]
  set F : ℝ := (fiber a.2 X K.1 : ℝ)
  set R := bal r a X - F with hR
  set N : ℝ := (number univ (r + 1) a.1 : ℝ)
  rw [div_lt_iff₀ ap] at g
  have l := (abs_le.1 k5).1
  unfold logN at l
  have : Real.log (8 * N) ≤ Real.log (F / R) := by linarith
  have := (Real.log_le_log_iff (by linarith) (div_pos k4 k3)).1 this
  rw [le_div_iff₀ k3] at this
  have B : bal r a X = F + R := by rw [hR]; ring
  have Bp : 0 < bal r a X := by rw [B]; linarith
  have e : F / bal r a X - 1 = -(R / bal r a X) := by rw [B]; field_simp; ring
  rw [e, abs_neg, abs_of_pos (div_pos k3 Bp), div_le_iff₀ Bp]
  have n1 : 1 ≤ ε * N := by rw [div_lt_iff₀ (by linarith)] at bN; exact bN.le
  have : 1 * R ≤ ε * N * R := mul_le_mul_of_nonneg_right n1 k3.le
  have : ε * (8 * N * R) ≤ ε * F := mul_le_mul_of_nonneg_left ‹_› hε.le
  have : 0 < ε * R := mul_pos hε k3
  have Np : 0 < N := by linarith
  have : 0 ≤ ε * N * R := by positivity
  rw [B]; nlinarith

end BallsTypical

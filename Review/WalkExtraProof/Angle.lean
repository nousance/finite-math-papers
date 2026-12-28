module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.PeakFunction

@[expose] public section

/-!
# Two angular integrals

The fair factor is cos φ and the lazy factor is 1 − 4p sin² ψ, both on [0, π/2].
The substitution sin(φ/2) = √(2p) sin ψ turns the first into the second. Its rate
is at most √(8p), and it reaches this value only at zero.
-/

noncomputable section
namespace FiniteMath.WalkExtra

open Real Set Filter intervalIntegral
open scoped Topology

variable {p : ℝ}

def lazy (p ψ : ℝ) : ℝ := 1 - 4*p*sin ψ^2

def angle (p ψ : ℝ) : ℝ := 2 * arcsin (√(2*p) * sin ψ)

def rate (p ψ : ℝ) : ℝ := √(8*p) * cos ψ / √(1 - 2*p*sin ψ^2)

def fairInt (n : ℕ) : ℝ := ∫ φ in (0:ℝ)..π/2, cos φ^n

def lazyInt (p : ℝ) (n : ℕ) : ℝ := ∫ ψ in (0:ℝ)..π/2, lazy p ψ^n

theorem lazy_continuous (p : ℝ) : Continuous (lazy p) := by unfold lazy; fun_prop

private theorem root_sq (hp : 0 < p) : √(2*p)^2 = 2*p := sq_sqrt (by linarith)

private theorem inner_pos (hle : p ≤ 1/4) (hp : 0 < p) (ψ : ℝ) : 0 < 1 - 2*p*sin ψ^2 := by
  nlinarith [sin_sq_le_one ψ, sq_nonneg (sin ψ)]

theorem rate_continuous (hp : 0 < p) (hle : p ≤ 1/4) : Continuous (rate p) := by
  unfold rate
  refine Continuous.div (by fun_prop) (by fun_prop) fun ψ => ?_
  exact (sqrt_pos.mpr (inner_pos hle hp ψ)).ne'

theorem rate_zero (p : ℝ) : rate p 0 = √(8*p) := by simp [rate]

theorem rate_lt (hp : 0 < p) (hle : p ≤ 1/4) {ψ : ℝ} (h : 0 < ψ) (h' : ψ ≤ π/2) :
    rate p ψ < √(8*p) := by
  have hi := inner_pos hle hp ψ
  have hs : 0 < sin ψ := sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos])
  have hc : cos ψ < √(1 - 2*p*sin ψ^2) := by
    apply lt_sqrt_of_sq_lt
    nlinarith [sin_sq_add_cos_sq ψ, pow_pos hs 2]
  rw [rate, div_lt_iff₀ (sqrt_pos.mpr hi)]
  exact mul_lt_mul_of_pos_left hc (sqrt_pos.mpr (by linarith))

theorem rate_le (hp : 0 < p) (hle : p ≤ 1/4) {ψ : ℝ} (h : 0 ≤ ψ) (h' : ψ ≤ π/2) :
    rate p ψ ≤ √(8*p) := by
  rcases h.eq_or_lt with rfl | h
  · exact (rate_zero p).le
  · exact (rate_lt hp hle h h').le

private theorem arg_bounds (hp : 0 < p) (hle : p ≤ 1/4) (ψ : ℝ) :
    -1 < √(2*p) * sin ψ ∧ √(2*p) * sin ψ < 1 := by
  apply abs_lt.mp
  apply abs_lt_of_sq_lt_sq _ zero_le_one
  rw [mul_pow, root_sq hp]
  linarith [inner_pos hle hp ψ]

theorem angle_deriv (hp : 0 < p) (hle : p ≤ 1/4) (ψ : ℝ) :
    HasDerivAt (angle p) (rate p ψ) ψ := by
  obtain ⟨h₁, h₂⟩ := arg_bounds hp hle ψ
  have h := ((hasDerivAt_arcsin h₁.ne' h₂.ne).comp ψ
    ((hasDerivAt_sin ψ).const_mul (√(2*p)))).const_mul 2
  refine h.congr_deriv ?_
  have h8 : √(8*p) = 2 * √(2*p) := by
    rw [show 8*p = 2^2*(2*p) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  rw [rate, mul_pow, root_sq hp, h8]
  ring

theorem angle_cos (hp : 0 < p) (hle : p ≤ 1/4) (ψ : ℝ) : cos (angle p ψ) = lazy p ψ := by
  obtain ⟨h₁, h₂⟩ := arg_bounds hp hle ψ
  rw [angle, cos_two_mul, cos_sq', sin_arcsin h₁.le h₂.le, mul_pow, root_sq hp, lazy]
  ring

theorem angle_zero (p : ℝ) : angle p 0 = 0 := by simp [angle]

theorem angle_end (hp : 0 < p) (hle : p ≤ 1/4) : 0 < angle p (π/2) ∧ angle p (π/2) ≤ π/2 := by
  have hc := angle_cos hp hle (π/2)
  have h0 : 0 < √(2*p) := sqrt_pos.mpr (by linarith)
  have hs : √(2*p) ≤ √2/2 := by
    refine (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp ?_
    rw [root_sq hp, div_pow, sq_sqrt (by norm_num)]
    linarith
  constructor
  · simp only [angle, sin_pi_div_two, mul_one]
    exact mul_pos two_pos (arcsin_pos.mpr h0)
  · simp only [angle, sin_pi_div_two, mul_one]
    have h := monotone_arcsin hs
    have he : arcsin (√2/2) = π/4 := by
      rw [← sin_pi_div_four]
      exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
    linarith

/-- The substitution. -/
theorem substitution (hp : 0 < p) (hle : p ≤ 1/4) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ φ in (0:ℝ)..angle p (π/2), F (cos φ) = ∫ ψ in (0:ℝ)..π/2, F (lazy p ψ) * rate p ψ := by
  have h := integral_comp_mul_deriv (a := 0) (b := π/2) (f := angle p) (f' := rate p)
    (g := fun φ => F (cos φ)) (fun x _ => angle_deriv hp hle x)
    (rate_continuous hp hle).continuousOn (by fun_prop)
  rw [angle_zero] at h
  rw [← h]
  refine integral_congr fun ψ _ => ?_
  simp only [Function.comp_apply, angle_cos hp hle]

theorem lazy_ge (hp : 0 < p) (ψ : ℝ) : 1 - 4*p ≤ lazy p ψ := by
  unfold lazy
  nlinarith [sin_sq_le_one ψ]

theorem lazy_nonneg (hp : 0 < p) (hle : p ≤ 1/4) (ψ : ℝ) : 0 ≤ lazy p ψ :=
  le_trans (by linarith) (lazy_ge hp ψ)

theorem lazy_gt (hp : 0 < p) {ψ : ℝ} (h : 0 ≤ ψ) (h' : ψ < π/2) : 1 - 4*p < lazy p ψ := by
  have hc : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h'⟩
  unfold lazy
  nlinarith [sin_sq_add_cos_sq ψ, pow_pos hc 2]

private theorem second_fair : fairInt 2 = π/4 := by
  rw [fairInt, integral_cos_sq]
  simp
  ring

private theorem second_lazy (p : ℝ) : lazyInt p 2 = π/2*(1 - 4*p + 6*p^2) := by
  have h2 : ∫ ψ in (0:ℝ)..π/2, sin ψ^2 = π/4 := by
    rw [integral_sin_sq]; simp; ring
  have h4 : ∫ ψ in (0:ℝ)..π/2, sin ψ^4 = 3*π/16 := by
    have h := integral_sin_pow (a := 0) (b := π/2) 2
    rw [h2] at h
    simp at h
    rw [h]; ring
  have he : ∀ ψ, lazy p ψ^2 = 1 - 8*p*sin ψ^2 + 16*p^2*sin ψ^4 := by
    intro ψ; unfold lazy; ring
  simp only [lazyInt, he]
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, h2, h4]
  · simp; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The comparison before using the second moment. -/
private theorem single_crossing (hp : 0 < p) (hle : p ≤ 1/4) (m : ℕ) :
    fairInt (m+3) - (1-4*p)^(m+1) * fairInt 2 <
      √(8*p) * (lazyInt p (m+3) - (1-4*p)^(m+1) * lazyInt p 2) := by
  set a := 1 - 4*p with ha
  have ha0 : 0 ≤ a := by linarith
  let F : ℝ → ℝ := fun x => x^2 * (x^(m+1) - a^(m+1))
  have hF : Continuous F := by unfold F; fun_prop
  have e₁ : fairInt (m+3) - a^(m+1) * fairInt 2 = ∫ φ in (0:ℝ)..π/2, F (cos φ) := by
    rw [fairInt, fairInt, ← integral_const_mul, ← integral_sub]
    · refine integral_congr fun φ _ => ?_
      simp only [F]; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hl := lazy_continuous p
  have e₂ : lazyInt p (m+3) - a^(m+1) * lazyInt p 2 = ∫ ψ in (0:ℝ)..π/2, F (lazy p ψ) := by
    rw [lazyInt, lazyInt, ← integral_const_mul, ← integral_sub]
    · refine integral_congr fun φ _ => ?_
      simp only [F]; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  obtain ⟨hb, hb'⟩ := angle_end hp hle
  have hcont : Continuous fun φ => F (cos φ) := by fun_prop
  rw [e₁, e₂, ← integral_const_mul,
    ← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (angle p (π/2)))
      (hcont.intervalIntegrable _ _), substitution hp hle hF]
  have htail : ∫ φ in angle p (π/2)..π/2, F (cos φ) ≤ 0 := by
    rw [← neg_nonneg, ← integral_neg]
    refine integral_nonneg hb' fun φ hφ => ?_
    have hc0 : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
    have hc : cos φ ≤ a := by
      have h := cos_le_cos_of_nonneg_of_le_pi hb.le (by linarith [hφ.2, pi_pos]) hφ.1
      rw [angle_cos hp hle, lazy, sin_pi_div_two] at h
      linarith
    simp only [F]
    nlinarith [mul_nonneg (sq_nonneg (cos φ)) (sub_nonneg.mpr (pow_le_pow_left₀ hc0 hc (m+1)))]
  have hr := rate_continuous hp hle
  have hmain : ∫ ψ in (0:ℝ)..π/2, F (lazy p ψ) * rate p ψ <
      ∫ ψ in (0:ℝ)..π/2, √(8*p) * F (lazy p ψ) := by
    have hF0 : ∀ ψ, 0 ≤ F (lazy p ψ) := fun ψ =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ ha0 (lazy_ge hp ψ) _))
    refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith [pi_pos])
      (by fun_prop) (by fun_prop) (fun ψ hψ => ?_) ⟨π/4, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (rate_le hp hle hψ.1.le hψ.2) (hF0 ψ)
    · rw [mul_comm]
      have hg := lazy_gt hp (ψ := π/4) (by positivity) (by linarith [pi_pos])
      refine mul_lt_mul_of_pos_right (rate_lt hp hle (by positivity) (by linarith [pi_pos])) ?_
      exact mul_pos (pow_pos (lt_of_le_of_lt ha0 hg) 2)
        (sub_pos.mpr (pow_lt_pow_left₀ hg ha0 (by omega)))
  linarith

/-- For more than two steps the fair integral stays strictly below the larger constant
times the lazy integral. -/
theorem fair_lt (hp : 0 < p) (hle : p ≤ 1/4) {n : ℕ} (hn : 2 < n) :
    fairInt n < max (1 / (2*(1 - 4*p + 6*p^2))) (√(8*p)) * lazyInt p n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  set R := max (1 / (2*(1 - 4*p + 6*p^2))) (√(8*p))
  have hα : 0 < 1 - 4*p + 6*p^2 := by nlinarith [sq_nonneg (3*p-1)]
  have h := single_crossing hp hle m
  rw [second_fair, second_lazy] at h
  have ha0 : 0 ≤ (1-4*p)^(m+1) := pow_nonneg (by linarith) _
  have hI : 0 ≤ lazyInt p (m+3) - (1-4*p)^(m+1) * (π/2*(1 - 4*p + 6*p^2)) := by
    by_contra hneg
    push Not at hneg
    have hl := lazy_continuous p
    have : 0 ≤ ∫ ψ in (0:ℝ)..π/2, (lazy p ψ^(m+3) - (1-4*p)^(m+1) * lazy p ψ^2) := by
      refine integral_nonneg (by positivity) fun ψ _ => ?_
      have h1 := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1-4*p) (lazy_ge hp ψ) (m+1)
      have h2 := mul_nonneg (sq_nonneg (lazy p ψ)) (sub_nonneg.mpr h1)
      have h3 : lazy p ψ^(m+3) - (1-4*p)^(m+1) * lazy p ψ^2 =
          lazy p ψ^2 * (lazy p ψ^(m+1) - (1-4*p)^(m+1)) := by ring
      rw [h3]; exact h2
    rw [integral_sub, integral_const_mul] at this
    · have h2 := second_lazy p
      unfold lazyInt at h2 hneg
      rw [h2] at this
      linarith
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h₁ : √(8*p) ≤ R := le_max_right _ _
  have h₂ : 1 ≤ R * (2*(1 - 4*p + 6*p^2)) :=
    (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
  have h₃ := mul_le_mul_of_nonneg_right h₁ hI
  nlinarith [mul_nonneg (mul_nonneg ha0 pi_pos.le) (sub_nonneg.mpr h₂)]

/-- At length two the integrals are the two pair probabilities. -/
theorem second_moments (p : ℝ) :
    fairInt 2 = π/2 * (1/2) ∧ lazyInt p 2 = π/2*(1 - 4*p + 6*p^2) :=
  ⟨by rw [second_fair]; ring, second_lazy p⟩

theorem lazyInt_pos (hp : 0 < p) (hle : p ≤ 1/4) (n : ℕ) : 0 < lazyInt p n := by
  have hl := lazy_continuous p
  refine integral_pos (by positivity) (by fun_prop)
    (fun ψ _ => pow_nonneg (lazy_nonneg hp hle ψ) n) ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
  simp [lazy]

/-- The ratio of the two integrals tends to the rate at zero. -/
theorem ratio_limit (hp : 0 < p) (hle : p ≤ 1/4) :
    Tendsto (fun n : ℕ => fairInt n / lazyInt p n) atTop (𝓝 √(8*p)) := by
  have hpi := pi_pos
  have hl := lazy_continuous p
  have hr := rate_continuous hp hle
  obtain ⟨hb, hb'⟩ := angle_end hp hle
  have hset (f : ℝ → ℝ) : ∫ x in Icc 0 (π/2), f x = ∫ x in (0:ℝ)..π/2, f x := by
    rw [integral_of_le (by positivity), MeasureTheory.integral_Icc_eq_integral_Ioc]
  have peak := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := MeasureTheory.volume) (x₀ := (0:ℝ)) (s := Icc 0 (π/2)) (c := lazy p) (g := rate p) isCompact_Icc
    hl.continuousOn (fun y hy hne => by
      have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi
        (lt_of_le_of_ne hy.1 (Ne.symm hne)) (by linarith [hy.2])
      simp only [lazy, sin_zero]
      nlinarith [pow_pos hs 2, mul_pos hp (pow_pos hs 2)])
    (fun x _ => lazy_nonneg hp hle x) (by simp [lazy])
    (by rw [interior_Icc, closure_Ioo (by positivity)]; exact ⟨le_rfl, by positivity⟩)
    hr.continuousOn
  rw [rate_zero] at peak
  simp only [hset, smul_eq_mul] at peak
  let tail : ℕ → ℝ := fun n => ∫ φ in angle p (π/2)..π/2, cos φ^n
  have split (n : ℕ) : fairInt n / lazyInt p n =
      (∫ ψ in (0:ℝ)..π/2, lazy p ψ^n)⁻¹ * (∫ ψ in (0:ℝ)..π/2, lazy p ψ^n * rate p ψ) +
        tail n / lazyInt p n := by
    have hc : Continuous fun φ => cos φ^n := by fun_prop
    rw [fairInt, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (angle p (π/2)))
      (hc.intervalIntegrable _ _), substitution hp hle (continuous_pow n)]
    simp only [lazyInt, tail]
    ring
  have tail_lim : Tendsto (fun n => tail n / lazyInt p n) atTop (𝓝 0) := by
    have q0 : 0 < 1 - 2*p := by linarith
    have geo : Tendsto (fun n : ℕ => (π/2)/(π/4) * ((1-4*p)/(1-2*p))^n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1-4*p)/(1-2*p))
        (div_nonneg (by linarith) q0.le) ((div_lt_one q0).mpr (by linarith))).const_mul
        ((π/2)/(π/4))
      simpa using this
    refine squeeze_zero (fun n => ?_) (fun n => ?_) geo
    · refine div_nonneg (integral_nonneg hb' fun φ hφ => pow_nonneg ?_ n)
        (lazyInt_pos hp hle n).le
      exact cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
    · have hup : tail n ≤ (π/2) * (1-4*p)^n := by
        have h := integral_mono_on (g := fun _ => (1-4*p)^n) hb'
          (Continuous.intervalIntegrable (by fun_prop) _ _ :
            IntervalIntegrable (fun φ => cos φ^n) MeasureTheory.volume _ _)
          intervalIntegrable_const (fun φ hφ => by
            have hc0 : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
            have h := cos_le_cos_of_nonneg_of_le_pi hb.le (by linarith [hφ.2]) hφ.1
            rw [angle_cos hp hle, lazy, sin_pi_div_two] at h
            exact pow_le_pow_left₀ hc0 (by linarith) n)
        rw [integral_const, smul_eq_mul] at h
        refine h.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) n))
      have hlow : (π/4) * (1-2*p)^n ≤ lazyInt p n := by
        have h0 : ∫ ψ in (0:ℝ)..π/4, (1-2*p)^n ≤ ∫ ψ in (0:ℝ)..π/4, lazy p ψ^n := by
          refine integral_mono_on (by positivity) intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun ψ hψ => ?_
          refine pow_le_pow_left₀ q0.le ?_ n
          have hs : sin ψ ≤ √2/2 := by
            rw [← sin_pi_div_four]
            exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hψ.1]) (by linarith) hψ.2
          have hs0 : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2])
          have : sin ψ^2 ≤ 1/2 := by
            have := pow_le_pow_left₀ hs0 hs 2
            rw [div_pow, sq_sqrt (by norm_num)] at this
            linarith
          unfold lazy
          nlinarith
        rw [integral_const, smul_eq_mul, sub_zero] at h0
        refine h0.trans ?_
        have hc : Continuous fun ψ => lazy p ψ^n := by fun_prop
        have hadd := integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π/4))
          (hc.intervalIntegrable (π/4) (π/2) (μ := MeasureTheory.volume))
        rw [lazyInt]
        have : 0 ≤ ∫ ψ in (π/4)..π/2, lazy p ψ^n :=
          integral_nonneg (by linarith) fun ψ _ => pow_nonneg (lazy_nonneg hp hle ψ) n
        linarith
      calc
        _ ≤ (π/2) * (1-4*p)^n / ((π/4) * (1-2*p)^n) :=
          div_le_div₀ (by have : 0 ≤ 1-4*p := by linarith
                          positivity) hup (by positivity) hlow
        _ = _ := by rw [div_pow, mul_div_mul_comm]
  have := peak.add tail_lim
  rw [add_zero] at this
  exact this.congr fun n => (split n).symm

end FiniteMath.WalkExtra

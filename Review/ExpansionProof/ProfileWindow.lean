module

public import Review.ExpansionProof.ProfileDefs

@[expose] public section

/-! # A precise width criterion for two positive contributions

All three tests apply to arbitrary sequences. In particular being within
the window means comparability by fixed factors, with no assertion of
exact equality at its center.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Real Filter Topology Asymptotics

def offset (r : ℝ) (l : ℕ → ℝ) (n : ℕ) : ℝ := l n - r * log n

/-- `z` measures displacement from the center in units of the mean
number of zeros. The first family dominates on the low side. -/
structure Window (F G z : ℕ → ℝ) : Prop where
  below : G =o[atTop] F ↔ Tendsto z atTop atBot
  within : F =Θ[atTop] G ↔ z =O[atTop] (fun _ => (1:ℝ))
  above : F =o[atTop] G ↔ Tendsto z atTop atTop

variable {F G F' G' z : ℕ → ℝ}

/-- Bounded changes in the weights, bounded away from zero, leave all
three comparisons unchanged. This also applies to sums of signed types. -/
theorem Window.congr (hw : Window F G z) (hf : F' =Θ[atTop] F) (hg : G' =Θ[atTop] G) :
    Window F' G' z := by
  constructor
  · rw [hg.isLittleO_congr_left, hf.isLittleO_congr_right, hw.below]
  · rw [hf.isTheta_congr_left, hg.isTheta_congr_right, hw.within]
  · rw [hf.isLittleO_congr_left, hg.isLittleO_congr_right, hw.above]

theorem Window.weighted (hw : Window F G z) {a b : ℕ → ℝ}
    (ha : a =Θ[atTop] (fun _ => (1:ℝ))) (hb : b =Θ[atTop] (fun _ => (1:ℝ))) :
    Window (fun n => a n * F n) (fun n => b n * G n) z := by
  refine hw.congr ?_ ?_
  · simpa only [one_mul] using ha.mul (isTheta_refl F atTop)
  · simpa only [one_mul] using hb.mul (isTheta_refl G atTop)

theorem Window.exp_weighted (hw : Window F G z) {a b : ℕ → ℝ}
    (ha : a =O[atTop] (fun _ => (1:ℝ))) (hb : b =O[atTop] (fun _ => (1:ℝ))) :
    Window (fun n => exp (a n) * F n) (fun n => exp (b n) * G n) z := by
  refine hw.weighted ?_ ?_
  · simpa only [isTheta_exp_comp_one, isBigO_one_iff, norm_eq_abs] using ha
  · simpa only [isTheta_exp_comp_one, isBigO_one_iff, norm_eq_abs] using hb

theorem theta_of_sandwich {a b : ℝ} (ha : 0 < a) (hg : ∀ᶠ n in atTop, 0 ≤ G n)
    (h : ∀ᶠ n in atTop, a * G n ≤ F n ∧ F n ≤ b * G n) :
    F =Θ[atTop] G := by
  have hf := (hg.and h).mono fun n h => (mul_nonneg ha.le h.1).trans h.2.1
  constructor
  · refine IsBigO.of_bound b ?_
    filter_upwards [h, hf, hg] with n hn hf' hg'
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg hf', abs_of_nonneg hg']
    exact hn.2
  · refine IsBigO.of_bound a⁻¹ ?_
    filter_upwards [h, hf, hg] with n hn hf' hg'
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg hf', abs_of_nonneg hg', le_inv_mul_iff₀ ha]
    exact hn.1

/-- Cover both a linear exponent difference and the maximum over
several possible degrees. The extra positive-part term permits the
maximizing degree to change after the crossing. -/
theorem exp_window {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ n, a * z n ≤ G n - F n ∧ G n - F n ≤ a * z n + b * max 0 (z n)) :
    Window (fun n => exp (F n)) (fun n => exp (G n)) z := by
  constructor
  · rw [isLittleO_exp_comp_exp_comp]
    constructor
    · intro hl
      apply tendsto_neg_atTop_iff.mp
      apply (tendsto_const_mul_atTop_of_pos ha).mp
      exact tendsto_atTop_mono (fun n => by linarith [(h n).1]) hl
    · intro hl
      refine tendsto_atTop_mono' atTop ?_ ((tendsto_neg_atTop_iff.mpr hl).const_mul_atTop ha)
      filter_upwards [hl.eventually_le_atBot 0] with n hn
      have hu := (h n).2
      rw [max_eq_left hn] at hu
      linarith
  · have ht : (fun n => |G n - F n|) =Θ[atTop] (fun n => |z n|) := by
      refine theta_of_sandwich (b := a+b) ha (.of_forall fun _ => abs_nonneg _) ?_
      refine .of_forall fun n => ?_
      obtain ⟨hl, hu⟩ := h n
      rcases le_total 0 (z n) with hn|hn
      · rw [max_eq_right hn] at hu
        rw [abs_of_nonneg hn, abs_of_nonneg ((mul_nonneg ha.le hn).trans hl), add_mul]
        exact ⟨hl, hu⟩
      · rw [max_eq_left hn, mul_zero, add_zero] at hu
        rw [le_antisymm hu hl, abs_mul, abs_of_pos ha, add_mul]
        exact ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg hb (abs_nonneg _))⟩
    rw [isTheta_comm, isTheta_exp_comp_exp_comp]
    simpa only [isBigO_one_iff, norm_eq_abs, abs_abs] using
      (ht.isBigO_congr_left (k := fun _ => (1:ℝ)))
  · rw [isLittleO_exp_comp_exp_comp]
    constructor
    · intro hl
      refine tendsto_atTop.mpr fun M => ?_
      filter_upwards [hl.eventually_ge_atTop ((a+b) * max 1 M)] with n hn
      have hm : max 1 M ≤ max 0 (z n) := by
        apply (mul_le_mul_iff_right₀ (show 0 < a+b by positivity)).mp
        rw [add_mul _ _ (max 0 (z n))]
        exact (hn.trans (h n).2).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le) _)
      rcases le_max_iff.mp hm with h₀ | h₁
      · exact ((by norm_num : ¬ (1:ℝ) ≤ 0) ((le_max_left _ _).trans h₀)).elim
      · exact (le_max_right _ _).trans h₁
    · intro hl
      exact tendsto_atTop_mono (fun n => (h n).1) (hl.const_mul_atTop ha)

theorem exp_window_linear {a : ℝ} (ha : 0 < a) (h : ∀ n, G n - F n = a * z n) :
    Window (fun n => exp (F n)) (fun n => exp (G n)) z := by
  exact exp_window ha le_rfl fun n => by simp [h n]

end FiniteMath.Boundary.Expansion.Profile
end

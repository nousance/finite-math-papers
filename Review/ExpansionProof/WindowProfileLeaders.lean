module

public import Review.ExpansionProof.WindowProfileFamily
public import Review.ExpansionProof.Leaders

@[expose] public section

/-! # The two sign-spanned leading families and the six-label correction -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Finset Filter Real Topology Asymptotics Core Correction
open scoped Classical

variable {d : ℕ} {ρ : ℕ → ℝ} {L : ℝ}

theorem large_profile (d j : ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n) (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ L*log n) :
    (fun n => (∑ V ∈ Leaders.large (n-j) d, power n (ρ n) 0 V) / cutoff d ^ n)
      ~[atTop] (fun n => Profile.large d n (n * ρ n)) := by
  have h := family_profile (d := d) (j := j) (g := 0) (s := 2*d+4)
    (fun n => Leaders.large (n-j) d)
    (fun _ _ hv => ⟨(mem_spanned.mp (Leaders.mem_large.mp hv).1).2.2,
      (Leaders.mem_large.mp hv).2, Leaders.gain_large hv⟩)
    (fun n => Leaders.large_choose (n-j) d) hr hw
  simpa only [Profile.large, Leaders.large_coeff, zero_mul, exp_zero, mul_one] using h

theorem middle_profile (hd : 0 < d) (j : ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n) (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ L*log n) :
    (fun n => (∑ V ∈ Leaders.middle (n-j) d, power n (ρ n) 0 V) / cutoff d ^ n)
      ~[atTop] (fun n => Profile.middle d n (n * ρ n)) := by
  have h := family_profile (d := d) (j := j) (g := 3/2) (s := 2*d+3)
    (fun n => Leaders.middle (n-j) d)
    (fun _ _ hv => ⟨(mem_spanned.mp (Leaders.mem_middle.mp hv).1).2.2,
      (Leaders.mem_middle.mp hv).2⟩)
    (fun n => Leaders.middle_choose (n-j) d) hr hw
  refine h.congr_right (.of_forall fun n => ?_)
  dsimp only
  rw [Profile.middle, Leaders.middle_coeff hd, div_mul_eq_mul_div]

theorem sharp_profile (j : ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n) (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ L*log n) :
    (fun n => sharpTerm j n (ρ n) 0 / (c j * cutoff 2 ^ n))
      ~[atTop] (fun n => (8/3) * Profile.x n (n * ρ n) ^ 6 * exp ((3/2) * (n * ρ n))) := by
  have h := family_profile (d := 2) (j := j) (g := 3/2) (s := 6)
    (fun n => Leaders.sharp (n-j))
    (fun _ _ hv => ⟨(mem_spanned.mp (Leaders.mem_sharp.mp hv).1).2.2,
      (Leaders.mem_sharp.mp hv).2⟩)
    (fun n => Leaders.sharp_choose (n-j)) hr hw
  have hc : c j ≠ 0 := by unfold c; split <;> norm_num
  simpa only [Leaders.sharp_coeff, sharpTerm, mul_div_mul_left _ _ hc] using h

theorem critical_nonneg
    (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    ∀ᶠ n in atTop, 0 ≤ ρ n := by
  filter_upwards [hρ, eventually_ge_atTop 1] with n hn hn'
  have he : 0 ≤ (n:ℝ) * ρ n := by
    rw [hn]
    exact mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast hn'))
  exact nonneg_of_mul_nonneg_right he (by positivity : (0:ℝ) < n)

/-- The 1920 labelled attachments contribute 8/3 times the third power
at the second transition, after the fair exponential normalization. -/
theorem sharp_normalized (j : ℕ)
    (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (fun n : ℕ => sharpTerm j n (ρ n) 0 / (c j * cutoff 2 ^ n) / (n:ℝ)^3)
      atTop (𝓝 (8/3)) := by
  have hs := sharp_profile j (critical_nonneg hρ) (hρ.mono fun _ h => h.le)
  have ht := hs.div (IsEquivalent.refl (u := fun n : ℕ => (n:ℝ)^3))
  refine ht.tendsto_nhds_iff.mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [hρ, eventually_gt_atTop 0] with n hn hn'
  have he : Profile.x n (n * ρ n) ^ 6 * exp ((3/2) * (n * ρ n)) = (n:ℝ)^3 := by
    rw [Profile.x_eq_exp hn', hn, ← exp_natCast_mul, ← exp_add,
      show (6:ℕ) * (log n - 2/3 * log n) + 3/2 * (2/3 * log n) =
        (3:ℕ) * log n by push_cast; ring, exp_natCast_mul, exp_log (by positivity)]
  rw [Pi.div_apply, mul_assoc, he, mul_div_cancel_right₀ _ (by positivity)]

end FiniteMath.Boundary.Expansion.Window
end

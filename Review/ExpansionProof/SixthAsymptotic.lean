module

public import Review.ExpansionProof.SixthProbability
public import Mathlib.Analysis.SpecialFunctions.Choose

@[expose] public section

/-! # The error after the five strict terms

Both events have the same leading coefficient at the boundary. The lower
binomial degrees, including every incidence correction, vanish after
normalization by the eighth power of the size.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Filter Topology Asymptotics

private theorem lower_choose {k : ℕ} (hk : k < 8) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n : ℝ)^8) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_
    (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hchoose : (n.choose k : ℝ) ≤ (n : ℝ)^7 :=
    (show (n.choose k : ℝ) ≤ (n : ℝ)^k by exact_mod_cast Nat.choose_le_pow n k).trans
      (pow_le_pow_right₀ hn' (by omega))
  have hn0 : (0 : ℝ) < n := by linarith
  rw [div_le_div_iff₀ (by positivity) hn0, one_mul, show (n : ℝ)^8 = n^7 * n from pow_succ _ 7]
  exact mul_le_mul_of_nonneg_right hchoose hn0.le

private theorem leading_choose :
    Tendsto (fun n : ℕ => (n.choose 8 : ℝ) / (n : ℝ)^8) atTop (𝓝 (1/40320)) := by
  have h := (isEquivalent_choose 8).div
    (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ)^8))
  refine h.tendsto_nhds_iff.mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  norm_num [Nat.factorial]
  field_simp

theorem sixthCoeff_limit (e : ℝ) :
    Tendsto (fun n : ℕ => sixthCoeff n e / (n : ℝ)^8) atTop (𝓝 (4/3)) := by
  have ht := (((((leading_choose.const_mul 53760).add
    ((lower_choose (k := 7) (by decide)).const_mul 6720)).add
    ((lower_choose (k := 6) (by decide)).const_mul (4560 + 240*e))).sub
    ((lower_choose (k := 5) (by decide)).const_mul (1600 - 160*e))).sub
    ((lower_choose (k := 4) (by decide)).const_mul (112 - 16*e)))
  norm_num at ht
  simpa only [sixthCoeff, add_div, sub_div, mul_div_assoc] using ht

/-- The leading omitted term at base 1/8. -/
def leading (n : ℕ) : ℝ := (4/3 : ℝ) * (n : ℝ)^8 * (1/8)^n

private theorem residual {p : ℕ → ℝ} {θ e : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/8)
    (h : ∀ᶠ n : ℕ in atTop, |p n - sixTerms n e| ≤ θ ^ n) :
    (fun n => p n - fiveTerms n) ~[atTop] leading := by
  have hsmall : Tendsto (fun n : ℕ => (p n - sixTerms n e) / (1/8 : ℝ)^n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ θ / (1/8) by positivity) ((div_lt_one (by norm_num)).mpr hθ'))
    filter_upwards [h] with n hn
    rw [Function.comp_apply, abs_div, abs_of_pos (by positivity : 0 < (1/8 : ℝ)^n), div_pow θ]
    exact div_le_div_of_nonneg_right hn (by positivity)
  have hpow : Tendsto (fun n : ℕ => (n : ℝ)^8) atTop atTop :=
    (tendsto_pow_atTop (by decide : (8 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have ht := (((hsmall.div_atTop hpow).add (sixthCoeff_limit e)).div_const (4/3))
  rw [show (0 + (4/3 : ℝ)) / (4/3) = 1 by norm_num] at ht
  apply isEquivalent_of_tendsto_one
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply, sixTerms, leading]
  field_simp
  ring

theorem CorankTwo.after_five (h : CorankTwo) :
    ((fun n => tail n - fiveTerms n) ~[atTop] leading) ∧
    ((fun n => point n - fiveTerms n) ~[atTop] leading) := by
  obtain ⟨θ, hθ, hθ', he⟩ := h
  exact ⟨residual (e := 1) hθ hθ' (he.mono fun _ h => h.1),
    residual (e := 0) hθ hθ' (he.mono fun _ h => h.2)⟩

end FiniteMath.Boundary.Expansion.Sixth
end

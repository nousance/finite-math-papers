module

public import Review.ExpansionProof.CorrectionLeading
public import Review.ExpansionProof.CorrectionPolynomial
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

/-! # The common asymptotic remainder after the strict terms -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Filter Topology Asymptotics

variable {d j : ℕ}

private theorem unshifted_limit (hd : 0 < d) (j : ℕ) (e : ℝ) :
    Tendsto (fun m : ℕ => (Poly.P d j e).eval (m:ℝ) / (m:ℝ)^exponent d)
      atTop (𝓝 (constant d j)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_natCast_atTop_atTop.const_div_atTop (j:ℝ))
  rw [add_zero] at h
  have ht := ((polynomial_limit hd j e).comp (tendsto_add_atTop_nat j)).mul (h.pow (exponent d))
  rw [one_pow, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m:ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, Nat.add_sub_cancel, Poly.eval_P]
  rw [← div_self hm', ← add_div, ← Nat.cast_add, div_pow]
  exact div_mul_div_cancel₀ (by positivity)

private theorem eval_limit (p : Polynomial ℝ) :
    Tendsto (fun m : ℕ => p.eval (m:ℝ) / (m:ℝ)^p.natDegree) atTop (𝓝 p.leadingCoeff) := by
  have h := (p.isEquivalent_atTop_lead.comp_tendsto tendsto_natCast_atTop_atTop).div
    (IsEquivalent.refl (u := fun m : ℕ => (m:ℝ)^p.natDegree))
  refine h.tendsto_nhds_iff.mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [Pi.div_apply, Function.comp_apply]
  rw [mul_div_cancel_right₀ _ (by positivity)]

/-- Degree and leading coefficient of the polynomial as an element of ℝ[X]. -/
theorem Poly.degree_lead (hd : 0 < d) (j : ℕ) (e : ℝ) :
    (P d j e).natDegree = exponent d ∧ (P d j e).leadingCoeff = constant d j := by
  let p := P d j e
  have hu := unshifted_limit hd j e
  have hv := eval_limit p
  rcases lt_trichotomy p.natDegree (exponent d) with hl | he | hg
  · exact ((constant_pos d j).ne' (tendsto_nhds_unique hu (lower_degree hv hl))).elim
  · rw [he] at hv
    exact ⟨he, tendsto_nhds_unique hv hu⟩
  · have hz : p = 0 := Polynomial.leadingCoeff_eq_zero.mp
      (tendsto_nhds_unique hv (lower_degree hu hg))
    simp [hz] at hg

private theorem equivalent_of_bound (hd : 0 < d) {f : ℕ → ℝ} {θ e : ℝ}
    (hθ : 0 < θ) (hθ' : θ < cutoff d)
    (h : ∀ᶠ n : ℕ in atTop, |f n - cutoff d ^ n * polynomial d j (n-j) e| ≤ θ ^ n) :
    f ~[atTop] leading d j := by
  have hb : 0 < cutoff d := by unfold cutoff; positivity
  have hsmall : Tendsto (fun n : ℕ =>
      (f n - cutoff d ^ n * polynomial d j (n-j) e) / cutoff d ^ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ θ / cutoff d by positivity) ((div_lt_one hb).mpr hθ'))
    filter_upwards [h] with n hn
    rw [Function.comp_apply, abs_div, abs_of_pos (pow_pos hb _), div_pow]
    exact div_le_div_of_nonneg_right hn (by positivity)
  have hk : exponent d ≠ 0 := by have := exponent_gt d; omega
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^exponent d) atTop atTop :=
    (tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop
  have hc := constant_pos d j
  have ht := (((hsmall.div_atTop hpow).add (polynomial_limit hd j e)).div_const (constant d j))
  rw [zero_add, div_self hc.ne'] at ht
  apply isEquivalent_of_tendsto_one
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply, leading]
  field_simp
  ring

theorem FairPolynomial.after_strict (h : FairPolynomial d j) (hd : 0 < d) :
    ((fun n => tailR d j n 0 0) ~[atTop] leading d j) ∧
    ((fun n => pointR d j n 0 0) ~[atTop] leading d j) := by
  obtain ⟨θ, hθ, hθ', he⟩ := h
  exact ⟨equivalent_of_bound (e := 1) hd hθ hθ' (he.mono fun _ h => h.1),
    equivalent_of_bound (e := 0) hd hθ hθ' (he.mono fun _ h => h.2)⟩

end FiniteMath.Boundary.Expansion.Correction
end

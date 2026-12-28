module

public import FiniteMath.FiniteLaw.JSSTruncatedRows
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Exponential first-mask typicality at every rate below Shannon entropy

The collision moment is not needed for the first-mask truncation. For a
positive finite probability vector, a one-sided exponential tilt gives an
exponentially small mass above any product-atom threshold below its Shannon
entropy. The constants depend on the law and the strict entropy margin.
-/

noncomputable section
namespace JSS.Shannon
open Finset Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

/-- Shannon entropy in natural logarithms. -/
def entropy (w : ι → ℝ) : ℝ := -∑ i, w i * Real.log (w i)

/-- Exponential tilt of the logarithmic product mass at threshold `t`. -/
def tilt (w : ι → ℝ) (t s : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (s * (Real.log (w i) + t))

theorem tilt_zero (hsum : ∑ i, w i = 1) (t : ℝ) : tilt w t 0 = 1 := by
  simpa [tilt] using hsum

theorem tilt_deriv_zero (hsum : ∑ i, w i = 1) (t : ℝ) :
    HasDerivAt (tilt w t) (t - entropy w) 0 := by
  have hd (i : ι) : HasDerivAt
      (fun s : ℝ => w i * Real.exp (s * (Real.log (w i) + t)))
      (w i * (Real.log (w i) + t)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Real.log (w i) + t)).exp.const_mul (w i))
  convert (HasDerivAt.fun_sum (u := univ) (fun i _ => hd i)) using 1
  · rfl
  · simp only [entropy, mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul]
    ring

/-- A strict entropy margin permits a positive tilt with base strictly below one. -/
theorem exists_tilt_lt_one (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    {t : ℝ} (ht : t < entropy w) :
    ∃ s : ℝ, 0 < s ∧ 0 < tilt w t s ∧ tilt w t s < 1 := by
  have hderiv := tilt_deriv_zero hsum t
  have he := hderiv.tendsto_slope_zero_right.eventually_lt_const (by linarith : t - entropy w < 0)
  have hex : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ tilt w t s < 1 := by
    filter_upwards [he, eventually_mem_nhdsWithin] with s he hs
    have hs' : 0 < s := hs
    simp only [zero_add, smul_eq_mul, tilt_zero hsum] at he
    exact ⟨hs', by nlinarith [inv_pos.mpr hs']⟩
  obtain ⟨s, hs, hlt⟩ := hex.exists
  refine ⟨s, hs, ?_, hlt⟩
  have hn : Nonempty ι := by
    by_contra he
    have : IsEmpty ι := not_nonempty_iff.mp he
    simp at hsum
  have := hn
  exact sum_pos (fun i _ => mul_pos (hpos i) (Real.exp_pos _)) univ_nonempty

/-- The finite exponential Markov bound, with no asymptotic hypotheses. -/
theorem mask_upper_tail (hpos : ∀ i, 0 < w i) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) (a : ℕ) :
    (∑ x : Fin a → ι, if Real.exp (-t * a) < maskWeight w x then maskWeight w x else 0)
      ≤ tilt w t s ^ a := by
  calc
    _ ≤ ∑ x : Fin a → ι, ∏ j, w (x j) * Real.exp (s * (Real.log (w (x j)) + t)) := by
      apply sum_le_sum
      intro x _
      by_cases hx : Real.exp (-t * a) < maskWeight w x
      · rw [ite_eq_left hx, prod_mul_distrib]
        have hlog : -t * a < ∑ j, Real.log (w (x j)) := by
          have hh := Real.strictMonoOn_log (Real.exp_pos (-t * a))
            (by exact Finset.prod_pos (fun j _ => hpos (x j))) hx
          simpa [maskWeight, Real.log_prod (fun j _ => (hpos (x j)).ne')] using hh
        have he : 1 ≤ ∏ j, Real.exp (s * (Real.log (w (x j)) + t)) := by
          rw [← Real.exp_sum, Real.one_le_exp_iff]
          simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          nlinarith [mul_nonneg hs (by linarith : 0 ≤ (∑ j, Real.log (w (x j))) + t * a)]
        exact le_mul_of_one_le_right (maskWeight_nonneg (fun i => (hpos i).le) x) he
      · rw [ite_eq_right hx]
        exact prod_nonneg (fun j _ => mul_nonneg (hpos (x j)).le (Real.exp_pos _).le)
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin a => ι)
        (fun _ i => w i * Real.exp (s * (Real.log (w i) + t)))]
      simp [tilt]

/-- Every strictly subentropy product threshold has a geometric exceptional mass. -/
theorem exists_geometric_tail (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    {t : ℝ} (ht : t < entropy w) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ a : ℕ,
      (∑ x : Fin a → ι, if Real.exp (-t * a) < maskWeight w x then maskWeight w x else 0)
        ≤ c ^ a := by
  obtain ⟨s, hs, hc, hc'⟩ := exists_tilt_lt_one hpos hsum ht
  exact ⟨tilt w t s, hc, hc', fun a => mask_upper_tail hpos hs.le t a⟩

/-- In base `q`, the actual first-mask predicate has an exponential exceptional cost.
This estimate supplies Shannon typicality independently of the collision moment. -/
theorem exists_first_bad_rate {q : ℕ} [Fact q.Prime] {δ h : ℝ}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ht : (1 - δ / 4) * h * Real.log q < entropy w) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ a : ℕ,
      (∑ x : Fin a → ι, if ¬firstTypical w q δ h x then maskWeight w x else 0)
        ≤ (q : ℝ) ^ (-(ν * a)) := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  obtain ⟨c, hc, hc', htail⟩ := exists_geometric_tail hpos hsum ht
  let ν := -Real.log c / Real.log q
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq
  refine ⟨ν, div_pos (neg_pos.mpr (Real.log_neg hc hc')) hlogq, fun a => ?_⟩
  have hcap : firstCap q δ h a = Real.exp (-((1 - δ / 4) * h * Real.log q) * a) := by
    rw [firstCap, Real.rpow_def_of_pos hq0]
    congr 1
    ring
  have hbase : (q : ℝ) ^ (-ν) = c := by
    rw [Real.rpow_def_of_pos hq0]
    have he : Real.log (q : ℝ) * -ν = Real.log c := by
      dsimp [ν]
      field_simp
    rw [he, Real.exp_log hc]
  rw [← neg_mul, Real.rpow_mul_natCast hq0.le, hbase]
  simpa only [firstTypical, not_le, hcap] using htail a

end JSS.Shannon

module

public import Review.CliqueCountProof.CliqueSecond
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section
/-!
# From explicit errors to the form of the main theorem
-/
noncomputable section
namespace CliqueMore
open Filter Real Asymptotics CliqueCounts CliqueCounts.Window

/-- An error in the denominator that stays bounded does not affect the first two terms. -/
theorem expansion_form {e : ℕ → ℝ} (he : e =O[atTop] fun _ => (1:ℝ)) :
    (fun n => (logSize n)^2/(2*(logLog n - logb 2 (logLog n) + e n)) - (logSize n)^2/(2*logLog n) -
      (logSize n)^2*logb 2 (logLog n)/(2*(logLog n)^2)) =O[atTop] fun n => (logSize n)^2/(logLog n)^2 := by
  obtain ⟨C, hC, h⟩ := he.exists_pos
  refine IsBigO.of_bound (1+2*C) ?_
  filter_upwards [h.bound, logLog_top.eventually (eventually_ge_atTop (max 16 (4*C))),
    square_small logLog_top] with n h1 h2 h3
  rw [norm_one, mul_one, Real.norm_eq_abs] at h1
  obtain ⟨h4, h5⟩ := max_le_iff.mp h2
  set L := logSize n
  set u := logLog n
  set v := logb 2 u
  have hv : 0 ≤ v := logb_nonneg (by norm_num) (by linarith)
  have hv4 : v ≤ u/4 := by
    by_contra! hc
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ u/4) hc.le 2]
  obtain ⟨e1, e2⟩ := abs_le.mp h1
  have hu : 0 < u := by linarith
  have hd : u/2 ≤ u - v + e n := by linarith
  have hd0 : 0 < u - v + e n := by linarith
  have key : L^2/(2*(u-v+e n)) - L^2/(2*u) - L^2*v/(2*u^2) =
      L^2/2*((v^2 - e n*(u+v))/(u^2*(u-v+e n))) := by field_simp; ring
  rw [key, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div (v^2 - _), abs_of_nonneg (by positivity : 0 ≤ L^2/2),
    abs_of_pos (by positivity : 0 < u^2*(u-v+e n)), abs_of_nonneg (by positivity : 0 ≤ L^2/u^2)]
  have top : |v^2 - e n*(u+v)| ≤ (1+2*C)*u := by
    have a1 : |e n*(u+v)| ≤ C*(2*u) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u+v)]
      exact mul_le_mul h1 (by linarith) (by positivity) hC.le
    have a2 := abs_sub (v^2) (e n*(u+v))
    rw [abs_of_nonneg (sq_nonneg v)] at a2
    linarith
  calc L^2/2*(|v^2 - e n*(u+v)|/(u^2*(u-v+e n))) ≤ L^2/2*((1+2*C)*u/(u^2*(u/2))) := by gcongr
    _ = (1+2*C)*(L^2/u^2) := by field_simp

/-- The two parts of the main theorem for one deficit. -/
theorem form_of_expansion {x : ℕ → ℝ} (h : ∀ᶠ n : ℕ in atTop, Expansion n (x n)) :
    (∃ e : ℕ → ℝ, e =O[atTop] (fun _ => (1:ℝ)) ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ) - x n = (logSize n)^2/(2*(logLog n - logb 2 (logLog n) + e n))) ∧
    (fun n : ℕ => ((n:ℝ) - x n) - (logSize n)^2/(2*logLog n) -
      (logSize n)^2*logb 2 (logLog n)/(2*(logLog n)^2)) =O[atTop] fun n => (logSize n)^2/(logLog n)^2 := by
  constructor
  · refine ⟨fun n => (logSize n)^2/(2*((n:ℝ)-x n)) - (logLog n - logb 2 (logLog n)), ?_, ?_⟩
    · refine IsBigO.of_bound 512 ?_
      filter_upwards [h] with n h
      rw [norm_one, mul_one, Real.norm_eq_abs]
      exact h.1.2
    · filter_upwards [h, logSize_top.eventually (eventually_gt_atTop 0)] with n h hl
      have hd : 0 < (n:ℝ) - x n := h.1.1
      rw [add_sub_cancel]
      field_simp
  · refine IsBigO.of_bound 1024 ?_
    filter_upwards [h] with n h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (logSize n)^2/(logLog n)^2),
      ← mul_div_assoc]
    exact h.2

end CliqueMore

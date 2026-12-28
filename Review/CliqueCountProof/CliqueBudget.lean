module

public import Review.CliqueCountProof.CliqueParameters

@[expose] public section
open Real Filter
open scoped Topology

/-!
# Cost of the construction

Only the quadratic term in the allocation of exterior vertices
contributes to the leading constant.
-/
noncomputable section
namespace CliqueCounts.Build

def bound (n : ℕ) : ℝ :=
  (level n:ℝ)*(level n + stride n + 2*(extra n:ℝ))/(2*stride n) + 32*level n

lemma budget_le : ∀ᶠ n in atTop, (budget n:ℝ) + level n + 1 ≤ bound n := by
  filter_upwards [costs] with n hc
  obtain ⟨hp,hg,hs,he,ht⟩ := hc
  have price : budget n + level n + 1 ≤
      level n*(level n+stride n+2*extra n)/(2*stride n) + 32*level n := by
    unfold budget reserve buffer
    unfold extra at *
    rw [mul_assoc 4 _ (checks n)]
    omega
  have h := Nat.cast_le (α := ℝ) |>.mpr price
  have hdiv : ((level n*(level n+stride n+2*extra n)/(2*stride n) : ℕ):ℝ) ≤
      (level n:ℝ)*(level n + stride n + 2*(extra n:ℝ))/(2*stride n) := by
    simpa using (Nat.cast_div_le (α := ℝ)
      (m := level n*(level n+stride n+2*extra n)) (n := 2*stride n))
  push_cast at h
  unfold bound
  exact h.trans (by gcongr)

theorem bound_limit :
    Tendsto (fun n => bound n * logLog n / (logSize n)^2) atTop (𝓝 (1/2)) := by
  have h1 := level_ratio.mul ((level_ratio.add stride_small).add (extra_small.const_mul 2))
  have h2 := h1.div (stride_ratio.const_mul 2) (by norm_num)
  have h := h2.add ((level_ratio.mul second_ratio).const_mul 32)
  norm_num at h
  apply h.congr'
  filter_upwards [logLog_top.eventually (eventually_gt_atTop 0),
    logSize_top.eventually (eventually_gt_atTop 0),works] with n hu hl hw
  have hs : (0:ℝ) < stride n := by exact_mod_cast hw.2.2.1
  unfold bound
  field_simp

lemma enough : ∀ᶠ n in atTop, budget n + level n + 1 ≤ n := by
  have ratio : Tendsto (fun n => (logSize n)^2 / (n:ℝ)) atTop (𝓝 0) := by
    simpa [logSize,Function.comp_def] using
      (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ratio.eventually_lt_const zero_lt_one,
    bound_limit.eventually_lt_const (by norm_num : (1:ℝ)/2 < 1),budget_le,
    logSize_top.eventually (eventually_gt_atTop 0),
    logLog_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with n hr hb hc hl hu hn
  have hp := (div_lt_one (sq_pos_of_pos hl)).mp hb
  have hs := (div_lt_one (by positivity : (0:ℝ) < n)).mp hr
  have hn' : 0 ≤ bound n := le_trans (by positivity) hc
  have h := hc.trans ((le_mul_of_one_le_right hn' hu).trans (hp.trans hs).le)
  exact_mod_cast h

theorem interval : ∀ᶠ n in atTop, Initial n (2^(n-budget n)) ∧ n ≤ 2^(n-budget n-1) := by
  filter_upwards [works,enough] with n hw hn
  exact ⟨initial_interval hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    (Nat.sub_add_cancel (by omega : budget n ≤ n)).le,
    hw.1.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

end CliqueCounts.Build

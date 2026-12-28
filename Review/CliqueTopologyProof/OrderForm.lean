module

public import Review.CliqueTopologyProof.OrderInterval
public import Review.CliqueMoreProof.CliqueForm

@[expose] public section

/-! # The form of the deficits

A sequence that lies between the two bounds `L²/(2(u - v ± C))` has the form of the main theorem. The
lower bound comes from the clique counts, and the upper one from the reserve of the theorem on the
interval, with the parameters of the construction for graphs. -/

noncomputable section
namespace CliqueTopology

open Finset Filter Real Asymptotics
open CliqueCounts (logSize logLog logSize_top logLog_top spectrum)
open CliqueCounts.Build (level checks stride)

/-- The form of the main theorem. -/
def Form (d : ℕ → ℝ) : Prop :=
  (∃ e : ℕ → ℝ, e =O[atTop] (fun _ => (1:ℝ)) ∧
    ∀ᶠ n : ℕ in atTop, d n = (logSize n)^2/(2*(logLog n - logb 2 (logLog n) + e n))) ∧
  (fun n => d n - (logSize n)^2/(2*logLog n) - (logSize n)^2*logb 2 (logLog n)/(2*(logLog n)^2))
    =O[atTop] fun n => (logSize n)^2/(logLog n)^2

theorem form_of_bounds {d : ℕ → ℝ} (C : ℝ) (h : ∀ᶠ n : ℕ in atTop, 0 < d n ∧
    2*d n*(logLog n - logb 2 (logLog n) - C) ≤ (logSize n)^2 ∧
    (logSize n)^2 ≤ 2*d n*(logLog n - logb 2 (logLog n) + C)) : Form d := by
  let e : ℕ → ℝ := fun n => (logSize n)^2/(2*d n) - (logLog n - logb 2 (logLog n))
  have he : e =O[atTop] fun _ => (1:ℝ) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [h] with n ⟨h0, h1, h2⟩
    rw [norm_one, mul_one, Real.norm_eq_abs, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith
  have eq : ∀ᶠ n : ℕ in atTop,
      d n = (logSize n)^2/(2*(logLog n - logb 2 (logLog n) + e n)) := by
    filter_upwards [h, logSize_top.eventually (eventually_gt_atTop 0)] with n hn hl
    have h0 := hn.1
    rw [add_sub_cancel]
    field_simp
  refine ⟨⟨e, he, eq⟩, (CliqueMore.expansion_form he).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eq] with n hn
  rw [← hn]

/-- The bound from the clique counts, with some loss. -/
theorem lower_bound : ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, (n:ℝ) - logb 2 #(spectrum n) - 2 ≤ d →
    0 < d ∧ (logSize n)^2 ≤ 2*d*(logLog n - logb 2 (logLog n) + 514) := by
  filter_upwards [CliqueCounts.second_order, logLog_top.eventually (eventually_ge_atTop 8192),
    CliqueCounts.Window.square_small CliqueCounts.logSize_top,
    CliqueCounts.Window.square_small CliqueCounts.logLog_top] with n h hu hs hv d hd
  obtain ⟨h0, h1⟩ := h.1.1
  change (logLog n)^2 ≤ logSize n at hs
  have h2 := (abs_le.mp h1).2
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at h2
  have v0 : 0 ≤ logb 2 (logLog n) := logb_nonneg (by norm_num) (by linarith)
  have v1 : logb 2 (logLog n) ≤ logLog n := by nlinarith
  generalize logb 2 (logLog n) = v at *
  generalize logLog n = u at *
  generalize logSize n = L at *
  generalize (n:ℝ) - logb 2 #(spectrum n) = D at *
  have big : 2*u ≤ D := by
    by_contra! hlt
    have : (512+(u-v))*(2*D) ≤ (2*u)*(4*u) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hL : 9 ≤ L := by nlinarith
    have : L*9 ≤ L*L := mul_le_mul_of_nonneg_left hL (by linarith)
    linarith
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ u - v + 514)]

/-! ## The reserve -/

/-- The reserve with the parameters of the construction for graphs. -/
def orderBudget (n : ℕ) : ℕ := orderReserve (stride n) (checks n) (level n)

private theorem upper_cost {U L c N e d : ℝ} (hu : 8192 ≤ U) (hl : U^2 ≤ L)
    (hc : 0 < c) (hle : c ≤ U) (hn : 0 ≤ N) (hs : N ≤ L+1) (he : e*U ≤ 14*L)
    (hd : d ≤ N*(N+c+2*e)/(2*c)+40*N) :
    2*d*c*U ≤ L^2*(U+221) := by
  have lp : 1 ≤ L := by nlinarith
  have up : 0 < U := by linarith
  have h := (le_div_iff₀ (by positivity : 0 < 2*c)).mp (sub_le_iff_le_add.mpr hd)
  have h' := mul_le_mul_of_nonneg_right h up.le
  have a : N^2*U ≤ L^2*U + 3*L^2 := by
    have x : U ≤ L := by nlinarith
    have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hs 2) up.le
    nlinarith [mul_le_mul_of_nonneg_right x (show 0 ≤ L by linarith)]
  have b : (81*c+2*e)*U ≤ 109*L := by nlinarith [mul_le_mul_of_nonneg_right hle up.le]
  have z := mul_le_mul_of_nonneg_left b hn
  nlinarith [mul_le_mul_of_nonneg_right (show N ≤ 2*L by linarith) (show 0 ≤ L by linarith)]

/-- The bound from the construction. -/
theorem budget_bound : ∀ᶠ n : ℕ in atTop,
    2*((orderBudget n:ℝ)+1)*(logLog n - logb 2 (logLog n) - 222) ≤ (logSize n)^2 := by
  filter_upwards [logLog_top.eventually (eventually_ge_atTop 8192),
    CliqueCounts.Window.square_small CliqueCounts.logSize_top,
    CliqueCounts.Window.square_small CliqueCounts.logLog_top,
    CliqueCounts.Build.selectors, CliqueCounts.Build.checks_bound, CliqueCounts.Build.works]
    with n hu hs hv ht hg hw
  change (logLog n)^2 ≤ logSize n at hs
  have v0 : 0 ≤ logb 2 (logLog n) := logb_nonneg (by norm_num) (by linarith)
  have v1 : logb 2 (logLog n) ≤ logLog n/2 := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ logLog n/2) h.le 2]
  have c1 : (stride n:ℝ) ≤ logLog n - logb 2 (logLog n) := Nat.floor_le (by linarith)
  have c2 : logLog n - logb 2 (logLog n) < (stride n:ℝ)+1 := Nat.lt_floor_add_one _
  have c0 : (0:ℝ) < stride n := by exact_mod_cast hw.2.2.1
  have hL : 0 ≤ logSize n := by nlinarith
  have n1 : logSize n ≤ level n := Nat.le_ceil _
  have n2 : (level n:ℝ) ≤ logSize n + 1 := (Nat.ceil_lt_add_one hL).le
  have overhead : (orderOverhead (stride n) (checks n):ℝ) ≤ 2*checks n + 10*2^stride n := by
    have : orderOverhead (stride n) (checks n) ≤ 2*checks n + 10*2^stride n := Nat.sub_le _ _
    exact_mod_cast this
  have reserve : (orderBudget n:ℝ) ≤
      level n*(level n+stride n+2*orderOverhead (stride n) (checks n))/(2*stride n) +
      2*(level n+orderOverhead (stride n) (checks n)) +
      (2*stride n+1)*(2*stride n+3*checks n+18) + 412*checks n + 647 := by
    have hdiv : ((level n*(level n+stride n+2*orderOverhead (stride n) (checks n))/(2*stride n) : ℕ):ℝ) ≤
        (level n:ℝ)*(level n+stride n+2*orderOverhead (stride n) (checks n))/(2*stride n) := by
      simpa using (Nat.cast_div_le (α := ℝ)
        (m := level n*(level n+stride n+2*orderOverhead (stride n) (checks n))) (n := 2*stride n))
    unfold orderBudget orderReserve
    push_cast
    linarith
  have g0 : (0:ℝ) ≤ checks n := Nat.cast_nonneg _
  have e0 : (0:ℝ) ≤ orderOverhead (stride n) (checks n) := Nat.cast_nonneg _
  have b0 : (0:ℝ) ≤ orderBudget n := Nat.cast_nonneg _
  have p0 : (0:ℝ) < 2^stride n := by positivity
  generalize (orderBudget n:ℝ) = d at *
  generalize (orderOverhead (stride n) (checks n):ℝ) = e at *
  generalize (2:ℝ)^stride n = M at *
  generalize (stride n:ℝ) = c at *
  generalize (checks n:ℝ) = g at *
  generalize (level n:ℝ) = N at *
  generalize logb 2 (logLog n) = v at *
  generalize logLog n = u at *
  generalize logSize n = L at *
  have he : e*u ≤ 14*L := by
    have h1 := mul_le_mul_of_nonneg_right overhead (by linarith : 0 ≤ u)
    have h2 := mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ u)
    nlinarith
  have he' : 2*e ≤ L := by
    have : 8192*e ≤ e*u := by nlinarith
    linarith
  have hsel : (2*c+1)*(2*c+3*g+18) ≤ 17*L := by
    have : (2*c+1)*(2*c+3*g+18) ≤ (2*u+1)*(8*u+18) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have hrest : 412*g + 648 ≤ L := by nlinarith
  have cost := upper_cost (d := d+1) hu hs c0 (by linarith) (by linarith) n2 he (by linarith)
  have fit : (u-v-222)*(u+221) ≤ c*u := by nlinarith
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < u+221)
  calc 2*(d+1)*(u-v-222)*(u+221) = 2*(d+1)*((u-v-222)*(u+221)) := by ring
    _ ≤ 2*(d+1)*(c*u) := by gcongr
    _ = 2*(d+1)*c*u := by ring
    _ ≤ _ := cost

/-- There are enough points for the reserve. -/
theorem budget_enough : ∀ᶠ n : ℕ in atTop, orderBudget n + level n + 1 ≤ n := by
  have ratio : Tendsto (fun n : ℕ => (logSize n)^2 / (n:ℝ)) atTop (nhds 0) := by
    simpa [logSize, Function.comp_def] using
      (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [budget_bound, logLog_top.eventually (eventually_ge_atTop 8192),
    CliqueCounts.Window.square_small CliqueCounts.logSize_top,
    CliqueCounts.Window.square_small CliqueCounts.logLog_top,
    ratio.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with n hb hu hs hv hr hn
  change (logLog n)^2 ≤ logSize n at hs
  have v0 : 0 ≤ logb 2 (logLog n) := logb_nonneg (by norm_num) (by linarith)
  have v1 : logb 2 (logLog n) ≤ logLog n/2 := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ logLog n/2) h.le 2]
  have hL : 8192 ≤ logSize n := by nlinarith
  have n2 : (level n:ℝ) ≤ logSize n + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have h1 := (div_lt_one (by positivity : (0:ℝ) < n)).mp hr
  have b0 : (0:ℝ) ≤ orderBudget n := Nat.cast_nonneg _
  have h2 : 2*((orderBudget n:ℝ)+1) ≤ (logSize n)^2 := by
    refine le_trans ?_ hb
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have : (orderBudget n:ℝ) + level n + 1 ≤ n := by nlinarith
  exact_mod_cast this

/-- A sequence between the two bounds has the form of the main theorem. -/
theorem form_between {d : ℕ → ℝ} (h : ∀ᶠ n : ℕ in atTop,
    (n:ℝ) - logb 2 #(spectrum n) - 2 ≤ d n ∧ d n ≤ orderBudget n + 1) : Form d := by
  refine form_of_bounds 514 ?_
  filter_upwards [h, lower_bound, budget_bound, logLog_top.eventually (eventually_ge_atTop 8192),
    CliqueCounts.Window.square_small CliqueCounts.logLog_top] with n hd lo hi hu hv
  obtain ⟨h0, h1⟩ := lo (d n) hd.1
  refine ⟨h0, ?_, h1⟩
  have v0 : 0 ≤ logb 2 (logLog n) := logb_nonneg (by norm_num) (by linarith)
  have v1 : logb 2 (logLog n) ≤ logLog n/2 := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ logLog n/2) h.le 2]
  calc 2*d n*(logLog n - logb 2 (logLog n) - 514)
      ≤ 2*d n*(logLog n - logb 2 (logLog n) - 222) := by gcongr; norm_num
    _ ≤ 2*(orderBudget n + 1)*(logLog n - logb 2 (logLog n) - 222) := by
        gcongr
        · linarith
        · exact hd.2
    _ ≤ _ := hi

end CliqueTopology

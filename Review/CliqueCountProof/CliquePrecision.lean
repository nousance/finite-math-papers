module

public import Review.CliqueCountProof.CliqueDenominator

@[expose] public section
/-!
# Asymptotic parameters for the movable resolution
-/
noncomputable section
namespace CliqueCounts.Window
open Finset
open scoped Classical

open Real Filter Build
open scoped Topology

lemma square_small {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    ∀ᶠ n in atTop, (logb 2 (x n))^2 ≤ x n := by
  have h : Tendsto (fun n => (logb 2 (x n))^2 / x n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 2 one_ne_zero).comp hx
  filter_upwards [h.eventually_lt_const zero_lt_one,hx.eventually (eventually_gt_atTop 0)]
    with n h' hp
  exact ((div_lt_one hp).mp h').le

lemma eventual_scale :
    ∀ᶠ n in atTop, 16 ≤ stride n + 3 ∧
      12*(2:ℝ)^(stride n+3) ≤ logSize n ∧
      logSize n ≤ (↑(stride n+3:ℕ):ℝ)*(2:ℝ)^(stride n+3) ∧
      (2:ℝ)^(stride n+3)*logLog n ≤ 8*logSize n := by
  filter_upwards [logSize_top.eventually (eventually_gt_atTop 0),
    logLog_top.eventually (eventually_ge_atTop 8192),selectors,
    stride_ratio.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with n hl hu hc hs
  have hp : 0 < logLog n := by linarith
  have hf : logLog n - logb 2 (logLog n) < (stride n:ℝ)+1 := Nat.lt_floor_add_one _
  have hb := (lt_div_iff₀ hp).mp hs
  have hz : 16 ≤ (stride n:ℝ)+3 := by linarith
  have h0 : (2:ℝ)^(stride n+3)*logLog n ≤ 8*logSize n := by rw [pow_add]; linarith
  refine ⟨by exact_mod_cast hz,?_,?_,h0⟩
  · nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^(stride n+3))]
  · have he : logLog n ≤ ↑(stride n+1:ℕ) + logb 2 (logLog n) := by push_cast; linarith
    have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
    rw [rpow_add (by norm_num),rpow_natCast,rpow_logb (by norm_num) (by norm_num) hp] at h
    have eq : (2:ℝ)^logLog n = logSize n := rpow_logb (by norm_num) (by norm_num) hl
    rw [eq] at h
    rw [Nat.cast_add,Nat.cast_ofNat,pow_add]
    rw [pow_add,pow_one] at h
    nlinarith [mul_le_mul_of_nonneg_right hb.le (by positivity : 0 ≤ (2:ℝ)^stride n)]

lemma extra_price :
    ∀ᶠ n in atTop, (extra n:ℝ)*logLog n ≤ 8*logSize n := by
  filter_upwards [selectors,checks_bound,square_small logSize_top,
    logLog_top.eventually (eventually_gt_atTop 0)] with n ht hg h hu
  change logLog n ^ 2 ≤ logSize n at h
  unfold extra overhead
  push_cast
  linarith [mul_le_mul_of_nonneg_right hg hu.le]

/-- One statement of the two estimates, with binary logarithms. -/
def Expansion (n : ℕ) (x : ℝ) : Prop :=
  let L := logSize n
  let U := logLog n
  let V := logb 2 U
  Accurate L U V (n-x) ∧ |(n-x) - L^2/(2*U) - L^2*V/(2*U^2)| ≤ 1024*L^2/U^2

theorem precision (x : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, (n:ℝ) - budget n - 1 ≤ x n ∧
      x n ≤ logb 2 #(spectrum n) + 1) :
    ∀ᶠ n in atTop, Expansion n (x n) := by
  filter_upwards [h,logSize_top.eventually (eventually_gt_atTop 0),
    logLog_top.eventually (eventually_ge_atTop 8192),works,eventual_scale,extra_price,
    square_small logSize_top,square_small logLog_top,budget_le,eventually_gt_atTop 0]
    with n hx hl hu hw hsc he hs hv hb hn
  have hp : 0 < logLog n := by linarith
  have h1 := logb_nonneg (by norm_num : (1:ℝ) < 2) (show 1 ≤ logLog n by linarith)
  have h2 : logb 2 (logLog n) ≤ logLog n / 2 := by
    by_contra! h'
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ logLog n/2) h'.le 2]
  have h3 : (stride n:ℝ) ≤ logLog n - logb 2 (logLog n) := Nat.floor_le (by linarith)
  have h4 : logLog n - logb 2 (logLog n) < (stride n:ℝ)+1 := Nat.lt_floor_add_one _
  have hd : (logSize n-12*(2:ℝ)^(stride n+3))^2/(2*((stride n:ℝ)+11)) - 3 ≤ n-x n := by
    have g := explicit hn hsc.1 hsc.2.1 hsc.2.2.1
    rw [Nat.cast_add,Nat.cast_ofNat,show (stride n:ℝ)+3+8 = (stride n:ℝ)+11 by ring] at g
    linarith [hx.2]
  have hd' : (n:ℝ) - x n ≤ bound n := by
    linarith [hx.1,Nat.cast_nonneg (α := ℝ) (level n)]
  have hp' : 0 < (stride n:ℝ) := by exact_mod_cast hw.2.2.1
  have hN : (level n:ℝ) ≤ logSize n+1 := (Nat.ceil_lt_add_one hl.le).le
  have eq := accurate_of_estimates hu hs h1 hp' h3 h4.le hsc.2.2.2
    (Nat.cast_nonneg (level n)) hN he hd hd'
  exact ⟨eq,eq.error hu h1 h2 hv⟩

end CliqueCounts.Window

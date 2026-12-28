module

public import Review.CliqueCountProof.CliqueUpper
public import Review.CliqueCountProof.CliqueInterval

@[expose] public section
open Real Filter
open scoped Topology

/-!
# Choosing the parameters of the construction

Write L = log n and U = log L. At scale N = ceil L, choose
g = ceil U + 2 check pairs and s = floor (U − log U).
In particular 2^s U ≤ L, so both the selector cost and the
loss at the final scale are small.
-/
noncomputable section
namespace CliqueCounts
namespace Build

def level (n : ℕ) := ⌈logSize n⌉₊
def checks (n : ℕ) := ⌈logLog n⌉₊ + 2
def stride (n : ℕ) := ⌊logLog n - logb 2 (logLog n)⌋₊
def extra (n : ℕ) := overhead (stride n) (checks n)
def budget (n : ℕ) := reserve (level n) (stride n) (checks n)

lemma level_ge (n : ℕ) : logSize n ≤ (level n:ℝ) := Nat.le_ceil _

lemma level_ratio : Tendsto (fun n => (level n:ℝ) / logSize n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add (logSize_top.const_div_atTop 1)
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [logSize_top.eventually (eventually_gt_atTop 0)] with n hn
    exact (one_le_div hn).mpr (level_ge n)
  filter_upwards [logSize_top.eventually (eventually_gt_atTop 0)] with n hn
  rw [div_le_iff₀ hn,add_mul,one_mul,div_mul_cancel₀ _ hn.ne']
  exact (Nat.ceil_lt_add_one hn.le).le

lemma checks_bound :
    ∀ᶠ n in atTop, (checks n:ℝ) ≤ 2*logLog n := by
  filter_upwards [logLog_top.eventually (eventually_ge_atTop 3)] with n hn
  have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ logLog n)
  unfold checks
  push_cast
  linarith

private lemma stride_bounds :
    ∀ᶠ n in atTop, 0 < stride n ∧ (stride n:ℝ) ≤ logLog n - logb 2 (logLog n) ∧
      (stride n:ℝ) ≤ logLog n := by
  filter_upwards [logLog_top.eventually (eventually_ge_atTop 2),
    third_ratio.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn h
  have ha := (div_lt_iff₀ (show 0 < logLog n by linarith)).mp h
  have hz := logb_nonneg (by norm_num : (1:ℝ) < 2) (show 1 ≤ logLog n by linarith)
  have hle := Nat.floor_le (by linarith : 0 ≤ logLog n - logb 2 (logLog n))
  exact ⟨Nat.floor_pos.mpr (by linarith),hle,hle.trans (sub_le_self _ hz)⟩

lemma stride_ratio : Tendsto (fun n => (stride n:ℝ) / logLog n) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub third_ratio).sub
    (logLog_top.const_div_atTop 1)
  norm_num at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [logLog_top.eventually (eventually_gt_atTop 0)] with n hn
    rw [le_div_iff₀ hn,sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hn.ne',inv_mul_cancel₀ hn.ne']
    have hb := Nat.lt_floor_add_one (logLog n - logb 2 (logLog n))
    unfold stride
    linarith
  filter_upwards [logLog_top.eventually (eventually_gt_atTop 0),stride_bounds] with n hn hs
  exact (div_le_one hn).mpr hs.2.2

lemma stride_small : Tendsto (fun n => (stride n:ℝ) / logSize n) atTop (𝓝 0) := by
  have h := stride_ratio.mul second_ratio
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [logLog_top.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_div_cancel₀ hn.ne'

lemma selectors :
    ∀ᶠ n in atTop, (2:ℝ)^stride n * logLog n ≤ logSize n := by
  filter_upwards [logSize_top.eventually (eventually_gt_atTop 0),
    logLog_top.eventually (eventually_gt_atTop 0),stride_bounds] with n hl hu hs
  have ht := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (le_sub_iff_add_le.mp hs.2.1)
  rw [rpow_add (by norm_num),rpow_natCast,rpow_logb (by norm_num) (by norm_num) hu] at ht
  exact ht.trans (rpow_logb (by norm_num) (by norm_num) hl).le

lemma extra_small : Tendsto (fun n => (extra n:ℝ) / logSize n) atTop (𝓝 0) := by
  have h := (second_ratio.const_mul 4).add (logLog_top.const_div_atTop 4)
  norm_num at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [logSize_top.eventually (eventually_gt_atTop 0)] with n hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  filter_upwards [logSize_top.eventually (eventually_gt_atTop 0),
    logLog_top.eventually (eventually_gt_atTop 0),checks_bound,selectors] with n hl hu hg ht
  unfold extra overhead
  push_cast
  rw [add_div]
  apply add_le_add
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  · rw [div_le_div_iff₀ hl hu]
    linarith

lemma works : ∀ᶠ n in atTop, n ≤ 2^level n ∧ level n < 2^checks n ∧
    0 < stride n ∧ 0 < checks n := by
  filter_upwards [eventually_gt_atTop 0, logSize_top.eventually (eventually_ge_atTop 1),
    stride_bounds] with n hn hl hs
  have hL : 0 < logSize n := by linarith
  refine ⟨?_,?_,hs.1,by unfold checks; omega⟩
  · have ht := level_ge n
    unfold logSize at ht
    rw [logb_le_iff_le_rpow (by norm_num) (by positivity),rpow_natCast] at ht
    exact_mod_cast ht
  · have hg : logLog n + 2 ≤ (checks n:ℝ) := by
      unfold checks
      push_cast
      exact add_le_add_left (Nat.le_ceil _) _
    have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hg
    rw [rpow_natCast,rpow_add (by norm_num),rpow_two] at h
    have eq : (2:ℝ)^logLog n = logSize n := rpow_logb (by norm_num) (by norm_num) hL
    rw [eq] at h
    have hc : (level n:ℝ) < logSize n + 1 := Nat.ceil_lt_add_one hL.le
    have : (level n:ℝ) < 2^checks n := by linarith
    exact_mod_cast this

lemma costs : ∀ᶠ n in atTop, 0 < level n ∧ checks n ≤ level n ∧ stride n ≤ level n ∧
    extra n ≤ level n ∧ 2^stride n * checks n ≤ 2*level n := by
  filter_upwards [logSize_top.eventually (eventually_gt_atTop 0),stride_bounds,selectors,
    checks_bound,second_ratio.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    extra_small.eventually_lt_const zero_lt_one] with n hl hs ht hg hu he
  have hN := level_ge n
  have hU := (div_lt_iff₀ hl).mp hu
  have he' := (div_lt_one hl).mp he
  have hT : (2:ℝ)^stride n * checks n ≤ 2*level n := by
    linarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (2:ℝ)^stride n)]
  exact ⟨by exact_mod_cast hl.trans_le hN,
    by exact_mod_cast (show (checks n:ℝ) ≤ level n by linarith),
    by exact_mod_cast (show (stride n:ℝ) ≤ level n by linarith [hs.2.2]),
    by exact_mod_cast he'.le.trans hN,by exact_mod_cast hT⟩

end Build
end CliqueCounts

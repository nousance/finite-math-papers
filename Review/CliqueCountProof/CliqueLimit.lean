module

public import Review.CliqueCountProof.CliqueBudget

@[expose] public section
open Real Filter Finset
open scoped Topology

/-!
# Three limits for the range of clique counts

All three deficits multiplied by log log n / (log n)^2 tend to 1/2.
All logarithms are to base two. Graphs have exactly n vertices.
-/
noncomputable section
namespace CliqueCounts
open Build

private lemma log_from_power {m b : ℕ} (h : 2^b ≤ m) : (b:ℝ) ≤ logb 2 m := by
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (2:ℝ)^b ≤ m by exact_mod_cast h)
  rwa [logb_pow,logb_self_eq_one (by norm_num),mul_one] at hl

lemma width_le_log (n : ℕ) : (width n:ℝ) ≤ logb 2 #(spectrum n) :=
  log_from_power (covers_width n).card

lemma wide : ∀ᶠ n : ℕ in atTop, n-budget n-1 ≤ width n ∧ n ≤ #(spectrum n) := by
  filter_upwards [interval,enough] with n hi hn
  have h : n + 2^(n-budget n-1) ≤ 2^(n-budget n) := by
    apply (Nat.add_le_add_right hi.2 _).trans
    rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by omega)]
  have hc := hi.1.covers h
  exact ⟨hc.le,hi.2.trans hc.card⟩

lemma endpoint_window : ∀ᶠ n : ℕ in atTop,
    (n:ℝ) - budget n ≤ logb 2 (endpoint n) ∧
    logb 2 (endpoint n) ≤ logb 2 #(spectrum n) + 1 := by
  filter_upwards [interval,wide,enough] with n hi hw hn
  have h := log_from_power hi.1.le
  rw [Nat.cast_sub (by omega : budget n ≤ n)] at h
  refine ⟨h,?_⟩
  have hle : endpoint n ≤ #(spectrum n)*2 :=
    (endpoint_le_card n).trans (by rw [mul_two]; exact Nat.add_le_add_right hw.2 _)
  have hp : (0:ℝ) < endpoint n := by exact_mod_cast (Nat.two_pow_pos _).trans_le hi.1.le
  have hc : (0:ℝ) < #(spectrum n) := by exact_mod_cast spectrum_pos n
  have hu := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp
    (show (endpoint n:ℝ) ≤ #(spectrum n)*(2:ℝ) by exact_mod_cast hle)
  rwa [logb_mul hc.ne' (by norm_num),logb_self_eq_one (by norm_num)] at hu

private lemma digit_small :
    Tendsto (fun n => logLog n / (logSize n)^2) atTop (𝓝 0) := by
  have h := second_ratio.mul (logSize_top.const_div_atTop 1)
  rw [zero_mul] at h
  apply h.congr
  intro n
  rw [pow_two,div_mul_div_comm,mul_one]

private theorem squeeze (x : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, (n:ℝ) - budget n - 1 ≤ x n ∧
      x n ≤ logb 2 #(spectrum n) + 1) :
    Tendsto (fun n => normalizedDeficit n (x n)) atTop (𝓝 (1/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let ε := ((1:ℝ)/2-a)/2
    have he : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [h,deficit_lower ε he,digit_small.eventually_lt_const he,
      logLog_top.eventually (eventually_ge_atTop 0)] with n hx hl hd hu
    have hb : normalizedDeficit n (logb 2 #(spectrum n)) ≤
        normalizedDeficit n (x n) + logLog n/(logSize n)^2 := by
      unfold normalizedDeficit
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_right hx.2 hu]
    unfold ε at hl hd
    linarith
  intro a ha
  filter_upwards [h,budget_le,bound_limit.eventually_lt_const ha,
    logLog_top.eventually (eventually_ge_atTop 0)] with n hx hc hb hu
  apply lt_of_le_of_lt _ hb
  unfold normalizedDeficit
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (level n)]) hu

theorem spectrum_limit :
    Tendsto (fun n => normalizedDeficit n (logb 2 #(spectrum n))) atTop (𝓝 (1/2)) := by
  apply squeeze
  filter_upwards [wide] with n hw
  have hl : n ≤ width n + budget n + 1 := by omega
  have hl' : (n:ℝ) ≤ width n + (budget n:ℝ) + 1 := by exact_mod_cast hl
  exact ⟨by linarith [width_le_log n],by linarith⟩

theorem residue_limit :
    Tendsto (fun n => normalizedDeficit n (width n)) atTop (𝓝 (1/2)) := by
  apply squeeze
  filter_upwards [wide] with n hw
  have hl : n ≤ width n + budget n + 1 := by omega
  have hl' : (n:ℝ) ≤ width n + (budget n:ℝ) + 1 := by exact_mod_cast hl
  exact ⟨by linarith,by linarith [width_le_log n]⟩

theorem interval_limit :
    Tendsto (fun n => normalizedDeficit n (logb 2 (endpoint n))) atTop (𝓝 (1/2)) := by
  apply squeeze
  filter_upwards [endpoint_window] with n hn
  exact ⟨by linarith [hn.1],hn.2⟩

theorem first_gap (n : ℕ) :
    n+1 ≤ endpoint n ∧ Initial n (endpoint n) ∧ endpoint n+1 ∉ spectrum n := by
  have low : Initial n (n+1) := by
    intro y hy hu
    rw [show y = n+1 by omega]
    exact minimum_mem n
  refine ⟨low.le,initial_endpoint n,?_⟩
  intro h
  have h' : Initial n (endpoint n+1) := by
    intro y hy hu
    rcases lt_or_eq_of_le hu with lt|rfl
    · exact initial_endpoint n y hy (by omega)
    · exact h
  exact (Nat.lt_succ_self _).not_ge h'.le

theorem full_width (n : ℕ) : Covers n (width n) ∧ ¬Covers n (width n+1) :=
  ⟨covers_width n,fun h => (Nat.lt_succ_self _).not_ge h.le⟩

end CliqueCounts

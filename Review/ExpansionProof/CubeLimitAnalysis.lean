module

public import Review.ExpansionProof.PairFormulaDefs
public import Review.RareZero.Window.Analysis
public import Review.NearFair.Profiles.AnalysisPolynomial

@[expose] public section

/-! # The zero-free row and signed column pair scales -/

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter Topology
open scoped Classical

open _root_.RareZero.Window _root_.NearFair.Profiles

variable {ρ δ : ℕ → ℝ} {s y : ℝ}

/-- The expected number of zero-free rows in the full square. -/
theorem cube_clean_scale
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log (n : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - ρ n)^n) atTop (𝓝 (Real.exp (-y))) := by
  have hr : ∀ᶠ n in atTop, 0 ≤ ρ n := (density_eventually_pos hw).mono fun _ h => h.le
  have h := normalized_power_tendsto_of_log_bound (f := fun x => 1 - x) (s := 1) hw hr
  simp only [Nat.cast_one, pow_one, neg_mul, one_mul] at h
  apply h
  refine ⟨1 / 2, 2, by norm_num, by norm_num, ?_⟩
  intro x hx hx'
  refine ⟨by linarith, ?_⟩
  have he := abs_log_one_add_sub_le (x := -x) (by rwa [abs_neg, abs_of_nonneg hx])
  simpa only [sub_eq_add_neg, neg_neg, neg_sq] using he

/-- Divide out the clean-row scale before taking a variable power.
The remaining zero term is quadratic and the sign term keeps its orientation. -/
theorem cube_pair_scale
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log (n : ℝ)) atTop (𝓝 y))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 s))
    (a : ℝ) (p : ℝ → ℝ → ℝ)
    (he : ∀ r d, 2 * p r d = 2 * r^2 + (1 - r)^2 * (1 + a * d^2)) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 * (2 * p (ρ n) (δ n))^(n - 1))
      atTop (𝓝 (Real.exp (-y)^2 * Real.exp (a * s))) := by
  have hr := density_tendsto_zero hw
  have hr2 := nat_mul_density_sq_tendsto_zero hw
  have hbase : Tendsto (fun n : ℕ => (1 - ρ n)^2) atTop (𝓝 1) := by
    simpa using (hr.const_sub 1).pow 2
  let u := fun n : ℕ => 2 * p (ρ n) (δ n) / (1 - ρ n)^2
  have hu : Tendsto (fun n : ℕ => (n : ℝ) * (u n - 1)) atTop (𝓝 (a * s)) := by
    have h := ((hr2.const_mul 2).div hbase (by norm_num)).add (hs.const_mul a)
    simp only [mul_zero, zero_div, zero_add] at h
    apply h.congr'
    filter_upwards [hbase.eventually (lt_mem_nhds zero_lt_one)] with n hn
    dsimp only [u, Pi.div_apply]
    rw [he]
    have hn' : 1 - ρ n ≠ 0 := fun e => by rw [e] at hn; norm_num at hn
    field_simp
    ring
  have hg : Tendsto (fun n : ℕ => 2 * p (ρ n) (δ n)) atTop (𝓝 1) := by
    simp only [he]
    simpa using (((hr.pow 2).const_mul 2).add
      (hbase.mul (((tendsto_sq_zero hs).const_mul a).const_add 1)))
  have h := (((cube_clean_scale hw).pow 2).mul
    (tendsto_pow_of_nat_mul_sub_one hu)).div hg (by norm_num)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hbase.eventually (lt_mem_nhds zero_lt_one),
    hg.eventually (lt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hn hg' hn'
  dsimp only [u, Pi.div_apply]
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  have heq : (2 * p (ρ n) (δ n)) ^ n =
      (2 * p (ρ n) (δ n)) ^ (n - 1) * (2 * p (ρ n) (δ n)) := by
    rw [← pow_succ, Nat.sub_add_cancel hn']
  rw [heq]
  have hh : 1 - ρ n ≠ 0 := fun e => by rw [e] at hn; norm_num at hn
  have hp : p (ρ n) (δ n) ≠ 0 := by linarith
  field_simp

/-- The two main terms of the expected section size, indexed by columns. -/
def cubeMeanApprox (ρ δ : ℝ) (n : ℕ) : ℝ :=
  2 * ((n - 1 : ℕ) : ℝ) * (1 - ρ)^n +
    2^(n - 1) * (n.choose 2 : ℝ) * (pairPlus ρ δ ^ (n - 1) + pairMinus ρ δ ^ (n - 1))

theorem cubeMeanApprox_limit
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log (n : ℝ)) atTop (𝓝 y))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => cubeMeanApprox (ρ n) (δ n) n) atTop
      (𝓝 (2 * Real.exp (-y) + Real.exp (-y)^2 * Real.cosh (4 * s))) := by
  have hplus := cube_pair_scale hw hs 4 pairPlus
    (fun _ _ => by rw [pairPlus_eq]; ring)
  have hminus := cube_pair_scale hw hs (-4) pairMinus
    (fun _ _ => by rw [pairMinus_eq]; ring)
  have h := (((tendsto_nat_sub_div 1).mul (cube_clean_scale hw)).const_mul 2).add
    ((tendsto_choose_div_pow 2).mul (hplus.add hminus))
  have hid : 2 * (1 * Real.exp (-y)) + 1 / ((2 : ℕ).factorial : ℝ) *
      (Real.exp (-y)^2 * Real.exp (4 * s) + Real.exp (-y)^2 * Real.exp (-4 * s)) =
      2 * Real.exp (-y) + Real.exp (-y)^2 * Real.cosh (4 * s) := by
    rw [Real.cosh_eq, neg_mul]
    norm_num [Nat.factorial]
    ring
  rw [hid] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  dsimp only [cubeMeanApprox]
  rw [mul_pow, mul_pow]
  field_simp

end FiniteMath.Boundary
end

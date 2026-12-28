module

public import Review.ExpansionProof.CubeLimitBinomial
public import Review.ExpansionProof.CubeLimitAnalysis

@[expose] public section

/-! # Poisson point masses in the rare-zero window -/

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter Topology
open scoped Classical

open _root_.NearFair.Profiles

/-- Poisson point mass with rate q. -/
def cubePoisson (q : ℝ) (k : ℕ) : ℝ := Real.exp (-q) * (q^k / (k.factorial : ℝ))

theorem cubePoisson_nonneg {q : ℝ} (hq : 0 ≤ q) (k : ℕ) : 0 ≤ cubePoisson q k := by
  unfold cubePoisson
  positivity

theorem cubePoisson_hasSum (q : ℝ) : HasSum (cubePoisson q) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp q).mul_left (Real.exp (-q))
  rwa [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

/-- Exact mass limits for every fixed count of zero-free rows. -/
theorem cube_binomial_poisson {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log (n : ℝ)) atTop (𝓝 y))
    (δ : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => prob (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n))
      (fun x : Sample (n - 1) n => zeroFreeRows x = k))
      atTop (𝓝 (cubePoisson (Real.exp (-y)) k)) := by
  let q := Real.exp (-y)
  let p := fun n : ℕ => (1 - ρ n)^n
  have hnp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 q) := cube_clean_scale hw
  have hp := tendsto_zero_of_nat_mul hnp
  have hbase : Tendsto (fun n => 1 - p n) atTop (𝓝 1) := by simpa using hp.const_sub 1
  have hpow : Tendsto (fun n => (1 - p n)^n) atTop (𝓝 (Real.exp (-q))) := by
    apply tendsto_pow_of_nat_mul_sub_one
    simpa using hnp.neg
  have htail : Tendsto (fun n => (1 - p n)^(n - 1 - k)) atTop (𝓝 (Real.exp (-q))) := by
    have h := hpow.div (hbase.pow (k + 1)) (by simp)
    rw [one_pow, div_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (k + 1), hbase.eventually (lt_mem_nhds zero_lt_one)]
      with n hn hpn
    dsimp only [Pi.div_apply]
    rw [div_eq_iff (pow_ne_zero _ hpn.ne'), ← pow_add, show n - 1 - k + (k + 1) = n by omega]
  have h := ((tendsto_shifted_choose_div_pow 1 k).mul (hnp.pow k)).mul htail
  have he : 1 / (k.factorial : ℝ) * q^k * Real.exp (-q) = cubePoisson q k := by
    unfold cubePoisson
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [cube_zeroFree_binomial]
  dsimp only [p]
  rw [mul_pow]
  field_simp

end FiniteMath.Boundary
end

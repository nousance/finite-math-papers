module

public import Review.ExpansionProof.CubeLimitGap

@[expose] public section

/-!
# The distribution and mean in Corollary 10

In the window centered at log n, the section size has a doubled Poisson limit.
Its mean retains an additional positive contribution from column pairs.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter Topology
open scoped Classical

variable {ρ δ : ℕ → ℝ} {y s : ℝ}

/-- With q = exp(-y), the CDF converges to that of 2 Poisson(q) at every
real threshold, including its jumps. The expectations converge to
2q + q² cosh(4s). -/
theorem cube_transition (gap : CubeGap)
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 s)) :
    (∀ t : ℝ, Tendsto (fun n => prob (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n))
      (fun x : Sample (n - 1) n => (cubeS x : ℝ) ≤ t)) atTop
        (𝓝 (∑' k : ℕ, if 2 * (k : ℝ) ≤ t then cubePoisson (Real.exp (-y)) k else 0))) ∧
    Tendsto (fun n => cubeMean (ρ n) (δ n) (n - 1)) atTop
      (𝓝 (2 * Real.exp (-y) + Real.exp (-y)^2 * Real.cosh (4 * s))) := by
  refine ⟨fun t => Metric.tendsto_nhds.mpr ?_, (cube_gap_window gap hw hs).2⟩
  intro ε hε
  filter_upwards [cube_transition_tv gap hw hs ε hε] with n hn
  simpa [Real.dist_eq] using hn (fun k => (k : ℝ) ≤ t)

/-- The mean of the limiting distribution, computed from its masses. -/
theorem cube_doubledPoisson_mean (q : ℝ) :
    HasSum (fun k : ℕ => 2 * (k : ℝ) * cubePoisson q k) (2 * q) := by
  let f := fun k : ℕ => 2 * (k : ℝ) * cubePoisson q k
  have h : HasSum (fun k => f (k + 1)) (2 * q) := by
    have hm := (cubePoisson_hasSum q).mul_left (2 * q)
    rw [mul_one] at hm
    apply hm.congr_fun
    intro k
    dsimp only [f, cubePoisson]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
  simpa [f] using (hasSum_nat_add_iff (f := f) 1).mp h

/-- The limit of the means is strictly larger than the mean of the limit. -/
theorem cube_transition_excess (gap : CubeGap)
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 s)) :
    Tendsto (fun n => cubeMean (ρ n) (δ n) (n - 1) -
      ∑' k : ℕ, 2 * (k : ℝ) * cubePoisson (Real.exp (-y)) k)
        atTop (𝓝 (Real.exp (-y)^2 * Real.cosh (4 * s))) ∧
    0 < Real.exp (-y)^2 * Real.cosh (4 * s) := by
  rw [(cube_doubledPoisson_mean _).tsum_eq]
  constructor
  · simpa using (cube_transition gap hw hs).2.sub_const (2 * Real.exp (-y))
  · exact mul_pos (pow_pos (Real.exp_pos _) _) (Real.cosh_pos _)

end FiniteMath.Boundary
end

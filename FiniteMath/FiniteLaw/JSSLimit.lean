module

public import FiniteMath.FiniteLaw.JSSConjecture
public import FiniteMath.FiniteLaw.JSSLower

@[expose] public section

/-!
# The sharp exponential base for fixed corank

This theorem concerns the rank in the original field, with no embedding,
specialization or uniformity assumption on the distribution. The law is
finite and is held fixed as n tends to infinity.
-/
namespace JSS
open Filter Finset
open scoped Classical Topology

theorem fixed_corank_limit {F : Type*} [Field F] [Algebra ℚ F]
    {ι : Type} [Fintype ι] (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ =>
      (∑ X : Matrix (Fin n) (Fin n) ι,
        if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0) ^ (n:ℝ)⁻¹)
      atTop (𝓝 (max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1)))) := by
  let M := max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1))
  have hM : 0 ≤ M := le_trans (sum_nonneg fun i _ => (pow_pos (hpos i) _).le)
    (le_max_right _ _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hT : M < M + ε/2 := by linarith
  have ht := product_upper a ha w hpos hsum k hk (M+ε/2)
    (lt_of_le_of_lt (le_max_left _ _) hT) (lt_of_le_of_lt (le_max_right _ _) hT)
  filter_upwards [ht, eventually_ge_atTop (k+1)] with n hu hn
  have hn0 : n ≠ 0 := by omega
  have hl := product_lower_of_weights a w (fun i => (hpos i).le) hsum k n hn
  have hr := Real.rpow_le_rpow (pow_nonneg hM n) hl (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  have hs := Real.rpow_le_rpow ((pow_nonneg hM n).trans hl) hu
    (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast hM hn0] at hr
  rw [Real.pow_rpow_inv_natCast (hM.trans hT.le) hn0] at hs
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr)]
  exact (sub_le_iff_le_add.mpr (hs.trans_eq (add_comm M _))).trans_lt (by linarith)

end JSS

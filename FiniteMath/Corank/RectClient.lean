module

public import FiniteMath.Corank.RectCoins
public import FiniteMath.Corank.Rectangle

@[expose] public section

/-!
# Rectangular rank rates for independent fair signs

This module connects the independently stated product law to the
ordinary matrix counts. It also records the finite comparisons in
the product-measure formulation.
-/

namespace RectCoins

theorem count_checked : CountClaim := SignRectangle.uniform_real_signs

theorem iid_rate : Rate := rate_of_count count_checked

theorem iid_uniform_log_limit : UniformLogLimit := uniformLogLimit_of_count count_checked

theorem iid_sandwich {m n k : ℕ} (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) :
    (1/2 : ℝ)^(n*k) ≤ point m n k ∧ point m n k ≤ tail m n k ∧ tail m n k ≤ tail n n k := by
  rw [point_eq_count n hkm.le, tail_eq_count n hkm.le, tail_eq_count n (hkm.le.trans hmn),
    one_div, ← Real.rpow_neg_one, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    Nat.cast_mul, ← mul_assoc, neg_one_mul]
  exact SignRectangle.sandwich ℝ hk hkm hmn

theorem iid_projection {m n k : ℕ} (hk : k ≤ m) (hm : 0 < m) (hmn : m ≤ n) :
    tail m n k ≤ tail m m k ^ ((n : ℝ)/m) := by
  rw [tail_eq_count n hk, tail_eq_count m hk]
  exact SignRectangle.projection ℝ k hm hmn

end RectCoins

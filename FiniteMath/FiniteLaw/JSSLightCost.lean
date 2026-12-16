module

public import FiniteMath.FiniteLaw.JSSLengths
public import FiniteMath.FiniteLaw.JSSReduce

@[expose] public section

/-!
# Cost of the final precision for light graphs

The floor defining the precision loses less than one level. One half
of the available exponent loss absorbs that rounding, and the other
half pays for the factor in each of at most twice the width many rows.
-/

noncomputable section
namespace JSS
open Filter

variable {δ h c : ℝ} {q r m n : ℕ} [Fact q.Prime]

private theorem light_exponent (hδ : 0 < δ) (hh : 0 < h) (hr : 1 ≤ r)
    (hm : m ≤ 2 * n) (hn : (r : ℝ) ≤ δ * h * n / 2) :
    δ * h / 4 * m - (maxLevel δ h r n : ℝ) * r * r ≤
      -(1 - 2 * δ) * h * r * n := by
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hm' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
  have hlevel : (1 - δ) * h * n - δ * h * n / 2 ≤ (maxLevel δ h r n : ℝ) * r := by
    linarith only [lt_maxLevel_add_one_mul δ h hr n, hn]
  have hrows := mul_le_mul_of_nonneg_left hm' (show 0 ≤ δ * h / 4 by positivity)
  have hslack := mul_le_mul_of_nonneg_left hr' (show 0 ≤ δ * h * n / 2 by positivity)
  have hden := mul_le_mul_of_nonneg_right hlevel (Nat.cast_nonneg (α := ℝ) r)
  linarith only [hrows, hslack, hden]

/-- A finite sufficient threshold for the light contribution. -/
theorem light_cost (hδ : 0 < δ) (hh : 0 < h) (hr : 1 ≤ r)
    (hm : m ≤ 2 * n) (hn : (r : ℝ) ≤ δ * h * n / 2)
    (hc : 0 ≤ c) (hcap : c ≤ (q : ℝ) ^ (δ * h / 4)) :
    c ^ m / (Fintype.card (G q (maxLevel δ h r n) r) : ℝ) ^ r ≤
      (q : ℝ) ^ (-(1 - 2 * δ) * h * r * n) := by
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fact.out (p := q.Prime)).pos
  have hq' : 0 < (q : ℝ) := zero_lt_one.trans_le hq
  refine le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hc hcap m)
    (pow_nonneg (Nat.cast_nonneg _) _)) ?_
  rw [card_G, Nat.cast_pow, ← Real.rpow_mul_natCast hq'.le, ← pow_mul,
    ← Real.rpow_natCast, ← Real.rpow_sub hq', Nat.cast_mul, Nat.cast_mul]
  exact Real.rpow_le_rpow_of_exponent_le hq (light_exponent hδ hh hr hm hn)

/-- Uniform in the pivot count, the number of rows and the row factor.
Only positivity of the two rate parameters enters this comparison. -/
theorem light_cost_eventually (q k : ℕ) [Fact q.Prime] (hδ : 0 < δ) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, ∀ r m : ℕ, 1 ≤ r → r ≤ k → m ≤ 2 * n →
      ∀ c : ℝ, 0 ≤ c → c ≤ (q : ℝ) ^ (δ * h / 4) →
        c ^ m / (Fintype.card (G q (maxLevel δ h r n) r) : ℝ) ^ r ≤
          (q : ℝ) ^ (-(1 - 2 * δ) * h * r * n) := by
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (mul_pos hδ hh)
  filter_upwards [hlim.eventually (eventually_ge_atTop (2 * (k : ℝ)))] with n hn
  intro r m hr hrk hm c hc hcap
  have hrk' : (r : ℝ) ≤ k := Nat.cast_le.mpr hrk
  exact light_cost hδ hh hr hm (by linarith only [hrk', hn]) hc hcap

end JSS

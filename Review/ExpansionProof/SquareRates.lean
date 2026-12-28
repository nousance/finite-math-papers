module

public import Review.ExpansionProof.SquareDefs
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! # Exponential comparisons for deleting one or two lines of a square -/

noncomputable section
namespace FiniteMath.Boundary.Square

open Filter

/-- Absorb a fixed polynomial factor into any strict increase in base. -/
theorem eventually_poly_mul_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (D : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, D * (n : ℝ) ^ k * a ^ n < b ^ n := by
  have hb := ha.trans_lt hab
  have h := tendsto_pow_const_mul_const_pow_of_lt_one k
    (div_nonneg ha hb.le) ((div_lt_one hb).mpr hab)
  have ht := (h.const_mul D).eventually_lt_const (by simp : D * 0 < 1)
  filter_upwards [ht] with n hn
  simp only [div_pow, ← mul_div_assoc, ← mul_assoc] at hn
  exact (div_lt_one (pow_pos hb n)).mp hn

theorem eventually_bias_small (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, (n : ℝ) * δ ^ 2 ≤ T → |δ| ≤ 1/2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (4*T)] with n hn δ hδ
  apply abs_le_of_sq_le_sq _ (by norm_num)
  by_contra! h
  have hs := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- The first atom test uses base 3/5. The clearing height forced by that
test grows at least as (4/3)^n, since their product base is 4/5. -/
def κ : ℝ := Real.log (4/3)

theorem κ_pos : 0 < κ := Real.log_pos (by norm_num)

theorem eventually_height :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ,
      1 ≤ (3/5 : ℝ)^n * (2 * (n : ℝ) * h + 1) →
      Real.exp (κ * n) ≤ (h : ℝ) := by
  have h := eventually_poly_mul_pow (a := (3/5 : ℝ) * (4/3)) (b := 1)
    (by norm_num) (by norm_num) 3 1
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn₁ k hk
  rw [mul_comm κ, Real.exp_natCast_mul, κ, Real.exp_log (by norm_num)]
  rw [pow_one, mul_pow, one_pow] at hn
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have h₂ : (1 : ℝ) ≤ (4/3 : ℝ)^n := one_le_pow₀ (by norm_num)
  by_contra! hlt
  have h₃ : 2 * (n : ℝ) * k + 1 ≤ 3 * (n : ℝ) * (4/3 : ℝ)^n := by
    have hk' := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ (2 : ℝ)*n)
    have h₄ := one_le_mul_of_one_le_of_one_le h₁ h₂
    linarith
  have h₅ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (3/5 : ℝ)^n)
  linarith

/-- The second atom slack may depend on the tail exponent c.
The loss from m to m+1 is absorbed by halving c for m ≥ 1. -/
theorem exists_fresh_base (c : ℝ) (hc : 0 < c) :
    ∃ a b : ℝ, 1/2 < a ∧ 0 < b ∧ b < 1/2 ∧
      ∀ m : ℕ, 1 ≤ m → Real.exp (-(c*m)) * a^(m+1) ≤ b^(m+1) := by
  let d := Real.exp (-c/2)
  have hd : 0 < d := Real.exp_pos _
  have hd' : d < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨a, ha, ha'⟩ := exists_between
    (show (1/2 : ℝ) < (1/2)/d by rw [lt_div_iff₀ hd]; linarith)
  have ha₀ : 0 < a := by linarith
  refine ⟨a, d*a, ha, mul_pos hd ha₀, ?_, ?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ hd).mp ha'
  intro m hm
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha₀.le _)
  unfold d
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [mul_le_mul_of_nonneg_left hm' hc.le]

/-- Sum of the localization error and both alternatives for a bounded head.
The exponent d will be one larger than its maximum cardinality. -/
theorem head_base (c : ℝ) (hc : 0 < c) (hc' : c < 1/2) (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ C < 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      (1/4 : ℝ)^n + d * ((n : ℝ) + 1)^d * (c^n + (9/20 : ℝ)^n) ≤ C^n := by
  let a := max c (9/20)
  have hac : c ≤ a := le_max_left _ _
  have ha₁ : 9/20 ≤ a := le_max_right _ _
  have ha₀ := hc.trans_le hac
  have ha₂ : a < 1/2 := max_lt hc' (by norm_num)
  obtain ⟨C, hC, hC'⟩ := exists_between ha₂
  refine ⟨C, ha₀.trans hC, hC', ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_poly_mul_pow ha₀.le hC (3 * d * 2^d) d] with n hn hbound
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)+1)
    (by linarith : (n : ℝ)+1 ≤ 2*n) d
  have hD : 1 ≤ d * ((n : ℝ)+1)^d :=
    one_le_mul_of_one_le_of_one_le hd₁ (one_le_pow₀ (by linarith))
  calc
    _ ≤ d * ((n : ℝ)+1)^d * a^n + d * ((n : ℝ)+1)^d * (a^n+a^n) := by
      apply add_le_add
      · exact (pow_le_pow_left₀ (by norm_num) (show (1:ℝ)/4 ≤ a by linarith) n).trans
          (le_mul_of_one_le_left (pow_nonneg ha₀.le _) hD)
      · exact mul_le_mul_of_nonneg_left
          (add_le_add (pow_le_pow_left₀ hc.le hac _) (pow_le_pow_left₀ (by norm_num) ha₁ _))
          (by positivity)
    _ = 3 * d * ((n : ℝ)+1)^d * a^n := by ring
    _ ≤ 3 * d * (2 * (n : ℝ))^d * a^n := by gcongr
    _ = 3 * d * 2^d * (n : ℝ)^d * a^n := by rw [mul_pow]; ring
    _ ≤ _ := hbound.le

/-- The two compressible sides, the full-square exception and the one-row
and two-column tests all fit under one strict base. -/
theorem union_base (c b : ℝ) (hc : 0 < c) (hc' : c < 1/2)
    (hb : 0 < b) (hb' : b < 1/2) :
    ∃ C : ℝ, 0 < C ∧ C < 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      c^n + (c^n + ((1/4 : ℝ)^n +
        ((n : ℝ) * ((1/4 : ℝ)^n + b^n) +
         (n : ℝ) * (n * ((1/4 : ℝ)^n + ((3/5 : ℝ)^n)^2))))) ≤ C^n := by
  let a := max c (max b (9/25))
  have hac : c ≤ a := le_max_left _ _
  have hab : b ≤ a := le_trans (le_max_left _ _) (le_max_right _ _)
  have ha₁ : 9/25 ≤ a := le_trans (le_max_right _ _) (le_max_right _ _)
  have ha₀ := hc.trans_le hac
  have ha₂ : a < 1/2 := max_lt hc' (max_lt hb' (by norm_num))
  obtain ⟨C, hC, hC'⟩ := exists_between ha₂
  refine ⟨C, ha₀.trans hC, hC', ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_poly_mul_pow ha₀.le hC 7 2] with n hn hbound
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc₁ := pow_le_pow_left₀ hc.le hac n
  have hb₁ := pow_le_pow_left₀ hb.le hab n
  have he₁ := pow_le_pow_left₀ (by norm_num) (show (1:ℝ)/4 ≤ a by linarith) n
  have hg₁ : ((3/5 : ℝ)^n)^2 ≤ a^n := by
    rw [← pow_mul, mul_comm n, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hmul₁ := le_mul_of_one_le_left (pow_nonneg ha₀.le n) hn₁
  have hmul₂ := mul_le_mul_of_nonneg_left hmul₁ (Nat.cast_nonneg (α := ℝ) n)
  calc
    _ ≤ a^n + (a^n + (a^n + ((n:ℝ) * (a^n + a^n) + n * (n * (a^n + a^n))))) := by
      gcongr
    _ ≤ 7 * (n:ℝ)^2 * a^n := by linarith
    _ ≤ _ := hbound.le

end FiniteMath.Boundary.Square
end

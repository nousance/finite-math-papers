module

public import Review.ExpansionProof.ConverseDelta
public import Review.ExpansionProof.PolyStripsDefs

@[expose] public section

/-! # Polynomial remainders in both formulas with a common cutoff -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Expansion

variable {a b h : ℕ} {D : Bool} {B : ℝ} {f : ℕ → ℝ}

/-- Convert the bounds at integer orders in t to all real orders in n = t+b.
One extra order absorbs the constant lost by shifting the exponential. -/
theorem Rapid.real_order (hf : Rapid B f) (hf₀ : ∀ t, 0 ≤ f t) (hB : 0 < B)
    (b : ℕ) (A : ℝ) :
    ∀ᶠ t : ℕ in atTop, f t ≤ ((t+b:ℕ):ℝ)^(-A) * B^(t+b) := by
  obtain ⟨k, hk⟩ := exists_nat_gt A
  filter_upwards [hf (k+1), eventually_ge_atTop (b+1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2:ℝ)^k / B^b)] with t ht htb hcost
  have h₁ : 1 ≤ ((t+b:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ t+b by omega)
  have h₂ : ((t+b:ℕ):ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast (show t+b ≤ 2*t by omega)
  have hpow : ((t+b:ℕ):ℝ)^A ≤ (2*(t:ℝ))^k := by
    refine (Real.rpow_le_rpow_of_exponent_le h₁ hk.le).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) h₂ k
  rw [Real.rpow_neg (by positivity), le_inv_mul_iff₀ (Real.rpow_pos_of_pos
    (zero_lt_one.trans_le h₁) A)]
  calc
    _ ≤ (2*(t:ℝ))^k * f t := mul_le_mul_of_nonneg_right hpow (hf₀ t)
    _ = 2^k * ((t:ℝ)^k * f t) := by rw [mul_pow, mul_assoc]
    _ ≤ ((t:ℝ) * B^b) * ((t:ℝ)^k * f t) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hB b)).mp hcost)
        (mul_nonneg (by positivity) (hf₀ t))
    _ = ((t:ℝ)^(k+1) * f t) * B^b := by ring
    _ ≤ B^t * B^b := mul_le_mul_of_nonneg_right ht (pow_nonneg hB.le _)
    _ = B^(t+b) := (pow_add _ _ _).symm

theorem rapid_outside (hU : RapidUnlocalized) (D : Bool) (ha : 0 < a) (hb : 0 < b) :
    Rapid ((1/2:ℝ)^(a+b-1)) (fun t => outside D (a+b-1) a b t 0 0) := by
  obtain ⟨s, _, hu⟩ := hU a b ha hb
  have H := Admissible.fair D
  have hm := ((Below.of_uniform H (missed_rate (a+b-1) (a*s) a b 0 D)).add
    (Below.of_uniform H (missed_rate (a+b-1) (b*s) b a 0 D))).rapid
  have hp : pos 0 0 = 1/2 := by simp [pos]
  have hq : neg 0 0 = 1/2 := by simp [neg]
  simp only [hp, hq] at hm
  refine (hu.add hm (by positivity)).mono ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [outside_eq_sub, hp, hq]
  exact (le_abs_self _).trans
    (unlisted_le le_rfl (by norm_num) (by norm_num) ht (Or.inr rfl))

theorem rapid_discrepancy (hU : RapidUnlocalized) (ha : 0 < a) (hb : 0 < b)
    (he : Below ((1/2:ℝ)^(a+b-1)) (fun t => |f t - outside D (a+b-1) a b t 0 0|)) :
    Rapid ((1/2:ℝ)^(a+b-1)) (fun t => |f t|) := by
  refine (he.rapid.add (rapid_outside hU D ha hb) (by positivity)).mono ?_
  filter_upwards [outside_nonneg (Admissible.fair D) (a+b-1) a b] with t ht
  simpa only [sub_zero, abs_of_nonneg ht] using
    abs_sub_le (f t) (outside D (a+b-1) a b t 0 0) 0

/-- The preceding tail is exponentially smaller. Both errors therefore
inherit every inverse power from localization at the original deficits. -/
theorem rapid_deltas (hU : RapidUnlocalized) (D : Bool) (ha : 0 < a) (hb : 0 < b) :
    Rapid ((1/2:ℝ)^(a+b-1)) (fun t =>
      |tailDelta D (a+b-1) a b t 0 0| + |pointDelta D (a+b-1) a b t 0 0|) :=
  (rapid_discrepancy hU ha hb (tail_distance (Admissible.fair D) ha hb le_rfl)).add
    (rapid_discrepancy hU ha hb (point_distance (Admissible.fair D) ha hb))
    (by positivity)

end FiniteMath.Boundary.Converse
end

module

public import FiniteMath.FiniteLaw.JSSLengths
public import FiniteMath.FiniteLaw.JSSReduce
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The three numerical smoothing inequalities

The two mask tests are reduced to linear comparisons between exponents.
The graph error uses a single integer exponent D, independent of n and
of the precision i. The estimates do not use an alphabet or a row law.
-/

noncomputable section
namespace JSS
open Filter

/-- Sufficient numerical conditions for the maximum-mass tail estimate. -/
structure SmoothBounds (q r B : ℕ) [Fact q.Prime] (δ h θ U ρ : ℝ) (n i : ℕ) : Prop where
  first : 2 * (q : ℝ) ^ tupleLen h (midLen δ n) * firstCap q δ h (firstLen δ r n) ≤
    U / Fintype.card (G q i r)
  last : 2 * (q : ℝ) ^ tupleLen h (midLen δ n) * lastCap q h (midLen δ n) ≤
    (θ / 2) / U
  tail : Fintype.card (G q i r) * ((2 / U) ^ tupleLen h (midLen δ n) +
      (16 * ρ ^ 2 * U ^ 2 / θ ^ 3) ^ tupleLen h (midLen δ n)) ≤
    1 / (q : ℝ) ^ (B * n)

namespace Smoothing

variable {δ h θ U ρ : ℝ} {q r i j n B d : ℕ}

private theorem cap_le {Q c : ℝ} {a b : ℕ} (hQ : 1 < Q) (hc : (a : ℝ) + b ≤ c) :
    2 * Q ^ a * Q ^ (-c) ≤ 2 / Q ^ b := by
  have hp : 0 < Q := by linarith
  rw [← Real.rpow_natCast Q a, ← Real.rpow_natCast Q b, mul_assoc, ← Real.rpow_add hp,
    div_eq_mul_inv, ← Real.rpow_neg hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith))
    (by norm_num)

theorem first_cutoff [Fact q.Prime] (hδ : 0 < δ) (hδ' : δ < 1 / 8) (hh : 0 < h)
    (hr : 1 ≤ r) (hU : 2 ≤ U) (ha : (n : ℝ) - δ * n / 4 ≤ firstLen δ r n)
    (hi : i ≤ maxLevel δ h r n) :
    2 * (q : ℝ) ^ tupleLen h (midLen δ n) * firstCap q δ h (firstLen δ r n) ≤
      U / Fintype.card (G q i r) := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  rw [card_G, Nat.cast_pow, firstCap]
  refine (cap_le hq ?_).trans (div_le_div_of_nonneg_right hU (by positivity))
  have hm := mul_le_mul_of_nonneg_left (midLen_le hδ n) hh.le
  have hl := mul_le_mul_of_nonneg_left ha hh.le
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (firstLen_le δ r n))
    (by positivity : 0 ≤ δ * h)
  linarith only [hm, hl, hu, tupleLen_le hh (midLen δ n), level_mul_le hδ' hh hr hi,
    show 0 ≤ δ * h * n by positivity]

theorem eventually_last_cutoff (hq : 1 < (q : ℝ)) (hδ : 0 < δ) (hh : 0 < h)
    (hθ : 0 < θ) (hU : 0 < U) :
    ∀ᶠ n : ℕ in atTop,
      2 * (q : ℝ) ^ tupleLen h (midLen δ n) * lastCap q h (midLen δ n) ≤
        (θ / 2) / U := by
  have he : 0 < (θ / 2) / U := by positivity
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / ((θ / 2) / U)) hq
  have hlim := (tendsto_tupleLen hh).comp (tendsto_midLen hδ)
  filter_upwards [hlim.eventually (eventually_ge_atTop k)] with n hn
  change k ≤ tupleLen h (midLen δ n) at hn
  unfold lastCap
  refine (cap_le (b := k) hq ?_).trans ?_
  · have hu : (k : ℝ) ≤ tupleLen h (midLen δ n) := Nat.cast_le.mpr hn
    linarith [tupleLen_le hh (midLen δ n), show 0 ≤ h * midLen δ n by positivity]
  · exact (div_le_iff₀ (by positivity)).mpr ((div_lt_iff₀' he).mp hk).le

theorem eventually_tuple_budget (hδ : 0 < δ) (hh : 0 < h)
    (hd : 512 * ((B : ℝ) + 2) ≤ (d : ℝ) * (δ * h)) :
    ∀ᶠ n : ℕ in atTop, (B + 2) * n ≤ d * tupleLen h (midLen δ n) := by
  filter_upwards [eventually_tupleLen_lower hδ hh] with n hn
  have hc : ((B : ℝ) + 2) * n ≤ (d : ℝ) * tupleLen h (midLen δ n) := by
    linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)]
  exact_mod_cast hc

/-- Two equal upper bounds on the bases suffice. One copy of n in the
budget pays for all targets, and another absorbs the factor of two. -/
theorem combine_tails {a : ℕ} {Q : ℝ} (hQ : 2 ≤ Q) (hn : 1 ≤ n)
    (ha : a ≤ n) (hd : (B + 2) * n ≤ d * j)
    (hU : U = 2 * Q ^ d) (hθ : 0 < θ)
    (hb : 16 * ρ ^ 2 * U ^ 2 / θ ^ 3 ≤ 2 / U) :
    Q ^ a * ((2 / U) ^ j + (16 * ρ ^ 2 * U ^ 2 / θ ^ 3) ^ j) ≤
      1 / Q ^ (B * n) := by
  have hQ' : 0 < Q := by linarith
  have hbudget : a + 1 + B * n ≤ d * j := by
    refine le_trans ?_ hd
    rw [add_mul]
    omega
  calc
    _ ≤ Q ^ a * ((2 / U) ^ j + (2 / U) ^ j) := by
      gcongr
    _ = Q ^ a * 2 / Q ^ (d * j) := by
      rw [hU, pow_mul, show 2 / (2 * Q ^ d) = 1 / Q ^ d by field_simp, div_pow, one_pow]
      ring
    _ ≤ 1 / Q ^ (B * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc
        _ ≤ Q ^ a * Q * Q ^ (B * n) := by gcongr
        _ = Q ^ (a + 1 + B * n) := by rw [pow_add, pow_succ]
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hbudget

/-- A fixed spectral threshold makes the final base at most the first. -/
theorem choose_quiet (hU : 2 ≤ U) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 16 * ρ ^ 2 * U ^ 2 / θ ^ 3 ≤ 2 / U := by
  let ρ := θ ^ 3 / (8 * U ^ 3)
  have hU' : 0 < U := by linarith
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith only [pow_le_one₀ (n := 3) hθ.le hθ'.le,
      one_le_pow₀ (n := 3) (by linarith : 1 ≤ U)]
  refine ⟨ρ, hρ, hρ', ?_⟩
  calc
    _ = ρ * (2 / U) := by unfold ρ; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hρ'.le

end Smoothing
end JSS

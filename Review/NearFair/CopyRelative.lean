module

public import Review.NearFair.CopyBonferroni
public import Review.Tikhomirov.TheoremA.Params

@[expose] public section

/-!
# Uniform relative error for the first-scale structured event

The constants are chosen before the bias. Thus the bounds here hold on an
actual fixed window, rather than one shrinking with the dimension.
-/

namespace NearFair

open Finset Tikhomirov Filter Topology

noncomputable section

theorem exists_polynomial_geometric_bound {a b B : ℝ} (ha : 0 < a) (hab : a < b)
    (hB : 0 ≤ B) (d : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B * (n : ℝ) ^ d * a ^ n ≤ b ^ n := by
  have hb : 0 < b := ha.trans hab
  have hr : 1 < b / a := (one_lt_div ha).mpr hab
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d hr
  have hc : (0 : ℝ) < 1 / (B + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  refine ⟨N, fun n hn => ?_⟩
  have hrpow : 0 < (b / a) ^ n := pow_pos (div_pos hb ha) n
  have hsmall : (n : ℝ) ^ d ≤ (1 / (B + 1)) * (b / a) ^ n := by
    exact le_of_lt ((div_lt_iff₀ hrpow).mp (hN n hn))
  have hfrac : B / (B + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hpoly : B * (n : ℝ) ^ d ≤ (b / a) ^ n := by
    calc
      B * (n : ℝ) ^ d ≤ B * ((1 / (B + 1)) * (b / a) ^ n) :=
        mul_le_mul_of_nonneg_left hsmall hB
      _ = (B / (B + 1)) * (b / a) ^ n := by ring
      _ ≤ 1 * (b / a) ^ n := mul_le_mul_of_nonneg_right hfrac hrpow.le
      _ = _ := one_mul _
  calc
    B * (n : ℝ) ^ d * a ^ n ≤ (b / a) ^ n * a ^ n :=
      mul_le_mul_of_nonneg_right hpoly (pow_nonneg ha.le n)
    _ = b ^ n := by rw [← mul_pow, div_mul_cancel₀ _ ha.ne']

theorem copy2SquareFirstMoment_lower {n : ℕ} (hn : 4 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    6 * (1 / 4 : ℝ) ^ n ≤ copy2SquareFirstMoment p n := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have ha : (1 / 2 : ℝ) ≤ p ^ 2 + (1 - p) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hb : 0 ≤ 2 * p * (1 - p) := by positivity
  have hsum : (1 / 2 : ℝ) ^ n ≤ (p ^ 2 + (1 - p) ^ 2) ^ n + (2 * p * (1 - p)) ^ n :=
    (pow_le_pow_left₀ (by norm_num) ha n).trans (le_add_of_nonneg_right (pow_nonneg hb n))
  have hsq := pow_le_pow_left₀ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n) hsum 2
  have he : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
    rw [pow_two, ← mul_pow]
    norm_num
  rw [he] at hsq
  have hc : (1 : ℝ) ≤ n.choose 4 := by exact_mod_cast Nat.choose_pos hn
  have hfirst : 0 ≤ 2 * (n.choose 3 : ℝ) *
      ((p ^ 3 + (1 - p) ^ 3) ^ n + 3 * (p * (1 - p)) ^ n) := by positivity
  calc
    6 * (1 / 4 : ℝ) ^ n ≤ 6 * (n.choose 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n)]
    _ ≤ 6 * (n.choose 4 : ℝ) *
        ((p ^ 2 + (1 - p) ^ 2) ^ n + (2 * p * (1 - p)) ^ n) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ copy2SquareFirstMoment p n := by rw [copy2SquareFirstMoment_eq]; linarith

theorem copy2Structured_relative_error_near_fair {n : ℕ} (hn : 4 ≤ n)
    {p : ℝ} (hp : |p - 1 / 2| ≤ 1 / 100) :
    |prob (bernMat p (Fin n) (Fin n)) (copy2StructuredEvent n) - copy2SquareFirstMoment p n| ≤
      ((512 / 3 : ℝ) * (n : ℝ) ^ 8 * (132651 / 250000 : ℝ) ^ n) * copy2SquareFirstMoment p n := by
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hF := copy2SquareFirstMoment_lower hn hp0 hp1
  have hmul := mul_le_mul_of_nonneg_left hF
    (show 0 ≤ (512 / 3 : ℝ) * (n : ℝ) ^ 8 * (132651 / 250000 : ℝ) ^ n by positivity)
  refine (copy2Structured_probability_error_near_fair hn hp).trans ?_
  calc
    1024 * (n : ℝ) ^ 8 * (132651 / 1000000 : ℝ) ^ n =
      1024 * (n : ℝ) ^ 8 * ((132651 / 250000 : ℝ) * (1 / 4 : ℝ)) ^ n := by norm_num
    _ = ((512 / 3 : ℝ) * (n : ℝ) ^ 8 * (132651 / 250000 : ℝ) ^ n) *
        (6 * (1 / 4 : ℝ) ^ n) := by rw [mul_pow]; ring
    _ ≤ _ := hmul

/-- The structured-event part of Theorem N, with a fully closed uniform
exponential relative error. The dimension threshold is independent of p. -/
theorem copy2Structured_uniform_exponential_error :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ 1 / 100 →
      |prob (bernMat p (Fin n) (Fin n)) (copy2StructuredEvent n) - copy2SquareFirstMoment p n| ≤
        (3 / 4 : ℝ) ^ n * copy2SquareFirstMoment p n := by
  obtain ⟨N, hN⟩ := exists_polynomial_geometric_bound
    (a := (132651 / 250000 : ℝ)) (b := (3 / 4 : ℝ)) (B := (512 / 3 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 8
  refine ⟨max N 4, fun n hn p hp => ?_⟩
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hF0 : 0 ≤ copy2SquareFirstMoment p n :=
    (by positivity : 0 ≤ 6 * (1 / 4 : ℝ) ^ n).trans (copy2SquareFirstMoment_lower hn4 hp0 hp1)
  exact (copy2Structured_relative_error_near_fair hn4 hp).trans
    (mul_le_mul_of_nonneg_right (hN n hnN) hF0)

end

end NearFair

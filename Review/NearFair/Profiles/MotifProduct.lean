module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# A uniform quadratic bound for paired finite products

The estimate keeps the linear term explicit. Pairing a Boolean pattern with
its complement then cancels that term, so a bounded support costs only
`1 + C δ²` near the fair law, including when `δ` changes sign.
-/

namespace NearFair.Profiles

open Finset

theorem natCast_le_three_pow (m : ℕ) : (m : ℝ) ≤ (3 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hp : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    linarith

theorem product_linear_remainder_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) {u : ℝ}
    (hu : |u| ≤ 1) (ha : ∀ i ∈ s, |a i| ≤ 1) :
    |(∏ i ∈ s, (1 + u * a i)) - 1 - u * ∑ i ∈ s, a i| ≤
      (3 : ℝ) ^ s.card * u ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [sq_nonneg]
  | @insert i s hi ih =>
    have hai : |a i| ≤ 1 := ha i (mem_insert_self i s)
    have has : ∀ j ∈ s, |a j| ≤ 1 := fun j hj => ha j (mem_insert_of_mem hj)
    have hmul : |u * a i| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hu hai (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hfac : |1 + u * a i| ≤ 2 := by
      calc |1 + u * a i| ≤ |(1 : ℝ)| + |u * a i| := abs_add_le (1 : ℝ) (u * a i)
        _ ≤ 2 := by rw [abs_one]; linarith
    have hsum : |∑ j ∈ s, a j| ≤ (s.card : ℝ) := by
      calc
        |∑ j ∈ s, a j| ≤ ∑ j ∈ s, |a j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ s, (1 : ℝ) := sum_le_sum has
        _ = _ := by simp
    have hidentity :
        (∏ j ∈ insert i s, (1 + u * a j)) - 1 - u * ∑ j ∈ insert i s, a j =
          (1 + u * a i) * ((∏ j ∈ s, (1 + u * a j)) - 1 - u * ∑ j ∈ s, a j) +
            u ^ 2 * a i * ∑ j ∈ s, a j := by
      rw [prod_insert hi, sum_insert hi]
      ring
    rw [hidentity, card_insert_of_notMem hi, pow_succ]
    calc
      |(1 + u * a i) * ((∏ j ∈ s, (1 + u * a j)) - 1 - u * ∑ j ∈ s, a j) +
          u ^ 2 * a i * ∑ j ∈ s, a j|
          ≤ |1 + u * a i| *
              |(∏ j ∈ s, (1 + u * a j)) - 1 - u * ∑ j ∈ s, a j| +
            u ^ 2 * |a i| * |∑ j ∈ s, a j| := by
        have habs : |u ^ 2 * a i * ∑ j ∈ s, a j| =
            u ^ 2 * |a i| * |∑ j ∈ s, a j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u)]
        calc
          _ ≤ |(1 + u * a i) * ((∏ j ∈ s, (1 + u * a j)) - 1 - u * ∑ j ∈ s, a j)| +
              |u ^ 2 * a i * ∑ j ∈ s, a j| := abs_add_le _ _
          _ = _ := by rw [habs, abs_mul]
      _ ≤ 2 * ((3 : ℝ) ^ s.card * u ^ 2) + u ^ 2 * 1 * (s.card : ℝ) := by
        gcongr
        exact ih has
      _ ≤ (3 : ℝ) ^ s.card * 3 * u ^ 2 := by
        have h := mul_le_mul_of_nonneg_left (natCast_le_three_pow s.card) (sq_nonneg u)
        nlinarith

theorem product_complement_pair_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) {u : ℝ}
    (hu : |u| ≤ 1) (ha : ∀ i ∈ s, |a i| ≤ 1) :
    (∏ i ∈ s, (1 + u * a i)) + (∏ i ∈ s, (1 - u * a i)) ≤
      2 * (1 + (3 : ℝ) ^ s.card * u ^ 2) := by
  have hpos := (abs_le.mp (product_linear_remainder_bound s a hu ha)).2
  have hneg := (abs_le.mp (product_linear_remainder_bound s a
    (u := -u) (by simpa using hu) ha)).2
  simp only [neg_mul, ← sub_eq_add_neg, neg_sq] at hneg
  linarith

end NearFair.Profiles

module

public import Review.MarginPolyExtra.Markov

@[expose] public section

/-! # The geometric error budget for the final dyadic steps -/

noncomputable section
namespace MarginPoly
open Finset MarginGood MarginCost MeasureTheory Filter
open scoped Classical

variable {n d s t : ℕ}

/-- The smaller power and the log of the expected number of admitted words. -/
def smallPower (n : ℕ) := ⌊0.17 * (n : ℝ)⌋₊
def gap (n d t : ℕ) : ℝ := Real.log (n.choose d) - t * Real.log 2

def eps (n d t : ℕ) := Real.exp (-(0.066 * gap n d t))
def level (n d t : ℕ) := Real.exp (-(0.19 * gap n d t))
def threshold (n d t : ℕ) := Real.exp (-(0.256 * gap n d t))
def allowance (n d t : ℕ) := 1 / 2 + 300 * n * eps n d t

lemma threshold_eq (n d t : ℕ) : threshold n d t = eps n d t * level n d t := by
  unfold threshold eps level
  rw [← Real.exp_add]; congr 1; ring

lemma gap_bounds (hn : 0 < n) (hs : 1 ≤ last n d) (ht : t ≤ last n d) :
    16 * Real.log n ≤ gap n d t ∧ gap n d t ≤ n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ly : n.choose d / n ^ 16 ≠ 0 := by
    intro e
    simp [last, e] at hs
  have bt : 2 ^ t * n ^ 16 ≤ n.choose d := (Nat.le_div_iff_mul_le (by positivity)).1
    ((Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans (Nat.pow_log_le_self 2 ly))
  have bt' : (2 : ℝ) ^ t * n ^ 16 ≤ n.choose d := by exact_mod_cast bt
  have b0 : (0 : ℝ) < n.choose d := lt_of_lt_of_le (by positivity) bt'
  have a := Real.log_le_log (by positivity) bt'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at a
  have b := Real.log_le_log b0 ((show (n.choose d : ℝ) ≤ (2 : ℝ) ^ n by
    exact_mod_cast Nat.choose_le_two_pow n d).trans (pow_two_exp n))
  rw [Real.log_exp] at b
  have l0 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have := mul_nonneg (Nat.cast_nonneg t) l0.le
  unfold gap
  push_cast at a
  constructor <;> linarith

lemma eps_growth (n d s : ℕ) : eps n d s ≤ 0.97 * eps n d (s + 1) := by
  have b : 1 ≤ 0.97 * Real.exp (0.066 * Real.log 2) := by
    linarith [Real.add_one_le_exp (0.066 * Real.log 2), Real.log_two_gt_d9]
  have e : eps n d (s + 1) = Real.exp (0.066 * Real.log 2) * eps n d s := by
    unfold eps gap
    rw [← Real.exp_add]
    push_cast; congr 1; ring
  rw [e, ← mul_assoc]
  exact le_mul_of_one_le_left (Real.exp_pos _).le b

lemma half_allowance (n d s : ℕ) : 1 / 2 ≤ allowance n d s := by
  unfold allowance eps
  exact le_add_of_nonneg_right (by positivity)

lemma allowance_step (n d s : ℕ) :
    allowance n d s + 9 * n * eps n d (s + 1) ≤ allowance n d (s + 1) := by
  unfold allowance
  linarith [mul_le_mul_of_nonneg_left (eps_growth n d s) (Nat.cast_nonneg n)]

lemma allowance_le {n d s : ℕ} (lg : 200 ≤ Real.log n) (hn : 0 < n) (hs : 1 ≤ last n d)
    (ht : s ≤ last n d) : allowance n d s ≤ 1 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have a : 600 * (n : ℝ) * eps n d s ≤ 1 := by
    unfold eps
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _),
      ← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) n0.ne']
    have c : Real.log 600 ≤ 10 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have e := pow_two_exp 10
      norm_num at e
      linarith
    linarith [(gap_bounds hn hs ht).1]
  unfold allowance
  linarith

lemma eps_est (hn : 1 ≤ n) (ht : allowance n d t ≤ 1) :
    (1 + eps n d t) ^ n ≤ 1 + 2 * n * eps n d t := by
  let x := eps n d t
  have x0 : 0 < x := Real.exp_pos _
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have y : (n : ℝ) * x ≤ 1 / 2 := by
    unfold allowance at ht
    change 1 / 2 + 300 * n * x ≤ 1 at ht
    linarith
  calc _ ≤ Real.exp x ^ n :=
        pow_le_pow_left₀ (by unfold eps; positivity) (by linarith [Real.add_one_le_exp x]) _
    _ = Real.exp (n * x) := (Real.exp_natCast_mul _ _).symm
    _ ≤ 1 / (1 - n * x) := Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
    _ ≤ _ := by
      change _ ≤ 1 + 2 * n * x
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ n * x by positivity) (show 0 ≤ 1 - 2 * (n * x) by linarith)]

lemma smallPower_le (n : ℕ) : smallPower n ≤ n := by
  have a : (smallPower n : ℝ) ≤ 0.17 * n := Nat.floor_le (by positivity)
  exact Nat.cast_le.1 (a.trans (mul_le_of_le_one_left (by positivity) (by norm_num)))

lemma smallPower_lower (hn : 1000 ≤ n) : 0.169 * n ≤ (smallPower n : ℝ) := by
  have c : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  unfold smallPower
  linarith [Nat.lt_floor_add_one (0.17 * (n : ℝ))]

lemma level_est (hn : 1000 ≤ n) (hs : 1 ≤ last n d) (ht : t ≤ last n d) :
    level n d t ≤ 1 ∧ level n d t ^ smallPower n ≤ Real.exp (-(0.51 * n * Real.log n)) := by
  have h := (gap_bounds (by omega : 0 < n) hs ht).1
  have lg := Real.log_natCast_nonneg n
  have g : 0 ≤ gap n d t := by linarith
  unfold level
  refine ⟨Real.exp_le_one_iff.2 (by linarith), ?_⟩
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.2
  have m := mul_le_mul (smallPower_lower hn) h (by positivity) (Nat.cast_nonneg _)
  linarith [mul_nonneg (Nat.cast_nonneg n) lg]

end MarginPoly

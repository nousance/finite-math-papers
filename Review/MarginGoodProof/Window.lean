module

public import Review.MarginGoodProof.Net
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

/-! # The number of ones in a block

A Chernoff bound, and the size of the atoms in the central window. -/

noncomputable section
namespace MarginGood
open Finset MarginCost
open scoped Real Classical

variable {J : Type} [Fintype J]

/-- The number of ones of a column. -/
def ones (c : J → Bool) : ℝ := ∑ i, if c i then (1 : ℝ) else 0

lemma ones_nonneg (c : J → Bool) : 0 ≤ ones c := sum_nonneg fun i _ => by split_ifs <;> norm_num

lemma ones_le (c : J → Bool) : ones c ≤ Fintype.card J := by
  unfold ones
  calc _ ≤ ∑ _i : J, (1 : ℝ) := sum_le_sum fun i _ => by split_ifs <;> norm_num
    _ = _ := by simp

lemma bt_log {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (c : J → Bool) :
    bt p c = Real.exp (ones c * Real.log p + (Fintype.card J - ones c) * Real.log (1 - p)) := by
  have q := sub_pos.2 hp1
  have e : ones c * Real.log p + (Fintype.card J - ones c) * Real.log (1 - p) =
      ∑ i, (if c i then Real.log p else Real.log (1 - p)) := by
    have h : (Fintype.card J : ℝ) = ∑ _i : J, (1 : ℝ) := by simp
    unfold ones
    rw [h, ← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [e, Real.exp_sum]
  unfold bt
  apply prod_congr rfl
  intro i _
  split_ifs
  · rw [Real.exp_log hp]
  · rw [Real.exp_log q]

lemma entropy_eq (p : ℝ) : Real.binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

/-- Atoms in the window around the mean. -/
lemma atom_window {η p d : ℝ} (hη : 0 < η) (hp : η ≤ p) (hp1 : p ≤ 1 - η) (hd : 0 ≤ d) (c : J → Bool)
    (h : |ones c - p * Fintype.card J| ≤ d) :
    bt p c ≤ Real.exp (-(Fintype.card J * Real.binEntropy p) + d * Real.log (1 / η)) := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  rw [bt_log p0 (by linarith)]
  apply Real.exp_le_exp.2
  rw [entropy_eq, one_div, Real.log_inv]
  have l1 : Real.log η ≤ Real.log p := Real.log_le_log hη hp
  have l2 : Real.log η ≤ Real.log (1 - p) := Real.log_le_log hη (by linarith)
  have l3 : Real.log p ≤ 0 := Real.log_nonpos p0.le (by linarith)
  have l4 : Real.log (1 - p) ≤ 0 := Real.log_nonpos q0.le (by linarith)
  have key : (ones c - p * Fintype.card J) * (Real.log p - Real.log (1 - p)) ≤ d * -Real.log η := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have : |Real.log p - Real.log (1 - p)| ≤ -Real.log η := by rw [abs_le]; constructor <;> linarith
    gcongr
  linarith

lemma bt_max {η p : ℝ} (hp : η ≤ p) (hp1 : p ≤ 1 - η) (hη : 0 < η) (c : J → Bool) :
    bt p c ≤ Real.exp (-(η * Fintype.card J)) := by
  have h1 : bt p c ≤ (1 - η) ^ Fintype.card J := by
    unfold bt
    calc _ ≤ ∏ _i : J, (1 - η) := prod_le_prod₀ (fun i _ => by split_ifs <;> linarith)
          fun i _ => by split_ifs <;> linarith
      _ = _ := by simp
  refine h1.trans ?_
  have h2 := Real.add_one_le_exp (-η)
  calc _ ≤ Real.exp (-η) ^ Fintype.card J := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

lemma one_bit {p l : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : |l| ≤ 1) :
    p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (-(l * p)) ≤ Real.exp (l ^ 2) := by
  have a1 : |l * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hp1)]
    nlinarith [abs_nonneg l]
  have a2 : |-(l * p)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_nonneg hp]
    nlinarith [abs_nonneg l]
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le a1)).2
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le a2)).2
  have h3 := Real.add_one_le_exp (l ^ 2)
  have h4 : p * Real.exp (l * (1 - p)) ≤ p * (1 + l * (1 - p) + (l * (1 - p)) ^ 2) := by gcongr; linarith
  have h5 : (1 - p) * Real.exp (-(l * p)) ≤ (1 - p) * (1 + -(l * p) + (-(l * p)) ^ 2) := by
    have := sub_nonneg.2 hp1; gcongr; linarith
  have h6 : p * (1 + l * (1 - p) + (l * (1 - p)) ^ 2) + (1 - p) * (1 + -(l * p) + (-(l * p)) ^ 2) ≤ l ^ 2 + 1 := by
    have : p * (1 - p) ≤ 1 := by nlinarith
    have : p * (1 - p) * l ^ 2 ≤ 1 * l ^ 2 := by gcongr
    linarith
  linarith

lemma mgf_bound {p l : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : |l| ≤ 1) :
    ∑ c : J → Bool, bt p c * Real.exp (l * (ones c - p * Fintype.card J)) ≤
      Real.exp (l ^ 2 * Fintype.card J) := by
  have e : ∑ c : J → Bool, bt p c * Real.exp (l * (ones c - p * Fintype.card J)) =
      ∏ _i : J, (p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (-(l * p))) := by
    have := (Finset.prod_univ_sum (fun _ : J => (univ : Finset Bool))
      (fun _ b => (if b then p * Real.exp (l * (1 - p)) else (1 - p) * Real.exp (-(l * p)))))
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fintype.piFinset_univ] at this
    rw [this]
    apply sum_congr rfl
    intro c _
    have e1 : l * (ones c - p * Fintype.card J) = ∑ i, (if c i then l * (1 - p) else -(l * p)) := by
      have h : (Fintype.card J : ℝ) = ∑ _i : J, (1 : ℝ) := by simp
      unfold ones
      rw [h, mul_sum, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro i _
      split_ifs <;> ring
    rw [e1, Real.exp_sum, bt, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [e, prod_const, card_univ]
  calc _ ≤ Real.exp (l ^ 2) ^ Fintype.card J := by
        have := sub_nonneg.2 hp1
        exact pow_le_pow_left₀ (by positivity) (one_bit hp hp1 hl) _
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Hoeffding's inequality with a worse constant. -/
theorem window_tail {p d : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 ≤ d) (hJ : 0 < Fintype.card J)
    (hdJ : d ≤ 2 * (Fintype.card J : ℝ)) :
    ms p (fun c : J → Bool => |ones c - p * Fintype.card J| ≤ d) ≤
      2 * Real.exp (-(d ^ 2 / (4 * Fintype.card J))) := by
  set n : ℝ := (Fintype.card J : ℝ) with hn
  have n0 : 0 < n := by rw [hn]; exact_mod_cast hJ
  set l := d / (2 * n) with hl
  have l0 : 0 ≤ l := by positivity
  have l1 : l ≤ 1 := by rw [hl, div_le_one (by positivity)]; exact hdJ
  have m1 := mgf_bound (J := J) (l := l) hp hp1 (by rw [abs_of_nonneg l0]; exact l1)
  have m2 := mgf_bound (J := J) (l := -l) hp hp1 (by rw [abs_neg, abs_of_nonneg l0]; exact l1)
  rw [← hn] at m1 m2
  have key : ms p (fun c : J → Bool => |ones c - p * n| ≤ d) * Real.exp (l * d) ≤
      ∑ c : J → Bool, bt p c * Real.exp (l * (ones c - p * n)) +
      ∑ c : J → Bool, bt p c * Real.exp (-l * (ones c - p * n)) := by
    unfold ms
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro c _
    have b0 := bt_nonneg hp hp1 c
    split_ifs with h
    · rw [zero_mul]; positivity
    · push Not at h
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ b0
      rcases lt_abs.1 h with h | h
      · have : Real.exp (l * d) ≤ Real.exp (l * (ones c - p * n)) := by gcongr
        have := Real.exp_pos (-l * (ones c - p * n)); linarith
      · have : Real.exp (l * d) ≤ Real.exp (-l * (ones c - p * n)) := by
          apply Real.exp_le_exp.2; nlinarith
        have := Real.exp_pos (l * (ones c - p * n)); linarith
  have k2 : ms p (fun c : J → Bool => |ones c - p * n| ≤ d) * Real.exp (l * d) ≤ 2 * Real.exp (l ^ 2 * n) := by
    rw [neg_sq] at m2; linarith
  have e1 : -(d ^ 2 / (4 * n)) = l ^ 2 * n - l * d := by rw [hl]; field_simp; ring
  rw [e1, Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  exact k2

lemma entropy_lower {η p : ℝ} (hη : 0 < η) (hp : η ≤ p) (hp1 : p ≤ 1 - η) : η ≤ Real.binEntropy p := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have v := variance_lower hη hp hp1
  have h1 := Real.log_le_sub_one_of_pos p0
  have h2 := Real.log_le_sub_one_of_pos q0
  rw [entropy_eq]
  have h3 : p * (1 - p) ≤ p * -Real.log p := by gcongr; linarith
  have h4 : (1 - p) * p ≤ (1 - p) * -Real.log (1 - p) := by gcongr; linarith
  linarith

lemma entropy_le_one (p : ℝ) : Real.binEntropy p ≤ 1 := by
  refine Real.binEntropy_le_log_two.trans ?_
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith

end MarginGood

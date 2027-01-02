module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # The series C and its growth -/

namespace BallsCross
open Real Finset

noncomputable def c (k : ℕ) : ℝ := (1 - (1 / 2) ^ (k + 1)) * (1 / (k + 1) - 1 / (k + 2))

lemma c_eq (k : ℕ) : c k = (1 - (1 / 2) ^ (k + 1)) / ((k + 1) * (k + 2)) := by
  unfold c; field_simp; ring

lemma c_nonneg (k : ℕ) : 0 ≤ c k := by
  rw [c_eq]
  have : ((1 : ℝ) / 2) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact div_nonneg (by linarith) (by positivity)

lemma c_le (k : ℕ) : c k ≤ 1 / ((k + 1) * (k + 2)) := by
  rw [c_eq]
  have : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  gcongr
  linarith

lemma c_mul_le (k : ℕ) : (k + 1) * c (k + 1) ≤ 1 / 6 := by
  have h := c_le (k + 1)
  have h2 : ((k : ℝ) + 1) * c (k + 1) ≤ (k + 1) * (1 / (((k + 1 : ℕ) + 1) * ((k + 1 : ℕ) + 2))) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  refine h2.trans ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  push_cast
  rcases k with _ | k
  · norm_num
  · push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma summ {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) : Summable fun k => c k * w ^ k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (c_nonneg k) (by positivity)) (fun k => ?_)
    (summable_geometric_of_lt_one h0 h1)
  have : c k ≤ 1 := (c_le k).trans (by
    rw [div_le_one (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  exact mul_le_of_le_one_left (by positivity) this

noncomputable def C (w : ℝ) : ℝ := ∑' k, c k * w ^ k

lemma log_series {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun k : ℕ => (1 / (k + 1) - 1 / (k + 2)) * x ^ (k + 2)) ((1 - x) * log (1 - x) + x) := by
  have h := hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg h0])
  have a := h.mul_left x
  have b := (hasSum_nat_add_iff' 1).mpr h
  convert a.sub b using 1
  · funext k; push_cast; field_simp; ring
  · simp; ring

lemma S_eq {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    (1 - w) * log (1 - w) - (2 - w) * log (1 - w / 2) = w ^ 2 * C w := by
  have a := log_series h0 h1
  have b := (log_series (x := w / 2) (by linarith) (by linarith)).mul_left 2
  have d := (summ h0 h1).hasSum.mul_left (w ^ 2)
  have e := a.sub b
  have : (fun k : ℕ => (1 / (k + 1) - 1 / (k + 2)) * w ^ (k + 2) -
      2 * ((1 / (k + 1) - 1 / (k + 2)) * (w / 2) ^ (k + 2))) = fun k => w ^ 2 * (c k * w ^ k) := by
    funext k; unfold c; rw [div_pow, div_pow]; field_simp; ring
  rw [this] at e
  have := e.unique d
  unfold C
  linarith

lemma C_ge {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) : 1 / 4 ≤ C w := by
  have := (summ h0 h1).sum_le_tsum {0} (fun k _ => mul_nonneg (c_nonneg k) (by positivity))
  refine le_trans (le_of_eq ?_) this
  simp [c]; norm_num

lemma C_mono {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) (h1 : b < 1) : C a ≤ C b :=
  (summ h0 (h.trans_lt h1)).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h k) (c_nonneg k))
    (summ (h0.trans h) h1)

lemma pow_diff {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) (h1 : b ≤ 1 / 4) (k : ℕ) :
    b ^ (k + 1) - a ^ (k + 1) ≤ (k + 1) * (1 / 4) ^ k * (b - a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : b ^ (k + 1 + 1) - a ^ (k + 1 + 1) =
        b * (b ^ (k + 1) - a ^ (k + 1)) + a ^ (k + 1) * (b - a) := by ring
    rw [e]
    have i1 : b * (b ^ (k + 1) - a ^ (k + 1)) ≤ 1 / 4 * ((k + 1) * (1 / 4) ^ k * (b - a)) :=
      mul_le_mul h1 ih (sub_nonneg.mpr (pow_le_pow_left₀ h0 h _)) (by norm_num)
    have i2 : a ^ (k + 1) * (b - a) ≤ (1 / 4) ^ (k + 1) * (b - a) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (h.trans h1) _) (by linarith)
    refine (add_le_add i1 i2).trans (le_of_eq ?_)
    push_cast; ring

lemma C_lip {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) (h1 : b ≤ 1 / 4) :
    C b - C a ≤ 2 / 9 * (b - a) := by
  have sa := summ h0 (h.trans_lt (by linarith))
  have sb := summ (h0.trans h) (by linarith : b < 1)
  have ea := (hasSum_nat_add_iff' 1).mpr sa.hasSum
  have eb := (hasSum_nat_add_iff' 1).mpr sb.hasSum
  have g := ((hasSum_geometric_of_lt_one (r := (1 : ℝ) / 4) (by norm_num) (by norm_num)).mul_left
    (1 / 6)).mul_right (b - a)
  have := hasSum_le (fun k => ?_) (eb.sub ea) g
  · simp only [sum_range_one, pow_zero] at this
    unfold C
    norm_num at this ⊢
    linarith
  · have h2 := mul_le_mul_of_nonneg_left (pow_diff h0 h h1 k) (c_nonneg (k + 1))
    have h3 := mul_le_mul_of_nonneg_right (c_mul_le k)
      (mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) ^ k) (sub_nonneg.mpr h))
    beta_reduce
    linarith

lemma C_lower {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) (N : ℕ) : ∑ k ∈ range N, c k * w ^ k ≤ C w :=
  (summ h0 h1).sum_le_tsum _ (fun k _ => mul_nonneg (c_nonneg k) (by positivity))

lemma C_upper {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) (N : ℕ) :
    C w ≤ ∑ k ∈ range N, c k * w ^ k + w ^ N / ((N + 1) * (N + 2)) / (1 - w) := by
  have e := (hasSum_nat_add_iff' N).mpr (summ h0 h1).hasSum
  have g := (hasSum_geometric_of_lt_one h0 h1).mul_left (w ^ N / ((N + 1) * (N + 2)))
  have := hasSum_le (fun k => ?_) e g
  · unfold C
    rw [div_eq_mul_inv _ (1 - w)]
    linarith
  · have : c (k + N) ≤ 1 / ((N + 1) * (N + 2)) := by
      refine (c_le _).trans ?_
      push_cast
      have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      gcongr <;> linarith
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ w ^ (k + N))
    refine this.trans (le_of_eq ?_)
    rw [pow_add]; ring

end BallsCross

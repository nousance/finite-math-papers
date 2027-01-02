module

public import Review.DiagonalLogProof.Cubic

@[expose] public section

/-! # The determinant through the squared singular values -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset DiagonalExpansion
open scoped Classical

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {A r : ℝ}

/-- The squared singular values with everything we need about them. -/
theorem spectrum (r0 : 0 < r) (r1 : r < 1)
    (op : ∀ x : Fin n → ℝ, ∑ i, (∑ j, T i j * x j) ^ 2 ≤ r ^ 2 * ∑ j, x j ^ 2) :
    ∃ μ : Fin n → ℝ, (∀ l, 0 ≤ μ l ∧ μ l ≤ r ^ 2) ∧ (∀ j, ((T.transpose * T) ^ j).trace = ∑ l, μ l ^ j) ∧
      0 < Gf T 1 ∧ Real.log (Gf T 1) = -(1 / 2) * ∑ l, Real.log (1 - μ l) ∧
      deriv (deriv (Gf T)) 1 = Gf T 1 * ((∑ l, μ l / (1 - μ l)) ^ 2 + ∑ l, μ l * (1 + μ l) / (1 - μ l) ^ 2) := by
  obtain ⟨v, μ, μ0, v1, v2, tv⟩ := svd T
  have μr : ∀ l, μ l ≤ r ^ 2 := by
    intro t
    have h := op (v t)
    have a2 : ∑ j, v t j ^ 2 = 1 := by
      have := v1 t t; rw [if_pos rfl] at this; rw [← this]; exact sum_congr rfl fun i _ => sq _
    have a1 : ∑ i, (∑ j, T i j * v t j) ^ 2 = μ t := by
      calc _ = ∑ j, v t j * ∑ i, T i j * ∑ k, T i k * v t k := by
            simp only [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [sq, sum_mul_sum]
            exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
        _ = μ t * ∑ j, v t j ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [tv]; ring
        _ = _ := by rw [a2, mul_one]
    rwa [a1, a2, mul_one] at h
  have hμ := fun l => And.intro (μ0 l) (μr l)
  have q1 : 1 < (1 + r) / (2 * r) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have qr : (1 + r) / (2 * r) * r < 1 := by
    have : (1 + r) / (2 * r) * r = (1 + r) / 2 := by field_simp
    rw [this]; linarith
  obtain ⟨f0, f1, f2⟩ := curve (f := Gf T) r0.le hμ q1 qr (fun z => by rw [Gf, det_eq v1 tv])
  refine ⟨μ, hμ, fun j => trace_pow v2 v1 tv j, f0, ?_, f2⟩
  have hp : ∀ l, 0 < 1 - μ l := fun l => by have := μr l; nlinarith
  have h := congrArg Real.log f1
  rw [Real.log_mul (by positivity) (prod_pos fun l _ => hp l).ne', Real.log_pow, Real.log_prod fun l _ => (hp l).ne', Real.log_one] at h
  push_cast at h; linarith

theorem t4_eq : t4 T = 2 * ((T.transpose * T) ^ 2).trace := by
  have h1 : t4 T = (blk T ^ (2 * 2)).trace := by
    rw [pow_mul, sq (blk T ^ 2), Matrix.trace, t4]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun b _ => ?_
    have : (blk T ^ 2).transpose = blk T ^ 2 := by rw [Matrix.transpose_pow, symT]
    rw [sq]; congr 1
    exact (congrFun (congrFun this a) b).symm
  rw [h1, blk_sq, Matrix.trace_fromBlocks, trace_other T (by norm_num)]; ring

/-- Scalar bounds for one squared singular value. -/
theorem scalar {x q : ℝ} (x0 : 0 ≤ x) (xq : x ≤ q) (q1 : q < 1) :
    (x ≤ x / (1 - x) ∧ x / (1 - x) ≤ x + 1 / (1 - q) * x ^ 2) ∧
    (x ≤ x * (1 + x) / (1 - x) ^ 2 ∧ x * (1 + x) / (1 - x) ^ 2 ≤ x + 3 * (1 / (1 - q)) ^ 2 * x ^ 2) := by
  have p : 0 < 1 - x := by linarith
  have p' : 0 < 1 - q := by linarith
  have h : 1 / (1 - x) ≤ 1 / (1 - q) := one_div_le_one_div_of_le p' (by linarith)
  have h0 : 0 < 1 / (1 - x) := by positivity
  have e1 : x / (1 - x) = x + 1 / (1 - x) * x ^ 2 := by field_simp; ring
  have e2 : x * (1 + x) / (1 - x) ^ 2 = x + (3 - x) * (1 / (1 - x)) ^ 2 * x ^ 2 := by field_simp; ring
  have e3 : 0 ≤ (3 - x) * (1 / (1 - x)) ^ 2 * x ^ 2 := by have : 0 ≤ 3 - x := by linarith
                                                          positivity
  refine ⟨⟨by rw [e1]; have : 0 ≤ 1 / (1 - x) * x ^ 2 := by positivity
              linarith, by rw [e1]; gcongr⟩, by rw [e2]; linarith, ?_⟩
  rw [e2]; gcongr; linarith

/-- -log(1-x) = x + x^2/2 + a remainder between 0 and x^3/(1-q). -/
theorem log_series {x q : ℝ} (x0 : 0 ≤ x) (xq : x ≤ q) (q1 : q < 1) :
    x + x ^ 2 / 2 ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x + x ^ 2 / 2 + 1 / (1 - q) * x ^ 3 := by
  have x1 : |x| < 1 := by rw [abs_of_nonneg x0]; linarith
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one x1
  have p : 0 < 1 - x := by linarith
  have p' : 0 < 1 - q := by linarith
  constructor
  · have := hs.summable.sum_le_tsum (range 2) (fun k _ => by positivity)
    rw [hs.tsum_eq] at this
    simp only [sum_range_succ, sum_range_zero] at this
    norm_num at this; linarith
  · have h := Real.abs_log_sub_add_sum_range_le x1 2
    rw [abs_of_nonneg x0] at h
    have := (abs_le.mp h).1
    simp only [sum_range_succ, sum_range_zero] at this
    norm_num at this
    have h2 : x ^ 3 / (1 - x) ≤ 1 / (1 - q) * x ^ 3 := by
      rw [div_eq_mul_one_div, mul_comm]; gcongr
    linarith

end DiagonalLog

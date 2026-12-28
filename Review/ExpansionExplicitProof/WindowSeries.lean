module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The marked factor, the crossings and the two rates -/

noncomputable section
namespace FiniteMath.Boundary.Explicit

open Real

/-- Weight of an ordinary block of size l. -/
def block (x z : ℝ) (l : ℕ) : ℝ := 2^(l-1) * x^l * z^(l-1) / l.factorial

/-- The exponential series without its first two terms. -/
theorem exp_tail (w : ℝ) :
    HasSum (fun l : ℕ => w^(l+2) / (l+2).factorial) (exp w - 1 - w) := by
  have h : HasSum (fun l : ℕ => w^l / l.factorial) (exp w) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have h' := (hasSum_nat_add_iff' 2).mpr h
  simpa [Finset.sum_range_succ, sub_sub] using h'

theorem block_sum (x z : ℝ) (hz : z ≠ 0) :
    HasSum (fun l => block x z (l+2)) ((exp (2*z*x) - 1 - 2*z*x) / (2*z)) := by
  convert (exp_tail (2*z*x)).div_const (2*z) using 1
  funext l
  have hf : ((l+2).factorial : ℝ) ≠ 0 := by positivity
  rw [block, show l+2-1 = l+1 from rfl]
  field_simp
  ring

/-- The common value of the two marked sums, before the factors x and 1/z. -/
private theorem double_tail (w : ℝ) :
    HasSum (fun l : ℕ => (2*w)^(l+2) / (l+2).factorial / 2 - w^(l+2) / (l+2).factorial)
      ((exp w - 1)^2 / 2) := by
  have h := ((exp_tail (2*w)).div_const 2).sub (exp_tail w)
  convert h using 1
  rw [show 2*w = w+w by ring, exp_add]
  ring

private theorem four_pow (z x : ℝ) (l : ℕ) :
    (2*(2*z*x))^(l+2) = 2^(l+2) * (2^(l+2) * (z*x)^(l+2)) := by
  rw [mul_pow, mul_assoc 2 z x, mul_pow 2 (z*x)]

theorem block_marked (x z : ℝ) :
    ∃ s t : ℝ, HasSum (fun l => block x z (l+3) * ((l+3) * (2^(l+1) - 1))) s ∧
      HasSum (fun l => block x z (l+2) * (2^(l+2) - 2)) t ∧
      s + block x z 2 * t = x*(1+x)/2 * (exp (2*z*x) - 1)^2 := by
  have h := double_tail (2*z*x)
  refine ⟨x * ((exp (2*z*x) - 1)^2 / 2), (exp (2*z*x) - 1)^2 / 2 / z, ?_, ?_, ?_⟩
  · convert h.mul_left x using 1
    funext l
    have hf : ((l+2).factorial : ℝ) ≠ 0 := by positivity
    rw [four_pow, block, show l+3-1 = l+2 from rfl, Nat.factorial_succ (l+2)]
    push_cast
    have h₃ : (l:ℝ)+2+1 ≠ 0 := by positivity
    field_simp
    ring
  · by_cases hz : z = 0
    · subst z
      simp [block]
    · convert h.div_const z using 1
      funext l
      have hf : ((l+2).factorial : ℝ) ≠ 0 := by positivity
      rw [four_pow, block, show l+2-1 = l+1 from rfl]
      field_simp
      ring
  · by_cases hz : z = 0
    · subst z
      simp [block]
    · rw [block]
      norm_num
      field_simp

theorem monomials_cross {x : ℝ} (hx : 0 < x) :
    (4*x^4 = 6*x^5 ↔ x = 2/3) ∧ (6*x^5 = 2*x^6 ↔ x = 3) ∧
    (x < 2/3 → 6*x^5 < 4*x^4 ∧ 2*x^6 < 4*x^4) ∧
    (2/3 < x → x < 3 → 4*x^4 < 6*x^5 ∧ 2*x^6 < 6*x^5) ∧
    (3 < x → 4*x^4 < 2*x^6 ∧ 6*x^5 < 2*x^6) := by
  have h₄ : 0 < x^4 := by positivity
  have e₁ : 4*x^4 - 6*x^5 = x^4 * (4-6*x) := by ring
  have e₂ : 6*x^5 - 2*x^6 = x^4 * (x*(6-2*x)) := by ring
  have e₃ : 4*x^4 - 2*x^6 = x^4 * (4-2*x^2) := by ring
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h h' => ?_,
    fun h => ?_⟩
  · rw [← sub_eq_zero, e₁, mul_eq_zero] at h
    linarith [h.resolve_left h₄.ne']
  · rw [← sub_eq_zero, e₁, h]; norm_num
  · rw [← sub_eq_zero, e₂, mul_eq_zero, mul_eq_zero] at h
    linarith [(h.resolve_left h₄.ne').resolve_left hx.ne']
  · rw [← sub_eq_zero, e₂, h]; norm_num
  · constructor
    · rw [← sub_pos, e₁]; exact mul_pos h₄ (by linarith)
    · rw [← sub_pos, e₃]; exact mul_pos h₄ (by nlinarith)
  · constructor
    · rw [← sub_neg, e₁]; exact mul_neg_of_pos_of_neg h₄ (by linarith)
    · rw [← sub_pos, e₂]; exact mul_pos h₄ (mul_pos hx (by linarith))
  · constructor
    · rw [← sub_neg, e₃]; exact mul_neg_of_pos_of_neg h₄ (by nlinarith)
    · rw [← sub_neg, e₂]
      exact mul_neg_of_pos_of_neg h₄ (mul_neg_of_pos_of_neg hx (by linarith))

/-- Balancing two exponentials in the mean number of zeros. -/
theorem balance {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    let r := 1/(1+a)
    (∀ l : ℝ, min (exp l / n) (exp (-(a*l))) ≤ (n:ℝ)^(-(a*r))) ∧
      exp (r * log n) / n = (n:ℝ)^(-(a*r)) ∧ exp (-(a*(r * log n))) = (n:ℝ)^(-(a*r)) := by
  intro r
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : r - 1 = -(a*r) := by unfold r; field_simp; ring
  have h₁ (l : ℝ) : exp l / n = exp (l - log n) := by rw [exp_sub, exp_log hn']
  have h₂ : (n:ℝ)^(-(a*r)) = exp (-(a*(r * log n))) := by
    rw [rpow_def_of_pos hn']
    congr 1
    ring
  have h₃ : r * log n - log n = -(a*(r * log n)) := by
    rw [← sub_one_mul, hr]
    ring
  refine ⟨fun l => ?_, by rw [h₁, h₂, h₃], h₂.symm⟩
  rw [h₁, h₂]
  rcases le_total l (r * log n) with h | h
  · refine (min_le_left _ _).trans (exp_le_exp.mpr ?_)
    linarith
  · refine (min_le_right _ _).trans (exp_le_exp.mpr (neg_le_neg ?_))
    exact mul_le_mul_of_nonneg_left h ha.le

end FiniteMath.Boundary.Explicit
end

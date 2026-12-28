module

public import Review.ExpansionMainProof.SpanAll
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Two theorems of Xie on random sign vectors

The statements of Theorems 3 and 7 of arXiv:2609.29756v2 as consequences of the expansion.
Here `r` vectors are drawn independently and uniformly from `{-1,1}^n`. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionKnown

open Filter Finset
open scoped Classical

variable {r n : ℕ}

/-- The sign vectors given by a Boolean array, one in each row. -/
def vectors (x : Fin r → Fin n → Bool) (i : Fin r) : Fin n → ℝ := fun j => if x i j then 1 else -1

/-- The probability of `E` for `r` independent uniform vectors of `{-1,1}^n`. -/
def pr (r n : ℕ) (E : (Fin r → Fin n → ℝ) → Prop) : ℝ :=
  ((univ.filter fun x : Fin r → Fin n → Bool => E (vectors x)).card : ℝ) / 2^(r*n)

/-- The vectors are linearly independent and their span meets the cube `{-1,1}^n` in exactly the
vectors and their negatives. -/
def Exact (v : Fin r → Fin n → ℝ) : Prop :=
  LinearIndependent ℝ v ∧
    {z : Fin n → ℝ | z ∈ Submodule.span ℝ (Set.range v) ∧ ∀ j, z j = 1 ∨ z j = -1} =
      {z | ∃ i, z = v i ∨ z = -v i}

/-- Theorem 3 of Xie with an exponential error. One rate and one threshold in `n` serve all `r`. -/
theorem span_exact :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ n-1 →
      1 - Real.exp (-(c*n)) ≤ pr r n Exact := by
  exact Boundary.Known.span_bound

#print axioms span_exact

/-- The form in Xie's paper: Theorem 3 at `A = 99` and Remark 4 for every fixed exponent. -/
theorem span_inverse_power (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ n-1 →
      1 - C * (n:ℝ)^(-A) ≤ pr r n Exact := by
  obtain ⟨c, hc, h⟩ := span_exact
  have hl := (isLittleO_exp_neg_mul_rpow_atTop hc (-A)).comp_tendsto tendsto_natCast_atTop_atTop
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [h, hl.bound zero_lt_one] with n hn hb r h1 hr
  refine le_trans ?_ (hn r h1 hr)
  simp only [Function.comp_apply, one_mul, Real.norm_eq_abs, Real.abs_exp] at hb
  rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), neg_mul] at hb
  linarith

#print axioms span_inverse_power

/-- Theorem 7 of Xie, with constants that depend on neither `r` nor `n`. -/
theorem linear_dependence :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n-1 →
      |pr r n (fun v => ¬ LinearIndependent ℝ v) - 2 * (r.choose 2 : ℝ) * (1/2)^n| ≤
        C * ((1/2)^n * Real.exp (-(c*n))) := by
  exact Boundary.Known.dependence_all

#print axioms linear_dependence

end FiniteMath.Verification.ExpansionKnown
end

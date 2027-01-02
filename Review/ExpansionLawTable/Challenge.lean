module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# The table of bit laws

The table "Choice of bit law" of The second term in the singularity probability of a random sign
matrix, and the numerical claims after it.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionLawTable

/-- The number z for a bit law of mean p, with b = 0.499. -/
def exponent (p : ℝ) : ℝ := -(2 * Real.log (1 - 2*p)) / 0.499

/-- The entropy H(p). -/
def entropy (p : ℝ) : ℝ := -(p * Real.log p) - (1-p) * Real.log (1-p)

/-- The logarithm of the gain G on the applicable line of the lemma on the ball. -/
def logGain (z : ℝ) : ℝ := if z ≤ 1/4 then Real.log 2 else (1-z)/3 * Real.log 2

/-- One line of the table: the range [lo, hi] of α, the mean p, and the bounds of the last
three columns. -/
def Line (lo hi p z H g : ℝ) : Prop :=
  0 < exponent p ∧ exponent p < z ∧ H < entropy p ∧ ∀ α, lo ≤ α → α ≤ hi → g < α + logGain (exponent p)

theorem table :
    Line 0 0.132 0.030 0.249 0.134 0.693 ∧ Line 0.132 0.148 0.035 0.291 0.151 0.295 ∧
    Line 0.148 0.164 0.040 0.335 0.167 0.301 ∧ Line 0.164 0.194 0.050 0.423 0.198 0.297 ∧
    Line 0.194 0.223 0.060 0.513 0.226 0.306 ∧ Line 0.223 0.248 0.070 0.605 0.253 0.314 ∧
    Line 0.248 0.274 0.080 0.699 0.278 0.317 ∧ Line 0.274 0.290 0.090 0.796 0.302 0.321 := by
  sorry

/-- The ranges cover all α up to C = log(4/3) + 10⁻¹¹. -/
theorem range_end : Real.log (4/3) + 1/10^11 < 0.290 := by
  sorry

/-- The correction for the conditioning. -/
theorem correction (p : ℝ) (h : 0.03 ≤ p) (h' : p ≤ 0.09) :
    1/10^4 * |Real.log ((1-p)/p)| < 0.0004 := by
  sorry

/-- The factor lost in the congruence bound. -/
theorem factor : Real.exp 0.293 < 0.999 * Real.exp 0.295 := by
  sorry

end FiniteMath.Verification.ExpansionLawTable
end

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.WalkDisplacementProof.DisplacementLift

@[expose] public section

/-! # The scalar displacement inequalities in Paper 3, Appendix B

Both families use the full closed interval for t. In the biased family the parameter
b ranges from the lower endpoint through 10/13. The integral inequality is separate.
-/

noncomputable section
namespace FiniteMath.Verification.WalkDisplacement
open Real

/-- The polynomial used for fair bits. -/
def fairR (c t : ℝ) : ℝ :=
  1 + 2*t/3 + t^2/2 + (5-31*c)*t^3/10 + (23*c-9)*t^4/10

/-- The lower endpoint of the biased family. -/
def bias (y : ℝ) : ℝ := 4*y/(1+3*y)

def biasedR (y t : ℝ) : ℝ := 1 + 2*t/3 + bias y*t^2/2

/-- Normalized derivative of the change of variables. -/
def J (c : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 + c * ((1-2*t)*R t + 2*t*(1-t)*deriv R t)) / (1+c)

/-- Logarithmic ratio less the displacement penalty. -/
def D (c b lam : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  let s := 1+c
  let G := 2*s^2 - b*t
  log ((1-b*t/(2*s^2))/(1-lam*t)^(b/(2*lam))) -
    b*c*t*(1-t)/(2*(s+1))*(R t + 2*s/G)^2

def scalarBound (c b lam m : ℝ) (R : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < J c R t ∧ J c R t ≤ 1 ∧
  0 ≤ D c b lam R t + log (J c R t) / m ∧
  (D c b lam R t + log (J c R t) / m = 0 ↔ t = 0)

/-- Fair bits, including c = 0. -/
theorem fair_scalar {c t : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    scalarBound c 1 (10/13) (1+3*c*(13+3*c)/8) (fairR c) t := by
  exact FiniteMath.WalkDisplacement.fair_scalar hc hc' ht ht'

/-- Biased bits at the lower endpoint b = λ. -/
theorem biased_scalar {y t : ℝ} (hy : 0 < y) (hy' : 2*y ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    scalarBound (y^2) (bias y) (bias y) (3/2+3*y^2) (biasedR y) t := by
  exact FiniteMath.WalkDisplacement.biased_scalar hy hy' ht ht'

/-- Hold the polynomial fixed while increasing the bias, including b = ρ. -/
theorem biased_scalar_lift {y b t : ℝ} (hy : 0 < y) (hy' : y ≤ 5/11)
    (hrb : bias y ≤ b) (hb : b ≤ 10/13) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    scalarBound (y^2) b b (3/2+3*y^2) (biasedR y) t := by
  exact FiniteMath.WalkDisplacement.biased_scalar_lift hy hy' hrb hb ht ht'

end FiniteMath.Verification.WalkDisplacement
end

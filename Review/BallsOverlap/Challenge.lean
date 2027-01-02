module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! # The covariance of two overlapping scores

Companion to Paper 8, Rank distance in regular binary matrices, the two inequalities for the
covariance rho_l of the Gaussian variables of two sets of h lines with l common lines. The formula
for rho_l as a covariance is in the folder BallsNormal. -/

noncomputable section
namespace FiniteMath.Verification.BallsOverlap
open Finset
open scoped Classical

/-- The mean of F(B) for B binomial with parameters h and p. -/
def mean (h : ℕ) (p : ℝ) (F : ℕ → ℝ) : ℝ := ∑ t ∈ range (h + 1), (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) * F t

/-- The slope beta = Cov(f(B), B) / (h p (1 - p)). -/
def slope (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  mean h p (fun t => (f t - mean h p f) * (t - h * p)) / (h * (p * (1 - p)))

/-- The distance tau of f from the affine functions, see `tau_least` in the folder BallsNormal. -/
def tau (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (mean h p fun t => (f t - mean h p f - slope h p f * (t - h * p)) ^ 2)

/-- The normalized residual g, as a function of the number t of ones. -/
def residual (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  (f t - mean h p f - slope h p f * (t - h * p)) / tau h p f

/-- The standardized bit (b - p) / sqrt(p (1 - p)). -/
def bit (p : ℝ) (b : Prop) : ℝ := if b then Real.sqrt ((1 - p) / p) else -Real.sqrt (p / (1 - p))

/-- The coefficient q_j of a product of j standardized bits in the expansion of g: the mean of g
times the product of the first j bits, for h independent bits. Words are given by their supports. -/
def coefficient (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ x : Finset (Fin h), (∏ i, if i ∈ x then p else 1 - p) * residual h p f #x *
    ∏ i with i.val < j, bit p (i ∈ x)

/-- f is not affine on 0, ..., h. -/
def Nonaffine (h : ℕ) (f : ℕ → ℝ) : Prop := ¬ ∃ a b : ℝ, ∀ t ≤ h, f t = a + b * t

/-- The covariance rho_l = sum over 2 ≤ j ≤ l of binom(l, j) q_j^2. -/
def rho (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (l : ℕ) : ℝ := ∑ j ∈ Icc 2 l, (l.choose j : ℝ) * coefficient h p f j ^ 2

/-- rho_l is at most l (l - 1) / (h (h - 1)). -/
theorem overlap {h : ℕ} {p : ℝ} {f : ℕ → ℝ} (p0 : 0 < p) (p1 : p < 1) (hf : Nonaffine h f) {l : ℕ} (hl : l ≤ h) :
    rho h p f l ≤ (l * (l - 1) : ℝ) / (h * (h - 1)) := by
  sorry

/-- For 1 ≤ l < h, 2 rho_l / (1 + rho_l) ≤ (l - 1) / (h - 1) < l / h. -/
theorem strict {h : ℕ} {p : ℝ} {f : ℕ → ℝ} (p0 : 0 < p) (p1 : p < 1) (hf : Nonaffine h f) {l : ℕ} (l1 : 1 ≤ l) (hl : l < h) :
    2 * rho h p f l / (1 + rho h p f l) ≤ (l - 1 : ℝ) / (h - 1) ∧ (l - 1 : ℝ) / (h - 1) < (l : ℝ) / h := by
  sorry

end FiniteMath.Verification.BallsOverlap

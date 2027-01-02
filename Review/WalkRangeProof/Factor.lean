module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The factors and their scalar conditions

A column contributes a quadratic polynomial in the squared sine t of its angle. We state
the scalar inequality used along a path of such factors and the one used to bound an
entry of the projection.
-/

noncomputable section
namespace LazyWalk.Range

/-- The factor of one column. -/
def fac (a b t : ℝ) : ℝ := 1 - a * t / 2 - b * t ^ 2

/-- The numerator of the displacement. -/
def num (a κ t : ℝ) : ℝ := a + (2 * a / 3 - a ^ 2 / 2) * t + κ * t ^ 2

/-- The scalar inequality for a column with projection entry l. -/
def Slack (a l b b' κ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    4 * l * (a * fac a b t ^ 2 - (1 - 2 * t) * num a κ t * fac a b t -
      2 * t * (1 - t) * ((2 * a / 3 - a ^ 2 / 2 + 2 * κ * t) * fac a b t +
        num a κ t * (a / 2 + 2 * b * t))) +
      t * (1 - t) * (num a κ t + a + 4 * b * t) ^ 2 ≤
    4 * a * (a * t + 2 * a * b' * t ^ 2) * fac a b t

/-- The factor at the upper end of every path. -/
def top (t : ℝ) : ℝ := fac 1 (1 / 8) t

lemma top_eq (t : ℝ) : top t = 1 - t / 2 - t ^ 2 / 8 := by
  unfold top fac; ring

lemma top_lower {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) : 3 / 8 ≤ top t := by
  rw [top_eq]; nlinarith

lemma top_pos {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) : 0 < top t := by
  linarith [top_lower h h']

lemma top_le_one {t : ℝ} (h : 0 ≤ t) : top t ≤ 1 := by
  rw [top_eq]; nlinarith

/-- Derivative of the logarithmic slope of the upper factor, up to sign. -/
def bend (t : ℝ) : ℝ :=
  ((1 - 2 * t) * (1 + t / 2) + t * (1 - t)) / top t + t * (1 - t) * (1 + t / 2) ^ 2 / top t ^ 2

private lemma bend_poly {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (3/160)*t^4 + (-13/80)*t^3 + (15/8)*t^2 + (-6/5)*t + (1/5) := by
  rcases le_total t (1/3) with h | h
  · have h2 : 0 ≤ 1/3 - t := by linarith
    have he : (3/160)*t^4 + (-13/80)*t^3 + (15/8)*t^2 + (-6/5)*t + (1/5) =
        (81/5)*(1/3 - t)^4 + (162/5)*t^1*(1/3 - t)^3 + (135/8)*t^2*(1/3 - t)^2 + (69/80)*t^3*(1/3 - t)^1 + (33/160)*t^4 := by ring
    rw [he]; positivity
  · rcases le_total t (2/5) with h' | h'
    · have h1 : 0 ≤ t - 1/3 := by linarith
      have h2 : 0 ≤ 2/5 - t := by linarith
      have he : (3/160)*t^4 + (-13/80)*t^3 + (15/8)*t^2 + (-6/5)*t + (1/5) =
        (4125/32)*(2/5 - t)^4 + (8175/16)*(t - 1/3)^1*(2/5 - t)^3 + (2295/2)*(t - 1/3)^2*(2/5 - t)^2 + (5103/4)*(t - 1/3)^3*(2/5 - t)^1 + (5103/10)*(t - 1/3)^4 := by ring
      rw [he]; positivity
    · have h1 : 0 ≤ t - 2/5 := by linarith
      have h2 : 0 ≤ 1 - t := by linarith
      have he : (3/160)*t^4 + (-13/80)*t^3 + (15/8)*t^2 + (-6/5)*t + (1/5) =
        (7/90)*(1 - t)^4 + (49/36)*(t - 2/5)^1*(1 - t)^3 + (25/3)*(t - 2/5)^2*(1 - t)^2 + (1825/144)*(t - 2/5)^3*(1 - t)^1 + (1625/288)*(t - 2/5)^4 := by ring
      rw [he]; positivity

lemma bend_le {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) : bend t ≤ 6 / 5 := by
  have hp := top_pos h h'
  have hs : 0 ≤ 1 - t := by linarith
  unfold bend
  rw [div_add_div _ _ hp.ne' (pow_pos hp 2).ne', div_le_iff₀ (by positivity)]
  have hq := bend_poly h h'
  have he : 6 / 5 * (top t * top t ^ 2) - (((1 - 2 * t) * (1 + t / 2) + t * (1 - t)) * top t ^ 2 +
      top t * (t * (1 - t) * (1 + t / 2) ^ 2)) =
      top t * ((3/160)*t^4 + (-13/80)*t^3 + (15/8)*t^2 + (-6/5)*t + (1/5)) := by
    rw [top_eq]; ring
  linarith [mul_nonneg hp.le hq]

/-- The numerical condition behind the bound. It is checked for two choices of the
cubic with coefficients g and of the multiplier m. -/
def CapCert (a L m : ℝ) (g : Fin 4 → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    0 ≤ ((4 - a) * (a * (2 * ((1 - 2 * t) * (g 0 + g 1 * t + g 2 * t ^ 2 + g 3 * t ^ 3) +
        2 * t * (1 - t) * (g 1 + 2 * g 2 * t + 3 * g 3 * t ^ 2)) - 6 / 5 / L) -
        t * (1 - t) * (g 0 + g 1 * t + g 2 * t ^ 2 + g 3 * t ^ 3) ^ 2) - 4 * m) * top t +
      m * (4 - a)

end LazyWalk.Range

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # Varying row intersections in a wide rectangle: the chi-square density

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Section 5.2, the reverse bound in "Choosing the event": the
density of the chi-square law with D₀ = m (m - 3) / 2 degrees of freedom at y is comparable to √D₀ e^(-I(y)) / y, and the interval
from x = D₀ + u to x + x / √D₀, u = m √l + l with l = m or l = m^3, lies below D₀ + 2u for large m and has I(y) = O(l)
throughout. All constants are absolute. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalWideDensity
open Finset MeasureTheory

/-- D₀ = m (m - 3) / 2. -/
def D₀ (m : ℕ) : ℝ := m * (m - 3) / 2

/-- u = m √l + l. -/
def u (m l : ℕ) : ℝ := m * √l + l

/-- The chi-square Chernoff exponent I(y) = (y - D₀ - D₀ log(y / D₀)) / 2. -/
def exponent (m : ℕ) (y : ℝ) : ℝ := (y - D₀ m - D₀ m * Real.log (y / D₀ m)) / 2

/-- The mean of ψ(|g|^2) for a standard Gaussian vector g with k entries, that is, of ψ under the chi-square law with k degrees
of freedom. -/
def chiSquareMean (k : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  (√(2 * Real.pi) ^ k)⁻¹ * ∫ g : Fin k → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g i ^ 2)

/-- The chi-square density with k degrees of freedom at y > 0. -/
def density (k : ℕ) (y : ℝ) : ℝ := y ^ ((k : ℝ) / 2 - 1) * Real.exp (-(y / 2)) / (2 ^ ((k : ℝ) / 2) * Real.Gamma (k / 2))

/-- It is the density of the law of |g|^2. -/
theorem density_law {k : ℕ} (hk : 1 ≤ k) (ψ : ℝ → ℝ) :
    chiSquareMean k ψ = ∫ y in Set.Ioi (0 : ℝ), density k y * ψ y := by
  sorry

/-- The density at y is comparable to √D₀ e^(-I(y)) / y. The paper needs this for y ≥ x; it holds for all y > 0. -/
theorem comparable : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (m : ℕ) (y : ℝ), 4 ≤ m → 0 < y →
    c * (√(D₀ m) * Real.exp (-exponent m y) / y) ≤ density (m * (m - 3) / 2) y ∧
    density (m * (m - 3) / 2) y ≤ C * (√(D₀ m) * Real.exp (-exponent m y) / y) := by
  sorry

/-- For large m the interval from x = D₀ + u to x + x / √D₀ lies below D₀ + 2u, and I(y) = O(l) on it. -/
theorem interval : ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m l : ℕ, m₀ ≤ m → (l = m ∨ l = m ^ 3) →
    (D₀ m + u m l) + (D₀ m + u m l) / √(D₀ m) ≤ D₀ m + 2 * u m l ∧
    ∀ y : ℝ, D₀ m + u m l ≤ y → y ≤ (D₀ m + u m l) + (D₀ m + u m l) / √(D₀ m) → exponent m y ≤ C * l := by
  sorry

end FiniteMath.Verification.DiagonalWideDensity

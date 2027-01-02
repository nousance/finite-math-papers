module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # Varying row intersections in a wide rectangle: choosing the event

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Section 5.2, from "Choosing the event" to its end. The tables
have m rows, m even, density one half, and a width n that is a multiple of N = binom(m, m/2). H is uniform among the tables with n/2
ones in every row and m/2 ones in every column. For l = m or l = m^3 put u = m √l + l; the event F says that the statistic
8 (Y - Y₀) / (γ n) of display (chisq) lies in [u, 2u]. For each m the width n is chosen so large that n ≥ m^6 and that pr(F) is
within a factor two of its limit as n grows with m fixed. All constants c, C below are absolute, and m₀ says how large m has to be.
The Hanson-Wright inequality, a cited theorem, is an explicit hypothesis where display (signed) is used. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalWideRare
open Finset MeasureTheory Filter Topology
open scoped Classical Matrix.Norms.L2Operator

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- W = H - δJ. -/
def W {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (if H i j then 1 else 0) - density n d

/-- The probability of E for a uniform regular table. -/
def pr (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{H : Fin m → Fin n → Bool | Regular d e H ∧ E H} : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The conditional expectation of X given E. -/
def mean (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) (X : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, X H) / #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H}

/-- The event Z: ones in the positions (i, π i), one per row in distinct columns. -/
def Prescribed {m n : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) : Prop := ∀ i, H i (π i) = true

/-- M(F) = pr(F | Z) / pr(F). -/
def M {m n : ℕ} (d e : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F

/-- Y = tr (W W^t)^2. -/
def Y {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := ((W d H * (W d H).transpose) ^ 2).trace

/-- Y_0, with s = δ(1 - δ) and s_0 = 1 - 2s. -/
def Y₀ (m n d : ℕ) : ℝ :=
  let s := density n d * (1 - density n d)
  let s₀ := 1 - 2 * s
  ((m : ℝ) ^ 2 * n ^ 2 * s ^ 2 + m ^ 2 * n * s * (m * s - s₀)) / (m - 1)

/-- γ = m (m - 2) / ((m - 1) (m - 3)). -/
def γ (m : ℕ) : ℝ := m * (m - 2) / ((m - 1) * (m - 3))

/-- D₀ = m (m - 3) / 2. -/
def D₀ (m : ℕ) : ℝ := m * (m - 3) / 2

/-- u = m √l + l. -/
def u (m l : ℕ) : ℝ := m * √l + l

/-- The statistic on the left of display (chisq), at density one half. -/
def statistic (m n : ℕ) (H : Fin m → Fin n → Bool) : ℝ := 8 * (Y (n / 2) H - Y₀ m n (n / 2)) / (γ m * n)

/-- The event F: the statistic lies in [u, 2u]. -/
def F (m l n : ℕ) (H : Fin m → Fin n → Bool) : Prop := u m l ≤ statistic m n H ∧ statistic m n H ≤ 2 * u m l

/-- The probability of F. -/
def prF (m l n : ℕ) : ℝ := pr m n (n / 2) (m / 2) (F m l n)

/-- L = -log pr(F). -/
def L (m l n : ℕ) : ℝ := -Real.log (prF m l n)

/-- The mean of ψ(|g|^2) for a standard Gaussian vector g with k entries, that is, of ψ under the chi-square law with k degrees
of freedom. -/
def chiSquareMean (k : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  (√(2 * Real.pi) ^ k)⁻¹ * ∫ g : Fin k → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g i ^ 2)

/-- The limiting probability: a variable χ² with D₀ degrees of freedom has χ² - D₀ in [u, 2u]. -/
def limitPr (m l : ℕ) : ℝ :=
  chiSquareMean (m * (m - 3) / 2) fun t => if u m l ≤ t - D₀ m ∧ t - D₀ m ≤ 2 * u m l then 1 else 0

/-- The chi-square Chernoff exponent I(x) = (x - D₀ - D₀ log(x / D₀)) / 2. -/
def exponent (m : ℕ) (x : ℝ) : ℝ := (x - D₀ m - D₀ m * Real.log (x / D₀ m)) / 2

/-- The choice of n: a multiple of N = binom(m, m/2), at least m^6, for which pr(F) is within a factor two of its limiting value. -/
def Chosen (m l n : ℕ) : Prop :=
  m.choose (m / 2) ∣ n ∧ m ^ 6 ≤ n ∧ 1 / 2 * limitPr m l ≤ prF m l n ∧ prF m l n ≤ 2 * limitPr m l

/-- The sign of a bit. -/
def sign (b : Bool) : ℝ := if b = true then 1 else -1

/-- The Hanson-Wright inequality for independent fair signs ε (Rudelson and Vershynin 2013, Theorem 1.1): with an absolute
constant c > 0, |ε^t B ε - tr B| > t has probability at most 2 exp(-c min(t^2 / |B|_F^2, t / |B|_op)). -/
def HansonWrightStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ), 0 ≤ t →
  (#{ε : Fin N → Bool | t < |∑ i, ∑ j, sign (ε i) * B i j * sign (ε j) - ∑ i, B i i|} : ℝ) / 2 ^ N ≤
    2 * Real.exp (-c * min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖))

/-- For fixed m and l the probability of F tends to its limiting value as n grows through the multiples of N. -/
theorem limit_value {m l : ℕ} (hm : Even m) (h4 : 4 ≤ m) (hl : l = m ∨ l = m ^ 3) :
    Tendsto (fun k : ℕ => prF m l (m.choose (m / 2) * k)) atTop (𝓝 (limitPr m l)) := by
  sorry

/-- "Choose n sufficiently large": for each large m, every sufficiently large multiple n of N is a possible choice. -/
theorem choice : ∃ m₀ : ℕ, ∀ m l : ℕ, m₀ ≤ m → Even m → (l = m ∨ l = m ^ 3) →
    ∀ᶠ k : ℕ in atTop, Chosen m l (m.choose (m / 2) * k) := by
  sorry

/-- The Chernoff exponent at x = D₀ + u: I(x) = Θ(u^2 / (D₀ + u)) = Θ(l), and pr(χ² ≥ x) ≤ exp(-I(x)). -/
theorem chernoff : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m l : ℕ, 4 ≤ m → (l = m ∨ l = m ^ 3) →
    c * (u m l ^ 2 / (D₀ m + u m l)) ≤ exponent m (D₀ m + u m l) ∧ exponent m (D₀ m + u m l) ≤ C * (u m l ^ 2 / (D₀ m + u m l)) ∧
    c * l ≤ exponent m (D₀ m + u m l) ∧ exponent m (D₀ m + u m l) ≤ C * l ∧
    chiSquareMean (m * (m - 3) / 2) (fun t => if D₀ m + u m l ≤ t then 1 else 0) ≤ Real.exp (-exponent m (D₀ m + u m l)) := by
  sorry

/-- The limiting probability is exp(-Θ(l)). -/
theorem limiting_probability : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ m l : ℕ, m₀ ≤ m → Even m → (l = m ∨ l = m ^ 3) →
    Real.exp (-(C * l)) ≤ limitPr m l ∧ limitPr m l ≤ Real.exp (-(c * l)) := by
  sorry

/-- Hence L = Θ(l). -/
theorem rarity : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ m l n : ℕ, m₀ ≤ m → Even m → (l = m ∨ l = m ^ 3) → Chosen m l n →
    0 < prF m l n ∧ c * l ≤ L m l n ∧ L m l n ≤ C * l := by
  sorry

/-- The last display: M(F) - 1 = (4 / n^4) E[Y - Y₀ | F] + O(m/n^3 + L^3/n^6) = Θ(u / n^3), wherever the diagonal is placed. -/
theorem change (hw : HansonWrightStatement) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ m l n : ℕ, m₀ ≤ m → Even m →
    (l = m ∨ l = m ^ 3) → Chosen m l n → ∀ π : Fin m ↪ Fin n,
      |M (n / 2) (m / 2) π (F m l n) - 1 -
        4 / n ^ 4 * mean m n (n / 2) (m / 2) (F m l n) fun H => Y (n / 2) H - Y₀ m n (n / 2)| ≤
          C * (m / n ^ 3 + L m l n ^ 3 / n ^ 6) ∧
      c * (u m l / n ^ 3) ≤ M (n / 2) (m / 2) π (F m l n) - 1 ∧ M (n / 2) (m / 2) π (F m l n) - 1 ≤ C * (u m l / n ^ 3) := by
  sorry

/-- At l = m the first term m √(1+L) / n^3 of display (transfer) dominates the other two, L/n^3 and L^2/n^4, and M(F) - 1 is
positive and of its order. -/
theorem first_dominates (hw : HansonWrightStatement) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ,
    ∀ m n : ℕ, m₀ ≤ m → Even m → Chosen m m n →
      L m m n / n ^ 3 + L m m n ^ 2 / n ^ 4 ≤ ε * (m * √(1 + L m m n) / n ^ 3) ∧ ∀ π : Fin m ↪ Fin n,
      c * (m * √(1 + L m m n) / n ^ 3) ≤ M (n / 2) (m / 2) π (F m m n) - 1 ∧
      M (n / 2) (m / 2) π (F m m n) - 1 ≤ C * (m * √(1 + L m m n) / n ^ 3) := by
  sorry

/-- At l = m^3 the second term L / n^3 of display (transfer) dominates the other two, m √(1+L) / n^3 and L^2/n^4, and M(F) - 1 is
positive and of its order. -/
theorem second_dominates (hw : HansonWrightStatement) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ,
    ∀ m n : ℕ, m₀ ≤ m → Even m → Chosen m (m ^ 3) n →
      m * √(1 + L m (m ^ 3) n) / n ^ 3 + L m (m ^ 3) n ^ 2 / n ^ 4 ≤ ε * (L m (m ^ 3) n / n ^ 3) ∧ ∀ π : Fin m ↪ Fin n,
      c * (L m (m ^ 3) n / n ^ 3) ≤ M (n / 2) (m / 2) π (F m (m ^ 3) n) - 1 ∧
      M (n / 2) (m / 2) π (F m (m ^ 3) n) - 1 ≤ C * (L m (m ^ 3) n / n ^ 3) := by
  sorry

end FiniteMath.Verification.DiagonalWideRare

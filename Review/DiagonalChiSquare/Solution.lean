module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Review.DiagonalWideProof.Answer

@[expose] public section

/-! # Varying row intersections in a wide rectangle: the chi-square limit

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Section 5.2, display (chisq). The tables have m rows, m even
and at least 4 and fixed, density one half, and a width n that grows through the multiples of N = binom(m, m/2). H is uniform among
the tables with n/2 ones in every row and m/2 ones in every column. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalChiSquare
open Finset MeasureTheory Filter Topology
open scoped Classical

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- W = H - δJ. -/
def W {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (if H i j then 1 else 0) - density n d

/-- The conditional expectation of X given E. -/
def mean (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) (X : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, X H) / #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H}

/-- Y = tr (W W^t)^2. -/
def Y {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := ((W d H * (W d H).transpose) ^ 2).trace

/-- Y_0, with s = δ(1 - δ) and s_0 = 1 - 2s. -/
def Y₀ (m n d : ℕ) : ℝ :=
  let s := density n d * (1 - density n d)
  let s₀ := 1 - 2 * s
  ((m : ℝ) ^ 2 * n ^ 2 * s ^ 2 + m ^ 2 * n * s * (m * s - s₀)) / (m - 1)

/-- γ = m (m - 2) / ((m - 1) (m - 3)). -/
def γ (m : ℕ) : ℝ := m * (m - 2) / ((m - 1) * (m - 3))

/-- The sign x_i of an entry of 2H - J. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- |U|^2 = sum_(i < j) U_ij^2, U = n^(-1/2) sum over the columns x of X(x), X(x)_ij = x_i x_j + 1/(m - 1). -/
def normU {m n : ℕ} (H : Fin m → Fin n → Bool) : ℝ :=
  ∑ i, ∑ j with i < j, (1 / √n * ∑ l, (sgn (H i l) * sgn (H j l) + 1 / ((m : ℝ) - 1))) ^ 2

/-- The mean of ψ(|g|^2) for a standard Gaussian vector g with k entries, that is, of ψ under the chi-square law with k degrees
of freedom. -/
def chiSquareMean (k : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  (√(2 * Real.pi) ^ k)⁻¹ * ∫ g : Fin k → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g i ^ 2)

/-- The equation in display (chisq), for every regular table of density one half, with D₀ = m (m - 3) / 2. -/
theorem identity {m n d : ℕ} (hm : Even m) (h4 : 4 ≤ m) (hn : 1 ≤ n) (hd : 2 * d = n) (H : Fin m → Fin n → Bool)
    (hH : Regular d (m / 2) H) :
    8 * (Y d H - Y₀ m n d) / (γ m * n) = normU H / γ m - m * (m - 3) / 2 := by
  exact _root_.DiagonalWide.identity' hm h4 hn hd H hH

/-- The limit in display (chisq): for fixed m and n = N k, k tending to infinity, 8 (Y - Y₀) / (γ n) converges in law to
χ² - D₀, χ² with D₀ = m (m - 3) / 2 degrees of freedom. Convergence in law: the means of all bounded continuous functions. -/
theorem limit_law {m : ℕ} (hm : Even m) (h4 : 4 ≤ m) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hb : ∃ M, ∀ t, |ψ t| ≤ M) :
    Tendsto (fun k : ℕ => mean m (m.choose (m / 2) * k) (m.choose (m / 2) * k / 2) (m / 2) (fun _ => True)
      fun H => ψ (8 * (Y (m.choose (m / 2) * k / 2) H - Y₀ m (m.choose (m / 2) * k) (m.choose (m / 2) * k / 2)) /
        (γ m * ((m.choose (m / 2) * k : ℕ) : ℝ)))) atTop
      (𝓝 (chiSquareMean (m * (m - 3) / 2) fun t => ψ (t - m * (m - 3) / 2))) := by
  exact _root_.DiagonalWide.limit_law hm h4 hψ hb

end FiniteMath.Verification.DiagonalChiSquare

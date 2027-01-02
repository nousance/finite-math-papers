module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # The size of a typical rank ball

Companion to Paper 8, Rank distance in regular binary matrices, the corollary on the mass of one
filling family. A table has n rows, n columns and exactly d ones on every line, and is chosen
uniformly, with p = d/n between eta and 1 - eta. The ball of radius r around X consists of the
tables whose difference from X has real rank at most r. An index is a set of h = r + 1 rows or of
h columns. Its fiber consists of the tables that agree with X off these lines, and its score is the
sum over the n positions of log binom(h, number of ones on the index). The first theorem is the
sharp size of one fiber that the corollary rests on. -/

noncomputable section
namespace FiniteMath.Verification.BallsTypical
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- All line sums are d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def tables (n d : ℕ) : Finset (Table n) := univ.filter fun X => Regular X d

/-- The probability of an event for a uniform table. -/
def pr (n d : ℕ) (E : Table n → Prop) : ℝ := (#{X ∈ tables n d | E X} : ℝ) / #(tables n d)

/-- The mean of F(B) for B binomial with parameters h and p. -/
def mean (h : ℕ) (p : ℝ) (F : ℕ → ℝ) : ℝ := ∑ t ∈ range (h + 1), (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) * F t

/-- The slope beta = Cov(f(B), B) / (h p (1 - p)). -/
def slope (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  mean h p (fun t => (f t - mean h p f) * (t - h * p)) / (h * (p * (1 - p)))

/-- The distance tau of f from the affine functions, see `tau_least` in the folder BallsNormal. -/
def tau (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (mean h p fun t => (f t - mean h p f - slope h p f * (t - h * p)) ^ 2)

/-- The entry at line i and position j. An index is a pair of a side and a set of lines, and the
side `true` means rows, the side `false` columns. -/
def entry {n : ℕ} (X : Table n) (side : Bool) (i j : Fin n) : Bool := if side then X i j else X j i

/-- The number of ones at position j on the lines of the index I. -/
def ones {n : ℕ} (X : Table n) (I : Bool × Finset (Fin n)) (j : Fin n) : ℕ := #{i ∈ I.2 | entry X I.1 i j = true}

/-- The indices: all sets of h rows and all sets of h columns. -/
def indices (n h : ℕ) : Finset (Bool × Finset (Fin n)) := univ ×ˢ powersetCard h univ

/-- The size F of the fiber at the index I: the tables that agree with X off the lines of I. -/
def fiber {n : ℕ} (d : ℕ) (X : Table n) (I : Bool × Finset (Fin n)) : ℕ :=
  #{Y ∈ tables n d | ∀ i, i ∉ I.2 → ∀ j, entry Y I.1 i j = entry X I.1 i j}

/-- The function f(t) = log binom(h, t). -/
def f (h t : ℕ) : ℝ := Real.log (h.choose t)

/-- The score S of the index I. -/
def score (h : ℕ) {n : ℕ} (X : Table n) (I : Bool × Finset (Fin n)) : ℝ := ∑ j, f h (ones X I j)

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- The number of tables in the ball of radius r around X, including X. -/
def ball {n : ℕ} (r d : ℕ) (X : Table n) : ℕ := #{Y ∈ tables n d | (difference Y X).rank ≤ r}

/-- The size of the largest fiber. -/
def largestFiber {n : ℕ} (r d : ℕ) (X : Table n) : ℕ := (indices n (r + 1)).sup (fiber d X)

/-- The centering b = sqrt(2 log N) - (log log N + log(4 pi)) / (2 sqrt(2 log N)). -/
def center (N : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log N) - (Real.log (Real.log N) + Real.log (4 * Real.pi)) / (2 * Real.sqrt (2 * Real.log N))

/-- The scale a_n = tau sqrt(n) / b, for N = 2 binom(n, r + 1) indices. -/
def spread (r n d : ℕ) : ℝ := tau (r + 1) (d / n) (f (r + 1)) * Real.sqrt n / center (2 * n.choose (r + 1))

/-- The factor C_n = sqrt(r + 1) / (2 pi n p (1 - p))^(r/2). -/
def factor (r n d : ℕ) : ℝ :=
  Real.sqrt (r + 1) / (2 * Real.pi * n * ((d : ℝ) / n * (1 - d / n))) ^ ((r : ℝ) / 2)

/-- The number V = sum of t_j (h - t_j) / (h (h - 1)) with h = r + 1, for the numbers t_j of ones on
the index. -/
def V (r : ℕ) {n : ℕ} (X : Table n) (I : Bool × Finset (Fin n)) : ℝ :=
  ∑ j, (ones X I j : ℝ) * ((r + 1 : ℕ) - ones X I j) / ((r + 1 : ℕ) * ((r + 1 : ℕ) - 1))

/-- The sharp size of a fiber, F = e^S sqrt(h) / (2 pi V)^(r/2) (1 + O(1/n)), whenever at least a
fixed positive fraction rho of the numbers t_j equal one. -/
theorem sharp_fiber {r : ℕ} (hr : 1 ≤ r) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, ∀ (n d : ℕ) (X : Table n) (I : Bool × Finset (Fin n)), 0 < n → Regular X d → #I.2 = r + 1 →
      ρ * n ≤ #{j | ones X I j = 1} →
        |fiber d X I / (Real.exp (score (r + 1) X I) * (Real.sqrt (r + 1) / (2 * Real.pi * V r X I) ^ ((r : ℝ) / 2))) - 1| ≤ K / n := by
  sorry

/-- With probability tending to one, the same unique index K maximizes score and size, and the ball
has size (1 + o(1)) C_n e^S for the largest score S = S_K. -/
theorem winner {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      1 - ε < pr n d (fun X => ∃ K ∈ indices n (r + 1),
        (∀ I ∈ indices n (r + 1), I ≠ K → score (r + 1) X I < score (r + 1) X K ∧ fiber d X I < fiber d X K) ∧
          |ball r d X / (factor r n d * Real.exp (score (r + 1) X K)) - 1| ≤ ε) := by
  sorry

/-- The share of the largest fiber F: the variable (1/a_n) log(F / (ball - F)) converges in law to a
standard exponential variable. When the ball is the largest fiber the variable is infinite. -/
theorem share {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {y : ℝ} (hy : 0 ≤ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      |pr n d (fun X => ball r d X = largestFiber r d X ∨
        y < Real.log (largestFiber r d X / (ball r d X - largestFiber r d X)) / spread r n d) - Real.exp (-y)| < ε := by
  sorry

/-- The logarithm of the size of the ball, centered at n mu + tau sqrt(n) b + log C_n and divided by
a_n, converges in law to the Gumbel law. -/
theorem size {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      |pr n d (fun X => (Real.log (ball r d X) - (n * mean (r + 1) (d / n) (f (r + 1)) +
          tau (r + 1) (d / n) (f (r + 1)) * Real.sqrt n * center (2 * n.choose (r + 1)) + Real.log (factor r n d))) /
        spread r n d ≤ x) - Real.exp (-Real.exp (-x))| < ε := by
  sorry

end FiniteMath.Verification.BallsTypical

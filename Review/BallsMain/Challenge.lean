module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # The two leading scales of rank balls and rank separation

Companion to Paper 8, Rank distance in regular binary matrices, the main theorem. A table has n
rows, n columns and exactly d ones on every line, with p = d/n between eta and 1 - eta. Fix r >= 1
and put h = r + 1, L = sqrt(n log n), f(t) = log binom(h, t). The mean of f(B) for B binomial with
parameters h and p is mu, and tau is the distance of f from the affine functions in the square mean
under the law of B. The ball of radius r around a table X consists of the tables whose difference
from X has real rank at most r. For a uniform table X its size is exp(n mu + tau sqrt(2h) L + o(L))
in probability. The largest fraction alpha_r of tables one can keep so that every two distinct
members have difference rank greater than r is exp(-(n mu + tau sqrt(2h-1) L + o(L))). -/

noncomputable section
namespace FiniteMath.Verification.BallsMain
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

/-- The distance tau of f from the affine functions, see `tau_least`. -/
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

/-- Every two distinct members of K have difference rank greater than r. -/
def Separated {n : ℕ} (r : ℕ) (K : Finset (Table n)) : Prop :=
  ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → r < (difference Y X).rank

/-- The largest fraction alpha_r of the tables in a set whose distinct members have difference rank
greater than r. -/
def alpha (r n d : ℕ) : ℝ :=
  ((((tables n d).powerset.filter (Separated r)).sup card : ℕ) : ℝ) / #(tables n d)

/-- For f(t) = log binom(h, t) with h = r + 1 the number tau is positive, and tau^2 is the minimum of
E (f(B) - a - b B)^2 over a and b. -/
theorem tau_least {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    0 < tau (r + 1) p (f (r + 1)) ∧
      IsLeast {v : ℝ | ∃ a b : ℝ, v = mean (r + 1) p fun t => (f (r + 1) t - a - b * t) ^ 2} (tau (r + 1) p (f (r + 1)) ^ 2) := by
  sorry

/-- The first estimate. With probability tending to one, log of the size of the ball is n mu + tau sqrt(2h) L + o(L), for
h = r + 1 and L = sqrt(n log n), uniformly in the degree. -/
theorem first_scale {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      1 - ε < pr n d (fun X => |Real.log (ball r d X) - (n * mean (r + 1) (d / n) (f (r + 1)) +
        tau (r + 1) (d / n) (f (r + 1)) * Real.sqrt (2 * (r + 1 : ℕ)) * Real.sqrt (n * Real.log n))| ≤ ε * Real.sqrt (n * Real.log n)) := by
  sorry

/-- The second estimate: -log alpha_r is n mu + tau sqrt(2h - 1) L + o(L), uniformly in the degree. The
fraction is positive, so the logarithm has its usual meaning. -/
theorem second_scale {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → 0 < alpha r n d ∧
      |-Real.log (alpha r n d) - (n * mean (r + 1) (d / n) (f (r + 1)) +
        tau (r + 1) (d / n) (f (r + 1)) * Real.sqrt (2 * (r + 1 : ℕ) - 1) * Real.sqrt (n * Real.log n))| ≤ ε * Real.sqrt (n * Real.log n) := by
  sorry

/-- The largest fraction of the ball obtainable by refilling one set of r + 1 rows or r + 1 columns
converges to one in probability. -/
theorem covered {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      1 - ε < pr n d (fun X => |(largestFiber r d X : ℝ) / ball r d X - 1| ≤ ε) := by
  sorry

end FiniteMath.Verification.BallsMain

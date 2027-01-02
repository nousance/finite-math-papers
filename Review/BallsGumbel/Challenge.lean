module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Sort

@[expose] public section

/-! # The two largest scores in a random table with constant line sums

Companion to Paper 8, Rank distance in regular binary matrices, the theorem on the Gumbel limit of
the largest score and the exponential limit of the gap. A table has n rows, n columns and exactly d
ones on every line, and is chosen uniformly, with p = d/n between eta and 1 - eta. An index is a set
of h rows or of h columns. Its normalized score W sums over the n positions the residual g(number of
ones on the index) of a fixed function f that is not affine on 0, ..., h. The number of indices is
N = m binom(n, h), with m = 1 for one side and m = 2 for both sides. -/

noncomputable section
namespace FiniteMath.Verification.BallsGumbel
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

/-- The normalized residual g, as a function of the number t of ones. -/
def residual (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  (f t - mean h p f - slope h p f * (t - h * p)) / tau h p f

/-- The entry at line i and position j. An index is a pair of a side and a set of lines, and the
side `true` means rows, the side `false` columns. -/
def entry {n : ℕ} (X : Table n) (side : Bool) (i j : Fin n) : Bool := if side then X i j else X j i

/-- The number of ones at position j on the lines of the index I. -/
def ones {n : ℕ} (X : Table n) (I : Bool × Finset (Fin n)) (j : Fin n) : ℕ := #{i ∈ I.2 | entry X I.1 i j = true}

/-- The normalized score W of the index I. -/
def score {n : ℕ} (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Bool × Finset (Fin n)) : ℝ :=
  ∑ j, residual h p f (ones X I j)

/-- f is not affine on 0, ..., h. -/
def Nonaffine (h : ℕ) (f : ℕ → ℝ) : Prop := ¬ ∃ a b : ℝ, ∀ t ≤ h, f t = a + b * t

/-- The indices: sets of h lines on the given sides. For one side m = 1, for both sides m = 2. -/
def indices (sides : Finset Bool) (n h : ℕ) : Finset (Bool × Finset (Fin n)) := sides ×ˢ powersetCard h univ

/-- The centering b = sqrt(2 log N) - (log log N + log(4 pi)) / (2 sqrt(2 log N)). -/
def center (N : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log N) - (Real.log (Real.log N) + Real.log (4 * Real.pi)) / (2 * Real.sqrt (2 * Real.log N))

/-- The rescaled score Z = b (W / sqrt(n) - b), for N the number of indices. -/
def rescaled {n : ℕ} (sides : Finset Bool) (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Bool × Finset (Fin n)) : ℝ :=
  center #(indices sides n h) * (score h p f X I / Real.sqrt n - center #(indices sides n h))

/-- The values Z over all indices in decreasing order, with ties repeated; `largest ... 0` is the
largest value and `largest ... 1` the second largest. (The default 0 beyond the end of the list plays
no role for large n.) -/
def largest {n : ℕ} (sides : Finset Bool) (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (j : ℕ) : ℝ :=
  (((indices sides n h).val.map (rescaled sides h p f X)).sort (· ≥ ·)).getD j 0

/-- For fixed nonaffine f, the largest rescaled score has the Gumbel law in the limit, and the gap of
the two largest ones the exponential law, uniformly in the degree. The set of sides may be the rows
alone, the columns alone, or both. -/
theorem gumbel {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) {sides : Finset Bool} (hs : sides.Nonempty)
    (x : ℝ) {y : ℝ} (hy : 0 ≤ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      |pr n d (fun X => largest sides h (d / n) f X 0 ≤ x) - Real.exp (-Real.exp (-x))| < ε ∧
      |pr n d (fun X => y < largest sides h (d / n) f X 0 - largest sides h (d / n) f X 1) - Real.exp (-y)| < ε := by
  sorry

end FiniteMath.Verification.BallsGumbel

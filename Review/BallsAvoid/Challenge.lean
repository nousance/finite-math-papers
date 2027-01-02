module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! # How rare is a small maximum?

Companion to Paper 8, Rank distance in regular binary matrices, the theorem on the probability that
all scores are low. A table has n rows, n columns and exactly d ones on every line, and is chosen
uniformly, with p = d/n between eta and 1 - eta. An index is a set of h rows or of h columns. Its
normalized score W sums over the n positions the residual g(number of ones on the index) of a fixed
function f that is not affine on 0, ..., h. The threshold is T(x) = sqrt(n) (u_0 + x/u_0) with
u_0 = sqrt((2h-1) log n), and Lambda is binom(n, h) times the normal tail at u_0 + x/u_0. With m
sides, m = 1 or 2, no score exceeds T(x) with probability exp(-(m + o(1)) Lambda). -/

noncomputable section
namespace FiniteMath.Verification.BallsAvoid
open Finset
open scoped Classical

open MeasureTheory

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

/-- The tail of the standard normal law. -/
def tail (u : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi u)

/-- u_0 = sqrt((2h - 1) log n). -/
def base (h n : ℕ) : ℝ := Real.sqrt ((2 * h - 1) * Real.log n)

/-- u = u_0 + x/u_0. -/
def level (h n : ℕ) (x : ℝ) : ℝ := base h n + x / base h n

/-- The threshold T(x) = sqrt(n) u. -/
def threshold (h n : ℕ) (x : ℝ) : ℝ := Real.sqrt n * level h n x

/-- Lambda = binom(n, h) times the normal tail at u. -/
def rate (h n : ℕ) (x : ℝ) : ℝ := n.choose h * tail (level h n x)

/-- Lambda = (1 + o(1)) b_0 e^(-x) / (h! sqrt(2 pi)) with b_0 = sqrt(n)/u_0, uniformly for x in a
fixed compact interval. -/
theorem rate_asymptotic {h : ℕ} (h2 : 2 ≤ h) (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x : ℝ, |x| ≤ A →
    |rate h n x - Real.sqrt n / base h n * Real.exp (-x) / (h.factorial * Real.sqrt (2 * Real.pi))| ≤
      ε * (Real.sqrt n / base h n * Real.exp (-x) / (h.factorial * Real.sqrt (2 * Real.pi))) := by
  sorry

/-- For any fixed f that is not affine, uniformly in the degree and for x in a fixed compact
interval, the probability that W_I <= T(x) for every index I is exp(-(m + o(1)) Lambda). The set of
sides may be the rows alone, the columns alone (m = 1), or both (m = 2). -/
theorem avoid {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) {sides : Finset Bool} (hs : sides.Nonempty) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, |x| ≤ A →
      Real.exp (-((#sides + ε) * rate h n x)) ≤ pr n d (fun X => ∀ I ∈ indices sides n h, score h (d / n) f X I ≤ threshold h n x) ∧
      pr n d (fun X => ∀ I ∈ indices sides n h, score h (d / n) f X I ≤ threshold h n x) ≤ Real.exp (-((#sides - ε) * rate h n x)) := by
  sorry

/-- The upper bound also holds on omitting every test that meets one set J of at most h lines on one
side s. -/
theorem avoid_omitting {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) {sides : Finset Bool} (hs : sides.Nonempty) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, |x| ≤ A → ∀ s ∈ sides, ∀ J : Finset (Fin n), #J ≤ h →
      pr n d (fun X => ∀ I ∈ indices sides n h, (I.1 = s → Disjoint I.2 J) → score h (d / n) f X I ≤ threshold h n x) ≤ Real.exp (-((#sides - ε) * rate h n x)) := by
  sorry

/-- For m = 2 one may in addition raise the threshold on the other side by a constant C. -/
theorem avoid_raised {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) (A : ℝ) {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, |x| ≤ A → ∀ (s : Bool) (J : Finset (Fin n)), #J ≤ h →
      pr n d (fun X => ∀ I ∈ indices univ n h, (I.1 = s → Disjoint I.2 J) → score h (d / n) f X I ≤ threshold h n x + if I.1 = s then 0 else C) ≤
        Real.exp (-((2 - ε) * rate h n x)) := by
  sorry

/-- For m = 1, that is on one side s, the upper bound, including the omission, also holds for
-ceil(2 log log n) <= x <= 0. -/
theorem avoid_low {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ 0 →
      ∀ (s : Bool) (J : Finset (Fin n)), #J ≤ h →
        pr n d (fun X => ∀ I ∈ indices {s} n h, (I.1 = s → Disjoint I.2 J) → score h (d / n) f X I ≤ threshold h n x) ≤ Real.exp (-((1 - ε) * rate h n x)) := by
  sorry

end FiniteMath.Verification.BallsAvoid

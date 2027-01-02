module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SquaresFarProof.Weak

@[expose] public section

/-! # The endpoints and a little beyond

Companion to Paper 8, What makes a dense random regular digraph singular?, Theorem A.1. X is uniform
among the binary tables of order n with all line sums a = pn, D is its deficiency, H is the binary
entropy with the natural logarithm, mu = 3 p (1 - p) log 3 and R = √(n log n). For fixed t with
0 < t < 2√2 and η > 0 the bounds are uniform over all densities p with η ≤ p ≤ 1 - η and
H - mu ≤ t p (1 - p) (log 3) R / n. Two rows or two columns are linked if they are equal or
complementary. The theorem of Canfield, Greenhill and McKay on dense binary tables with given line
sums is the hypothesis DenseEnumeration of the asymptotic equivalents. The bound without a link
does not use it. -/

noncomputable section
namespace FiniteMath.Verification.SquaresEndpoints
open Finset
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | X i j = true} = a) ∧ ∀ j, #{i | X i j = true} = c

/-- The rank deficiency D = m - rk X, with the rank over the reals. -/
def deficiency {m n : ℕ} (X : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{X : Fin m → Fin n → Bool | Regular a c X ∧ E X} : ℝ) /
    #{X : Fin m → Fin n → Bool | Regular a c X}

/-- The transposed table. -/
def transposed {n : ℕ} (X : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := fun j i => X i j

/-- Two rows are linked if they are equal or complementary. -/
def Linked {n : ℕ} (X : Fin n → Fin n → Bool) (i i' : Fin n) : Prop :=
  X i = X i' ∨ ∀ j, X i j = !X i' j

/-- Two rows or two columns are linked. -/
def HasLink {n : ℕ} (X : Fin n → Fin n → Bool) : Prop :=
  ∃ i i', i ≠ i' ∧ (Linked X i i' ∨ Linked (transposed X) i i')

/-- The leading term n(n-1) / binom(n, a) (exp(-1) + 1[2a = n] e). -/
def lead (n a : ℕ) : ℝ :=
  n * (n - 1) / n.choose a * (Real.exp (-1) + if 2 * a = n then Real.exp 1 else 0)

/-- The exponent 3 p (1 - p) log 3 of the number of completions of three rows. -/
def mu (p : ℝ) : ℝ := 3 * (p * (1 - p)) * Real.log 3

/-- The number of binary m by n tables with row sums r and column sums t. -/
def tables {m n : ℕ} (r : Fin m → ℕ) (t : Fin n → ℕ) : ℕ :=
  #{X : Fin m → Fin n → Bool |
    (∀ i, #{j | X i j = true} = r i) ∧ ∀ j, #{i | X i j = true} = t j}

/-- The number of tables predicted by Canfield, Greenhill and McKay for row sums r and column
sums t of common total S. With q = S / (mn) the correction factor is
exp(-(1 - R / (q(1-q)mn)) (1 - C / (q(1-q)mn)) / 2), where R and C are the sums of the squared
deviations of the row sums and of the column sums from their means. -/
def predicted {m n : ℕ} (q : ℝ) (r : Fin m → ℕ) (t : Fin n → ℕ) : ℝ :=
  ((m * n).choose (∑ i, r i) : ℝ)⁻¹ * (∏ i, (n.choose (r i) : ℝ)) * (∏ j, (m.choose (t j) : ℝ)) *
    Real.exp (-(1 / 2) * (1 - (∑ i, ((r i : ℝ) - q * n) ^ 2) / (q * (1 - q) * m * n)) *
      (1 - (∑ j, ((t j : ℝ) - q * m) ^ 2) / (q * (1 - q) * m * n)))

/-- Canfield, Greenhill and McKay, Theorem 1, for comparable dimensions and a density between
η and 1 - η. The row sums deviate from their mean by O(n^(1/2+θ)) and the column sums by
O(m^(1/2+θ)) for some small θ > 0. Then the number of tables is (1 + o(1)) times the
predicted number, uniformly. -/
def DenseEnumeration : Prop :=
  ∀ lam η : ℝ, 0 < lam → 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ K δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ m n : ℕ,
    n₀ ≤ n → lam * n ≤ m → lam * m ≤ n → ∀ q, η ≤ q → q ≤ 1 - η →
      ∀ (r : Fin m → ℕ) (t : Fin n → ℕ), (∑ i, r i : ℝ) = q * m * n → ∑ j, t j = ∑ i, r i →
        (∀ i, |(r i : ℝ) - q * n| ≤ K * (n : ℝ) ^ (1 / 2 + θ)) →
        (∀ j, |(t j : ℝ) - q * m| ≤ K * (m : ℝ) ^ (1 / 2 + θ)) →
          |(tables r t : ℝ) / predicted q r t - 1| ≤ δ

/-- R = √(n log n). -/
def scale (n : ℕ) : ℝ := Real.sqrt (n * Real.log n)

/-- The range of densities: η ≤ p ≤ 1 - η and H - mu ≤ t s (log 3) R / n with s = p (1 - p). -/
def Window (η t : ℝ) (n : ℕ) (p : ℝ) : Prop :=
  η ≤ p ∧ p ≤ 1 - η ∧ Real.binEntropy p - mu p ≤ t * (p * (1 - p)) * Real.log 3 * scale n / n

/-- Theorem A.1: the asymptotic equivalent of the probability of D ≥ 1 and of D = 1. -/
theorem endpoint_answer (cgm : DenseEnumeration) {η t δ : ℝ} (hη : 0 < η) (ht : 0 < t)
    (ht2 : t < 2 * Real.sqrt 2) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p : ℝ, Window η t n p → ∀ a : ℕ, (a : ℝ) = p * n →
      |pr n n a a (fun X => 1 ≤ deficiency X) / lead n a - 1| ≤ δ ∧
        |pr n n a a (fun X => deficiency X = 1) / lead n a - 1| ≤ δ := SquaresFar.end_answer cgm hη ht ht2 hδ

/-- Theorem A.1: singularity without a link has probability at most exp(-nH - cR). -/
theorem endpoint_no_link {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (ht2 : t < 2 * Real.sqrt 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p : ℝ, Window η t n p → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (fun X => 1 ≤ deficiency X ∧ ¬ HasLink X) ≤
        Real.exp (-(n * Real.binEntropy p) - c * scale n) := SquaresFar.end_no_link hη ht ht2

end FiniteMath.Verification.SquaresEndpoints

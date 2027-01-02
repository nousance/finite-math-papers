module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.SquaresEndLoopsProof.Loops
public import Review.DiagonalFixed.Solution

@[expose] public section

/-! # Forbidding loops at the endpoints

Companion to Paper 8, What makes a dense random regular digraph singular?, the last sentence of Theorem A.1. X is uniform among the
binary tables of order n with all line sums a = pn (the adjacency matrix of a regular digraph), D is its deficiency, H is the binary
entropy with the natural logarithm, mu = 3 p (1 - p) log 3 and R = √(n log n). Z_0 is the event that the diagonal vanishes: there are
no loops. For fixed t with 0 < t < 2√2 and η > 0, uniformly over the densities p with η ≤ p ≤ 1 - η and
H - mu ≤ t p (1 - p) (log 3) R / n, the events D ≥ 1 and D = 1 satisfy pr(F | Z_0) / pr(F) = 1 + (a / (n - a))^2 / (2 n^2) + o(n^(-2)).
The error is written with ε and a cutoff for n that depends on η, t and ε only.

Two cited theorems are explicit hypotheses: the Hanson-Wright inequality for fair signs and the theorem of Canfield, Greenhill
and McKay on the number of dense binary tables with given line sums (`DenseEnumeration`). -/

noncomputable section
namespace FiniteMath.Verification.SquaresEndpointLoops
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator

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

/-- The event Z_0: the diagonal is zero. -/
def Loopless {n : ℕ} (X : Fin n → Fin n → Bool) : Prop := ∀ i, X i i = false

/-- The conditional probability of F given Z. -/
def cond (n a : ℕ) (F Z : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  pr n n a a (fun X => F X ∧ Z X) / pr n n a a Z

/-- The exponent 3 p (1 - p) log 3 of the number of completions of three rows. -/
def mu (p : ℝ) : ℝ := 3 * (p * (1 - p)) * Real.log 3

/-- R = √(n log n). -/
def scale (n : ℕ) : ℝ := Real.sqrt (n * Real.log n)

/-- The range of densities: η ≤ p ≤ 1 - η and H - mu ≤ t s (log 3) R / n with s = p (1 - p). -/
def Window (η t : ℝ) (n : ℕ) (p : ℝ) : Prop :=
  η ≤ p ∧ p ≤ 1 - η ∧ Real.binEntropy p - mu p ≤ t * (p * (1 - p)) * Real.log 3 * scale n / n

/-- F has positive probability, and forbidding loops changes it by the factor 1 + (a / (n - a))^2 / (2 n^2) up to ε / n^2. -/
def Changed (ε : ℝ) (n a : ℕ) (F : (Fin n → Fin n → Bool) → Prop) : Prop :=
  0 < pr n n a a F ∧
    |cond n a F Loopless / pr n n a a F - (1 + 1 / (2 * n ^ 2) * ((a : ℝ) / (n - a)) ^ 2)| ≤ ε / n ^ 2

/-- The sign of a bit. -/
def sign (b : Bool) : ℝ := if b = true then 1 else -1

/-- The Hanson-Wright inequality for independent fair signs ε (Rudelson and Vershynin 2013, Theorem 1.1): with an absolute
constant c > 0, |ε^t B ε - tr B| > t has probability at most 2 exp(-c min(t^2 / |B|_F^2, t / |B|_op)). -/
def HansonWrightStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ), 0 ≤ t →
  (#{ε : Fin N → Bool | t < |∑ i, ∑ j, sign (ε i) * B i j * sign (ε j) - ∑ i, B i i|} : ℝ) / 2 ^ N ≤
    2 * Real.exp (-c * min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖))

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

/-- Theorem A.1: the conclusion of Corollary 6.2 in the window at the endpoints. -/
theorem endpoint_loops (hw : HansonWrightStatement) (cgm : DenseEnumeration) {η t ε : ℝ} (hη : 0 < η) (ht : 0 < t)
    (ht2 : t < 2 * Real.sqrt 2) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p : ℝ, Window η t n p → ∀ a : ℕ, (a : ℝ) = p * n →
      Changed ε n a (fun X => 1 ≤ deficiency X) ∧ Changed ε n a (fun X => deficiency X = 1) := by
  obtain ⟨n₀, h⟩ := _root_.SquaresLoops.end_loops hw cgm (DiagonalFixed.given hw cgm) hη ht ht2 hε
  refine ⟨n₀, fun n h1 p h2 a ha => ⟨?_, ?_⟩⟩
  · exact h n h1 p h2 a ha (fun X => 1 ≤ deficiency X) (Or.inr (by simp; rfl))
  · exact h n h1 p h2 a ha (fun X => deficiency X = 1) (Or.inl (by simp; rfl))

end FiniteMath.Verification.SquaresEndpointLoops

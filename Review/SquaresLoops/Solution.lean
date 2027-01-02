module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.SquaresLoopsProof.Loops
public import Review.DiagonalFixed.Solution

@[expose] public section

/-! # Forbidding loops in a singular regular digraph

Companion to Paper 8, What makes a dense random regular digraph singular?, Corollary 6.2. X is uniform among the binary tables of
order n with all line sums a = pn (the adjacency matrix of a regular digraph), D is its deficiency, H is the binary entropy with
the natural logarithm and mu = 3 p (1 - p) log 3. Z_0 is the event that the diagonal vanishes: there are no loops. In the range of
the main theorem, mu - H ≥ ν or 1/6 ≤ p ≤ 5/6, the events D ≥ 1 and D = 1 satisfy
pr(F | Z_0) / pr(F) = 1 + (a / (n - a))^2 / (2 n^2) + o(n^(-2)). The error is written with ε and a cutoff for n that depends on ν and
ε only.

Two cited theorems are explicit hypotheses: the Hanson-Wright inequality for fair signs and the theorem of Canfield, Greenhill
and McKay on the number of dense binary tables with given line sums (`DenseEnumeration`). -/

noncomputable section
namespace FiniteMath.Verification.SquaresLoops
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

/-- Corollary 6.2, uniformly over all densities p with mu - H ≥ ν. -/
theorem loops (hw : HansonWrightStatement) (cgm : DenseEnumeration) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p : ℝ, 0 < p → p < 1 → ν ≤ mu p - Real.binEntropy p → ∀ a : ℕ, (a : ℝ) = p * n →
      Changed ε n a (fun X => 1 ≤ deficiency X) ∧ Changed ε n a (fun X => deficiency X = 1) := by
  obtain ⟨n₀, h⟩ := _root_.SquaresLoops.loops hw cgm (DiagonalFixed.given hw cgm) hν hε
  refine ⟨n₀, fun n h1 p h2 h3 h4 a ha => ⟨?_, ?_⟩⟩
  · exact h n h1 p h2 h3 h4 a ha (fun X => 1 ≤ deficiency X) (Or.inr (by simp; rfl))
  · exact h n h1 p h2 h3 h4 a ha (fun X => deficiency X = 1) (Or.inl (by simp; rfl))

/-- Corollary 6.2, uniformly for 1/6 ≤ p ≤ 5/6. -/
theorem interval_loops (hw : HansonWrightStatement) (cgm : DenseEnumeration) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p : ℝ, 1 / 6 ≤ p → p ≤ 5 / 6 → ∀ a : ℕ, (a : ℝ) = p * n →
      Changed ε n a (fun X => 1 ≤ deficiency X) ∧ Changed ε n a (fun X => deficiency X = 1) := by
  obtain ⟨ν, hν, H⟩ := SquaresCt.surplus
  obtain ⟨n₀, h⟩ := loops hw cgm hν hε
  exact ⟨n₀, fun n h1 p h2 h3 a ha => h n h1 p (by linarith) (by linarith) (H p h2 h3) a ha⟩

end FiniteMath.Verification.SquaresLoops

#print axioms FiniteMath.Verification.SquaresLoops.loops
#print axioms FiniteMath.Verification.SquaresLoops.interval_loops

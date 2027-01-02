module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SquaresMainProof.Final

@[expose] public section

/-! # What makes a dense random regular digraph singular?

Companion to Paper 8, What makes a dense random regular digraph singular?, Theorem 1.1. X is uniform
among the binary tables of order n with all line sums a = pn, D is its deficiency, H is the binary
entropy with the natural logarithm and mu = 3 p (1 - p) log 3. For every ν > 0 the bounds are uniform
over all densities p with mu - H ≥ ν. Two rows or two columns are linked if they are equal or
complementary. The theorem of Canfield, Greenhill and McKay on dense binary tables with given line
sums is the hypothesis DenseEnumeration of the two asymptotic equivalents. The bounds without a link
do not use it. -/

noncomputable section
namespace FiniteMath.Verification.SquaresMain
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

/-- Some minor of order n - 2 of Z = X - p vanishes. -/
def MinorVanishes {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  ∃ r c : Fin (n - 2) ↪ Fin n, (Matrix.of fun i j => (if X (r i) (c j) then (1 : ℝ) else 0) - p).det = 0

/-- The event E: D = 1 and every minor of order n - 2 of Z is nonzero. -/
def Core {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  deficiency X = 1 ∧ ¬ MinorVanishes p X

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

/-- The asymptotic equivalent of the probability of D ≥ 1 and of D = 1. -/
theorem main_answer (cgm : DenseEnumeration) {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p : ℝ, 0 < p → p < 1 → ν ≤ mu p - Real.binEntropy p →
      ∀ a : ℕ, (a : ℝ) = p * n →
        |pr n n a a (fun X => 1 ≤ deficiency X) / lead n a - 1| ≤ δ ∧
          |pr n n a a (fun X => deficiency X = 1) / lead n a - 1| ≤ δ := SquaresCt.main_answer cgm hν hδ

/-- Singularity without a link is exponentially less likely than a single link. -/
theorem main_no_link {ν : ℝ} (hν : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
      ν ≤ mu p - Real.binEntropy p → ∀ a : ℕ, (a : ℝ) = p * n →
        pr n n a a (fun X => 1 ≤ deficiency X ∧ ¬ HasLink X) ≤
          Real.exp (-(n * Real.binEntropy p) - c * n) := SquaresCt.main_no_link hν

/-- The equivalent is uniform for 1/6 ≤ p ≤ 5/6. -/
theorem interval_answer (cgm : DenseEnumeration) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p : ℝ, 1 / 6 ≤ p → p ≤ 5 / 6 → ∀ a : ℕ, (a : ℝ) = p * n →
      |pr n n a a (fun X => 1 ≤ deficiency X) / lead n a - 1| ≤ δ ∧
        |pr n n a a (fun X => deficiency X = 1) / lead n a - 1| ≤ δ := by
  obtain ⟨ν, hν, h⟩ := SquaresCt.surplus
  obtain ⟨n₀, H⟩ := main_answer cgm hν hδ
  exact ⟨n₀, fun n hn p p1 p2 a ha => H n hn p (by linarith) (by linarith) (h p p1 p2) a ha⟩

/-- The bound without a link is uniform for 1/6 ≤ p ≤ 5/6. -/
theorem interval_no_link :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p : ℝ, 1 / 6 ≤ p → p ≤ 5 / 6 →
      ∀ a : ℕ, (a : ℝ) = p * n →
        pr n n a a (fun X => 1 ≤ deficiency X ∧ ¬ HasLink X) ≤
          Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨ν, hν, h⟩ := SquaresCt.surplus
  obtain ⟨c, c0, n₀, H⟩ := main_no_link hν
  exact ⟨c, c0, n₀, fun n hn p p1 p2 a ha => H n hn p (by linarith) (by linarith) (h p p1 p2) a ha⟩

/-- Section 3: the event E (deficiency one and no vanishing minor) is negligible. -/
theorem core_negligible {ν : ℝ} (hν : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
      ν ≤ mu p - Real.binEntropy p → ∀ a : ℕ, (a : ℝ) = p * n →
        pr n n a a (Core p) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := SquaresCt.core_negligible hν

end FiniteMath.Verification.SquaresMain

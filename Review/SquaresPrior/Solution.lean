module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SquaresPriorProof.Assembly

@[expose] public section

/-! # What remains to be shown

Companion to Paper 8, What makes a dense random regular digraph singular?, Section 1.1. X is uniform
among the binary tables of order n with all line sums a = pn, η ≤ p ≤ 1 - η, D is its deficiency and
H is the binary entropy with the natural logarithm. An event is negligible if its probability is at
most exp(-nH - cn) for some c > 0 and all large n. Deficiency two is negligible, and so is deficiency
one with a vanishing minor but no link. The main theorem follows if the event E (deficiency one and
no vanishing minor) is negligible. That E is negligible is the hypothesis of the last two
statements, it is not proved here. The theorem of Canfield, Greenhill and McKay on dense binary
tables with given line sums is the hypothesis DenseEnumeration. -/

noncomputable section
namespace FiniteMath.Verification.SquaresPrior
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

/-- A link forces a vanishing minor. -/
theorem link_minor {n a : ℕ} {p : ℝ} (hn : 4 ≤ n) (ha : (a : ℝ) = p * n) {X : Fin n → Fin n → Bool}
    (hX : Regular a a X) (h : HasLink X) : MinorVanishes p X := SquaresCt.has_minor hn ha hX h

/-- Deficiency at least two is negligible. -/
theorem deficiency_two {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (fun X => 2 ≤ deficiency X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  by_cases hη1 : η ≤ 1 / 2
  · exact SquaresCt.two_rare hη hη1
  · exact ⟨1, one_pos, 0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩

/-- Deficiency one with a vanishing minor and without a link is negligible. -/
theorem minor_without_link {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (fun X => deficiency X = 1 ∧ MinorVanishes p X ∧ ¬ HasLink X) ≤
        Real.exp (-(n * Real.binEntropy p) - c * n) := by
  by_cases hη1 : η ≤ 1 / 2
  · exact SquaresCt.minor_rare hη hη1
  · exact ⟨1, one_pos, 0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩

/-- The second bound of the main theorem at every density where E has the bound exp(-nH - cn). -/
theorem no_link_of_core {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (Core p) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) →
        pr n n a a (fun X => 1 ≤ deficiency X ∧ ¬ HasLink X) ≤
          Real.exp (-(n * Real.binEntropy p) - c' * n) := by
  by_cases hη1 : η ≤ 1 / 2
  · exact SquaresCt.no_link_bound hη hη1 hc
  · exact ⟨1, one_pos, 0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩

/-- The asymptotic equivalent of the main theorem at every density where E has the bound
exp(-nH - cn). -/
theorem answer_of_core (cgm : DenseEnumeration) {η c δ : ℝ} (hη : 0 < η) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (Core p) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) →
        |pr n n a a (fun X => 1 ≤ deficiency X) / lead n a - 1| ≤ δ ∧
          |pr n n a a (fun X => deficiency X = 1) / lead n a - 1| ≤ δ := by
  by_cases hη1 : η ≤ 1 / 2
  · exact SquaresCt.answer_bound cgm hη hη1 hδ hc
  · exact ⟨0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩

end FiniteMath.Verification.SquaresPrior

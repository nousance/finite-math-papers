module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SquaresEffectsProof.Causes

@[expose] public section

/-! # Moving the degree by one

Companion to Paper 8, What makes a dense random regular digraph singular?, Section 6.2. The order is
n = 2m. The probability of singularity at degree m + 1 or m - 1 divided by the one at degree m tends
to 1 / (1 + e^2). At degree m the conditional probability of an equal pair of rows or columns given
singularity tends to 1 / (1 + e^2), and that of a complementary pair to e^2 / (1 + e^2). The theorem of Canfield, Greenhill and McKay on dense binary tables with given line
sums is the hypothesis DenseEnumeration. -/

noncomputable section
namespace FiniteMath.Verification.SquaresJump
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

/-- The probability that the table of order n with all line sums d is singular. -/
def singular (n d : ℕ) : ℝ := pr n n d d fun X => 1 ≤ deficiency X

/-- Two rows or two columns are equal. -/
def EqualPair {n : ℕ} (X : Fin n → Fin n → Bool) : Prop :=
  ∃ i i', i ≠ i' ∧ (X i = X i' ∨ transposed X i = transposed X i')

/-- Two rows or two columns are complementary. -/
def ComplementaryPair {n : ℕ} (X : Fin n → Fin n → Bool) : Prop :=
  ∃ i i', i ≠ i' ∧ ((∀ j, X i j = !X i' j) ∨ ∀ j, transposed X i j = !transposed X i' j)

/-- The conditional probability of an event given singularity. -/
def given (n d : ℕ) (E : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  pr n n d d (fun X => 1 ≤ deficiency X ∧ E X) / singular n d

/-- One more edge at every vertex. -/
theorem jump_up (cgm : DenseEnumeration) :
    Filter.Tendsto (fun m : ℕ => singular (2 * m) (m + 1) / singular (2 * m) m) Filter.atTop
      (nhds (1 / (1 + Real.exp 2))) := SquaresCt.jump_up cgm

/-- One edge fewer at every vertex. -/
theorem jump_down (cgm : DenseEnumeration) :
    Filter.Tendsto (fun m : ℕ => singular (2 * m) (m - 1) / singular (2 * m) m) Filter.atTop
      (nhds (1 / (1 + Real.exp 2))) := SquaresCt.jump_down cgm

/-- An equal pair given singularity. -/
theorem equal_pair (cgm : DenseEnumeration) :
    Filter.Tendsto (fun m : ℕ => given (2 * m) m EqualPair) Filter.atTop
      (nhds (1 / (1 + Real.exp 2))) := SquaresCt.equal_cause cgm

/-- A complementary pair given singularity. -/
theorem complementary_pair (cgm : DenseEnumeration) :
    Filter.Tendsto (fun m : ℕ => given (2 * m) m ComplementaryPair) Filter.atTop
      (nhds (Real.exp 2 / (1 + Real.exp 2))) := SquaresCt.opposite_cause cgm

end FiniteMath.Verification.SquaresJump

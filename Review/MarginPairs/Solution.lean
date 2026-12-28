module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.MarginPairsProof.Answer

@[expose] public section

/-! # Equal and complementary rows of a dense regular table

Paper 8, Proposition 10.1 and the estimate for any fixed number of rows in its proof.
A regular table of density p is a binary m by n table with row sums a = pn and column sums
c = pm, where lam n ≤ m ≤ n, and pr is the uniform law on these tables. An asymptotic
statement 1 + o(1), uniform in m, p and the prescribed rows, is written with δ and a cutoff
for n that depends on lam, η, δ (and the number of rows) only.

The theorem of Canfield, Greenhill and McKay on the number of dense binary tables with given
line sums is a hypothesis, `DenseEnumeration`. It is the only input that is not proved. -/

noncomputable section
namespace FiniteMath.Verification.MarginPairs
open Finset
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | X i j = true} = a) ∧ ∀ j, #{i | X i j = true} = c

/-- The rank over the reals. -/
def rank {m n : ℕ} (X : Fin m → Fin n → Bool) : ℕ :=
  (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank

/-- The rank deficiency D = m - rk X. -/
def deficiency {m n : ℕ} (X : Fin m → Fin n → Bool) : ℕ := m - rank X

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{X : Fin m → Fin n → Bool | Regular a c X ∧ E X} : ℝ) /
    #{X : Fin m → Fin n → Bool | Regular a c X}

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

/-- The estimate for s prescribed rows in the proof of Proposition 10.1. The rows x of weight a
are prescribed at the places ρ, and u is the number of ones of x in a column. -/
theorem few_rows (cgm : DenseEnumeration) (s : ℕ) {lam η δ : ℝ} (hl : 0 < lam) (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ (ρ : Fin s ↪ Fin m) (x : Fin s → Fin n → Bool), (∀ i, #{j | x i j = true} = a) →
          |(n.choose a : ℝ) ^ s * pr m n a c (fun X => ∀ i, X (ρ i) = x i) /
            Real.exp (1 / (2 * m) * (n * s - (p * (1 - p))⁻¹ *
              ∑ j, ((#{i | x i j = true} : ℝ) - p * s) ^ 2)) - 1| ≤ δ := by
  exact _root_.MarginPairs.few_rows cgm s hl hη hδ

/-- Proposition 10.1: two given rows are equal with probability (1 + o(1)) exp(-n/m) / b. -/
theorem equal_rows (cgm : DenseEnumeration) {lam η δ : ℝ} (hl : 0 < lam) (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ i i' : Fin m, i ≠ i' →
        |pr m n a c (fun X => X i = X i') / (Real.exp (-(n / m)) / n.choose a) - 1| ≤ δ := by
  obtain ⟨n₀, h⟩ := _root_.MarginPairs.equal_rows cgm hl hη hδ
  exact ⟨n₀, fun m n h1 h2 h3 p p1 p2 a c ha hc i i' hi => (h m n h1 h2 h3 p p1 p2 a c ha hc i i' hi).2⟩

/-- Proposition 10.1: at density one half two given rows are complementary with probability
(1 + o(1)) exp(n/m) / b. -/
theorem complementary_rows (cgm : DenseEnumeration) {lam δ : ℝ} (hl : 0 < lam) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n →
      ∀ a c : ℕ, (a : ℝ) = 1 / 2 * n → (c : ℝ) = 1 / 2 * m → ∀ i i' : Fin m, i ≠ i' →
        |pr m n a c (fun X => ∀ j, X i j = !X i' j) / (Real.exp (n / m) / n.choose a) - 1| ≤ δ := by
  obtain ⟨n₀, h⟩ := _root_.MarginPairs.complementary_rows cgm hl hδ
  refine ⟨n₀, fun m n h1 h2 h3 a c ha hc i i' hi => ?_⟩
  have e : (fun X : Fin m → Fin n → Bool => ∀ j, X i j = !X i' j) = fun X => X i = fun j => !X i' j := by
    funext X; exact propext ⟨fun h => funext h, fun h => congrFun h⟩
  rw [e]
  exact (h m n h1 h2 h3 a c ha hc i i' hi).2

/-- Proposition 10.1: the lower bound for the probability that the table is singular. -/
theorem singular_lower (cgm : DenseEnumeration) {lam η δ : ℝ} (hl : 0 < lam) (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        (1 - δ) * (m.choose 2 *
          (Real.exp (-(n / m)) + if p = 1 / 2 then Real.exp (n / m) else 0) / n.choose a) ≤
        pr m n a c (fun X => 1 ≤ deficiency X) := by
  exact _root_.MarginPairs.singular_lower cgm hl hη hδ

end FiniteMath.Verification.MarginPairs

#print axioms FiniteMath.Verification.MarginPairs.singular_lower

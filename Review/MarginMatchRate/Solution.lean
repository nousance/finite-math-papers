module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.MarginMatchProof.Answer

@[expose] public section

/-! # The leading factor at fixed deficiency

Paper 8, Theorem 14.1. A regular table of density p is a binary m by n table with row sums a = pn
and column sums c = pm, where lam n ≤ m ≤ n and η ≤ p ≤ 1 - η, and pr is the uniform law on these
tables. For fixed k the deficiency D = m - rk X is at least k with probability (1 + o(1)) A_k in
rectangles and (1 + o(1)) 2 A_k in squares, and the reason is a matching of k linked pairs of rows
(in squares, of rows or of columns). In a square with k = 1 this is stated together with one of the
events F_1 (some minor of order n - 2 of X - p vanishes) and S_tau (a sparse vector).

An asymptotic statement 1 + o(1), uniform in m and p, is written with δ > 0 and a cutoff for n that
depends on lam, η, k, δ (and tau) only. A conditional probability is a quotient of two values of pr.

The theorem of Canfield, Greenhill and McKay on the number of dense binary tables with given
line sums is a hypothesis, `DenseEnumeration`. It is the only input that is not proved. -/

noncomputable section
namespace FiniteMath.Verification.MarginMatchRate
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

/-- Two rows are linked if they are equal or, at density one half, complementary. -/
def Linked {m n : ℕ} (p : ℝ) (X : Fin m → Fin n → Bool) (i i' : Fin m) : Prop :=
  X i = X i' ∨ p = 1 / 2 ∧ ∀ j, X i j = !X i' j

/-- A matching of k links: 2k different rows in k pairs, each pair linked. -/
def Matching {m n : ℕ} (p : ℝ) (k : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  ∃ ρ : Fin k × Bool ↪ Fin m, ∀ i, Linked p X (ρ (i, false)) (ρ (i, true))

/-- The transposed table. -/
def transposed {m n : ℕ} (X : Fin m → Fin n → Bool) : Fin n → Fin m → Bool := fun j i => X i j

/-- The number A_k = (m)_(2k) / (2^k k! b^k) (exp(-n/m) + 1[p = 1/2] exp(n/m))^k, b = binom(n, a). -/
def A (k m n a : ℕ) (p : ℝ) : ℝ :=
  (m.descFactorial (2 * k) : ℝ) / (2 ^ k * k.factorial * (n.choose a : ℝ) ^ k) *
    (Real.exp (-((n : ℝ) / m)) + if p = 1 / 2 then Real.exp ((n : ℝ) / m) else 0) ^ k

/-- The event F_1 for a square: some minor of order n - 2 of Z = X - p vanishes. -/
def MinorVanishes {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  ∃ r c : Fin (n - 2) ↪ Fin n, (Matrix.of fun i j => (if X (r i) (c j) then (1 : ℝ) else 0) - p).det = 0

/-- The event S_tau for a square: the row space or the column space of Z = X - p contains a nonzero
vector with entries -1, 0, 1 and at most tau n nonzero entries. -/
def Sparse {n : ℕ} (τ p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  ∃ w : Fin n → ℝ, w ≠ 0 ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ (#{i | w i ≠ 0} : ℝ) ≤ τ * n ∧
    (w ∈ Submodule.span ℝ (Set.range fun i j => (if X i j then (1 : ℝ) else 0) - p) ∨
      w ∈ Submodule.span ℝ (Set.range fun j i => (if X i j then (1 : ℝ) else 0) - p))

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

/-- Theorem 14.1, Part 1. For m < n, P(D ≥ k) ~ P(D = k) ~ A_k, and given either event a matching of
k row links occurs with probability tending to one. -/
theorem rectangle (cgm : DenseEnumeration) {lam η δ : ℝ} (hl : 0 < lam) (hη : 0 < η) (hδ : 0 < δ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m < n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        |pr m n a c (fun X => k ≤ deficiency X) / A k m n a p - 1| ≤ δ ∧
        |pr m n a c (fun X => deficiency X = k) / A k m n a p - 1| ≤ δ ∧
        1 - δ ≤ pr m n a c (fun X => k ≤ deficiency X ∧ Matching p k X) /
          pr m n a c (fun X => k ≤ deficiency X) ∧
        1 - δ ≤ pr m n a c (fun X => deficiency X = k ∧ Matching p k X) /
          pr m n a c (fun X => deficiency X = k) := by
  obtain ⟨n₀, h⟩ := MarginMatch.rectangle cgm hl hη hδ hk
  refine ⟨n₀, fun m n h1 h2 h3 p p1 p2 a c ha hc => ?_⟩
  have := h m n h1 h2 h3 p p1 p2 a c ha hc
  simp only [MarginMatch.Leads, and_true] at this
  exact this

/-- Theorem 14.1, Part 2. For m = n and k ≥ 2, P(D ≥ k) ~ P(D = k) ~ 2 A_k, and given either event a
matching of k links between rows or of k links between columns occurs with probability tending to
one. -/
theorem square (cgm : DenseEnumeration) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
        |pr n n a a (fun X => k ≤ deficiency X) / (2 * A k n n a p) - 1| ≤ δ ∧
        |pr n n a a (fun X => deficiency X = k) / (2 * A k n n a p) - 1| ≤ δ ∧
        1 - δ ≤ pr n n a a (fun X => k ≤ deficiency X ∧ (Matching p k X ∨ Matching p k (transposed X))) /
          pr n n a a (fun X => k ≤ deficiency X) ∧
        1 - δ ≤ pr n n a a (fun X => deficiency X = k ∧ (Matching p k X ∨ Matching p k (transposed X))) /
          pr n n a a (fun X => deficiency X = k) := by
  obtain ⟨n₀, h⟩ := MarginMatch.square_many cgm hη hδ hk
  refine ⟨n₀, fun n h1 p p1 p2 a ha => ?_⟩
  have := h n h1 p p1 p2 a ha
  simp only [MarginMatch.Leads, and_true] at this
  exact this

/-- Theorem 14.1, Part 3 for E = F_1. For m = n and k = 1, P(D ≥ 1, F_1) ~ P(D = 1, F_1) ~ 2 A_1, and
given either event two rows or two columns are linked with probability tending to one. -/
theorem square_minor (cgm : DenseEnumeration) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
        |pr n n a a (fun X => 1 ≤ deficiency X ∧ MinorVanishes p X) / (2 * A 1 n n a p) - 1| ≤ δ ∧
        |pr n n a a (fun X => deficiency X = 1 ∧ MinorVanishes p X) / (2 * A 1 n n a p) - 1| ≤ δ ∧
        1 - δ ≤ pr n n a a (fun X => 1 ≤ deficiency X ∧ MinorVanishes p X ∧ (Matching p 1 X ∨ Matching p 1 (transposed X))) /
          pr n n a a (fun X => 1 ≤ deficiency X ∧ MinorVanishes p X) ∧
        1 - δ ≤ pr n n a a (fun X => deficiency X = 1 ∧ MinorVanishes p X ∧ (Matching p 1 X ∨ Matching p 1 (transposed X))) /
          pr n n a a (fun X => deficiency X = 1 ∧ MinorVanishes p X) := by
  obtain ⟨n₀, h⟩ := MarginMatch.square_minor cgm hη hδ
  refine ⟨n₀, fun n h1 p p1 p2 a ha => ?_⟩
  have := h n h1 p p1 p2 a ha
  simp only [MarginMatch.Leads, and_assoc] at this
  exact this

/-- Theorem 14.1, Part 3 for E = S_tau. For m = n and k = 1, P(D ≥ 1, S_tau) ~ P(D = 1, S_tau) ~ 2 A_1,
and given either event two rows or two columns are linked with probability tending to one. -/
theorem square_sparse (cgm : DenseEnumeration) {η τ δ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hτ1 : τ < η * (1 - η)) (hτ2 : Real.binEntropy τ + τ * Real.log 2 < Real.binEntropy η) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
        |pr n n a a (fun X => 1 ≤ deficiency X ∧ Sparse τ p X) / (2 * A 1 n n a p) - 1| ≤ δ ∧
        |pr n n a a (fun X => deficiency X = 1 ∧ Sparse τ p X) / (2 * A 1 n n a p) - 1| ≤ δ ∧
        1 - δ ≤ pr n n a a (fun X => 1 ≤ deficiency X ∧ Sparse τ p X ∧ (Matching p 1 X ∨ Matching p 1 (transposed X))) /
          pr n n a a (fun X => 1 ≤ deficiency X ∧ Sparse τ p X) ∧
        1 - δ ≤ pr n n a a (fun X => deficiency X = 1 ∧ Sparse τ p X ∧ (Matching p 1 X ∨ Matching p 1 (transposed X))) /
          pr n n a a (fun X => deficiency X = 1 ∧ Sparse τ p X) := by
  obtain ⟨n₀, h⟩ := MarginMatch.square_sparse cgm hη hτ hτ1 hτ2 hδ
  refine ⟨n₀, fun n h1 p p1 p2 a ha => ?_⟩
  have := h n h1 p p1 p2 a ha
  simp only [MarginMatch.Leads, and_assoc] at this
  exact this

end FiniteMath.Verification.MarginMatchRate

#print axioms FiniteMath.Verification.MarginMatchRate.rectangle
#print axioms FiniteMath.Verification.MarginMatchRate.square
#print axioms FiniteMath.Verification.MarginMatchRate.square_minor
#print axioms FiniteMath.Verification.MarginMatchRate.square_sparse

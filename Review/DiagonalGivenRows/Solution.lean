module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.DiagonalGivenRowsProof.MeanY

@[expose] public section

/-! # The effect of a fixed number of prescribed rows on the probability of a diagonal

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Lemma 6.1. A regular table is a binary m x n matrix with
d = δn ones in every row and e = δm ones in every column, with λn ≤ m ≤ n and η ≤ δ ≤ 1 - η. R(H) is the probability that a
uniform column permutation of H has ones on a given diagonal, divided by δ^m. The lemma compares the mean of R over all regular
tables with its mean over those with h prescribed rows. The error o(n^(-2)), uniform in the prescribed rows, is written with ε
and a cutoff for n that depends on λ, η, h, ε only.

The theorem of Canfield, Greenhill and McKay on the number of dense binary tables with given line sums is an explicit hypothesis,
`DenseEnumeration`. It is the only input that is not proved. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalGivenRows
open Finset
open scoped Classical

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- The number of injections that choose a one in each row. -/
def inj {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ :=
  #{f : Fin m → Fin n | Function.Injective f ∧ ∀ i, H i (f i) = true}

/-- R(H) = inj(H) / ((n)_m δ^m). -/
def R {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := inj H / (n.descFactorial m * density n d ^ m)

/-- The conditional expectation of X given E, for a uniform regular table. -/
def mean (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) (X : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, X H) / #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H}

/-- The rows at the places ρ are the rows u. -/
def Given {m n h : ℕ} (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool) (H : Fin m → Fin n → Bool) : Prop :=
  ∀ i, H (ρ i) = u i

/-- The centered row U = u - δ. -/
def centered {n : ℕ} (d : ℕ) (u : Fin n → Bool) (j : Fin n) : ℝ := (if u j then 1 else 0) - density n d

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

/-- Lemma 6.1, display (prescribed): uniformly in the h prescribed rows of weight δn,
E_U R / E R = 1 + (4 δ^4 n^4)^(-1) sum_(i ≠ j) ⟨U_i, U_j⟩^2 + o(n^(-2)). For large n there are such tables and the means are
positive, so that the quotient makes sense. -/
theorem prescribed (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η)
    (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          (∃ H : Fin m → Fin n → Bool, Regular d e H ∧ Given ρ u H) ∧
          0 < mean m n d e (Given ρ u) (R d) ∧ 0 < mean m n d e (fun _ => True) (R d) ∧
          |mean m n d e (Given ρ u) (R d) / mean m n d e (fun _ => True) (R d) -
            (1 + 1 / (4 * density n d ^ 4 * n ^ 4) *
              ∑ i, ∑ j with j ≠ i, (∑ l, centered d (u i) l * centered d (u j) l) ^ 2)| ≤ ε / n ^ 2 := by
  obtain ⟨n₀, h0⟩ := _root_.DiagonalGiven.prescribed cgm h hl hη (_root_.DiagonalGiven.meanY cgm h hl hη) hε
  exact ⟨n₀, fun m n hn hm hmn d e hde h1 h2 ρ u hu => h0 m n hn hm hmn d e hde h1 h2 ρ u hu⟩

end FiniteMath.Verification.DiagonalGivenRows

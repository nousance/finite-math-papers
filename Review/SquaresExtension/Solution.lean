module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SquaresFarProof.Extend

@[expose] public section

/-! # How far the interval of densities can be extended

Companion to Paper 8, What makes a dense random regular digraph singular?, the consequence stated
after Theorem A.1. X is uniform among the binary tables of order n with all line sums a, D is its
deficiency, H is the binary entropy with the natural logarithm, mu = 3 p (1 - p) log 3 and
R = √(n log n). The inequality mu > H holds exactly on an interval (s, 1 - s), and s is the p_* of
the text. The interval [s n, (1 - s) n] of degrees can be extended by C R at each end whenever
0 < C < C_*. Two rows or two columns are linked if they are equal or complementary. The theorem of
Canfield, Greenhill and McKay on dense binary tables with given line sums is the hypothesis
DenseEnumeration of the asymptotic equivalents. -/

noncomputable section
namespace FiniteMath.Verification.SquaresExtension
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

/-- The number s is the left endpoint of the interval where mu > H. -/
def IsEndpoint (s : ℝ) : Prop :=
  0 < s ∧ s < 1 / 6 ∧ ∀ p : ℝ, 0 < p → p < 1 → (Real.binEntropy p < mu p ↔ s < p ∧ p < 1 - s)

/-- The derivative of mu - H at p. -/
def slope (p : ℝ) : ℝ := 3 * (1 - 2 * p) * Real.log 3 - Real.log ((1 - p) / p)

/-- The bound C_* for the extension. -/
def reach (p : ℝ) : ℝ := 2 * Real.sqrt 2 * (p * (1 - p)) * Real.log 3 / slope p

/-- The endpoint exists, and the derivative of mu - H is positive there. -/
theorem endpoint_exists : ∃ s : ℝ, IsEndpoint s ∧ 0 < slope s := by
  obtain ⟨s, h⟩ := SquaresFar.interval_exists
  refine ⟨s, h, ?_⟩
  have := (SquaresFar.interval_extend h.1 h.2.1 h.2.2).1
  rwa [SquaresFar.d1_eq h.1 (by linarith [h.2.1])] at this

/-- The equivalents of the probabilities of D ≥ 1 and D = 1 in the extended interval of degrees. -/
theorem extension_answer (cgm : DenseEnumeration) {s C δ : ℝ} (hs : IsEndpoint s) (hC : 0 < C)
    (hC2 : C < reach s) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : ℕ, s * n - C * scale n ≤ a → a ≤ (1 - s) * n + C * scale n →
      |pr n n a a (fun X => 1 ≤ deficiency X) / lead n a - 1| ≤ δ ∧
        |pr n n a a (fun X => deficiency X = 1) / lead n a - 1| ≤ δ := by
  have e := SquaresFar.d1_eq hs.1 (by linarith [hs.2.1])
  obtain ⟨η, hη, t, t0, t1, n₁, H⟩ := (SquaresFar.interval_extend hs.1 hs.2.1 hs.2.2).2 C hC (by rw [e]; exact hC2)
  obtain ⟨n₂, h⟩ := SquaresFar.end_answer cgm hη t0 t1 hδ
  refine ⟨max n₁ (max n₂ 1), fun n hn a h1 h2 => ?_⟩
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have w := H n (by omega) (a / n) (by rw [le_div_iff₀ nr, sub_mul, div_mul_cancel₀ _ nr.ne']; exact h1)
    (by rw [div_le_iff₀ nr, add_mul, div_mul_cancel₀ _ nr.ne']; exact h2)
  exact h n (by omega) (a / n) w a (by field_simp)

/-- The bound without a link in the extended interval of degrees. -/
theorem extension_no_link {s C : ℝ} (hs : IsEndpoint s) (hC : 0 < C) (hC2 : C < reach s) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : ℕ, s * n - C * scale n ≤ a →
      a ≤ (1 - s) * n + C * scale n →
        pr n n a a (fun X => 1 ≤ deficiency X ∧ ¬ HasLink X) ≤
          Real.exp (-(n * Real.binEntropy (a / n)) - c * scale n) := by
  have e := SquaresFar.d1_eq hs.1 (by linarith [hs.2.1])
  obtain ⟨η, hη, t, t0, t1, n₁, H⟩ := (SquaresFar.interval_extend hs.1 hs.2.1 hs.2.2).2 C hC (by rw [e]; exact hC2)
  obtain ⟨c, c0, n₂, h⟩ := SquaresFar.end_no_link hη t0 t1
  refine ⟨c, c0, max n₁ (max n₂ 1), fun n hn a h1 h2 => ?_⟩
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have w := H n (by omega) (a / n) (by rw [le_div_iff₀ nr, sub_mul, div_mul_cancel₀ _ nr.ne']; exact h1)
    (by rw [div_le_iff₀ nr, add_mul, div_mul_cancel₀ _ nr.ne']; exact h2)
  exact h n (by omega) (a / n) w a (by field_simp)

end FiniteMath.Verification.SquaresExtension

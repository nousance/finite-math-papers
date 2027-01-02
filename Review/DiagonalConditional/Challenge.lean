module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # The fourth moment of a regular table with a bounded number of prescribed rows

Companion to Paper 8 (Forbidding loops in a dense regular digraph), the steps "A bounded number of rows", "Three residual rows" and
"Summing" in the proof of Lemma 6.1. A regular table is a binary m x n matrix with d = δn ones in every row and e = δm ones in every
column, with λn ≤ m ≤ n and η ≤ δ ≤ 1 - η. The rows at h places ρ are prescribed, U_i are their centered versions, X consists of the
other centered rows and M_0 = m - h. An error o(·), uniform in the prescribed rows, is written with ε and a cutoff for n that depends
on h, λ, η, ε only. The theorem of Canfield, Greenhill and McKay on the number of dense binary tables with given line sums is a
hypothesis, `DenseEnumeration`. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalConditional
open Finset Matrix
open scoped Classical

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- s = δ(1 - δ). -/
def var (n d : ℕ) : ℝ := density n d * (1 - density n d)

/-- The conditional expectation of X given E, for a uniform regular table. -/
def mean (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) (X : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, X H) / #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H}

/-- The rows at the places ρ are the rows u. -/
def Given {m n h : ℕ} (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool) (H : Fin m → Fin n → Bool) : Prop :=
  ∀ i, H (ρ i) = u i

/-- The centered row u - δ. -/
def centered {n : ℕ} (d : ℕ) (u : Fin n → Bool) (j : Fin n) : ℝ := (if u j then 1 else 0) - density n d

/-- W = H - δJ. -/
def W {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i => centered d (H i)

/-- Y = tr (W W^t)^2. -/
def Y {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := ((W d H * (W d H)ᵀ) ^ 2).trace

/-- X: the centered rows at the places without a prescribed row. -/
def residual {m n h : ℕ} (d : ℕ) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) : Matrix {i : Fin m // ∀ q, ρ q ≠ i} (Fin n) ℝ :=
  (W d H).submatrix Subtype.val id

/-- Y_X = tr (X X^t)^2. -/
def Y_X {m n h : ℕ} (d : ℕ) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) : ℝ :=
  ((residual d ρ H * (residual d ρ H)ᵀ) ^ 2).trace

/-- r = X^t 1: the column totals of X. -/
def total {m n h : ℕ} (d : ℕ) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) (l : Fin n) : ℝ := ∑ i, residual d ρ H i l

/-- Y_0(M), with s_0 = 1 - 2s. -/
def Y₀ (M n d : ℕ) : ℝ :=
  let s := var n d
  let s₀ := 1 - 2 * s
  ((M : ℝ) ^ 2 * n ^ 2 * s ^ 2 + M ^ 2 * n * s * (M * s - s₀)) / (M - 1)

/-- T_ijk = (A_ik - A_jk)^2 for A = W W^t. -/
def tripleT {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (i j k : Fin m) : ℝ :=
  ((W d H * (W d H)ᵀ) i k - (W d H * (W d H)ᵀ) j k) ^ 2

/-- D_ijk is the sum of W_kl^2 over the columns l where rows i and j differ. -/
def tripleD {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (i j k : Fin m) : ℝ := ∑ l with H i l ≠ H j l, W d H k l ^ 2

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

/-- The sum of T_ijk over the triples of residual rows, i < j and k different from both:
(M_0 - 1) Y_X - M_0^2 n^2 s^2 - |X r|^2 + 2 n s |r|^2. -/
theorem sum_T {m n d e h : ℕ} (hn : 1 ≤ n) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) (hH : Regular d e H) :
    ∑ i : {i : Fin m // ∀ q, ρ q ≠ i}, ∑ j with i < j, ∑ k with k ≠ i ∧ k ≠ j, tripleT d H i j k =
      (((m - h : ℕ) : ℝ) - 1) * Y_X d ρ H - ((m - h : ℕ) : ℝ) ^ 2 * n ^ 2 * var n d ^ 2 -
        ∑ k, (residual d ρ H *ᵥ total d ρ H) k ^ 2 + 2 * n * var n d * ∑ l, total d ρ H l ^ 2 := by
  sorry

/-- The sum of D_ijk over the same triples: sum_l (δ M_0 + r_l)((1 - δ) M_0 - r_l)(M_0 s + (1 - 2δ) r_l - s_0). -/
theorem sum_D {m n h : ℕ} (d : ℕ) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) :
    ∑ i : {i : Fin m // ∀ q, ρ q ≠ i}, ∑ j with i < j, ∑ k with k ≠ i ∧ k ≠ j, tripleD d H i j k =
      ∑ l, (density n d * (m - h : ℕ) + total d ρ H l) * ((1 - density n d) * (m - h : ℕ) - total d ρ H l) *
        ((m - h : ℕ) * var n d + (1 - 2 * density n d) * total d ρ H l - (1 - 2 * var n d)) := by
  sorry

/-- There are tables with the prescribed rows, for all large n, so that the conditional means below make sense. -/
theorem completions (cgm : DenseEnumeration) (h : ℕ) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          ∃ H : Fin m → Fin n → Bool, Regular d e H ∧ Given ρ u H := by
  sorry

/-- E_U ⟨U_i, X_j⟩^2 = n s^2 + o(n) for every residual row j. -/
theorem inner_products (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          ∀ i, ∀ j, (∀ q, ρ q ≠ j) →
            |mean m n d e (Given ρ u) (fun H => (∑ l, centered d (u i) l * centered d (H j) l) ^ 2) - n * var n d ^ 2| ≤ ε * n := by
  sorry

/-- E_U (T_ijk - D_ijk) = 2 n s^2 / (n - 1) + o(1) for three different residual rows. -/
theorem three_rows (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          ∀ i j k, (∀ q, ρ q ≠ i) → (∀ q, ρ q ≠ j) → (∀ q, ρ q ≠ k) → i ≠ j → i ≠ k → j ≠ k →
            |mean m n d e (Given ρ u) (fun H => tripleT d H i j k - tripleD d H i j k) - 2 * n * var n d ^ 2 / (n - 1)| ≤ ε := by
  sorry

/-- E_U Y_X = Y_0(M_0) + M_0^2 s^2 + o(n^2). -/
theorem residual_fourth (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          |mean m n d e (Given ρ u) (Y_X d ρ) - (Y₀ (m - h) n d + ((m - h : ℕ) : ℝ) ^ 2 * var n d ^ 2)| ≤ ε * n ^ 2 := by
  sorry

/-- E_U Y - E Y = sum_(i ≠ j) ⟨U_i, U_j⟩^2 + o(n^2). -/
theorem fourth_change (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          |mean m n d e (Given ρ u) (Y d) - mean m n d e (fun _ => True) (Y d) -
            ∑ i, ∑ j with j ≠ i, (∑ l, centered d (u i) l * centered d (u j) l) ^ 2| ≤ ε * n ^ 2 := by
  sorry

end FiniteMath.Verification.DiagonalConditional

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Paper 2, Section 21: the number `B_k(m,n)` as an expected number of labelled patterns, and the examples that
follow Theorem 21.1. The intentional placeholders are confined to this statement file. The statements were prepared
by the same project as the proofs. -/

noncomputable section
namespace FiniteMath.Verification.LawBlocks
open Finset Matrix
open scoped Classical

/-- The probability of an event for a matrix of independent letters of law `w`. -/
def prob {ι : Type} [Fintype ι] {m n : ℕ} (w : ι → ℝ) (E : Matrix (Fin m) (Fin n) ι → Prop) : ℝ :=
  ∑ X, if E X then ∏ i, ∏ j, w (X i j) else 0

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- The law extended by zero to the whole field. -/
def mass (a : ι → F) (w : ι → ℝ) (y : F) : ℝ := ∑ i, if a i = y then w i else 0

/-- The set of all ratios of two nonzero letters. -/
def ratios (a : ι → F) : Finset F :=
  ((univ : Finset (ι × ι)).filter (fun p => a p.1 ≠ 0 ∧ a p.2 ≠ 0)).image (fun p => a p.1 / a p.2)

/-- The number `D_j(g)`, the probability that `j` letters are the multiples by `g` of one further letter. -/
def D (a : ι → F) (w : ι → ℝ) {j : ℕ} (g : Fin j → ratios a) : ℝ :=
  ∑ x, w x * ∏ i, mass a w ((g i : F) * a x)

/-- The number `W_j` for rows of length `n`. -/
def W (a : ι → F) (w : ι → ℝ) (n j : ℕ) : ℝ := ∑ g : Fin j → ratios a, D a w g ^ n

/-- The number `Z`, the probability that a row of length `n` vanishes. -/
def Z (a : ι → F) (w : ι → ℝ) (n : ℕ) : ℝ := mass a w 0 ^ n

/-- The number `B_k(m,n)`. The sum runs over the numbers `z` of zero rows and `l j` of blocks of size `j+2`, where
`j` runs from `0` to `k-1`, with total loss `k`. The size of a block is one more than its loss, which is `j+1`
here. -/
def B (a : ι → F) (w : ι → ℝ) (k m n : ℕ) : ℝ :=
  ∑ z ∈ range (k+1), ∑ l ∈ Fintype.piFinset (fun _ : Fin k => range (k+1)),
    if z + ∑ j, (j.val+1) * l j = k then
      (m.descFactorial (z + ∑ j, (j.val+2) * l j) : ℝ) /
        (z.factorial * ∏ j, (((j.val+2).factorial : ℝ) ^ l j * (l j).factorial)) *
        Z a w n ^ z * ∏ j, W a w n (j.val+1) ^ l j
    else 0

/-- What a labelled pattern says about one row. -/
inductive Role (a : ι → F) (m : ℕ)
  /-- The row is an anchor or belongs to no block. -/
  | free
  /-- The row vanishes. -/
  | zero
  /-- The row is the multiple by `g` of the row `r`, the anchor of its block. -/
  | copy (r : Fin m) (g : ratios a)

/-- The labelled patterns of total loss `k` on `m` rows. The anchor of a block is its first row. So a block of size
`j+1` has `j` copies, and the loss is the number of rows that are not free. -/
structure Pattern (a : ι → F) (m k : ℕ) where
  role : Fin m → Role a m
  anchor : ∀ i r g, role i = .copy r g → r < i ∧ role r = .free
  loss : #{i | role i ≠ .free} = k

variable {a : ι → F} {m n k : ℕ}

/-- A table satisfies a pattern on its rows. -/
def Pattern.Holds (p : Pattern a m k) (X : Matrix (Fin m) (Fin n) ι) : Prop :=
  ∀ i j, match p.role i with
    | .free => True
    | .zero => a (X i j) = 0
    | .copy r g => a (X i j) = (g : F) * a (X r j)

/-- There are finitely many patterns. -/
instance : Finite (Pattern a m k) := by
  have : Finite (Role a m) := Finite.of_injective
    (fun r : Role a m => (match r with
      | .free => none
      | .zero => some none
      | .copy r g => some (some (r, g)) : Option (Option (Fin m × ratios a))))
    (by rintro (_|_|_) (_|_|_) h <;> simp_all)
  exact Finite.of_injective Pattern.role (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)

instance : Fintype (Pattern a m k) := Fintype.ofFinite _

/-- The number `B_k(m,n)` is the expected number of labelled patterns. -/
theorem expected_number (a : ι → F) (w : ι → ℝ) (hs : ∑ i, w i = 1) (k m n : ℕ) :
    B a w k m n = ∑ p : Pattern a m k, prob w (fun X : Matrix (Fin m) (Fin n) ι => p.Holds X) := by
  sorry

theorem one_dimension (a : ι → F) (w : ι → ℝ) (m n : ℕ) :
    B a w 1 m n = m * Z a w n + m.choose 2 * W a w n 1 := by
  sorry

theorem two_dimensions (a : ι → F) (w : ι → ℝ) (m n : ℕ) :
    B a w 2 m n = m.choose 2 * Z a w n^2 + 3 * m.choose 3 * Z a w n * W a w n 1 + m.choose 3 * W a w n 2 +
      3 * m.choose 4 * W a w n 1^2 := by
  sorry

/-- For fair bits the coefficient of `2^{-nk}` is a Stirling number of the second kind. -/
theorem fair_bits (k m n : ℕ) : B (![0,1] : Fin 2 → F) (fun _ => 1/2) k m n =
    Nat.stirlingSecond (m+1) (m+1-k) * (1/2:ℝ)^(n*k) := by
  sorry

/-- For fair signs the coefficient is `2^k S(m,m-k)`. -/
theorem fair_signs [Algebra ℚ F] (k m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    B (![1,-1] : Fin 2 → F) (fun _ => 1/2) k m n = 2^k * Nat.stirlingSecond m (m-k) * (1/2:ℝ)^(n*k) := by
  sorry

/-- For the coin with heads probability `3/4`, where heads is the letter `1`, the ratio of the last term of `B_2` to
the triple term. -/
theorem biased_coin (m n : ℕ) (hm : 4 ≤ m) :
    (3 * m.choose 4 * W (![0,1] : Fin 2 → F) ![1/4,3/4] n 1^2) / (m.choose 3 * W (![0,1] : Fin 2 → F) ![1/4,3/4] n 2) =
      3 * ((m:ℝ) - 3) / 4 * (25/28)^n := by
  sorry

theorem biased_coin_sizes : (1:ℝ) < 3 * (20 - 3) / 4 * (25/28)^21 ∧ 3 * (20 - 3) / 4 * (25/28:ℝ)^120 < 0.00002 := by
  sorry

end FiniteMath.Verification.LawBlocks

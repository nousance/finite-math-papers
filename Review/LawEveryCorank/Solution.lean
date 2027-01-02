module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.LawEveryProof.Large
public import Review.LawEveryProof.Small

@[expose] public section

/-! Paper 2, Theorem 1.2: the exponential rate for every corank at once, with one cutoff. The law has finitely
many letters `a s`, at least two and all distinct, with positive probabilities `w s`. In the theorem the letters
lie in a field that contains the rational numbers, such as the complex numbers. The lower bound and the
equivalence hold over every field. The proof files do not import the statement file. The
statements were prepared by the same project as the proofs. -/

noncomputable section
namespace FiniteMath.Verification.LawEveryCorank
open Finset Filter Matrix
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- The probability of an event for an `m` by `n` matrix of independent entries, each of which is the letter
`a s` with probability `w s`. -/
def prob (a : ι → F) (w : ι → ℝ) {m n : ℕ} (E : Matrix (Fin m) (Fin n) F → Prop) : ℝ :=
  ∑ X : Matrix (Fin m) (Fin n) ι, if E (X.map a) then ∏ i, ∏ j, w (X i j) else 0

/-- The probability that an `m` by `n` matrix has rank at most `m - k`. -/
def tail (a : ι → F) (w : ι → ℝ) (m n k : ℕ) : ℝ :=
  prob a w fun M : Matrix (Fin m) (Fin n) F => M.rank + k ≤ m

/-- The probability that an `m` by `n` matrix has rank exactly `m - k`. -/
def exactMass (a : ι → F) (w : ι → ℝ) (m n k : ℕ) : ℝ :=
  prob a w fun M : Matrix (Fin m) (Fin n) F => M.rank + k = m

/-- The probability of the letter zero. It is zero if zero is not a letter. -/
def zeroMass (a : ι → F) (w : ι → ℝ) : ℝ := ∑ s, if a s = 0 then w s else 0

/-- The number `M_k`, the larger of the probability that `k` independent letters are zero and the probability
that `k+1` independent letters are equal. -/
def base (a : ι → F) (w : ι → ℝ) (k : ℕ) : ℝ := max (zeroMass a w ^ k) (∑ s, w s ^ (k + 1))

/-- The largest value of `|log (P n k) / (n log M_k) - 1|` for `1 ≤ k ≤ n - 1`. It is zero if there is no such
`k`. -/
def error (a : ι → F) (w : ι → ℝ) (P : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ⨆ k : Set.Icc 1 (n - 1), |Real.log (P n k) / (n * Real.log (base a w k)) - 1|

variable [Nontrivial ι]

/-- Theorem 1.2. The cutoff `n₀` depends on the law and on `ε`, and not on `k` or `m`. The three parts are the
tail for square matrices, rank exactly `n - k`, and the tail for matrices with at most as many rows as columns.
Corank `n` is left out because there the lower bound can fail. -/
theorem every_corank [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ k, 1 ≤ k → k ≤ n - 1 →
        base a w k ^ n ≤ tail a w n n k ∧ tail a w n n k ≤ base a w k ^ ((1 - ε) * n)) ∧
      (∀ k, 1 ≤ k → k ≤ n - 1 →
        base a w k ^ ((1 + ε) * n) ≤ exactMass a w n n k ∧ exactMass a w n n k ≤ base a w k ^ ((1 - ε) * n)) ∧
      ∀ m k, 1 ≤ k → k < m → m ≤ n →
        base a w k ^ n ≤ tail a w m n k ∧ tail a w m n k ≤ base a w k ^ ((1 - ε) * n) := by
  have hS : FiniteMath.LawEvery.SmallBound a w := FiniteMath.LawEvery.Small.small_bound a ha w hw hs
  have hE := FiniteMath.LawEvery.every_of_large_small a w hw hs (FiniteMath.LawEvery.large_bound a ha w hw hs) hS
  have ht (m n k : ℕ) : tail a w m n k = FiniteMath.LawEvery.tail a w m n k :=
    Fintype.sum_congr _ _ fun _ => FiniteMath.LawEvery.ite_iff Iff.rfl _
  have he (m n k : ℕ) : exactMass a w m n k = FiniteMath.LawEvery.exactMass a w m n k :=
    Fintype.sum_congr _ _ fun _ => FiniteMath.LawEvery.ite_iff Iff.rfl _
  simp only [ht, he]
  exact FiniteMath.LawEvery.every_corank a ha w hw hs hE ε hε hε'

/-- The lower bound for the tail, which is elementary, holds for all `1 ≤ k < m ≤ n`, without a cutoff. The case
`m = n` is the one for square matrices. -/
theorem lower_bound (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (m n k : ℕ) (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) :
    base a w k ^ n ≤ tail a w m n k := by
  rw [show tail a w m n k = FiniteMath.LawEvery.tail a w m n k from
    Fintype.sum_congr _ _ fun _ => FiniteMath.LawEvery.ite_iff Iff.rfl _]
  exact FiniteMath.LawEvery.lower_bound a w (fun s => (hw s).le) hs m n k hkm

/-- The form with the supremum: the largest relative error over `1 ≤ k ≤ n - 1` tends to zero, for rank at most
`n - k` and for rank exactly `n - k`. -/
theorem relative_error [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) :
    Tendsto (error a w fun n k => tail a w n n k) atTop (𝓝 0) ∧
    Tendsto (error a w fun n k => exactMass a w n n k) atTop (𝓝 0) := by
  have hS : FiniteMath.LawEvery.SmallBound a w := FiniteMath.LawEvery.Small.small_bound a ha w hw hs
  have hE := FiniteMath.LawEvery.every_of_large_small a w hw hs (FiniteMath.LawEvery.large_bound a ha w hw hs) hS
  have ht : (fun n k => tail a w n n k) = fun n k => FiniteMath.LawEvery.tail a w n n k :=
    funext fun n => funext fun k => Fintype.sum_congr _ _ fun _ => FiniteMath.LawEvery.ite_iff Iff.rfl _
  have he : (fun n k => exactMass a w n n k) = fun n k => FiniteMath.LawEvery.exactMass a w n n k :=
    funext fun n => funext fun k => Fintype.sum_congr _ _ fun _ => FiniteMath.LawEvery.ite_iff Iff.rfl _
  rw [ht, he]
  exact FiniteMath.LawEvery.relative_error a ha w hw hs hE

/-- The equivalence in Theorem 1.2. Let `P n k` be any numbers that satisfy the lower bound with exponent
`(1 + ε) n`, for every `ε` and with one cutoff for all `k`. Then the upper bound with exponent `(1 - ε) n`, again for
every `ε` and with one cutoff for all `k`, holds if and only if the supremum tends to zero. The hypothesis is weaker
than the lower bound with exponent `n`, so this covers the tail and also rank exactly `n - k`. -/
theorem upper_iff_error (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (P : ℕ → ℕ → ℝ)
    (hP : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k, 1 ≤ k → k ≤ n - 1 →
      base a w k ^ ((1 + ε) * n) ≤ P n k) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k, 1 ≤ k → k ≤ n - 1 →
      P n k ≤ base a w k ^ ((1 - ε) * n)) ↔ Tendsto (error a w P) atTop (𝓝 0) := by
  exact FiniteMath.LawEvery.upper_iff_error a ha w hw hs P hP

end FiniteMath.Verification.LawEveryCorank

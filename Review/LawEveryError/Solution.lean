module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.LawEveryProof.Additive

@[expose] public section

/-! Paper 2, Proposition 16.5: at corank `⌊n/2⌋` the logarithm of the probability exceeds `n log M_k` by at least
`n log 2 - O(log n)`, for every law. So the rate has no error `o(n)` that serves all coranks. The law has finitely
many letters `a s`, at least two and all distinct, with positive probabilities `w s`. They may lie in any field,
such as the complex numbers. The proof files do not import the statement file. The statements were prepared by the
same project as the proofs. -/

noncomputable section
namespace FiniteMath.Verification.LawEveryError
open Finset Filter Matrix
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- The probability that an `n` by `n` matrix of independent entries, each of which is the letter `a s` with
probability `w s`, has rank at most `n - k`. -/
def tail (a : ι → F) (w : ι → ℝ) (n k : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι, if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0

/-- The number `M_k`, the larger of the probability that `k` independent letters are zero and the probability
that `k+1` independent letters are equal. -/
def base (a : ι → F) (w : ι → ℝ) (k : ℕ) : ℝ :=
  max ((∑ s, if a s = 0 then w s else 0) ^ k) (∑ s, w s ^ (k + 1))

variable [Nontrivial ι]

/-- The first assertion. Here `n / 2` is rounded down, and `O(log n)` means at most `C log n` for all large `n`. -/
theorem half_corank (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      n * Real.log (base a w (n / 2)) + n * Real.log 2 - C * Real.log n ≤ Real.log (tail a w n (n / 2)) := by
  exact FiniteMath.LawEvery.half_corank a ha w hw hs

/-- The second assertion. No numbers `r n` with `r n / n → 0` bound the error of the rate for all `k` from `1` to
`n - 1`, not even for large `n` only. This is the error of the logarithm itself. In Theorem 1.2 the error is divided
by `n |log M_k|`, which for large `k` is much larger than `n`. -/
theorem no_common_error (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) :
    ¬∃ r : ℕ → ℝ, Tendsto (fun n : ℕ => r n / n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k, 1 ≤ k → k ≤ n - 1 →
        |Real.log (tail a w n k) - n * Real.log (base a w k)| ≤ r n := by
  exact FiniteMath.LawEvery.no_common_error a ha w hw hs

end FiniteMath.Verification.LawEveryError

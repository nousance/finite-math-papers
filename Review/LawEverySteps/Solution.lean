module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.LawEveryProof.Large
public import Review.LawEveryProof.Small

@[expose] public section

/-! Paper 2, the numbered statements of the section "Every corank at once" on the way to Theorem 1.2: the display
(40), Propositions 16.1 and 16.2, Corollary 16.3 and Lemma 16.4. The law has finitely many distinct letters `a s`
with probabilities `w s`, and `p` is the largest of these. In the display, the propositions and the corollary there
are at least two letters, and all probabilities are positive. In the propositions and the corollary the letters also
lie in a field that contains the rational numbers, such as the complex numbers. The proof files do not
import the statement file. The statements were prepared by the same project as the proofs. -/

noncomputable section
namespace FiniteMath.Verification.LawEverySteps
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- The probability that an `n` by `n` matrix of independent entries, each of which is the letter `a s` with
probability `w s`, has rank at most `n - k`. -/
def tail (a : ι → F) (w : ι → ℝ) (n k : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι, if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0

/-- The largest probability `p` of a letter. -/
def largest (w : ι → ℝ) : ℝ := ⨆ s, w s

/-- The number `M_k`, the larger of the probability that `k` independent letters are zero and the probability
that `k+1` independent letters are equal. -/
def base (a : ι → F) (w : ι → ℝ) (k : ℕ) : ℝ :=
  max ((∑ s, if a s = 0 then w s else 0) ^ k) (∑ s, w s ^ (k + 1))

/-- Lemma 16.4, Odlyzko's bound in this form: a nonempty affine subspace of `F^t` of dimension `d` has probability
at most `p^(t-d)`. The field `F` is arbitrary, and probabilities may be zero. -/
theorem affine_mass (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hs : ∑ s, w s = 1) (t : ℕ) (V : AffineSubspace F (Fin t → F)) (hV : (V : Set (Fin t → F)).Nonempty) :
    (∑ x : Fin t → ι, if (fun i => a (x i)) ∈ V then ∏ i, w (x i) else 0) ≤
      largest w ^ (t - Module.finrank F V.direction) := by
  exact FiniteMath.LawEvery.affine_mass a ha w hw hs t V

variable [Nontrivial ι]

/-- The display (40): `p^(d+1) ≤ M_d ≤ p^d`. So `log M_d` is `d log p` times a factor between `1` and `1 + 1/d`. In
this sense the base `M_k` of Theorem 1.2 and the base `p^k` of the statements below agree for large `k`. Their
quotient need not tend to one. The field `F` is arbitrary. -/
theorem base_bounds (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (d : ℕ) (hd : 1 ≤ d) :
    largest w ^ (d + 1) ≤ base a w d ∧ base a w d ≤ largest w ^ d := by
  exact FiniteMath.LawEvery.base_bounds a ha w hw hs d

variable [Algebra ℚ F]

/-- Proposition 16.1, the bound for coranks proportional to the size. -/
theorem large_corank (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ n → k ≤ n →
      tail a w n k ≤ (n + 1) * C ^ n * largest w ^ ((n : ℝ) * k - γ * (n : ℝ) ^ 2) := by
  exact FiniteMath.LawEvery.large_bound a ha w hw hs γ hγ hγ'

/-- Proposition 16.2, the bound for coranks up to a small fraction of the size. -/
theorem small_corank (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 8) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ρ * n →
      tail a w n k ≤ largest w ^ ((1 - 6 * δ) * n * k) := by
  exact FiniteMath.LawEvery.Small.small_bound a ha w hw hs δ hδ hδ'

/-- Corollary 16.3, the base `p` at every corank from `1` to `n`. -/
theorem every_corank_largest (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ k : ℕ, 1 ≤ k → k ≤ n →
      tail a w n k ≤ largest w ^ ((1 - ε) * n * k) := by
  exact FiniteMath.LawEvery.every_of_large_small a w hw hs (FiniteMath.LawEvery.large_bound a ha w hw hs)
    (fun δ hδ hδ' => small_corank a ha w hw hs δ hδ hδ') ε hε hε'

end FiniteMath.Verification.LawEverySteps

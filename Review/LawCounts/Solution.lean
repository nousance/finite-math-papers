module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Review.LawCountsProof.Sparse
public import Review.LawCountsProof.Stirling

@[expose] public section

/-! Paper 2, two counts: the local estimate for a multinomial law in the proof of Corollary 12.1, and the bound in
display (47) of Section 20 for the number of sparse vectors. The proofs are in the modules of
`LawCountsProof`. This file does not import the statement file. -/

noncomputable section
namespace FiniteMath.Verification.LawCounts
open Finset
open scoped Classical

/-! ## The local multinomial estimate -/

variable {ι : Type} [Fintype ι]

/-- The probability that `N` independent draws of law `w` give the letter `x` exactly `c x` times, for all `x`. -/
def countProb (w : ι → ℝ) (N : ℕ) (c : ι → ℕ) : ℝ :=
  ∑ f : Fin N → ι, if ∀ x, #{i | f i = x} = c x then ∏ i, w (f i) else 0

/-- The square `‖y‖²_μ = ∑ y_x² / μ(x)`. -/
def normSq (w : ι → ℝ) (y : ι → ℝ) : ℝ := ∑ x, y x^2 / w x

/-- The approximation in the text. Here `a₀` is the number of letters. -/
def gaussian (w : ι → ℝ) (N : ℕ) (y : ι → ℝ) : ℝ :=
  (2 * Real.pi * N)^(-((Fintype.card ι : ℝ) - 1)/2) * (∏ x, w x)^(-(1/2) : ℝ) * Real.exp (-normSq w y / 2)

/-- For `N = n² - O(n)` draws, the probability of the counts `N μ + n y` with bounded `y` is the approximation times
`1 + o(1)`, uniformly. The vector `y` is determined by the integral counts, and its entries have sum zero because the
counts have sum `N`. -/
theorem local_multinomial (w : ι → ℝ) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (D R ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, |(N:ℝ) - (n:ℝ)^2| ≤ D * n → ∀ c : ι → ℕ, ∑ x, c x = N →
      ∀ y : ι → ℝ, (∀ x, (c x : ℝ) = N * w x + n * y x) → (∀ x, |y x| ≤ R) →
        |countProb w N c / gaussian w N y - 1| ≤ ε :=
  JSS.Counts.local_uniform hw hs D R ε hε

/-! ## The number of sparse vectors -/

/-- The number `N_τ(n)` of nonzero vectors of weight at most `τ n` over the field with `q` elements. -/
def sparse (q : ℕ) (τ : ℝ) (n : ℕ) : ℕ :=
  Nat.card {y : Fin n → ZMod q // y ≠ 0 ∧ (#{i | y i ≠ 0} : ℝ) ≤ τ * n}

/-- The entropy of a bit that is one with probability `τ`. -/
def Ent (τ : ℝ) : ℝ := -τ * Real.log τ - (1-τ) * Real.log (1-τ)

/-- Display (47), both inequalities. -/
theorem sparse_count (q : ℕ) (hq : q.Prime) (τ : ℝ) (hτ : 0 < τ) (hτ2 : τ ≤ 1/2) (n : ℕ) :
    (sparse q τ n : ℝ) ≤ (q:ℝ)^(τ * n) * ∑ i ∈ (range (n+1)).filter (fun i : ℕ => (i:ℝ) ≤ τ * n), (n.choose i : ℝ) ∧
      (q:ℝ)^(τ * n) * ∑ i ∈ (range (n+1)).filter (fun i : ℕ => (i:ℝ) ≤ τ * n), (n.choose i : ℝ) ≤
        Real.exp (n * (Ent τ + τ * Real.log q)) :=
  ⟨JSS.Counts.sparse_first hq n,JSS.Counts.sparse_second hq hτ hτ2 n⟩

end FiniteMath.Verification.LawCounts

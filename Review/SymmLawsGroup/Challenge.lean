module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # The cost of grouping

Low rank at fixed edge density and prescribed entry counts, Proposition 7.1: lower bounds, uniform in
the rank, for the probability that a symmetric or alternating matrix with independent entries from
a finite complex alphabet has rank `t`, or rank at most `t`. No outside theorem is assumed. -/

noncomputable section
namespace FiniteMath.Verification.SymmLawsGroup
open Matrix Finset
open scoped Classical

/-- The three models of Section 4: symmetric with free diagonal, symmetric with zero diagonal, and
alternating. -/
inductive Model | free | hollow | alternating

/-- The matrix with entry `l (ω (i,j))` at each position `i < j`, reflected with the transpose sign of
the model. The diagonal entry is `l (ω (i,i))` in the free model and zero in the other two. Letters
at the remaining positions are not read. -/
def matrixOf {k : ℕ} (l : Fin k → ℂ) (T : Model) {n : ℕ} (ω : Fin n × Fin n → Fin k) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i < j then l (ω (i, j))
    else if j < i then (match T with | .alternating => -l (ω (j, i)) | _ => l (ω (j, i)))
    else match T with | .free => l (ω (i, i)) | _ => 0

/-- The probability that the matrix has rank `t` (`exactRank = true`) or rank at most `t`, when the
letters at all positions are independent and the `i`-th letter has probability `p i`. -/
def prob {k : ℕ} (l : Fin k → ℂ) (p : Fin k → ℝ) (T : Model) (n t : ℕ) (exactRank : Bool) : ℝ :=
  ∑ ω : Fin n × Fin n → Fin k,
    if (if exactRank then (matrixOf l T ω).rank = t else (matrixOf l T ω).rank ≤ t) then ∏ e, p (ω e) else 0

/-- `I = -log₂ P(rk A ⋄ t)`. -/
def cost {k : ℕ} (l : Fin k → ℂ) (p : Fin k → ℝ) (T : Model) (n t : ℕ) (exactRank : Bool) : ℝ :=
  -Real.logb 2 (prob l p T n t exactRank)

/-- The leading term `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

/-- `q = max_i p_i`. -/
def top {k : ℕ} (p : Fin k → ℝ) : ℝ := ⨆ i, p i

/-- `I₀ = (M - F(n,t)) log₂ (1/q)` with `M = n(n-1)/2`. -/
def ideal {k : ℕ} (p : Fin k → ℝ) (n t : ℕ) : ℝ := ((n:ℝ)*(n-1)/2 - lead n t) * Real.logb 2 (1/top p)

/-- A primitive linear relation on the alphabet: integers of sum one with `∑ z_i l_i = 0`. -/
def Primitive {k : ℕ} (l : Fin k → ℂ) : Prop :=
  ∃ z : Fin k → ℤ, ∑ i, z i = 1 ∧ ∑ i, (z i : ℂ) * l i = 0

/-- Proposition 7.1, first sentence: in the free model, or with a zero of maximum probability in the
other two, `I ≤ I₀ + O(n)` for `2 ≤ t ≤ n`. Exact odd alternating rank is excluded. The probability is
positive, so that `I` is finite. -/
theorem zero_or_free {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℂ) (hl : Function.Injective l) (p : Fin k → ℝ)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (T : Model) (hT : T = .free ∨ ∃ i, l i = 0 ∧ p i = top p) :
    ∃ K : ℝ, ∀ (n t : ℕ) (exactRank : Bool), 2 ≤ t → t ≤ n → (T = .alternating → exactRank = true → Even t) →
      0 < prob l p T n t exactRank ∧ cost l p T n t exactRank ≤ ideal p n t + K*n := by
  sorry

/-- Proposition 7.1, second sentence: zero is present with less than the maximum probability in the
hollow or alternating model. Then `I ≤ I₀ + O(nh + n²/h)` for `2 ≤ h ≤ t`, with `t - h` even when the
exact rank is sought and `h` even in the alternating case. -/
theorem smaller_zero {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℂ) (hl : Function.Injective l) (p : Fin k → ℝ)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (T : Model) (hT : T ≠ .free) (h0 : ∃ i, l i = 0 ∧ p i < top p) :
    ∃ K : ℝ, ∀ (n t h : ℕ) (exactRank : Bool), 2 ≤ h → h ≤ t → t ≤ n → (exactRank = true → Even (t - h)) →
      (T = .alternating → Even h) →
      0 < prob l p T n t exactRank ∧ cost l p T n t exactRank ≤ ideal p n t + K*((n:ℝ)*h + (n:ℝ)^2/h) := by
  sorry

/-- Proposition 7.1, last sentence, display (cost): the hollow symmetric model without zero, under a
primitive relation. For `C_L` depending on the alphabet and `e` only, and `C_L n^(1-e) ≤ t ≤ n`,
`I ≤ I₀ + O(n^((2+e)/(1+e)) + n (n/t)^(1/e))`. The text takes `e = 1/3`, and `e = 1/2` for rational
alphabets. Here every `0 < e ≤ 1/2` is allowed for every alphabet. -/
theorem no_zero {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℂ) (hl : Function.Injective l) (h0 : ∀ i, l i ≠ 0)
    (hz : Primitive l) (e : ℝ) (e0 : 0 < e) (e1 : e ≤ 1/2) :
    ∃ CL : ℝ, 0 < CL ∧ ∀ p : Fin k → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 →
      ∃ K : ℝ, ∀ (n t : ℕ) (exactRank : Bool), 1 ≤ n → CL*(n:ℝ)^(1-e) ≤ t → t ≤ n →
        0 < prob l p .hollow n t exactRank ∧
        cost l p .hollow n t exactRank ≤ ideal p n t + K*((n:ℝ)^((2+e)/(1+e)) + n*((n:ℝ)/t)^(1/e)) := by
  sorry

end FiniteMath.Verification.SymmLawsGroup

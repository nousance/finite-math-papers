module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # Independent entries at positive rank fractions

Low rank at fixed edge density and prescribed entry counts, Theorem 4.2 and the limit stated after its
proof. The bounded-torsion Freiman-Ruzsa theorem at one prime is a hypothesis. Bukh's theorem is not:
the necessity of the primitive relation is proved here. -/

noncomputable section
namespace FiniteMath.Verification.SymmLawsIid
open Matrix Finset
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℝ) : ℝ := Real.logb 2 (s+2)

/-- `ω_s = sqrt (log₂ (2 T_s) / T_s)`. -/
def omega (s : ℝ) : ℝ := Real.sqrt (Real.logb 2 (2 * bigT s) / bigT s)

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

/-- The hypotheses of the three models: none for the free diagonal, a primitive relation for the zero
diagonal, a zero letter for alternating matrices. -/
def Eligible {k : ℕ} (l : Fin k → ℂ) : Model → Prop
  | .free => True
  | .hollow => Primitive l
  | .alternating => ∃ i, l i = 0

/-- The estimate (mass) for one rank relation at rank fractions at least `η`: with constants that depend on
`l`, `p`, `η` only, for `n ≥ n₀` and `ηn ≤ t ≤ n` the probability is positive and
`|-log₂ P(rk A ⋄ t) - (M - F(n,t)) log₂ (1/q)| ≤ K n² ω_t`. Exact odd alternating rank is excluded. -/
def Rate {k : ℕ} (l : Fin k → ℂ) (p : Fin k → ℝ) (T : Model) (exactRank : Bool) (η : ℝ) : Prop :=
  ∃ (n₀ : ℕ) (K : ℝ), ∀ n t : ℕ, n₀ ≤ n → η * n ≤ t → t ≤ n →
    (T = .alternating → exactRank = true → Even t) →
    0 < prob l p T n t exactRank ∧ |cost l p T n t exactRank - ideal p n t| ≤ K*((n:ℝ)^2*omega t)

/-- Theorem 4.2, the estimate, in the three models and for both rank relations. -/
theorem independent (r : ℕ) [Fact r.Prime] (Cf : ℕ) (hFR : FreimanRuzsa r Cf) {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℂ)
    (hl : Function.Injective l) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (T : Model)
    (hT : Eligible l T) (exactRank : Bool) (η : ℝ) (η0 : 0 < η) : Rate l p T exactRank η := by
  sorry

/-- Theorem 4.2, the criterion: for the hollow symmetric model and any law with support `l`, the estimate
holds at every fixed positive rank fraction if and only if the alphabet has a primitive relation. This
is true for each of the two rank relations. -/
theorem criterion (r : ℕ) [Fact r.Prime] (Cf : ℕ) (hFR : FreimanRuzsa r Cf) {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℂ)
    (hl : Function.Injective l) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (exactRank : Bool) :
    (∀ η : ℝ, 0 < η → Rate l p .hollow exactRank η) ↔ Primitive l := by
  sorry

/-- The obstruction behind the necessity, attributed to Bukh in the text: a square matrix of order `n`
with zero diagonal, off-diagonal entries in an alphabet of `k` letters without a primitive relation, and
rank at most `t` has `n ≤ k(t+1)`. No symmetry is assumed. -/
theorem obstruction {k : ℕ} (hk : 1 ≤ k) (l : Fin k → ℂ) (hl : ¬ Primitive l) (n t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (h0 : ∀ i, A i i = 0) (hA : ∀ i j, i ≠ j → A i j ∈ Set.range l) (hr : A.rank ≤ t) : n ≤ k*(t+1) := by
  sorry

/-- The limiting cost per `n²` when `t/n → ρ > 0`. -/
theorem limiting_cost (r : ℕ) [Fact r.Prime] (Cf : ℕ) (hFR : FreimanRuzsa r Cf) {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℂ)
    (hl : Function.Injective l) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (T : Model)
    (hT : Eligible l T) (exactRank : Bool) (ρ : ℝ) (ρ0 : 0 < ρ) (t : ℕ → ℕ) (htn : ∀ n, t n ≤ n)
    (ht : Filter.Tendsto (fun n => (t n : ℝ)/n) Filter.atTop (nhds ρ))
    (he : T = .alternating → exactRank = true → ∀ n, Even (t n)) :
    Filter.Tendsto (fun n => cost l p T n (t n) exactRank / (n:ℝ)^2) Filter.atTop
      (nhds (Real.logb 2 (1/top p) * min ((1-ρ^2)/2) ((1-ρ/2)^2/2))) := by
  sorry

/-- The other direction in Section 7: `I ≥ I₀ - O(n t ω_t)` for all `2 ≤ t ≤ n`, every model and both rank
relations, whenever the probability is positive (otherwise `I` is infinite). -/
theorem cost_lower (r : ℕ) [Fact r.Prime] (Cf : ℕ) (hFR : FreimanRuzsa r Cf) {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℂ)
    (hl : Function.Injective l) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) :
    ∃ K : ℝ, ∀ (n t : ℕ) (T : Model) (exactRank : Bool), 2 ≤ t → t ≤ n → 0 < prob l p T n t exactRank →
      ideal p n t - K*((n:ℝ)*t*omega t) ≤ cost l p T n t exactRank := by
  sorry

end FiniteMath.Verification.SymmLawsIid

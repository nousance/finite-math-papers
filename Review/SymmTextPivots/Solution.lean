module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmTextPivotProof.Typical

@[expose] public section

/-! # The typical number of completions of a pivot

Paper 11, completions in Theorem 9.2. Rank is over ℚ. The parameter `hollow` forces zeros on
the diagonal when it is true. The law is uniform on the symmetric binary matrices of rank exactly
`t`; probabilities are written as inequalities between numbers of matrices. The bounded-torsion
Freiman-Ruzsa theorem at one prime is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmTextPivots
open Finset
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

/-- The leading term `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

def rational {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good {n : ℕ} (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

/-- The matrices counted by `N(n, = t)`, `N(n, ≤ t)` and by `N₀`. -/
def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

/-- `T` is an invertible principal `t`-pivot of `X`. -/
def IsPivot {n : ℕ} (t : ℕ) (X : Board n) (T : Finset (Fin n)) : Prop :=
  T.card = t ∧ IsUnit ((rational X).submatrix (fun i : T => i.1) (fun i : T => i.1))

/-- The completions of the block of `X` at `T`: the matrices of rank exactly `t`, with the same
diagonal convention, that have the same block at `T`. -/
def completions {n : ℕ} (t : ℕ) (hollow : Bool) (X : Board n) (T : Finset (Fin n)) : Finset (Board n) :=
  (family n t hollow true).filter fun Y => ∀ i ∈ T, ∀ j ∈ T, Y i j = X i j

/-- Above the crossing: at each tolerance `ζ`, uniformly for `t/n ≥ κ > 4/5`, all but a fraction
`2^(-c n²)` of the matrices have `|log₂ C| ≤ ζ n²` for every invertible principal `t`-pivot. -/
theorem typical_high (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (κ : ℝ) (hκ : 4/5 < κ)
    (ζ : ℝ) (ζ0 : 0 < ζ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow : Bool), n₀ ≤ n → κ ≤ (t:ℝ)/n → t ≤ n →
      (((family n t hollow true).filter fun X => ∃ T, IsPivot t X T ∧
        ¬ |Real.logb 2 (completions t hollow X T).card| ≤ ζ*(n:ℝ)^2).card : ℝ) ≤
        (2:ℝ)^(-(c*(n:ℝ)^2)) * (family n t hollow true).card := by
  obtain ⟨c, c0, n₀, h⟩ := FiniteMath.SymmText.high p Cf hFR hκ ζ ζ0
  refine ⟨c, c0, max n₀ 1, fun n t hollow hn h1 h2 => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
  exact h n t hollow ((le_max_left _ _).trans hn) ((le_div_iff₀ n0).1 h1) h2

/-- Below the crossing: at each tolerance `ζ`, uniformly for `t/n` in a compact interval inside
`(0, 4/5)`, all but a fraction `2^(-c n²)` of the matrices have
`|log₂ C - t(n-t)/2| ≤ ζ n²` for every invertible principal `t`-pivot. -/
theorem typical_low (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (κ₀ κ₁ : ℝ)
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) (ζ : ℝ) (ζ0 : 0 < ζ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow : Bool), n₀ ≤ n → κ₀ ≤ (t:ℝ)/n → (t:ℝ)/n ≤ κ₁ →
      (((family n t hollow true).filter fun X => ∃ T, IsPivot t X T ∧
        ¬ |Real.logb 2 (completions t hollow X T).card - (t:ℝ)*(n-t)/2| ≤ ζ*(n:ℝ)^2).card : ℝ) ≤
        (2:ℝ)^(-(c*(n:ℝ)^2)) * (family n t hollow true).card := by
  obtain ⟨c, c0, n₀, h⟩ := FiniteMath.SymmText.low p Cf hFR h₀ h₁ ζ ζ0
  refine ⟨c, c0, max n₀ 1, fun n t hollow hn h1 h2 => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
  exact h n t hollow ((le_max_left _ _).trans hn) ((le_div_iff₀ n0).1 h1) ((div_le_iff₀ n0).1 h2)

end FiniteMath.Verification.SymmTextPivots

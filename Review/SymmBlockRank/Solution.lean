module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmBlockRankProof.Final

@[expose] public section

/-! # A large principal block of small rank

Paper 11, the principal block in Theorem 9.2 for fair bits below the crossing. Rank is over
ℚ. The parameter `hollow` forces a zero diagonal when true, and `exactRank` asks for rank exactly
`t` when it is true and for rank at most `t` otherwise. The bounded-torsion Freiman-Ruzsa
theorem at one prime is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmBlockRank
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

/-- `X` has a principal block of order `m` and rank at most `r`. -/
def HasBlock {n : ℕ} (X : Board n) (m : ℕ) (r : ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card = m ∧
    (((rational X).submatrix (fun i : S => i.1) (fun i : S => i.1)).rank : ℝ) ≤ r

/-- At scale `ω_t`, for each compact interval `[κ₀, κ₁]` inside `(0, 4/5)` there are `c, C > 0` such
that, for all large `n`, whenever `t/n ∈ [κ₀, κ₁]` and `ω_t ≤ u ≤ c`, fewer than `2^(F(n,t) - u n²)`
matrices of rank at most `t` (or of rank exactly `t`) lack a principal block of order
`n - ⌊t/2⌋` and rank at most `C sqrt(u) n`. -/
theorem block_rank (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (κ₀ κ₁ : ℝ)
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool) (u : ℝ), n₀ ≤ n →
      κ₀ ≤ (t:ℝ)/n → (t:ℝ)/n ≤ κ₁ → omega t ≤ u → u ≤ c →
      (((family n t hollow exactRank).filter fun X =>
        ¬ HasBlock X (n - t/2) (C*Real.sqrt u*n)).card : ℝ) < (2:ℝ)^(lead n t - u*(n:ℝ)^2) := by
  obtain ⟨c, C, c0, C0, n₀, h⟩ := FiniteMath.SymmBlockRank.block_rank_theorem p Cf hFR h₀ h₁
  refine ⟨c, C, c0, C0, max n₀ 1, fun n t hollow ex u hn h1 h2 h3 h4 => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
  refine h n t hollow ex u ((le_max_left _ _).trans hn) ((le_div_iff₀ n0).1 h1) ((div_le_iff₀ n0).1 h2) h3 h4 _
    (filter_subset _ _) fun X hX => (mem_filter.1 hX).2

end FiniteMath.Verification.SymmBlockRank

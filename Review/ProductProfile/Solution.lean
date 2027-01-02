module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.ProductProfileProof.Final

@[expose] public section

/-! # The number of positive entries

`N d` is the number of positions `(i, j)` with a positive entry `C_d(i, j)`. Divided by
`d^2 2^d` it is close to a function of the ratio of `d` to a power of two, so it has different
limits along different sequences of ranks. -/

noncomputable section
namespace FiniteMath.Verification.ProductProfile

open Filter Asymptotics Topology

/-- A zero-one matrix with distinct nonzero rows and distinct nonzero columns. -/
def Basic {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : Prop :=
  (∀ x y, M x y = 0 ∨ M x y = 1) ∧ Function.Injective M.row ∧ Function.Injective M.col ∧
    (∀ x, M.row x ≠ 0) ∧ ∀ y, M.col y ≠ 0

/-- `C_d(i,j)`. -/
def C (d i j : ℕ) : ℕ := {M : Matrix (Fin i) (Fin j) ℝ | Basic M ∧ M.rank = d}.ncard

/-- The number of positive entries. -/
def N (d : ℕ) : ℕ := {p : ℕ × ℕ | 0 < C d p.1 p.2}.ncard

/-- The largest power of two up to `2d/3`, divided by `d`. The exponent is an integer. -/
def l (d : ℕ) : ℝ := (2 : ℝ)^⌊Real.logb 2 (2*d/3)⌋ / d

/-- There are finitely many positive entries. -/
theorem finite (d : ℕ) : {p : ℕ × ℕ | 0 < C d p.1 p.2}.Finite := by
  exact SignProjection.Profile.positions_finite d

/-- The range of `l`. -/
theorem range {d : ℕ} (h : 1 ≤ d) : 1/3 < l d ∧ l d ≤ 2/3 := by
  exact SignProjection.Profile.level_range h

/-- The leading term. The two cases agree at `l = 1/2`. -/
theorem profile : (fun d : ℕ => (N d : ℝ) / ((d : ℝ)^2 * 2^d) -
      (3/8 + (1 - 2 * l d)^2 / (24 * l d) *
        if l d ≤ 1/2 then 7 * l d - 2 else 4 - 5 * l d)) =O[atTop]
    fun d : ℕ => Real.log d / d := by
  exact SignProjection.Profile.share_bigO

/-- The limit along the powers of two. -/
theorem powers : Tendsto (fun j : ℕ => (N (2^j) : ℝ) / (((2^j : ℕ) : ℝ)^2 * 2^(2^j))) atTop
    (𝓝 (3/8)) := by
  exact SignProjection.Profile.limit_two

/-- The limit along three times the powers of two. -/
theorem triples : Tendsto (fun j : ℕ => (N (3 * 2^j) : ℝ) /
    (((3 * 2^j : ℕ) : ℝ)^2 * 2^(3 * 2^j))) atTop (𝓝 (41/108)) := by
  exact SignProjection.Profile.limit_three

end FiniteMath.Verification.ProductProfile

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.FieldTheory.Finiteness
public import Review.SquaresKernelProof.Kernel

@[expose] public section

/-! # The kernel of an integer matrix modulo q

Companion to Paper 8, What makes a dense random regular digraph singular?, the elementary determinant
fact at the start of Section 4.3. U is an integer square matrix with a nonzero determinant. -/

noncomputable section
namespace FiniteMath.Verification.SquaresKernel
open Finset
open scoped Classical

/-- Reduction modulo q. -/
def reduced {m : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) (ZMod q) :=
  U.map (Int.cast : ℤ → ZMod q)

/-- The kernel modulo q has at most |det U| elements. -/
theorem kernel_card {m q : ℕ} [NeZero q] (U : Matrix (Fin m) (Fin m) ℤ) (hU : U.det ≠ 0) :
    Nat.card {x : Fin m → ZMod q // (reduced q U).mulVec x = 0} ≤ U.det.natAbs := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine le_trans (le_of_eq ?_) (SquaresKr.kernel_card (q := q) U hU)
  congr!

/-- The rank deficit modulo a prime P is at most log |det U| / log P. -/
theorem rank_deficit {m P : ℕ} [Fact P.Prime] (U : Matrix (Fin m) (Fin m) ℤ) (hU : U.det ≠ 0) :
    ((m - (reduced P U).rank : ℕ) : ℝ) ≤ Real.log |(U.det : ℝ)| / Real.log P := SquaresKr.deficit U hU

end FiniteMath.Verification.SquaresKernel

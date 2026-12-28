module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SymmBlockProof.Statements

@[expose] public section

/-! # Two estimates for binary arrays

Paper 11. The sum of two cubes and the affine map estimate in §7.7 feed the
two-array bound in Lemma A.1. -/

noncomputable section
namespace FiniteMath.Verification.SymmBlockArrays
open Finset
open scoped Classical

/-- A word of bits as a rational row. -/
def row {d : ℕ} (x : Fin d → Bool) : Fin d → ℚ := fun i => if x i then 1 else 0

/-- An array of bits as a rational matrix. -/
def array {a b : ℕ} (X : Fin a → Fin b → Bool) : Matrix (Fin a) (Fin b) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

/-- A signed coordinate matrix: every entry is `0`, `1` or `-1` and each column has at most one
nonzero entry. A row may be used many times. -/
def SignedCoordinate {a b : ℕ} (P : Matrix (Fin a) (Fin b) ℚ) : Prop :=
  (∀ i j, P i j = 0 ∨ P i j = 1 ∨ P i j = -1) ∧ ∀ i i' j, P i j ≠ 0 → P i' j ≠ 0 → i = i'

/-- Adding two cubes: for independent uniform words `x, y` of length `v` and invertible `M, N`,
the point `x M + y N + e` lies in a set of `2^v` points with probability at most `(3/4)^(v/2)`. -/
theorem two_cubes (v : ℕ) (M N : Matrix (Fin v) (Fin v) ℚ) (hM : IsUnit M) (hN : IsUnit N)
    (e : Fin v → ℚ) (S : Finset (Fin v → ℚ)) (hS : S.card = 2^v) :
    ((univ.filter fun p : (Fin v → Bool) × (Fin v → Bool) =>
        Matrix.vecMul (row p.1) M + Matrix.vecMul (row p.2) N + e ∈ S).card : ℝ) /
      (Fintype.card ((Fin v → Bool) × (Fin v → Bool)) : ℝ) ≤ (3/4:ℝ)^((v:ℝ)/2) := by
  exact FiniteMath.SymmBlock.two_cubes_prob v M N hM hN e S hS

/-- Affine map estimate. If `x B + b` is binary on at least `2^(d-z)` binary inputs, some signed
coordinate matrix `P` has `rank (B - P) ≤ 46 z`. -/
theorem affine_map (d n : ℕ) (z : ℝ) (hz : 0 ≤ z) (B : Matrix (Fin d) (Fin n) ℚ) (b : Fin n → ℚ)
    (h : (2:ℝ)^((d:ℝ)-z) ≤ ((univ : Finset (Fin d → Bool)).filter fun x =>
      ∀ k, (Matrix.vecMul (row x) B + b) k = 0 ∨ (Matrix.vecMul (row x) B + b) k = 1).card) :
    ∃ P : Matrix (Fin d) (Fin n) ℚ, SignedCoordinate P ∧ ((B-P).rank : ℝ) ≤ 46*z := by
  exact FiniteMath.SymmBlock.affine_map hz B b h

/-- Two-array bound. The arrays `X` and `Y` are independent and uniform. If `X D + C Y + X B Y + A` is
binary with probability at least `2^(-z)`, then `v² ≤ 64 v b + 2048 z`. -/
theorem two_arrays_sharp (v h : ℕ) (hv : 1 ≤ v) (z b : ℝ) (D : Matrix (Fin h) (Fin v) ℚ)
    (C : Matrix (Fin v) (Fin h) ℚ) (B : Matrix (Fin h) (Fin h) ℚ) (A : Matrix (Fin v) (Fin v) ℚ)
    (hCD : (v:ℝ) - b ≤ min (C.rank:ℝ) D.rank) (hB : (B.rank:ℝ) ≤ b)
    (hS : (2:ℝ)^(-z) ≤
      ((univ.filter fun p : (Fin v → Fin h → Bool) × (Fin h → Fin v → Bool) =>
        ∀ i j, (array p.1 * D + C * array p.2 + array p.1 * B * array p.2 + A) i j = 0 ∨
          (array p.1 * D + C * array p.2 + array p.1 * B * array p.2 + A) i j = 1).card : ℝ) /
      (Fintype.card ((Fin v → Fin h → Bool) × (Fin h → Fin v → Bool)) : ℝ)) :
    (v:ℝ)^2 ≤ 64*v*b + 2048*z := by
  refine FiniteMath.SymmBlock.two_arrays_prob_sharp hv D C B A hCD hB (hS.trans (le_of_eq ?_))
  refine congrArg (fun m : ℕ => (m:ℝ) /
    (Fintype.card ((Fin v → Fin h → Bool) × (Fin h → Fin v → Bool)) : ℝ))
    (congrArg Finset.card (Finset.ext fun p => ?_))
  rw [Finset.mem_filter, Finset.mem_filter]
  exact Iff.rfl

/-- Earlier consequence used in the principal block count. -/
theorem two_arrays (v h : ℕ) (hv : 1 ≤ v) (z b : ℝ) (D : Matrix (Fin h) (Fin v) ℚ)
    (C : Matrix (Fin v) (Fin h) ℚ) (B : Matrix (Fin h) (Fin h) ℚ) (A : Matrix (Fin v) (Fin v) ℚ)
    (hCD : (v:ℝ) - b ≤ min (C.rank:ℝ) D.rank) (hB : (B.rank:ℝ) ≤ b)
    (hS : (2:ℝ)^(-z) ≤
      ((univ.filter fun p : (Fin v → Fin h → Bool) × (Fin h → Fin v → Bool) =>
        ∀ i j, (array p.1 * D + C * array p.2 + array p.1 * B * array p.2 + A) i j = 0 ∨
          (array p.1 * D + C * array p.2 + array p.1 * B * array p.2 + A) i j = 1).card : ℝ) /
      (Fintype.card ((Fin v → Fin h → Bool) × (Fin h → Fin v → Bool)) : ℝ)) :
    (v:ℝ)^2 ≤ 128*v*b + 4096*z := by
  refine FiniteMath.SymmBlock.two_arrays_prob hv D C B A hCD hB (hS.trans (le_of_eq ?_))
  refine congrArg (fun m : ℕ => (m:ℝ) /
    (Fintype.card ((Fin v → Fin h → Bool) × (Fin h → Fin v → Bool)) : ℝ))
    (congrArg Finset.card (Finset.ext fun p => ?_))
  rw [Finset.mem_filter, Finset.mem_filter]
  exact Iff.rfl

end FiniteMath.Verification.SymmBlockArrays

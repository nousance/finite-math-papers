module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! # A bound on all principal nullities in a random symmetric matrix

Fix the diagonal and take independent Boolean entries above the diagonal.
The distributions may depend on the positions. A choice of a principal
square and a basis within it colours each index in one of three ways.
The basis rows determine the missing triangle, whose entries each cost
at most `q`. Summing gives the finite bound used at end zero in Paper 11.
-/

noncomputable section
namespace FiniteMath.Verification.SymmNullity
open Finset
open scoped Classical

section
variable {ι K : Type} [Field K]

/-- Rank of a principal submatrix. -/
def rankOn (M : Matrix ι ι K) (S : Finset ι) : ℕ :=
  (M.submatrix (fun i : S => i.val) (fun i : S => i.val)).rank

/-- The rows in P span the principal square on S, and their number is its rank. -/
def Covers (M : Matrix ι ι K) (S P : Finset ι) : Prop :=
  P ⊆ S ∧ P.card = rankOn M S ∧
    ∀ i ∈ S, ∃ c : P → K, ∀ j ∈ S, M i j = ∑ a : P, c a * M a.val j

end

/-- The probability of E under independent draws with individual masses w. -/
def mass {I X : Type} [Fintype I] [Fintype X] (w : I → X → ℝ) (E : (I → X) → Prop) : ℝ :=
  ∑ ξ : I → X, if E ξ then ∏ i, w i (ξ i) else 0

/-- Orient each strict off-diagonal pair upwards. The diagonal is fixed. -/
def table {n : ℕ} (a : Fin n → Bool) (ξ : Fin n × Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if (if i < j then ξ (i,j) else if j < i then ξ (j,i) else a i) then 1 else 0

/-- Positions of the free bits within a principal square. -/
def pairs {n : ℕ} (D : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (D ×ˢ D).filter fun x => x.1 < x.2

variable {n : ℕ} (a : Fin n → Bool)

/-- Fixing all bits except the pairs off a row basis leaves at most one table. -/
theorem unique_off_cover (S P : Finset (Fin n)) (ξ η : Fin n × Fin n → Bool)
    (u : Covers (table a ξ) S P) (v : Covers (table a η) S P)
    (agree : ∀ e ∉ pairs (S \ P), ξ e = η e) : ξ = η := by
  sorry

/-- Every principal nullity is below v, except on an event of the indicated
mass. Only strict upper entries need an atom bound. The diagonal is arbitrary. -/
theorem simultaneous_nullity (w : Fin n × Fin n → Bool → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hnorm : ∀ i, ∑ x, w i x = 1)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hmax : ∀ i j : Fin n, i < j → ∀ x, w (i, j) x ≤ q) (v : ℕ) :
    mass w (fun ξ => ∃ S : Finset (Fin n), v ≤ S.card - rankOn (table a ξ) S) ≤
      (3 : ℝ)^n * q ^ (v.choose 2) := by
  sorry

end FiniteMath.Verification.SymmNullity
end

module

public import FiniteMath.FiniteLaw.JSSBase
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# Interfaces for eliminating sparse dependencies

The exposed sets R and C are not required to have the same cardinality.
The shift on the unexposed rectangle is fixed by entries on the exposed
rows and columns. All support tests are on the reduction modulo q.
-/

noncomputable section
namespace JSS

open Matrix

def pivotBound (W k : ℕ) : ℕ := 2 * 2 ^ (2 * k) * W

variable {q n m r h : ℕ} [Fact q.Prime]

def NoShortRight {I K : Type} [Fintype K] (W : ℕ) (A : Matrix I K (ZMod q)) : Prop :=
  ∀ x : K → ZMod q, x ≠ 0 → A.mulVec x = 0 →
    W < (Finset.univ.filter (fun i => x i ≠ 0)).card

def DenseResidual (W r : ℕ) (X : Matrix (Fin m) (Fin n) ℤ_[q]) : Prop :=
  (X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + r ≤ min m n ∧
  NoShortRight W (X.map PadicInt.toZMod) ∧
  NoShortRight W (X.map PadicInt.toZMod)ᵀ

def SparseRows (d : ℕ) (X : Matrix (Fin n) (Fin n) ℤ_[q])
    (R : Finset (Fin n)) : Prop :=
  ((X.map PadicInt.toZMod).submatrix (fun x : R => x.val) id).rank + d ≤ R.card

def pivotShift (X : Matrix (Fin n) (Fin n) ℤ_[q]) (i j : Fin r → Fin n)
    (e : Fin m → Fin n) (f : Fin h → Fin n) : Matrix (Fin m) (Fin h) ℤ_[q] :=
  -(X.submatrix e j * (X.submatrix i j)⁻¹ * X.submatrix i f)

def outside {R : Finset (Fin n)} (e : Fin m ≃ ↥(Rᶜ : Finset (Fin n))) :
    Fin m → Fin n := fun x => (e x).val

theorem pivotShift_congr {X Y : Matrix (Fin n) (Fin n) ℤ_[q]}
    {R C : Finset (Fin n)} {i j : Fin r → Fin n}
    (hi : ∀ t, i t ∈ R) (hj : ∀ t, j t ∈ C)
    (hXY : ∀ x y, x ∈ R ∨ y ∈ C → X x y = Y x y)
    (e : Fin m → Fin n) (f : Fin h → Fin n) :
    pivotShift X i j e f = pivotShift Y i j e f := by
  have h₁ : X.submatrix e j = Y.submatrix e j :=
    Matrix.ext fun x y => hXY _ _ (.inr (hj y))
  have h₂ : X.submatrix i j = Y.submatrix i j :=
    Matrix.ext fun x y => hXY _ _ (.inl (hi x))
  have h₃ : X.submatrix i f = Y.submatrix i f :=
    Matrix.ext fun x y => hXY _ _ (.inl (hi x))
  unfold pivotShift
  rw [h₁, h₂, h₃]

/-- A certificate either already has at least k localized relations, or an
unexposed rectangle retains every as-yet-unaccounted-for missing dimension.
Only the second branch requires a Schur complement. -/
def SparsePivotClaim (W k : ℕ) (X : Matrix (Fin n) (Fin n) ℤ_[q]) : Prop :=
  ∃ (R C : Finset (Fin n)) (r d : ℕ) (i j : Fin r ↪ Fin n),
    R.card + C.card ≤ pivotBound W k ∧ d ≤ k ∧
    (∀ t, i t ∈ R) ∧ (∀ t, j t ∈ C) ∧
    (SparseRows d X R ∨ SparseRows d Xᵀ C) ∧
    (d < k → ∀ (e : Fin (n - R.card) ≃ ↥(Rᶜ : Finset (Fin n)))
        (f : Fin (n - C.card) ≃ ↥(Cᶜ : Finset (Fin n))),
      DenseResidual W (k - d)
        (X.submatrix (outside e) (outside f) + pivotShift X i j (outside e) (outside f)))

end JSS

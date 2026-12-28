module

public import Review.ExpansionProof.Model
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset Filter
open scoped Classical

variable {m l p : ℕ}

def deficient (p : ℕ) (A : ZMatrix m l) : Prop :=
  ∃ v, primitive p v ∧ kills p v A

def escapes (p : ℕ) (A : ZMatrix m m) (y : Fin m → ℤ) : Prop :=
  ∃ v, primitive p v ∧ kills p v A ∧ ¬(p : ℤ) ∣ ∑ i, v i * y i

def lead (A : ZMatrix m (m+1)) {j : ℕ} (hj : j ≤ m) : ZMatrix j j :=
  Matrix.of fun i k => A (Fin.castLE hj i) (Fin.castLE (by omega) k)

def nextCol (A : ZMatrix m (m+1)) {j : ℕ} (hj : j ≤ m) : Fin j → ℤ :=
  fun i => A (Fin.castLE hj i) ⟨j, by omega⟩

def nextRow (A : ZMatrix m (m+1)) {j : ℕ} (hj : j < m) : Fin j → ℤ :=
  fun i => A ⟨j,hj⟩ (Fin.castLE (by omega) i)

end FiniteMath.Boundary
end

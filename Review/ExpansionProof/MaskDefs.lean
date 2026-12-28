module

public import Review.ExpansionProof.Model

@[expose] public section

/-!
# Visibility masks and conditional signs

A true bit records a nonzero entry. To sample conditional signs we can use
independent signs even at the invisible entries, then set those entries to zero.
-/

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset
open scoped Classical

abbrev MaskCol (m : ℕ) := Fin m → Bool
abbrev Mask (m l : ℕ) := Fin l → MaskCol m

variable {m l : ℕ}

def mask (x : Sample m l) : Mask m l :=
  fun j i => decide (x j i ≠ 0)

def maskMat (Z : Mask m l) : ZMatrix m l :=
  Matrix.of fun i j => if Z j i then 1 else 0

def maskedCol (z : MaskCol m) (y : Word m) : Word m :=
  fun i => if z i then y i else 0

def masked (Z : Mask m l) (x : Sample m l) : Sample m l :=
  fun j => maskedCol (Z j) (x j)

def maskWeight (ρ : ℝ) (Z : Mask m l) : ℝ :=
  ∏ j, ∏ i, if Z j i then 1 - ρ else ρ

def maskedAtom (δ : ℝ) (q : ℕ) (v : Fin m → ℤ) (z : MaskCol m) : ℝ :=
  ∑ y : Word m, if (q : ℤ) ∣ ∑ i, v i * vector (maskedCol z y) i then
    colMass 0 (1/2+δ) (1/2-δ) y else 0

def MaskGood (a : ℝ) (Z : Mask m l) : Prop :=
  (∀ j, (((univ.filter fun i => Z j i = false).card : ℕ) : ℝ) ≤ a*m) ∧
    (∀ i, (((univ.filter fun j => Z j i = false).card : ℕ) : ℝ) ≤ a*m)

end FiniteMath.Boundary
end

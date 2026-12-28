module

public import Review.ExpansionProof.Model

@[expose] public section

/-! # Cube sections of row spaces -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

variable {m l : ℕ}

/-- A Boolean sequence labels the signs of a cube vertex. -/
def cubeVertex (b : Fin l → Bool) : Fin l → ℝ :=
  fun j => if b j then 1 else -1

/-- A sign vector as a ternary word, with no zero coordinates. -/
def cubeWord (b : Fin l → Bool) : Word l :=
  fun j => if b j then 1 else 2

/-- Row labels refer to rows of `mat x`, even though the sample is stored by columns. -/
def cubeRow (x : Sample m l) (i : Fin m) : Fin l → ℝ :=
  fun j => (vector (x j) i : ℝ)

def cubeSpan (x : Sample m l) : Submodule ℝ (Fin l → ℝ) :=
  Submodule.span ℝ (Set.range (cubeRow x))

/-- The number of distinct sign vectors in the real row span. -/
def cubeS (x : Sample m l) : ℕ :=
  (univ.filter fun b : Fin l → Bool => cubeVertex b ∈ cubeSpan x).card

def zeroFreeRows (x : Sample m l) : ℕ :=
  (univ.filter fun i => ∀ j, x j i ≠ 0).card

/-- Twice the number of rows having no zero entries, counting multiplicity. -/
def cubeX (x : Sample m l) : ℕ :=
  2 * zeroFreeRows x

/-- Expected section size for `m` rows and `m+1` columns. -/
def cubeMean (ρ δ : ℝ) (m : ℕ) : ℝ :=
  ∑ x : Sample m (m+1), weight ρ (pos ρ δ) (neg ρ δ) x * cubeS x

end FiniteMath.Boundary
end

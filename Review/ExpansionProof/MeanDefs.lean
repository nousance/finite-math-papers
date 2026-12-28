module

public import Review.ExpansionProof.Model

@[expose] public section

/-! # Canonical modular rows and the parity normalization -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

variable {m l q : ℕ}

/-- Coordinate representatives in the interval from zero through q minus one. -/
def liftRow (v : Fin m → Fin q) : Fin m → ℤ := fun i => ((v i).val : ℤ)

/-- Primitive rows of exact order q annihilating the columns. -/
def annRows (q : ℕ) (A : ZMatrix m l) : Finset (Fin m → Fin q) :=
  univ.filter fun v => primitive q (liftRow v) ∧ kills q (liftRow v) A

/-- Raw count through B, including the trivial row at order one when B ≥ 1.
The expectation restricts the integrand to full rank separately. -/
def Y (B : ℝ) (A : ZMatrix m l) : ℕ :=
  ∑ q ∈ Icc 1 ⌊B⌋₊, (annRows q A).card

/-- Every parity annihilator, including the zero row. -/
def parityRows (A : ZMatrix m l) : Finset (Fin m → Fin 2) :=
  univ.filter fun v => kills 2 (liftRow v) A

/-- The order of the subgroup killed by two. -/
def K₂ (A : ZMatrix m l) : ℕ := (parityRows A).card

theorem mem_annRows {A : ZMatrix m l} {v : Fin m → Fin q} :
    v ∈ annRows q A ↔ primitive q (liftRow v) ∧ kills q (liftRow v) A := by
  simp [annRows]

theorem mem_parityRows {A : ZMatrix m l} {v : Fin m → Fin 2} :
    v ∈ parityRows A ↔ kills 2 (liftRow v) A := by
  simp [parityRows]

theorem K₂_pos (A : ZMatrix m l) : 0 < K₂ A := by
  apply card_pos.mpr
  refine ⟨fun _ => 0, mem_parityRows.mpr ?_⟩
  intro j
  simp [liftRow]

end FiniteMath.Boundary
end

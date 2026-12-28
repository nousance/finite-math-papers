module

public import Review.BinaryProductProof.SharpProduct
public import Review.BinaryProductProof.Representatives

@[expose] public section

/-! # The two largest column counts above the deletion bound

Here h = r − 1, and t records the number of single columns. -/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy
open scoped Classical

def cutoff (h t : ℕ) := max ((h+2)*3*2^(h-2)) ((2*h-t)*(H h + 2^t))

variable {I J : Type} [Fintype I] [Fintype J]

/-- The original labels on the retained rows. -/
def remaining (A : Matrix I J ℝ) (E : Finset I) :=
  A.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id

def Drops (A : Matrix I J ℝ) (E : Finset I) := (remaining A E).rank < A.rank

def Minimal (A : Matrix I J ℝ) (E : Finset I) :=
  Drops A E ∧ ∀ F : Finset I, F ⊂ E → ¬ Drops A F

structure High (A : Matrix I J ℝ) (h : ℕ) : Prop where
  size : 5 ≤ h
  signs : ∀ i j, IsSign (A i j)
  row : Reduced A.row
  col : Reduced A.col
  rank : A.rank = h+1
  large : h+1 < Fintype.card J
  order : Fintype.card J ≤ Fintype.card I
  above : cutoff h 2 < Fintype.card I * Fintype.card J

end SignProjection.Spectrum

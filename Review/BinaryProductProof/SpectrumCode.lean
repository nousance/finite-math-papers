module

public import Review.BinaryProductProof.SpectrumProjection
public import Review.BinaryProductProof.SpectrumUnique
public import Review.BinaryProductProof.Model
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-! # Recording the two largest column counts

The exceptional row set E and a distinguished row z in it are fixed.
A slot is a coordinate with one of two orientations. A word records an
ordinary projective sign row, with the zeroth bit fixed. The remaining
sign choices on both sides are independent. -/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

abbrev Word (h : ℕ) := {v : Fin h → Bool // ∀ i, i.val = 0 → v i = false}

variable {I J : Type} [Fintype I] {h : ℕ}

abbrev Outside (E : Finset I) := ↥(Eᶜ : Finset I)

abbrev Slots (J : Type) (h : ℕ) := J ↪ Fin h × Bool

def Paired (u : Slots J h) (j : J) : Prop :=
  ∃ k : J, k ≠ j ∧ (u k).1 = (u j).1

def rel (u : Slots J h) (z i : I) (j : J) : Bool :=
  if i = z ∨ Paired u j then false else true

abbrev Code (E : Finset I) (J : Type) (h : ℕ) :=
  Slots J h × (Outside E ↪ Word h) × (I → Bool) × (J → Bool)

variable {E : Finset I}

namespace Code

abbrev slot (d : Code E J h) := d.1
abbrev word (d : Code E J h) := d.2.1
abbrev rs (d : Code E J h) := d.2.2.1
abbrev cs (d : Code E J h) := d.2.2.2

def decode (d : Code E J h) (z : I) : Matrix I J ℝ :=
  Matrix.of fun i j => turn (d.cs j) (turn (d.rs i)
    (if hi : i ∈ E then turn (rel d.slot z i j) 1
     else turn (d.slot j).2 (turn ((d.word ⟨i,mem_compl.mpr hi⟩).val (d.slot j).1) 1)))

lemma inside (d : Code E J h) (z : I) {i : I} (hi : i ∈ E) (j : J) :
    d.decode z i j = turn (d.cs j) (turn (d.rs i) (turn (rel d.slot z i j) 1)) := by
  simp [decode,hi]

lemma outside (d : Code E J h) (z : I) (i : Outside E) (j : J) :
    d.decode z i.val j = turn (d.cs j) (turn (d.rs i.val)
      (turn (d.slot j).2 (turn ((d.word i).val (d.slot j).1) 1))) := by
  simp [decode,mem_compl.mp i.property]

end Code

abbrev Classes (A : Matrix I J ℝ) (E : Finset I) :=
  Types (remaining A E).transpose

abbrev group (A : Matrix I J ℝ) (E : Finset I) (j : J) : Classes A E :=
  observed (remaining A E).transpose j

abbrev Label (A : Matrix I J ℝ) (E : Finset I) (h : ℕ) :=
  (Classes A E ≃ Fin h) × (Classes A E → Bool) × Bool

def Aligned (A : Matrix I J ℝ) (z : I) (d : Code E J h) (L : Label A E h) : Prop :=
  d.rs z = L.2.2 ∧
  (∀ j, (d.slot j).1 = L.1 (group A E j)) ∧
  ∀ c : Classes A E, (d.slot c.out).2 = L.2.1 c

def Fits (A : Matrix I J ℝ) (z : I) (d : Code E J h) : Prop :=
  (∀ j, d.decode z z j = A z j) ∧
  ∀ (i : Outside E) j, d.decode z i.val j = A i.val j

/-- The column label after projection equals the slot's coordinate up to a bijection. -/
def ReflectsClasses (A : Matrix I J ℝ) (E : Finset I) (u : Slots J h) : Prop :=
  ∀ j j', group A E j = group A E j' ↔ (u j).1 = (u j').1

structure RangeOK (E : Finset I) (J : Type) [Fintype J] (h : ℕ) : Prop where
  size : 5 ≤ h
  columns : Fintype.card J = 2*h-1 ∨ Fintype.card J = 2*h
  high : cutoff h 2 < Fintype.card I * Fintype.card J
  nonempty : E.Nonempty
  small : E.card ≤ 2
  one : Fintype.card J = 2*h → E.card = 1

end SignProjection.Spectrum

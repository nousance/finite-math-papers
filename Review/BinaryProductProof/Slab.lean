module

public import Review.BinaryProductProof.Representatives
public import Review.BinaryProductProof.Classification
public import Review.BinaryProductProof.BinaryProducts

@[expose] public section

/-! # Two-level vertex tables

Use one direction per column. A distinguished subset P records
directions with two parallel facets. A row represents a vertex. -/

noncomputable section
namespace SignProjection.Slab

open Finset
open scoped Classical

variable {I J : Type}

def augment (M : Matrix I J ℝ) : Matrix I (Option J) ℝ :=
  Matrix.of fun i j => j.elim 1 (M i)

abbrev Side (M : Matrix I J ℝ) (j : J) (b : Bool) :=
  {i : I // M i j = turn b 1}

def face (M : Matrix I J ℝ) (j : J) (b : Bool) : Matrix (Side M j b) J ℝ :=
  M.submatrix Subtype.val id

variable [Fintype I] [Fintype J]

structure Table (M : Matrix I J ℝ) (P : Finset J) (d : ℕ) : Prop where
  pos : 1 ≤ d
  signs : ∀ i j, IsSign (M i j)
  rows : Function.Injective M.row
  cols : Reduced M.col
  both : ∀ j b, Nonempty (Side M j b)
  rank : (augment M).rank = d+1
  faces : ∀ j ∈ P, ∀ b, (face M j b).rank = d

def Eligible (d l a b : ℕ) : Prop :=
  l < d ∧ (l = 0 ∨ ((d-l+1)*2^l < a ∧ (d-l+1)*2^l < b))

def value (d l : ℕ) := (d-l)*(2^(d-l-1)+l)*2^l

variable {M : Matrix I J ℝ} {P : Finset J} {d : ℕ}

omit [Fintype J] in
lemma side_total (M : Matrix I J ℝ) (sg : ∀ i j, IsSign (M i j)) (j : J) :
    Fintype.card (Side M j false) + Fintype.card (Side M j true) = Fintype.card I := by
  have eq : (fun i => M i j = turn true 1) = (fun i => ¬ M i j = turn false 1) := by
    ext i
    simp only [turn, Bool.false_eq_true, ↓reduceIte]
    rcases sg i j with e|e <;> simp [e] <;> norm_num
  have e : Fintype.card (Side M j true) = Fintype.card {i // ¬ M i j = turn false 1} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl I) (fun i => Iff.of_eq (congrFun eq i)))
  rw [e,Fintype.card_subtype_compl,Nat.add_sub_of_le (Fintype.card_subtype_le _)]

end SignProjection.Slab

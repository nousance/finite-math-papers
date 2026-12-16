module

public import FiniteMath.FiniteLaw.JSSLiftOrder
public import FiniteMath.FiniteLaw.JSSPeak

@[expose] public section

/-!
# One shifted row and a fixed ordered graph

The first r positions after reindexing are the pivots. The remaining
positions can be viewed either as a function on a sum type or as three blocks.
-/

noncomputable section
namespace JSS

variable {ι : Type} {q J n r a b : ℕ}

/-- Product weight in the original column order. -/
def rowWeight (w : ι → ℝ) (x : Fin n → ι) : ℝ := ∏ j, w (x j)

/-- Only the first nonpivot mask enters the typicality test. -/
def rowTypical (E : LiftOrder n r a b) (T : (Fin a → ι) → Prop)
    (x : Fin n → ι) : Prop := T (fun j ↦ x (E.symm (.inr (.inl j))))

def blockVector (V : Smooth.Blocks (G q J r) a b) (i : Fin a ⊕ Fin b ⊕ Fin b) : G q J r :=
  Sum.elim V.1 (Sum.elim V.2.1 V.2.2) i

def blockVectorEquiv (q J r a b : ℕ) :
    Smooth.Blocks (G q J r) a b ≃ (Fin a ⊕ Fin b ⊕ Fin b → G q J r) where
  toFun := blockVector
  invFun f := (fun i ↦ f (.inl i), fun i ↦ f (.inr (.inl i)), fun i ↦ f (.inr (.inr i)))
  left_inv _ := rfl
  right_inv f := by
    funext i
    rcases i with i | i | i <;> rfl

@[simp] theorem blockVectorEquiv_apply (V : Smooth.Blocks (G q J r) a b) :
    blockVectorEquiv q J r a b V = blockVector V := rfl

@[simp] theorem liftAssemble_block (E : LiftOrder n r a b)
    (V : Smooth.Blocks (G q J r) a b) (j : Fin a ⊕ Fin b ⊕ Fin b) :
    liftAssemble E V (E.symm (.inr j)) = blockVector V j := by
  simp [liftAssemble, blockVector]

variable [Fact q.Prime]

/-- The shift is fixed before the independent letters are sampled. -/
def shiftedRow (A : ι → ℤ_[q]) (s : Fin n → ℤ_[q]) (x : Fin n → ι)
    (j : Fin n) : ℤ_[q] := s j + A (x j)

def rowHits (E : LiftOrder n r a b) (V : Smooth.Blocks (G q J r) a b)
    (y : Fin n → ℤ_[q]) : Prop :=
  ∑ j : Fin n, (PadicInt.toZModPow J (y j)).val • liftAssemble E V j = 0

/-- Splitting a fixed row at the pivots gives an equation on the free columns. -/
theorem rowHits_iff (E : LiftOrder n r a b) (V : Smooth.Blocks (G q J r) a b)
    (y : Fin n → ℤ_[q]) :
    rowHits E V y ↔
      (∑ j : Fin a ⊕ Fin b ⊕ Fin b,
        (PadicInt.toZModPow J (y (E.symm (.inr j)))).val • blockVector V j) =
      -∑ i : Fin r, (PadicInt.toZModPow J (y (E.symm (.inl i)))).val •
        (Pi.single i 1 : G q J r) := by
  rw [rowHits, ← E.symm.sum_comp (fun j ↦
      (PadicInt.toZModPow J (y j)).val • liftAssemble E V j),
      Fintype.sum_sum_type, add_comm, add_eq_zero_iff_eq_neg]
  simp only [liftAssemble_pivot, liftAssemble_block]

end JSS

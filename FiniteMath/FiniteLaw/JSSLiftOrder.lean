module

public import FiniteMath.FiniteLaw.JSSBase
public import FiniteMath.Corank.Smooth

@[expose] public section

/-!
# Ordered graph coordinates

The equivalence names the pivots followed by the three nonpivot blocks.
Each pivot column is a standard coordinate vector.
-/

noncomputable section
namespace JSS

abbrev LiftOrder (n r a b : ℕ) := Fin n ≃ Fin r ⊕ Fin a ⊕ Fin b ⊕ Fin b

variable {q J n r a b : ℕ}

def liftAssemble (E : LiftOrder n r a b) (V : Smooth.Blocks (G q J r) a b)
    (i : Fin n) : G q J r :=
  Sum.elim (fun k => Pi.single k 1) (Sum.elim V.1 (Sum.elim V.2.1 V.2.2)) (E i)

@[simp] theorem liftAssemble_pivot (E : LiftOrder n r a b)
    (V : Smooth.Blocks (G q J r) a b) (i : Fin r) :
    liftAssemble E V (E.symm (.inl i)) = Pi.single i 1 := by
  simp [liftAssemble]

@[simp] theorem liftAssemble_first (E : LiftOrder n r a b)
    (V : Smooth.Blocks (G q J r) a b) (i : Fin a) :
    liftAssemble E V (E.symm (.inr (.inl i))) = V.1 i := by
  simp [liftAssemble]

@[simp] theorem liftAssemble_middle (E : LiftOrder n r a b)
    (V : Smooth.Blocks (G q J r) a b) (i : Fin b) :
    liftAssemble E V (E.symm (.inr (.inr (.inl i)))) = V.2.1 i := by
  simp [liftAssemble]

@[simp] theorem liftAssemble_last (E : LiftOrder n r a b)
    (V : Smooth.Blocks (G q J r) a b) (i : Fin b) :
    liftAssemble E V (E.symm (.inr (.inr (.inr i)))) = V.2.2 i := by
  simp [liftAssemble]

def liftBlocks (E : LiftOrder n r a b) (V : Fin n → G q J r) :
    Smooth.Blocks (G q J r) a b :=
  (fun i => V (E.symm (.inr (.inl i))),
   fun i => V (E.symm (.inr (.inr (.inl i)))),
   fun i => V (E.symm (.inr (.inr (.inr i)))))

theorem liftAssemble_liftBlocks (E : LiftOrder n r a b) (V : Fin n → G q J r)
    (hp : ∀ i, V (E.symm (.inl i)) = Pi.single i 1) :
    liftAssemble E (liftBlocks E V) = V := by
  funext i
  obtain ⟨t, rfl⟩ := E.symm.surjective i
  rcases t with i | i | i | i <;> simp [liftBlocks, hp]

end JSS

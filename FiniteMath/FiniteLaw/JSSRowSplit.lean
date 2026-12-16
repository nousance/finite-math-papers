module

public import FiniteMath.FiniteLaw.JSSRowBasic

@[expose] public section

/-!
# Reindexing a row and moving its shift into the target

The pivot letters are held fixed while the other three masks are summed.
The shift may depend on the entire graph. Its contribution stays inside
the target, so none of the three free masks appears there.
-/

noncomputable section
namespace JSS

variable {ι : Type} {q J n r a b : ℕ}

/-- Reindex a row by an ordered layout without discarding its pivot letters. -/
def splitRow (ι : Type) (E : LiftOrder n r a b) :
    (Fin n → ι) ≃ (Fin r → ι) × (Fin a → ι) × (Fin b → ι) × (Fin b → ι) where
  toFun x := (fun i ↦ x (E.symm (.inl i)), fun i ↦ x (E.symm (.inr (.inl i))),
    fun i ↦ x (E.symm (.inr (.inr (.inl i)))), fun i ↦ x (E.symm (.inr (.inr (.inr i)))))
  invFun y i := Sum.elim y.1 (Sum.elim y.2.1 (Sum.elim y.2.2.1 y.2.2.2)) (E i)
  left_inv x := by
    funext i
    obtain ⟨i, rfl⟩ := E.symm.surjective i
    rcases i with i | i | i | i <;> simp
  right_inv y := by simp

theorem rowTypical_iff (E : LiftOrder n r a b) (T : (Fin a → ι) → Prop) (x : Fin n → ι) :
    rowTypical E T x ↔ T (splitRow ι E x).2.1 := Iff.rfl

theorem rowWeight_split (w : ι → ℝ) (E : LiftOrder n r a b) (x : Fin n → ι) :
    rowWeight w x = maskWeight w (splitRow ι E x).1 *
      (maskWeight w (splitRow ι E x).2.1 *
        (maskWeight w (splitRow ι E x).2.2.1 * maskWeight w (splitRow ι E x).2.2.2)) := by
  rw [rowWeight, ← E.symm.prod_comp (fun i ↦ w (x i))]
  simp only [Fintype.prod_sum_type]
  rfl

variable [Fact q.Prime]

private theorem add_val_smul (x y : D q J) (v : G q J r) :
    (x + y).val • v = x.val • v + y.val • v := by
  funext i
  rw [Pi.add_apply, nsmul_val_G, nsmul_val_G, nsmul_val_G, add_mul]

/-- The negative of the complete shift contribution plus the pivot contribution. -/
def rowTarget (A : ι → ℤ_[q]) (s : Fin n → ℤ_[q]) (E : LiftOrder n r a b)
    (V : Smooth.Blocks (G q J r) a b) (p : Fin r → ι) : G q J r :=
  -((∑ j, (PadicInt.toZModPow J (s j)).val • liftAssemble E V j) +
    ∑ i, (PadicInt.toZModPow J (A (p i))).val • (Pi.single i 1 : G q J r))

/-- For a fixed pivot mask the shifted annihilation test is one unshifted
three-mask equation, even when the given shifts vary across coordinates. -/
theorem rowHits_shifted_iff (A : ι → ℤ_[q]) (s : Fin n → ℤ_[q]) (E : LiftOrder n r a b)
    (V : Smooth.Blocks (G q J r) a b) (x : Fin n → ι) :
    rowHits E V (shiftedRow A s x) ↔
      maskSum A V.1 (splitRow ι E x).2.1 +
        maskSum A V.2.1 (splitRow ι E x).2.2.1 + maskSum A V.2.2 (splitRow ι E x).2.2.2 =
      rowTarget A s E V (splitRow ι E x).1 := by
  have letters :
      (∑ j, (PadicInt.toZModPow J (A (x j))).val • liftAssemble E V j) =
        (∑ i, (PadicInt.toZModPow J (A ((splitRow ι E x).1 i))).val •
          (Pi.single i 1 : G q J r)) +
        (maskSum A V.1 (splitRow ι E x).2.1 +
          maskSum A V.2.1 (splitRow ι E x).2.2.1 + maskSum A V.2.2 (splitRow ι E x).2.2.2) := by
    rw [← E.symm.sum_comp (fun j ↦
      (PadicInt.toZModPow J (A (x j))).val • liftAssemble E V j)]
    simp only [Fintype.sum_sum_type, liftAssemble_pivot, liftAssemble_first,
      liftAssemble_middle, liftAssemble_last, add_assoc]
    rfl
  rw [rowHits, rowTarget]
  simp only [shiftedRow, map_add, add_val_smul, Finset.sum_add_distrib, letters]
  rw [← add_assoc, add_comm, add_eq_zero_iff_eq_neg]

end JSS

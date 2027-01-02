module

public import Review.BinaryProductProof.CapacityRows
public import Review.BinaryProductProof.CapacityData
public import Review.BinaryProductProof.SpanningFive

@[expose] public section

/-! # Kernel evaluation of the changed table at rank five -/

namespace SignProjection.Spanning.Tables.Terms

open scoped Nat

def shift : List (ℕ × ℕ × ℤ) → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | t::T, i, j => if t.1 = min i j ∧ t.2.1 = max i j then t.2.2 else shift T i j

/-- The changed table as a list of natural numbers. -/
def moved (ε : ℤ) : List (ℕ × ℕ × ℕ) :=
  table5.map fun t => (t.1, t.2.1, (t.2.2 + ε * shift change t.1 t.2.1).toNat)

theorem moved_plus : ∀ i < 33, ∀ j < 33, (entry (moved 1) i j : ℤ) = entry table5 i j + 1 * shift change i j := by
  decide +kernel

theorem moved_minus : ∀ i < 33, ∀ j < 33,
    (entry (moved (-1)) i j : ℤ) = entry table5 i j + -1 * shift change i j := by
  decide +kernel

theorem valid_table : valid 4 161280 33 table5 = true := by decide +kernel
theorem valid_plus : valid 4 161280 33 (moved 1) = true := by decide +kernel
theorem valid_minus : valid 4 161280 33 (moved (-1)) = true := by decide +kernel

theorem fits_table : fits 5 table5 = true ∧ fits 4 table5 = true := by decide +kernel
theorem fits_plus : fits 5 (moved 1) = true ∧ fits 4 (moved 1) = true := by decide +kernel
theorem fits_minus : fits 5 (moved (-1)) = true ∧ fits 4 (moved (-1)) = true := by decide +kernel

theorem rows_table : flat (rowsOf table5) = table5 := by decide +kernel
theorem rows_plus : flat (rowsOf (moved 1)) = moved 1 := by decide +kernel
theorem rows_minus : flat (rowsOf (moved (-1))) = moved (-1) := by decide +kernel

theorem gather_plus : gather 161280 (rowsOf (moved 1)) = gather 161280 (rowsOf table5) := by
  decide +kernel

theorem gather_minus : gather 161280 (rowsOf (moved (-1))) = gather 161280 (rowsOf table5) := by
  decide +kernel

theorem weigh_plus : rowPowers 1 0 (weigh 5 161280 (moved 1)) = rowPowers 1 0 (weigh 5 161280 table5) := by
  decide +kernel

theorem weigh_minus :
    rowPowers 1 0 (weigh 5 161280 (moved (-1))) = rowPowers 1 0 (weigh 5 161280 table5) := by
  decide +kernel

theorem facts_plus : ∀ i < 33, ∀ j < 33, (entry (moved 1) i j ≠ 0 ↔ entry table5 i j ≠ 0) ∧
    i ! ∣ entry (moved 1) i j ∧ j ! ∣ entry (moved 1) i j := by
  decide +kernel

theorem facts_minus : ∀ i < 33, ∀ j < 33, (entry (moved (-1)) i j ≠ 0 ↔ entry table5 i j ≠ 0) ∧
    i ! ∣ entry (moved (-1)) i j ∧ j ! ∣ entry (moved (-1)) i j := by
  decide +kernel

theorem change_facts : change.length = 30 ∧ (∀ t ∈ change, 5 < t.1 ∧ 5 < t.2.1 ∧ t.2.1 < 32) ∧
    shift change 17 6 = 128047474114560000 := by
  decide +kernel

end SignProjection.Spanning.Tables.Terms

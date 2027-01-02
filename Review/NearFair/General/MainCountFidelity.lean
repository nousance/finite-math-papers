module

public import Review.NearFair.General.MainCountRecurrence
public import Review.NearFair.UnsignedPartitionCount
public import Review.NearFair.CopyPartitionFirstMoment

@[expose] public section

namespace NearFair.General
open Finset UniformCorank
noncomputable section

/-- Actual unsigned partition labels have the paper's associated-Stirling
count, with the natural extension `N₀(n) = 1`. -/
theorem card_unsignedCopyLevel_eq_extendedMainCount (n k : ℕ) :
    Fintype.card (UnsignedCopyLevelLabel n k) = extendedMainCount k n :=
  eq_extendedMainCount_of_recurrence
    (fun n k => Fintype.card (UnsignedCopyLevelLabel n k))
    card_unsignedCopyLevel_zero card_unsignedCopyLevel_empty card_unsignedCopyLevel_succ n k

theorem card_unsignedCopyLevel_eq_mainCount {k : ℕ} (hk : 0 < k) (n : ℕ) :
    Fintype.card (UnsignedCopyLevelLabel n k) = UniformCorank.mainCount k n := by
  rw [card_unsignedCopyLevel_eq_extendedMainCount, extendedMainCount_eq_mainCount hk]

theorem copyLevelSquareFirstMoment_half_mainCount {k : ℕ} (hk : 0 < k) (n : ℕ) :
    copyLevelSquareFirstMoment (1 / 2) n k =
      (2 : ℝ) ^ (k + 1) * (UniformCorank.mainCount k n : ℝ) *
        (1 / 2 : ℝ) ^ (k * n) := by
  rw [copyLevelSquareFirstMoment_half_unsigned, card_unsignedCopyLevel_eq_mainCount hk]

theorem copyLevelSquareFirstMoment_half_extendedMainCount (n k : ℕ) :
    copyLevelSquareFirstMoment (1 / 2) n k =
      (2 : ℝ) ^ (k + 1) * (extendedMainCount k n : ℝ) *
        (1 / 2 : ℝ) ^ (k * n) := by
  rw [copyLevelSquareFirstMoment_half_unsigned, card_unsignedCopyLevel_eq_extendedMainCount]

#print axioms card_unsignedCopyLevel_eq_extendedMainCount
#print axioms copyLevelSquareFirstMoment_half_mainCount

end
end NearFair.General

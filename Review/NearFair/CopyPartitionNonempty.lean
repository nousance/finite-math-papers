module

public import Review.NearFair.CopyPartitionBounds

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem copyLevelLabel_nonempty {n k : ℕ} (hn : k + 1 ≤ n) :
    Nonempty (CopyLevelLabel n k) := by
  let z : Fin n := ⟨0, by omega⟩
  let parent : Fin n → Fin n := fun i => if i.val < k + 1 then z else i
  have hz : parent z = z := by simp [parent, z]
  have hid (i : Fin n) : parent (parent i) = parent i := by
    by_cases hi : i.val < k + 1
    · simpa only [parent, ite_eq_left hi] using hz
    · simp only [parent, ite_eq_right hi]
  have hle (i : Fin n) : parent i ≤ i := by
    dsimp only [parent]
    split_ifs
    · change 0 ≤ i.val
      exact Nat.zero_le _
    · exact le_rfl
  let l : CopyPartition n := ⟨(parent, fun _ => false), hid, hle, fun _ _ => rfl⟩
  have hdep : copyDependent l = (univ.filter (fun i : Fin n => i.val < k + 1)).erase z := by
    ext i
    rw [mem_copyDependent]
    change (if i.val < k + 1 then z else i) ≠ i ↔ _
    by_cases hi : i.val < k + 1
    · simp [hi, ne_comm]
      omega
    · simp [hi]
      omega
  have hzmem : z ∈ univ.filter (fun i : Fin n => i.val < k + 1) := by simp [z]
  have hdef : copyDefect l = k := by
    rw [copyDefect, hdep, card_erase_of_mem hzmem, Fin.card_filter_val_lt, min_eq_right hn]
    omega
  exact ⟨⟨l, hdef⟩⟩

theorem copyLevelSquareFirstMoment_lower {n k : ℕ} {p : ℝ}
    (hn : k + 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * (1 / 2 : ℝ) ^ (k * n) ≤ copyLevelSquareFirstMoment p n k :=
  copyLevelSquareFirstMoment_lower_of_nonempty hp0 hp1 (copyLevelLabel_nonempty hn)

end

end NearFair

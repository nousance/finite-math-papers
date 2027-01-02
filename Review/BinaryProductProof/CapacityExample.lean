module

public import Review.BinaryProductProof.CapacityMoved

@[expose] public section

/-! # A second table at rank five with positive entries -/

noncomputable section
namespace SignProjection.Spanning.Tables.Terms

open Finset
open scoped Nat

theorem shift_symmetric (T : List (ℕ × ℕ × ℤ)) (i j : ℕ) : shift T i j = shift T j i := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [shift, shift, ih, min_comm, max_comm]

theorem entry_symmetric (T : List (ℕ × ℕ × ℕ)) (i j : ℕ) : entry T i j = entry T j i := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [entry, entry, ih, min_comm, max_comm]

theorem shift_zero {T : List (ℕ × ℕ × ℤ)} {i j : ℕ} (h : ∀ t ∈ T, 5 < t.1 ∧ 5 < t.2.1 ∧ t.2.1 < 32)
    (hij : i = 5 ∨ 33 ≤ i ∨ 33 ≤ j) : shift T i j = 0 := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    have := h t List.mem_cons_self
    rw [shift, ite_eq_right (by omega), ih fun s hs => h s (List.mem_cons_of_mem _ hs)]

variable {ε : ℤ}

theorem same_sequences {T S : List (ℕ × ℕ × ℕ)} (hT : valid 4 161280 33 T = true) (hS : valid 4 161280 33 S = true)
    (fT : fits 5 T = true ∧ fits 4 T = true) (fS : fits 5 S = true ∧ fits 4 S = true)
    (rT : flat (rowsOf T) = T) (rS : flat (rowsOf S) = S)
    (g : gather 161280 (rowsOf T) = gather 161280 (rowsOf S))
    (w : rowPowers 1 0 (weigh 5 161280 T) = rowPowers 1 0 (weigh 5 161280 S)) (n : ℕ) :
    gapMap 0 (fun i j => (entry T i j : ℚ)) n = gapMap 0 (fun i j => (entry S i j : ℚ)) n ∧
      weightMap 5 (fun i j => (entry T i j : ℚ)) n = weightMap 5 (fun i j => (entry S i j : ℚ)) n := by
  have L : ((161280 : ℕ) : ℚ) ≠ 0 := by norm_num
  constructor
  · exact mul_left_cancel₀ L (by rw [squares_rows hT fT.1 rT, squares_rows hS fS.1 rS, g])
  · refine mul_left_cancel₀ L ?_
    have row : ∀ l : List ℤ, ev (n+1) 0 l = pw n (rowPowers 1 0 l) := fun l => by
      rw [pw_rowPowers, one_pow, Nat.cast_one, one_mul]
    rw [weights_terms hT fT.2, weights_terms hS fS.2, row, row, w]

theorem positive_of {f : ℕ → ℕ → ℤ} (hf : ∀ i j, f i j = entry table5 i j + ε * shift change i j)
    (same : ∀ i < 33, ∀ j < 33, (entry (moved ε) i j : ℤ) = entry table5 i j + ε * shift change i j)
    (hv : valid 4 161280 33 (moved ε) = true) (hF : fits 5 (moved ε) = true ∧ fits 4 (moved ε) = true)
    (hr : flat (rowsOf (moved ε)) = moved ε)
    (hg : gather 161280 (rowsOf (moved ε)) = gather 161280 (rowsOf table5))
    (hw : rowPowers 1 0 (weigh 5 161280 (moved ε)) = rowPowers 1 0 (weigh 5 161280 table5))
    (facts : ∀ i < 33, ∀ j < 33, (entry (moved ε) i j ≠ 0 ↔ entry table5 i j ≠ 0) ∧
      i ! ∣ entry (moved ε) i j ∧ j ! ∣ entry (moved ε) i j) :
    change.length = 30 ∧ (∀ i j, f i j = f j i) ∧
    (∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 ↔ entry table5 i j ≠ 0)) ∧
    (∀ i j, (i ! : ℤ) ∣ f i j ∧ (j ! : ℤ) ∣ f i j) ∧
    (∀ j, f 5 j = entry table5 5 j) ∧
    f 17 6 = entry table5 17 6 + ε * 128047474114560000 ∧
    ∀ n, gapMap 0 (fun i j => (f i j : ℚ)) n = gapMap 0 (fun i j => (entry table5 i j : ℚ)) n ∧
      weightMap 5 (fun i j => (f i j : ℚ)) n = weightMap 5 (fun i j => (entry table5 i j : ℚ)) n := by
  obtain ⟨c1, c2, c3⟩ := change_facts
  have eq : ∀ i j, f i j = entry (moved ε) i j := fun i j => by
    by_cases h : i < 33 ∧ j < 33
    · rw [hf, same i h.1 j h.2]
    · rw [hf, shift_zero c2 (by omega), entry_large hv i j (by omega),
        entry_large valid_table i j (by omega)]
      simp
  have all : ∀ i j, (entry (moved ε) i j ≠ 0 ↔ entry table5 i j ≠ 0) ∧
      i ! ∣ entry (moved ε) i j ∧ j ! ∣ entry (moved ε) i j := fun i j => by
    by_cases h : i < 33 ∧ j < 33
    · exact facts i h.1 j h.2
    · rw [entry_large hv i j (by omega), entry_large valid_table i j (by omega)]
      simp
  refine ⟨c1, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun j => ?_, ?_, fun n => ?_⟩
  · rw [eq, eq, entry_symmetric]
  · rw [eq]
    exact ⟨Int.natCast_nonneg _, by rw [Int.natCast_ne_zero]; exact (all i j).1⟩
  · rw [eq]
    exact ⟨Int.natCast_dvd_natCast.mpr (all i j).2.1, Int.natCast_dvd_natCast.mpr (all i j).2.2⟩
  · rw [hf, shift_zero c2 (Or.inl rfl)]; simp
  · rw [hf, c3]
  · have e : (fun i j => (f i j : ℚ)) = fun i j => (entry (moved ε) i j : ℚ) := by
      funext i j; rw [eq, Int.cast_natCast]
    rw [e]
    exact same_sequences hv valid_table hF fits_table hr rows_table hg hw n

theorem positive_example (hε : ε = 1 ∨ ε = -1) {f : ℕ → ℕ → ℤ}
    (hf : ∀ i j, f i j = entry table5 i j + ε * shift change i j) :
    change.length = 30 ∧ (∀ i j, f i j = f j i) ∧
    (∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 ↔ entry table5 i j ≠ 0)) ∧
    (∀ i j, (i ! : ℤ) ∣ f i j ∧ (j ! : ℤ) ∣ f i j) ∧
    (∀ j, f 5 j = entry table5 5 j) ∧
    f 17 6 = entry table5 17 6 + ε * 128047474114560000 ∧
    ∀ n, gapMap 0 (fun i j => (f i j : ℚ)) n = gapMap 0 (fun i j => (entry table5 i j : ℚ)) n ∧
      weightMap 5 (fun i j => (f i j : ℚ)) n = weightMap 5 (fun i j => (entry table5 i j : ℚ)) n := by
  rcases hε with rfl | rfl
  · exact positive_of hf moved_plus valid_plus fits_plus rows_plus gather_plus weigh_plus facts_plus
  · exact positive_of hf moved_minus valid_minus fits_minus rows_minus gather_minus weigh_minus facts_minus

end SignProjection.Spanning.Tables.Terms

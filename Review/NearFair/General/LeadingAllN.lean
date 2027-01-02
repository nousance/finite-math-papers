module

public import Review.NearFair.General.Exponential
public import Review.NearFair.General.MainCountFidelity

@[expose] public section

namespace NearFair.General
open Finset Matrix Tikhomirov UniformCorank
open scoped Classical
noncomputable section

theorem mainCount_eq_zero_of_size_le {n k : ℕ} (hn : n ≤ k) : mainCount k n = 0 := by
  unfold mainCount
  apply sum_eq_zero
  intro j hj
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  rw [Nat.choose_eq_zero_of_lt (by omega : n < k + j)]
  simp

theorem copyLevelSquareFirstMoment_eq_zero_of_size_le {n k : ℕ}
    (hk : 0 < k) (hn : n ≤ k) (p : ℝ) : copyLevelSquareFirstMoment p n k = 0 := by
  have hc : Fintype.card (CopyLevelLabel n k) = 0 := by
    rw [card_copyLevelLabel_eq, card_unsignedCopyLevel_eq_mainCount hk,
      mainCount_eq_zero_of_size_le hn, mul_zero]
  let _ : IsEmpty (CopyLevelLabel n k) := Fintype.card_eq_zero_iff.mp hc
  simp [copyLevelSquareFirstMoment]

theorem signMatrixRect_rank_pos {n : ℕ} (hn : 0 < n)
    (W : Fin n → Fin n → Bool) : 0 < (signMatrixRect W).rank := by
  rw [← Matrix.finrank_span_range_row]
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  let i : Fin n := ⟨0, hn⟩
  let v : Submodule.span ℝ (Set.range (signMatrixRect W).row) :=
    ⟨(signMatrixRect W).row i, Submodule.subset_span ⟨i, rfl⟩⟩
  refine ⟨v, ?_⟩
  intro hv
  have he := congrArg (fun x : Submodule.span ℝ (Set.range (signMatrixRect W).row) => x.val i) hv
  change (if W i i then (1 : ℝ) else -1) = 0 at he
  cases h : W i i <;> simp [h] at he

theorem corank_probability_eq_zero_of_size_le {n k : ℕ}
    (hk : 0 < k) (hn : n ≤ k) (p : ℝ) :
    prob (bernMat p (Fin n) (Fin n)) (fun W => k ≤ n - (signMatrixRect W).rank) = 0 := by
  have hfalse (W : Fin n → Fin n → Bool) : ¬k ≤ n - (signMatrixRect W).rank := by
    by_cases hn0 : n = 0
    · omega
    · have hr := signMatrixRect_rank_pos (by omega) W
      omega
  simp [prob, ind, hfalse]

/-- The literal statement of Theorem N_k, including the empty small-size
cases `n ≤ k`, where both the event and its structured first moment vanish. -/
theorem theoremN_all_n_exponential {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C c : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧ 0 < c ∧
      ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n))
          (fun W => k ≤ n - (signMatrixRect W).rank) - copyLevelSquareFirstMoment p n k| ≤
          C * Real.exp (-c * (n : ℝ)) * copyLevelSquareFirstMoment p n k := by
  obtain ⟨w, C, c, hw, hwc, hC, hc, h⟩ := theoremN_all_k_exponential hk
  refine ⟨w, C, c, hw, hwc, hC, hc, ?_⟩
  intro n p hp
  by_cases hn : k + 1 ≤ n
  · exact h n hn p hp
  · rw [corank_probability_eq_zero_of_size_le (by omega : 0 < k) (by omega),
      copyLevelSquareFirstMoment_eq_zero_of_size_le (by omega : 0 < k) (by omega)]
    simp

#print axioms theoremN_all_n_exponential

end
end NearFair.General

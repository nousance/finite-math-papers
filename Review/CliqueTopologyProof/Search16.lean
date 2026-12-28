module

public import Review.CliqueTopologyProof.Scaled

@[expose] public section

/-! # The searches for 8983 -/

namespace CliqueTopology.Search

theorem run_3_0 : search 40 48 3 (8983*2^(3+0+40-16)) = true := by decide +kernel
theorem run_4_0 : search 40 48 4 (8983*2^(4+0+40-16)) = true := by decide +kernel
theorem run_5_0 : search 40 48 5 (8983*2^(5+0+40-16)) = true := by decide +kernel
theorem run_6_0 : search 40 48 6 (8983*2^(6+0+40-16)) = true := by decide +kernel
theorem run_2_1 : search 40 48 2 (8983*2^(2+1+40-16)) = true := by decide +kernel
theorem run_3_1 : search 40 48 3 (8983*2^(3+1+40-16)) = true := by decide +kernel
theorem run_4_1 : search 40 48 4 (8983*2^(4+1+40-16)) = true := by decide +kernel
theorem run_1_2 : search 40 48 1 (8983*2^(1+2+40-16)) = true := by decide +kernel
theorem run_2_2 : search 40 48 2 (8983*2^(2+2+40-16)) = true := by decide +kernel

attribute [local irreducible] search in
theorem runs (w δ : ℕ) (h1 : 2^16 ≤ 8983*2^(w+δ)) (h2 : 8983*4^w*2^δ ≤ 2^16*3^w) :
    0 < w ∧ w ≤ 7 ∧ search 40 48 w (8983*2^(w+δ+40-16)) = true := by
  obtain ⟨hw, hδ⟩ := few (w₁ := 6) (δ₁ := 2) h2 (by decide +kernel) (by decide +kernel)
  refine ⟨?_, by omega, ?_⟩
  · rcases Nat.eq_zero_or_pos w with rfl | h
    · interval_cases δ <;> revert h1 h2 <;> decide +kernel
    · exact h
  · interval_cases δ <;> interval_cases w <;>
      first
      | exact absurd h1 (by decide +kernel) | exact absurd h2 (by decide +kernel)
      | exact run_3_0 | exact run_4_0 | exact run_5_0 | exact run_6_0 | exact run_2_1 | exact run_3_1 | exact run_4_1
      | exact run_1_2 | exact run_2_2

theorem not_16 {n : ℕ} (hn : 16 ≤ n) : 8983*2^(n-16) ∉ T n :=
  not_topology (by decide) hn (by decide) runs

end CliqueTopology.Search

module

public import Review.CliqueTopologyProof.Scaled
public import Review.CliqueTopologyProof.Start16
public import Review.CliqueTopologyProof.Search15Few
public import Review.CliqueTopologyProof.Search15Six
public import Review.CliqueTopologyProof.Search15Seven

@[expose] public section

/-! # The number 3821 -/

namespace CliqueTopology

section
-- Without this line the elaborator unfolds the finite sets when `n` is a numeral.
attribute [local irreducible] CliqueCounts.spectrum

theorem mem_15 : 3821 ∈ CliqueCounts.spectrum 15 :=
  graph_mem_of (L := fourRows 11 (2^0) (2^1+2^2) (2^0+2^3+2^4+2^5) (2^0+2^6+2^7+2^8+2^9+2^10)) (by decide +kernel)

theorem mem_from_15 {n : ℕ} (hn : 15 ≤ n) : 3821*2^(n-15) ∈ CliqueCounts.spectrum n := doubles mem_15 hn

end

namespace Search

attribute [local irreducible] search in
theorem runs15 (w δ : ℕ) (h1 : 2^15 ≤ 3821*2^(w+δ)) (h2 : 3821*4^w*2^δ ≤ 2^15*3^w) :
    0 < w ∧ w ≤ 7 ∧ search 40 48 w (3821*2^(w+δ+40-15)) = true := by
  obtain ⟨hw, hδ⟩ := few (w₁ := 7) (δ₁ := 3) h2 (by decide +kernel) (by decide +kernel)
  refine ⟨?_, by omega, ?_⟩
  · rcases Nat.eq_zero_or_pos w with rfl | h
    · interval_cases δ <;> revert h1 h2 <;> decide +kernel
    · exact h
  · interval_cases δ <;> interval_cases w <;>
      first
      | exact absurd h1 (by decide +kernel) | exact absurd h2 (by decide +kernel)
      | exact run15_4_0 | exact run15_5_0 | exact run15_6_0 | exact run15_7_0
      | exact run15_3_1 | exact run15_4_1 | exact run15_5_1 | exact run15_2_2

theorem not_15 {n : ℕ} (hn : 15 ≤ n) : 3821*2^(n-15) ∉ T n :=
  not_topology (by decide) hn (by decide) runs15

end Search
end CliqueTopology

module

public import Review.ExpansionProof.Finite
public import Review.ExpansionProof.SignRank
public import Review.ExpansionProof.Sixth

@[expose] public section

/-! # Corank two for fair signs with the sixth term and strict error -/

noncomputable section
namespace FiniteMath.Boundary

open Filter Asymptotics Expansion.Sixth

theorem tail_as_count (n : ℕ) :
    tail n = fairRankProb n (fun r => r+2 ≤ n) :=
  fair_rank_eq n (fun r => r+2 ≤ n)

theorem point_as_count (n : ℕ) :
    point n = fairRankProb n (fun r => r+2 = n) :=
  fair_rank_eq n (fun r => r+2 = n)

/-- Theorem 1, corank two. No external rank estimates are assumed. -/
theorem sign_rank_two :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/8 ∧ ∀ᶠ n : ℕ in atTop,
      |fairRankProb n (fun r => r+2 ≤ n) - sixTerms n 1| ≤ θ^n ∧
      |fairRankProb n (fun r => r+2 = n) - sixTerms n 0| ≤ θ^n := by
  obtain ⟨θ,hθ,hθ',h⟩ := corank_two finite_rank_expansion
  refine ⟨θ,hθ,hθ',h.mono ?_⟩
  intro n hn
  rw [← tail_as_count, ← point_as_count]
  exact hn

/-- The asymptotic equivalent of the remainder after the five larger bases. -/
theorem sign_after_five :
    ((fun n => fairRankProb n (fun r => r+2 ≤ n) - fiveTerms n) ~[atTop] leading) ∧
    ((fun n => fairRankProb n (fun r => r+2 = n) - fiveTerms n) ~[atTop] leading) := by
  simpa only [tail_as_count, point_as_count] using after_five finite_rank_expansion

#print axioms sign_rank_one
#print axioms finite_rank_expansion
#print axioms sign_rank_two
#print axioms sign_after_five

end FiniteMath.Boundary
end

module

public import Review.ExpansionProof.Singularity
public import Review.ExpansionProof.PairFormula

@[expose] public section

/-! # Singularity and exact corank one on the two-letter sample space -/

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter
open scoped Classical

def fairRankProb (n : ℕ) (P : ℕ → Prop) : ℝ :=
  (((univ : Finset (SignArray n n)).filter fun x => P (signMatrix x).rank).card : ℝ) /
    2 ^ (n*n)

theorem fair_rank_eq (n : ℕ) (P : ℕ → Prop) :
    prob 0 (1/2) (1/2) (fun x : Sample n n => P (realMat x).rank) = fairRankProb n P := by
  rw [prob_fair_eq_card, fairRankProb]
  congr 3
  ext x
  simp only [mem_filter, realMat_signSample]

/-- The same leading term and the same error base work for both probabilities. -/
theorem sign_rank_one :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      |fairRankProb n (fun r => r < n) - 4 * (n.choose 2 : ℝ) * (1/2)^n| ≤ c^n ∧
      |fairRankProb n (fun r => r = n-1) - 4 * (n.choose 2 : ℝ) * (1/2)^n| ≤ c^n := by
  obtain ⟨c,hc,hc',h⟩ := pairFormula_fair square_gap
  refine ⟨c,hc,hc',h.mono ?_⟩
  intro n hn
  rw [← fair_rank_eq, ← fair_rank_eq]
  exact hn

/-- The corresponding law-dependent expressions at bounded sign-bias budget. -/
theorem ternary_rank_one (T : ℝ) (hT : 0 ≤ T) :
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ ^ 2 ≤ T →
      let p := ρ^2 + (1-ρ)^2 * (1/2 + 2*δ^2)
      let q := ρ^2 + (1-ρ)^2 * (1/2 - 2*δ^2)
      |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n => (realMat x).rank < n) -
        2 * (n.choose 2 : ℝ) * (p^n + q^n)| ≤ c^n ∧
      |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n => (realMat x).rank = n-1) -
        2 * (n.choose 2 : ℝ) * (p^n + q^n)| ≤ c^n := by
  obtain ⟨w,c,hw,hc,hc',h⟩ := pairFormula_square square_gap T hT
  refine ⟨w,c,hw,hc,hc',h.mono ?_⟩
  intro n hn ρ δ hr hr' hd
  simpa only [realMat, pairPlus_eq, pairMinus_eq] using hn ρ δ hr hr' hd

#print axioms sign_rank_one
#print axioms ternary_rank_one

end FiniteMath.Boundary
end

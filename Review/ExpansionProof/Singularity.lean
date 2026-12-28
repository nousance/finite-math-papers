module

public import Review.ExpansionProof.Smith
public import Review.ExpansionProof.Square
public import Review.ExpansionProof.SignLaw

@[expose] public section

/-! # The strict exponential gap for singularity without signed pairs -/

noncomputable section
namespace FiniteMath.Boundary

open Filter Finset
open scoped Classical

/-- All probabilistic inputs to the square argument are proved for the same entry law. -/
theorem square_gap : SquareGap := square_gap_of_smith smith_tail

/-- A version of the event with real rank and explicit row and column tests. -/
theorem strict_square_bound :
    ∀ T : ℝ, 0 ≤ T →
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ ^ 2 ≤ T →
        prob ρ (pos ρ δ) (neg ρ δ)
          (fun x : Sample n n => (realMat x).rank < n ∧ pairFree x) ≤ c ^ n := by
  intro T hT
  obtain ⟨w,c,hw,hc,hc',h⟩ := square_gap T hT
  refine ⟨w,c,hw,hc,hc',h.mono ?_⟩
  intro n hn ρ δ hr hr' hd
  exact (pairFreeFailure_eq ρ δ n).trans_le (hn ρ δ hr hr' hd)

/-- Count the event directly in the space of all Boolean sign arrays. -/
theorem fair_square_bound :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      ((((univ : Finset (SignArray n n)).filter fun x =>
        (signMatrix x).rank < n ∧
          (∀ j k : Fin n, j ≠ k → (∃ i, x i j ≠ x i k) ∧ (∃ i, x i j = x i k)) ∧
          (∀ i k : Fin n, i ≠ k → (∃ j, x i j ≠ x k j) ∧ (∃ j, x i j = x k j))).card : ℝ)
        / 2 ^ (n*n)) ≤ c ^ n := by
  obtain ⟨c,hc,hc',h⟩ := square_gap.fair
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  rw [prob_fair_eq_card] at hn
  refine le_trans (le_of_eq ?_) hn
  congr 3
  ext x
  simp only [mem_filter, mem_univ, true_and, full_iff_real_rank_eq]
  change _ ↔ ¬ (realMat (signSample x)).rank = n ∧ pairFree (signSample x)
  rw [realMat_signSample, pairFree_signSample x hpos hpos]
  exact and_congr_left' (lt_iff_le_and_ne.trans (and_iff_right (Matrix.rank_le_height _)))

#print axioms square_gap
#print axioms strict_square_bound
#print axioms fair_square_bound

end FiniteMath.Boundary
end

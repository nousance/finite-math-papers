module

public import Review.ExpansionProof.SquareProof

@[expose] public section

/-! # The pair-free singularity gap for independent ternary entries -/

noncomputable section
namespace FiniteMath.Boundary

open Filter Topology

/-- Lemma 7, uniformly for a positive density window and any fixed bias
budget. The input here is exactly the one-extra-column arithmetic tail. -/
theorem square_gap_of_smith (hSmith : SmithTail) : SquareGap :=
  Square.gap_from_compression hSmith

/-- Pair-free singularity measured using the rank of the real matrix. -/
def pairFreeFailure (ρ δ : ℝ) (n : ℕ) : ℝ :=
  prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
    ((mat x).map (Int.castRingHom ℝ)).rank < n ∧ pairFree x)

theorem pairFreeFailure_eq (ρ δ : ℝ) (n : ℕ) :
    pairFreeFailure ρ δ n = prob ρ (pos ρ δ) (neg ρ δ)
      (fun x : Sample n n => ¬ full (mat x) ∧ pairFree x) := by
  apply prob_congr
  intro x
  rw [full_iff_real_rank_eq, lt_iff_le_and_ne]
  exact and_congr_left' (and_iff_right (Matrix.rank_le_height _))

/-- The upper exponential base in Lemma 7, for the sequences in Theorem 2.
All probability and bias hypotheses need only hold eventually. -/
theorem SquareGap.expBase (h : SquareGap) (ρ δ : ℕ → ℝ)
    (hρ : ∀ᶠ n in atTop, 0 ≤ ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∃ T : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) * (δ n)^2 ≤ T) :
    limsup (fun n : ℕ => (pairFreeFailure (ρ n) (δ n) n) ^ (n : ℝ)⁻¹) atTop < 1/2 := by
  obtain ⟨T, hT⟩ := hδ
  obtain ⟨w, c, hw, hc, hc', hbound⟩ := h (max T 0) (le_max_right _ _)
  have hprob : ∀ᶠ n : ℕ in atTop, 0 ≤ pairFreeFailure (ρ n) (δ n) n := by
    filter_upwards [hρ, hρ₀.eventually_le_const zero_lt_one,
      Square.eventually_bias_small T, hT] with n hn hw' hd ht
    exact prob_nonneg hn (pos_nonneg hw' (hd _ ht)) (neg_nonneg hw' (hd _ ht)) _
  refine lt_of_le_of_lt (limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le _ (hprob.mono fun n hn => Real.rpow_nonneg hn _)) ?_) hc'
  filter_upwards [hprob, hρ, hρ₀.eventually_le_const hw, hT, hbound,
    eventually_gt_atTop 0] with n hn hr hw' ht hb hn₀
  have hs := hb (ρ n) (δ n) hr hw' (ht.trans (le_max_left _ _))
  rw [← pairFreeFailure_eq] at hs
  exact (Real.rpow_le_rpow hn hs (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast hc.le hn₀.ne')

/-- The probability bound for the law assigning weight one half to each
sign and zero to the third letter. -/
theorem SquareGap.fair (h : SquareGap) :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      prob 0 (1/2) (1/2) (fun x : Sample n n => ¬ full (mat x) ∧ pairFree x) ≤ c^n := by
  obtain ⟨_, c, hw, hc, hc', hbound⟩ := h 0 le_rfl
  refine ⟨c, hc, hc', hbound.mono ?_⟩
  intro n hn
  simpa only [pos, neg, sub_zero, add_zero, one_mul] using
    hn 0 0 le_rfl hw.le (by simp)

end FiniteMath.Boundary
end

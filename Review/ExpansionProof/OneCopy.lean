module

public import Review.ExpansionProof.OneCopyRate
public import Review.ExpansionProof.OneShort

@[expose] public section

/-!
# Lower bound for the one-sided remainder

Take t iid columns. Require the first to contain only signs and subtract
the full, unconditional probability of a bounded row defect. Copy that
first column into each of the last b positions. The resulting rank is
at most t, and every restricted row rank is preserved.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Filter

/-- The lower base 2^(-b) holds at every fixed row support cutoff. -/
theorem copy_lower (a b s : ℕ) (ha : 0 < a) (hb : 0 < b) (T : ℝ) (hT : 0 ≤ T)
    {c : ℝ} (hc : 0 < c) (hcb : c < (1/2:ℝ)^b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
      c^t ≤ prob ρ (pos ρ δ) (neg ρ δ)
        (fun x : Sample (t+a) (t+b) => (realMat x).rank ≤ t ∧ ¬ rowLocal a s x) := by
  obtain ⟨γ, w, hγ, hγ', hw, hlocal⟩ := row_local_rate a s ha T hT
  obtain ⟨u, hu, hu', hgap, hbase⟩ := Copy.choose_mass hγ' hcb
  obtain ⟨v, hv, hsign⟩ := Copy.sign_window T hu hu'
  refine ⟨min w v, lt_min hw hv, ?_⟩
  filter_upwards [hlocal, hsign, Copy.shift_half hγ.le hgap a,
      Copy.shift_half hc.le hbase a, eventually_ge_atTop b]
    with t hl hs hsmall hmain ht ρ δ hr hr' hd
  obtain ⟨hrw, hrv⟩ := le_min_iff.mp hr'
  obtain ⟨hp, hq⟩ := hs ρ δ hr hrv hd
  let j : Fin t := ⟨0, hb.trans_le ht⟩
  have hret := Copy.retained_lower hr hu hp hq (pos_neg_sum ρ δ) j
    ((hl ρ δ hr hrw hd).trans hsmall)
  refine hmain.trans (le_trans ?_ (Copy.completion hr hu.le hp hq a b s j))
  rw [mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hret (pow_nonneg (pow_nonneg hu.le _) _)

end FiniteMath.Boundary.OneSide
end

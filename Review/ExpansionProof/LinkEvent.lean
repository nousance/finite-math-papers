module

public import Review.ExpansionProof.LinkEventFinite
public import Review.ExpansionProof.LinkFixedCore

@[expose] public section

/-!
# The maximal signed systems on either side of a square

At defect k ≥ 2, the cutoff 2⁻ᵏ is strictly above the two-sided endpoint
2¹⁻²ᵏ. The interior expansion suffices. At this cutoff both orientations
give the same sum, and the list at defect k+1 is empty.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Filter Finset Expansion OneSide
open scoped Classical

/-- The point and tail probabilities have the same leading sum, with
one common error base and density window. -/
theorem rank_errors (k : ℕ) (hk : 2 ≤ k) (T : ℝ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < (1/2 : ℝ)^k ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n : ℝ)*δ^2 ≤ T → ∀ point : Bool,
      |prob ρ (pos ρ δ) (neg ρ δ) (rankEvent (m := n) (n := n) point k) -
        2 * (∑ V ∈ Partition.family n k, actual ρ (pos ρ δ) (neg ρ δ) V ^ n)| ≤ γ^n := by
  obtain ⟨γ, ε, hγ, hγ', hε, h⟩ := all_top false (by simp) k (by omega) T
  refine ⟨γ, min ε 1, hγ, hγ', lt_min hε zero_lt_one, min_le_right _ _, ?_⟩
  filter_upwards [h, eventually_ge_atTop k] with n ht hn ρ δ hρ hρ' hδ point
  simpa only [Z_family, multiplicity, ite_true] using
    ht ρ δ hρ (hρ'.trans (min_le_left _ _)) hδ n hn le_rfl (Or.inr (Or.inl hk)) point

/-- Reindex the two-sided incidence estimate by the square order.
The fixed shift k is absorbed before choosing the final rate. -/
theorem seen_errors (k : ℕ) (hk : 0 < k) (T : ℝ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < (1/2 : ℝ)^k ∧ 0 < ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n : ℝ)*δ^2 ≤ T →
      |prob ρ (pos ρ δ) (neg ρ δ) (seen (Partition.family n k)) -
        2 * (∑ V ∈ Partition.family n k, actual ρ (pos ρ δ) (neg ρ δ) V ^ n)| ≤ γ^n := by
  obtain ⟨c, ε, hc, hc', hε, h⟩ := incidence_tail k k k hk hk (by omega) T true
  obtain ⟨γ, hcγ, hγ⟩ := exists_between hc'
  have hc₁ : c ≤ 1 := hc'.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨γ, ε, hc.trans hcγ, hγ, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (N+k), TwoSide.eventually_threshold hc hc₁ hcγ k]
    with n hn hshift ρ δ hρ hρ' hδ
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ n by omega)
  have hb : (t : ℝ)*δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right t k)) (sq_nonneg δ)).trans hδ
  rw [prob_congr (fun _ => seen_family_iff true), two_mul]
  simpa only [sides, Z_family] using
    (hN t (by omega) ρ δ hρ hρ' hb (Or.inl rfl)).trans (hshift t le_rfl)

/-- One error bound works simultaneously for both rank conventions and
every subfamily at the specified defect. F may vary with n and the law. -/
theorem event_errors (k : ℕ) (hk : 2 ≤ k) (T : ℝ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < (1/2 : ℝ)^k ∧ 0 < ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n : ℝ)*δ^2 ≤ T → ∀ point : Bool,
      |prob ρ (pos ρ δ) (neg ρ δ) (rankEvent (m := n) (n := n) point k) -
        2 * (∑ V ∈ Partition.family n k, actual ρ (pos ρ δ) (neg ρ δ) V ^ n)| ≤ γ^n ∧
      ∀ F : Finset (Core.Space n), F ⊆ Partition.family n k →
        |prob ρ (pos ρ δ) (neg ρ δ) (fun x => rankEvent point k x ∧ seen F x) -
          2 * (∑ V ∈ F, actual ρ (pos ρ δ) (neg ρ δ) V ^ n)| ≤ γ^n := by
  obtain ⟨a, u, ha, ha', hu, hu', hR⟩ := rank_errors k hk T
  obtain ⟨b, v, hb, hb', hv, hS⟩ := seen_errors k (by omega) T
  obtain ⟨d, hd, hd', hdouble⟩ := double_cost ha ha ha' ha'
  obtain ⟨γ, hγ, hγ', hmerge⟩ := double_cost hb hd hb' hd'
  refine ⟨γ, min u v, hγ, hγ', lt_min hu hv, ?_⟩
  filter_upwards [hR, hS, hdouble, hmerge, Square.eventually_bias_small T]
    with n hr hs he hm hsmall ρ δ hρ hρ' hδ point
  obtain ⟨hρu, hρv⟩ := le_min_iff.mp hρ'
  have hp := pos_nonneg (hρu.trans hu') (hsmall δ hδ)
  have hn := neg_nonneg (hρu.trans hu') (hsmall δ hδ)
  have hpoint := hr ρ δ hρ hρu hδ point
  have htail := hr ρ δ hρ hρu hδ false
  have hseen := hs ρ δ hρ hρv hδ
  have hdiff :
      prob ρ (pos ρ δ) (neg ρ δ) (rankEvent (m := n) (n := n) false k) -
        prob ρ (pos ρ δ) (neg ρ δ) (rankEvent (m := n) (n := n) point k) ≤ d^n := by
    linarith only [(abs_le.mp htail).2, (abs_le.mp hpoint).1, he]
  refine ⟨hpoint.trans ?_, fun F hF => ?_⟩
  · linarith only [he, hm, pow_nonneg ha.le n, pow_nonneg hb.le n]
  · exact (rank_seen_error hρ hp hn point hF).trans ((add_le_add hseen hdiff).trans hm)

end FiniteMath.Boundary.Links
end

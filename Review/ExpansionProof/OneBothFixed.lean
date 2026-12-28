module

public import Review.ExpansionProof.OneTransfer
public import Review.ExpansionProof.OneCutoff
public import Review.ExpansionProof.ExpansionAt

@[expose] public section

/-! # Both rank formulas at fixed positive deficits and a real cutoff -/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Filter Expansion
open scoped Classical

namespace BothFixed

variable {a b : ℕ} {D : Bool} {B θ T : ℝ}

private theorem raise {f : ℕ → ℝ → ℝ → ℝ} (hf : StrictRate D B T f) (h : B ≤ θ) :
    StrictRate D θ T f := by
  obtain ⟨c, ε, hc, hcB, hε, hbound⟩ := hf
  exact ⟨c, ε, hc, hcB.trans_le h, hε, hbound⟩

/-- At a cutoff strictly above the endpoint, the square transfer with
slack suffices. Charge the incidence and missed-space errors at the
dyadic endpoint before raising both lists to the requested cutoff. -/
theorem slack_tail (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (T : ℝ) (D : Bool)
    (hθ : (1/2:ℝ)^(a+b-1) < θ) :
    StrictRate D θ T (tailError D θ a b) := by
  let h := a+b-1
  let B := (1/2:ℝ)^h
  obtain ⟨s, c, ε, _, hc, hcθ, hε, hcore⟩ := core_slack a b ha hb T hθ
  have hu : StrictRate D θ T (fun t ρ δ =>
      prob ρ (pos ρ δ) (neg ρ δ) (unlocalized t a b s (m := t+a) (l := t+b))) := by
    refine ⟨c, ε, hc, hcθ, hε, ?_⟩
    filter_upwards [hcore] with t ht ρ δ hρ hρε hδ _
    exact ht ρ δ hρ hρε hδ
  have hm := raise ((missed_rate h (a*s) a b T D).add (missed_rate h (b*s) b a T D)) hθ.le
  have hi := raise (incidence_rate h a b ha hb le_rfl T D) hθ.le
  have hbase : StrictRate D θ T (tailError D B a b) := by
    refine ((hu.add hm).add hi).mono ?_
    intro t ht ρ δ hρ hp hn hD
    exact (abs_sub_le _ _ _).trans (add_le_add (unlisted_le hρ hp hn ht hD) le_rfl)
  have hl := cutoff_rate a b h a T D hθ.le
  have hr := cutoff_rate b a h b T D hθ.le
  refine (hbase.add (hl.add hr)).mono ?_
  intro t _ ρ δ _ _ _ _
  refine (abs_sub_le _ (sides D B (t+a) (t+b) a b ρ δ) _).trans (add_le_add le_rfl ?_)
  rw [sides, sides, add_sub_add_comm]
  exact abs_add_le _ _

/-- The next rank tail is strictly inside the available range even at
equality for the first tail. Both use the same law and the same cutoff. -/
theorem combine (hθ : (1/2:ℝ)^(a+b-1) ≤ θ) (h : StrictRate D θ T (tailError D θ a b)) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < θ ∧ 0 < ε ∧
      ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
        (D = true ∨ ρ = 0) → formulasAt D θ a b t ρ δ γ := by
  have hnext : (1/2:ℝ)^((a+1)+(b+1)-1) < θ :=
    (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)).trans_le hθ
  obtain ⟨c, u, hc, hcθ, hu, h₀⟩ := h
  obtain ⟨d, v, hd, hdθ, hv, h₁⟩ := slack_tail (a+1) (b+1) (by omega) (by omega) T D hnext
  obtain ⟨γ, hγ, hγθ, hmerge⟩ := merge_shifted hc hd hcθ hdθ b
  refine ⟨γ, min u v, hγ, hγθ, lt_min hu hv, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((h₀.and h₁).and hmerge)
  filter_upwards [eventually_gt_atTop N] with t ht ρ δ hρ hρε hδ hD
  obtain _ | t := t
  · omega
  obtain ⟨hρu, hρv⟩ := le_min_iff.mp hρε
  have hδ' : (t:ℝ)*δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ t)) (sq_nonneg δ)).trans hδ
  have hx := (hN (t+1) ht.le).1.1 ρ δ hρ hρu hδ hD
  have hy := (hN t (by omega)).1.2 ρ δ hρ hρv hδ' hD
  exact formulasAt_of_tail_errors ((add_le_add hx hy).trans (hN t (by omega)).2)

end BothFixed

/-- Both formulas with strict slack require no pair-free square estimate. -/
theorem both_fixed_slack (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (T : ℝ) (D : Bool)
    {θ : ℝ} (hθ : (1/2:ℝ)^(a+b-1) < θ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < θ ∧ 0 < ε ∧
      ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
        (D = true ∨ ρ = 0) → formulasAt D θ a b t ρ δ γ :=
  BothFixed.combine hθ.le (BothFixed.slack_tail a b ha hb T D hθ)

/-- The endpoint uses the explicit square hypothesis for the first tail
alone. Strict inequalities give the unconditional result above. -/
theorem both_fixed (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (T : ℝ) (D : Bool)
    {θ : ℝ} (hθ : (1/2:ℝ)^(a+b-1) ≤ θ) (hgap : (1/2:ℝ)^(a+b-1) = θ → SquareGap) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < θ ∧ 0 < ε ∧
      ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
        (D = true ∨ ρ = 0) → formulasAt D θ a b t ρ δ γ := by
  rcases lt_or_eq_of_le hθ with hlt | he
  · exact both_fixed_slack a b ha hb T D hlt
  apply BothFixed.combine hθ
  rw [← he]
  exact Expansion.tail_rate (core_strict (hgap he)) (a+b-1) a b ha hb le_rfl T D

end FiniteMath.Boundary.OneSide
end

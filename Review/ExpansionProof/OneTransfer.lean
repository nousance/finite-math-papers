module

public import Review.ExpansionProof.OneCore
public import Review.ExpansionProof.OneLong
public import Review.ExpansionProof.OneTransferFinite

@[expose] public section

/-!
# Direct transfer from a deterministically selected square

The same finite estimate gives a strict saving from a pair-free square
gap and an estimate at every larger base from the one-sided theorem alone.
The only random tests outside the square are the two disjoint strips.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Filter

namespace CoreTransfer

private theorem square_bias {T δ : ℝ} {t : ℕ} (ht : 1 ≤ t) (hδ : (t : ℝ)*δ^2 ≤ T) :
    ((t+1 : ℕ) : ℝ)*δ^2 ≤ 2*max 0 T := by
  have he : ((t+1 : ℕ) : ℝ) ≤ 2*t := by exact_mod_cast (show t+1 ≤ 2*t by omega)
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg δ)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hδ.trans (le_max_right _ _)) (by norm_num)

/-- Apply a bound on the square of order t+1 directly to the event with
neither bounded witness. The cutoff is large enough for both the square
bound and the fresh atom estimate. -/
theorem transfer {a b s₀ : ℕ} {T γ β θ w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 1/2 < β) (hβ' : β < 1)
    (hgap : γ * β^((a-1)+(b-1)) < θ) (hw : 0 < w)
    (hsquare : ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ w → ρ ≤ 1 → |δ| ≤ 1/2 → (t : ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (retained t s₀) ≤ γ^(t+1)) :
    ∃ s : ℕ, ∃ c ρ₀ : ℝ, 2 ≤ s ∧ 0 < c ∧ c < θ ∧ 0 < ρ₀ ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (t : ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (unlocalized (m := t+a) (l := t+b) t a b s) ≤ c^t := by
  have hβ₀ : 0 < β := by linarith
  let z := γ * β^((a-1)+(b-1))
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨c, hc, hc'⟩ := exists_between hgap
  obtain ⟨s₁, ε, hs₁, hε, hε', hbad⟩ :=
    TwoSide.eventually_bad_le (by positivity : 0 ≤ 2*max 0 T) hβ hβ' hz
  let s := max s₁ s₀
  have hs : 2 ≤ s := hs₁.trans (le_max_left _ _)
  refine ⟨s, c, min ε w, hs, hz.trans hc, hc', lt_min hε hw, ?_⟩
  filter_upwards [hsquare, (tendsto_add_atTop_nat 1).eventually hbad,
    TwoSide.eventually_union hz hc ha hb, eventually_ge_atTop 1, Square.eventually_bias_small T]
    with t hsquare' he hu ht hd ρ δ hρ hρ' hδ
  obtain ⟨hρε, hρw⟩ := le_min_iff.mp hρ'
  have hρ₁ := hρε.trans hε'
  have hsmall := hd δ hδ
  have hp := pos_nonneg hρ₁ hsmall
  have hn := neg_nonneg hρ₁ hsmall
  have hsquare'' : prob ρ (pos ρ δ) (neg ρ δ) (retained t s) ≤ γ^(t+1) :=
    (prob_mono hρ hp hn (fun _ h => retained.anti (le_max_right s₁ s₀) h)).trans
      (hsquare' ρ δ hρ hρw hρ₁ hsmall hδ)
  have he' : prob ρ (pos ρ δ) (neg ρ δ) (twoBad (n := t+1) ρ δ (β^(t+1)) s) ≤ z^(t+1) := by
    refine le_trans ?_ (he ρ δ hρ hρε hsmall (square_bias ht hδ))
    apply prob_mono hρ hp hn
    rintro _ ⟨u, hnormal, hsup, hatom⟩
    exact ⟨u, hnormal, (le_max_left _ _).trans_lt hsup, hatom⟩
  exact (joint_le hρ hρ₁ hsmall hβ₀.le (core_of_unlocalized ha hb hs) he' hsquare'').trans hu

end CoreTransfer

/-- Strict localization from the pair-free square gap. The square input
is explicit and there is no recurrence over probabilities of deletions. -/
theorem core_strict (h : SquareGap) : UnlocalizedTail := by
  intro a b ha hb T
  obtain ⟨w, γ, hw, hγ, hγ', hsq⟩ := h (2*max 0 T) (by positivity)
  obtain ⟨β, hβ, hβ', hgap⟩ := TwoSide.exists_strip_base hγ' ((a-1)+(b-1))
  rw [show (a-1)+(b-1)+1 = a+b-1 by omega] at hgap
  refine CoreTransfer.transfer (s₀ := 0) ha hb hγ hβ hβ' hgap hw ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hsq, eventually_ge_atTop 1]
    with t ht ht' ρ δ hρ hρw hρ₁ hd hδ
  refine le_trans ?_ (ht ρ δ hρ hρw (CoreTransfer.square_bias ht' hδ))
  exact prob_mono hρ (pos_nonneg hρ₁ hd) (neg_nonneg hρ₁ hd) (fun _ hY => hY.1)

/-- Above the cutoff, use just the one-sided estimate at deficits (1,1)
for the square and charge all remaining tests at a common base β. -/
theorem core_slack (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (T : ℝ) {θ : ℝ}
    (hθ : (1/2 : ℝ)^(a+b-1) < θ) :
    ∃ s : ℕ, ∃ c ρ₀ : ℝ, 2 ≤ s ∧ 0 < c ∧ c < θ ∧ 0 < ρ₀ ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (t : ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (unlocalized (m := t+a) (l := t+b) t a b s) ≤ c^t := by
  obtain ⟨β, hβ, hβ', hgap⟩ := Prescribed.exists_atom_base hθ
  rw [show a+b-1 = (a-1)+(b-1)+1 by omega, pow_succ'] at hgap
  obtain ⟨γ, hγ, hγβ⟩ := exists_between hβ
  have hγ₀ : 0 < γ := by linarith
  obtain ⟨s₀, _, hsquare⟩ := long_tail 1 1 (by decide) (by decide) (max 0 T) (le_max_left _ _)
  obtain ⟨w, hw, hsq⟩ := hsquare γ (by simpa using hγ)
  refine CoreTransfer.transfer (s₀ := s₀) ha hb (hγ₀.trans hγβ) hβ hβ' hgap hw ?_
  have hshift := TwoSide.eventually_threshold hγ₀ (hγβ.trans hβ').le hγβ 1
  filter_upwards [hsq, (tendsto_add_atTop_nat 1).eventually hshift]
    with t ht he ρ δ hρ hρw hρ₁ hd hδ
  refine le_trans ?_ ((ht ρ δ hρ hρw (hδ.trans (le_max_right _ _))).trans (he t le_rfl))
  exact prob_mono hρ (pos_nonneg hρ₁ hd) (neg_nonneg hρ₁ hd) (fun _ hY => hY.long)

end FiniteMath.Boundary.OneSide
end

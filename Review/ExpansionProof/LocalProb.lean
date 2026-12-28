module

public import Review.ExpansionProof.Local
public import Review.ExpansionProof.LocalProbPredict
public import Review.ExpansionProof.LocalProbRates
public import Review.ExpansionProof.TwoSideDefs

@[expose] public section

/-!
# Localization of the full deficit

Induct on the sum of the two positive deficits. A short row dependence
allows one row to be predicted from a bounded set of labels. After its
deletion the retained matrix is still unlocalized for the smaller deficits.
The cost of the predicted row recovers the factor of two in the cutoff.
The transpose gives the column case. Only the strict unbordered part of
the two-sided estimate is used.
-/

noncomputable section
namespace FiniteMath.Boundary

open Filter
open scoped Classical

namespace LocalProb

private def pointTail (a b : ℕ) (T : ℝ) : Prop :=
  ∃ s : ℕ, ∃ c ρ₀ : ℝ, 2 ≤ s ∧ 0 < c ∧ c < (1/2 : ℝ)^(a+b-1) ∧ 0 < ρ₀ ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (t : ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (unlocalized (m := t+a) (l := t+b) t a b s) ≤ c^t

private def rowEvent {m l : ℕ} (t a b s : ℕ) (x : Sample m l) : Prop :=
  unlocalized t a b s x ∧ rowLocal 1 s x

/-- The asymptotic threshold may depend on the fixed cutoff s. This lets
us take the maximum of the three cutoffs before choosing a dimension. -/
private def rowTail (a b : ℕ) (T : ℝ) : Prop :=
  ∃ s₀ : ℕ, ∃ c ρ₀ : ℝ, 0 < c ∧ c < (1/2 : ℝ)^(a+b-1) ∧ 0 < ρ₀ ∧
    ∀ s : ℕ, s₀ ≤ s → ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ ρ₀ → (t : ℝ)*δ^2 ≤ T →
        prob ρ (pos ρ δ) (neg ρ δ) (rowEvent (m := t+a) (l := t+b) t a b s) ≤ c^t

private theorem row_tail {a b : ℕ} {T : ℝ} (ha : 0 < a)
    (ih : 2 ≤ a → pointTail (a-1) b T) : rowTail a b T := by
  obtain _ | a := a
  · omega
  by_cases ha' : 0 < a
  case neg =>
    have ha₀ : a = 0 := by omega
    subst a
    obtain ⟨c, hc, hc'⟩ := exists_between
      (by positivity : 0 < (1/2 : ℝ)^((0+1)+b-1))
    refine ⟨0, c, 1, hc, hc', zero_lt_one, ?_⟩
    intro s _
    refine Eventually.of_forall fun t ρ δ _ _ _ => ?_
    have he : rowEvent (m := t+(0+1)) (l := t+b) t (0+1) b s = fun _ => False := by
      ext x
      exact iff_false_intro fun h => h.1.2.1 h.2
    rw [he, prob_false]
    exact pow_nonneg hc.le _
  obtain ⟨s₀, c, ε, _, hc, hc', hε, htail⟩ : pointTail a b T := ih (by omega)
  let B := (1/2 : ℝ)^((a+1)+b-1)
  have hgap : (1/2)*c < B := by
    have he : (a+1)+b-1 = (a+b-1)+1 := by omega
    unfold B
    rw [he, pow_succ, mul_comm]
    exact mul_lt_mul_of_pos_right hc' (by norm_num)
  obtain ⟨q, hq, hq'⟩ := exists_between
    (lt_min (by norm_num : (1/2 : ℝ) < 1) ((lt_div_iff₀ hc).mpr hgap))
  obtain ⟨hq₁, hqB⟩ := lt_min_iff.mp hq'
  have hq₀ : 0 < q := by linarith
  obtain ⟨d, hd, hd'⟩ := exists_between ((lt_div_iff₀ hc).mp hqB)
  refine ⟨s₀, d, min ε (1/2), (mul_pos hq₀ hc).trans hd, hd',
    lt_min hε (by norm_num), ?_⟩
  intro s hs
  filter_upwards [htail, eventually_entry_bound T hq,
    eventually_forecast_bound hq₀.le hq₁.le hc.le hd (a+1) b s]
    with t ht hlaw hcount ρ δ hρ hρ' hδ
  obtain ⟨hρε, hρ₂⟩ := le_min_iff.mp hρ'
  obtain ⟨hp, hb, hentry⟩ := hlaw ρ δ hρ hρ₂ hδ
  let P := unlocalized (m := t+a) (l := t+b) t a b s₀
  refine le_trans ?_ (le_trans (prob_forecast_le hρ hp hb hentry s P) ?_)
  · apply prob_mono hρ hp hb
    intro x hx
    obtain ⟨i, w, f, hy, hf⟩ := (local_extract ha hx.1 hx.2).2
    exact ⟨i, w, f, unlocalized_anti hs hy, hf⟩
  · refine le_trans ?_ hcount
    have hP : prob ρ (pos ρ δ) (neg ρ δ) P ≤ c^t := ht ρ δ hρ hρε hδ
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hP (pow_nonneg hq₀.le _)) (by positivity)

private theorem combine {a b : ℕ} {T : ℝ} (hstrict : TwoSideGap) (ha : 0 < a) (hb : 0 < b)
    (hr : rowTail a b T) (hc : rowTail b a T) : pointTail a b T := by
  obtain ⟨s₀, c₀, ε₀, hs₀, hc₀, hc₀', hε₀, h₀⟩ :=
    hstrict a b ha hb (max T 0) (le_max_right _ _)
  obtain ⟨s₁, c₁, ε₁, hc₁, hc₁', hε₁, h₁⟩ := hr
  obtain ⟨s₂, c₂, ε₂, hc₂, hc₂', hε₂, h₂⟩ := hc
  rw [Nat.add_comm b a] at hc₂'
  obtain ⟨d, hd, hd', hmerge⟩ := merge_rates hc₀ hc₁ hc₂ hc₀' hc₁' hc₂'
  let s := max s₀ (max s₁ s₂)
  have hs₀' : s₀ ≤ s := le_max_left _ _
  have hs₁ : s₁ ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs₂ : s₂ ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨s, d, min (1/2) (min ε₀ (min ε₁ ε₂)), hs₀.trans hs₀', hd, hd',
    lt_min (by norm_num) (lt_min hε₀ (lt_min hε₁ hε₂)), ?_⟩
  filter_upwards [h₀, h₁ s hs₁, h₂ s hs₂, hmerge, Square.eventually_bias_small T]
    with t ht₀ ht₁ ht₂ ht hsmall ρ δ hρ hρ' hδ
  simp only [le_min_iff] at hρ'
  obtain ⟨hρ₂, hρε₀, hρε₁, hρε₂⟩ := hρ'
  have hρ1 : ρ ≤ 1 := by linarith
  have hp := pos_nonneg hρ1 (hsmall δ hδ)
  have hn := neg_nonneg hρ1 (hsmall δ hδ)
  let E := unbordered (m := t+a) (l := t+b) t s₀
  let R := rowEvent (m := t+a) (l := t+b) t a b s
  let C := rowEvent (m := t+b) (l := t+a) t b a s
  have hcover : ∀ x : Sample (t+a) (t+b), unlocalized t a b s x →
      E x ∨ R x ∨ C (transpose x) := by
    intro x hx
    by_cases hx₁ : rowLocal 1 s x
    · exact Or.inr (Or.inl ⟨hx, hx₁⟩)
    by_cases hx₂ : rowLocal 1 s (transpose x)
    · exact Or.inr (Or.inr ⟨unlocalized_transpose hx, hx₂⟩)
    exact Or.inl (unbordered_anti hs₀' ⟨hx.1, hx₁, hx₂⟩)
  refine (prob_mono hρ hp hn hcover).trans ?_
  refine (prob_or_le hρ hp hn E (fun x => R x ∨ C (transpose x))).trans ?_
  refine le_trans ?_ ht
  refine add_le_add (ht₀ ρ δ hρ hρε₀ (hδ.trans (le_max_left _ _))) ?_
  refine (prob_or_le hρ hp hn R (fun x => C (transpose x))).trans ?_
  rw [prob_transpose C]
  exact add_le_add (ht₁ ρ δ hρ hρε₁ hδ) (ht₂ ρ δ hρ hρε₂ hδ)

private theorem point_tail (hstrict : TwoSideGap) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (T : ℝ) : pointTail a b T := by
  apply combine hstrict ha hb
  · exact row_tail ha fun h => point_tail hstrict (a-1) b (by omega) hb T
  · exact row_tail hb fun h => point_tail hstrict (b-1) a (by omega) ha T
termination_by a+b
decreasing_by all_goals omega

end LocalProb

/-- Lemma 9, with the support cutoff and the strict exponential gap chosen
uniformly for the specified bound on the sign bias. -/
theorem localization_of_strict (hstrict : TwoSideGap) : UnlocalizedTail :=
  LocalProb.point_tail hstrict

end FiniteMath.Boundary
end

module

public import Review.ExpansionProof.PolyStripsRates
public import Review.ExpansionProof.Local
public import Review.ExpansionProof.LocalProbPredict

@[expose] public section

/-!
# Localization at every polynomial order for fair signs

The cutoff is enlarged only when descending to smaller positive deficits.
Once it is fixed, all polynomial costs in the prediction of a deleted row
can be absorbed at any requested order.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter
open scoped Classical

namespace PolyStrips

private def Point (a b : ℕ) : Prop :=
  ∃ s : ℕ, 2 ≤ s ∧ Rapid ((1/2 : ℝ)^(a+b-1)) (fun t =>
    prob 0 (1/2) (1/2) (unlocalized (m := t+a) (l := t+b) t a b s))

private def withRow {m l : ℕ} (t a b s : ℕ) (x : Sample m l) : Prop :=
  unlocalized t a b s x ∧ rowLocal 1 s x

private def Rows (a b : ℕ) : Prop :=
  ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
    Rapid ((1/2 : ℝ)^(a+b-1)) (fun t =>
      prob 0 (1/2) (1/2) (withRow (m := t+a) (l := t+b) t a b s))

private theorem rows {a b : ℕ} (ha : 0 < a)
    (ih : 2 ≤ a → Point (a-1) b) : Rows a b := by
  obtain _ | a := a
  · omega
  by_cases ha' : 0 < a
  case neg =>
    have ha₀ : a = 0 := by omega
    subst a
    refine ⟨0, fun s _ k => Eventually.of_forall fun t => ?_⟩
    have he : withRow (m := t+(0+1)) (l := t+b) t (0+1) b s = fun _ => False := by
      ext x
      exact iff_false_intro fun hx => hx.1.2.1 hx.2
    simp only [he, prob_false, mul_zero]
    positivity
  obtain ⟨s₀, _, h⟩ : Point a b := ih (by omega)
  refine ⟨s₀, fun s hs => ?_⟩
  rw [show (a+1)+b-1 = (a+b-1)+1 by omega, pow_succ']
  have hq : ∀ i : Fin 3, ![(0 : ℝ),1/2,1/2] i ≤ 1/2 := by
    intro i
    fin_cases i <;> norm_num
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  refine (predict h (fun _ => prob_nonneg le_rfl hp hp _) (a+1) b s).mono ?_
  refine Eventually.of_forall fun t => ?_
  let P := unlocalized (m := t+a) (l := t+b) t a b s₀
  refine le_trans ?_ (LocalProb.prob_forecast_le le_rfl hp hp hq s P)
  apply prob_mono le_rfl hp hp
  intro x hx
  obtain ⟨i, w, f, hy, hf⟩ := (local_extract ha hx.1 hx.2).2
  exact ⟨i, w, f, unlocalized_anti hs hy, hf⟩

private theorem combine {a b : ℕ} (h : RapidUnbordered) (ha : 0 < a) (hb : 0 < b)
    (hR : Rows a b) (hC : Rows b a) : Point a b := by
  obtain ⟨s₀, hs₀, h₀⟩ := h a b ha hb
  obtain ⟨s₁, h₁⟩ := hR
  obtain ⟨s₂, h₂⟩ := hC
  rw [Nat.add_comm b a] at h₂
  let s := max s₀ (max s₁ s₂)
  have hs₀' : s₀ ≤ s := le_max_left _ _
  have hs₁ : s₁ ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs₂ : s₂ ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0 ≤ (1/2 : ℝ)^(a+b-1) := by positivity
  refine ⟨s, hs₀.trans hs₀', (h₀.add ((h₁ s hs₁).add (h₂ s hs₂) hB) hB).mono ?_⟩
  refine Eventually.of_forall fun t => ?_
  let E := unbordered (m := t+a) (l := t+b) t s₀
  let R := withRow (m := t+a) (l := t+b) t a b s
  let C := withRow (m := t+b) (l := t+a) t b a s
  have hcover (x : Sample (t+a) (t+b)) (hx : unlocalized t a b s x) :
      E x ∨ R x ∨ C (transpose x) := by
    by_cases hR : rowLocal 1 s x
    · exact Or.inr (Or.inl ⟨hx, hR⟩)
    by_cases hC : rowLocal 1 s (transpose x)
    · exact Or.inr (Or.inr ⟨unlocalized_transpose hx, hC⟩)
    exact Or.inl (unbordered_anti hs₀' ⟨hx.1, hR, hC⟩)
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  refine (prob_mono le_rfl hp hp hcover).trans ?_
  refine (prob_or_le le_rfl hp hp E (fun x => R x ∨ C (transpose x))).trans ?_
  refine add_le_add le_rfl ((prob_or_le le_rfl hp hp R (fun x => C (transpose x))).trans_eq ?_)
  rw [prob_transpose C]

private theorem point (h : RapidUnbordered) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Point a b := by
  refine combine h ha hb (rows ha ?_) (rows hb ?_)
  · exact fun _ => point h (a-1) b (by omega) hb
  · exact fun _ => point h (b-1) a (by omega) ha
termination_by a+b
decreasing_by all_goals omega

end PolyStrips

theorem rapid_localization (h : RapidUnbordered) : RapidUnlocalized :=
  PolyStrips.point h

end FiniteMath.Boundary.Converse
end

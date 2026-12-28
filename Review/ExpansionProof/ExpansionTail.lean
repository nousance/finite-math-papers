module

public import Review.ExpansionProof.ExpansionIncidence

@[expose] public section

/-! # Passing from local defects to the rank tail -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Filter
open scoped Classical

variable {t a b s : ℕ} {D : Bool} {B r p q : ℝ}

/-- The rank event splits into listed witnesses, the localization error,
and supported spaces below the cutoff in the two orientations. -/
theorem rank_cover (ht : 0 < t) (hD : D = true ∨ r = 0)
    {x : Sample (t+a) (t+b)} (hx : weight r p q x ≠ 0) (hr : (realMat x).rank ≤ t) :
    eitherSide D B a b x ∨ unlocalized t a b s x ∨
      missed D B (a*s) x ∨ missed D B (b*s) (transpose x) := by
  by_cases hl : rowLocal a s x
  · rcases rowLocal_cases (B := B) (by omega) (grid_of_weight_ne hD hx) le_rfl hl with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  by_cases hc : rowLocal b s (transpose x)
  · have ht' : weight r p q (transpose x) ≠ 0 := by rwa [weight_transpose]
    rcases rowLocal_cases (B := B) (by omega) (grid_of_weight_ne hD ht') le_rfl hc with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (Or.inr h))
  exact Or.inr (Or.inl ⟨hr, hl, hc⟩)

theorem unlisted_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 < t) (hD : D = true ∨ r = 0) :
    |prob r p q (fun x : Sample (t+a) (t+b) => (realMat x).rank ≤ t) -
        prob r p q (eitherSide D B a b (m := t+a) (l := t+b))| ≤
      prob r p q (unlocalized t a b s (m := t+a) (l := t+b)) +
        (prob r p q (missed D B (a*s) (m := t+a) (l := t+b)) +
          prob r p q (missed D B (b*s) (m := t+b) (l := t+a))) := by
  let E := eitherSide D B a b (m := t+a) (l := t+b)
  let U := unlocalized t a b s (m := t+a) (l := t+b)
  let L := missed D B (a*s) (m := t+a) (l := t+b)
  let R := missed D B (b*s) (m := t+b) (l := t+a)
  have hsub : prob r p q E ≤ prob r p q
      (fun x : Sample (t+a) (t+b) => (realMat x).rank ≤ t) :=
    prob_mono hr hp hq fun _ => rank_le_of_eitherSide
  rw [abs_of_nonneg (sub_nonneg.mpr hsub), sub_le_iff_le_add', ← prob_transpose R]
  refine (prob_mono_ne hr hp hq (fun _ hx => rank_cover (s := s) (B := B) ht hD hx)).trans ?_
  refine (prob_or_le hr hp hq E _).trans (add_le_add le_rfl ?_)
  refine (prob_or_le hr hp hq U _).trans (add_le_add le_rfl ?_)
  exact prob_or_le hr hp hq L (fun x => R (transpose x))

/-- The localization estimate at the given deficits suffices for any
larger cutoff, including the cutoff used for the preceding tail. -/
theorem unlisted_rate (hU : UnlocalizedTail) (h a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : h ≤ a+b-1) (T : ℝ) (D : Bool) :
    StrictRate D ((1/2)^h) T (fun t ρ δ =>
      |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (t+a) (t+b) => (realMat x).rank ≤ t) -
        prob ρ (pos ρ δ) (neg ρ δ) (eitherSide D ((1/2)^h) a b (m := t+a) (l := t+b))|) := by
  obtain ⟨s, c, ε, _, hc₀, hc', hε, hᵤ⟩ := hU a b ha hb T
  have hB := hc'.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  have hu : StrictRate D ((1/2)^h) T (fun t ρ δ =>
      prob ρ (pos ρ δ) (neg ρ δ) (unlocalized t a b s (m := t+a) (l := t+b))) := by
    refine ⟨c, ε, hc₀, hB, hε, ?_⟩
    filter_upwards [hᵤ] with t ht ρ δ hρ hρε hδ _
    exact ht ρ δ hρ hρε hδ
  have hl := missed_rate h (a*s) a b T D
  have hr := missed_rate h (b*s) b a T D
  refine (hu.add (hl.add hr)).mono ?_
  intro t ht ρ δ hρ hp hn hD
  exact unlisted_le hρ hp hn ht hD

def tailError (D : Bool) (B : ℝ) (a b t : ℕ) (ρ δ : ℝ) : ℝ :=
  |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (t+a) (t+b) => (realMat x).rank ≤ t) -
    sides D B (t+a) (t+b) a b ρ δ|

theorem tail_rate (hU : UnlocalizedTail) (h a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : h ≤ a+b-1) (T : ℝ) (D : Bool) :
    StrictRate D ((1/2)^h) T (tailError D ((1/2)^h) a b) := by
  have hu := unlisted_rate hU h a b ha hb hc T D
  have hi := incidence_rate h a b ha hb hc T D
  refine (hu.add hi).mono ?_
  intro t _ ρ δ _ _ _ _
  exact abs_sub_le _ _ _

end FiniteMath.Boundary.Expansion
end

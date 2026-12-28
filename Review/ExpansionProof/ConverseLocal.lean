module

public import Review.ExpansionProof.ConverseRates
public import Review.ExpansionProof.Local
public import Review.ExpansionProof.LocalProbPredict
public import Review.ExpansionProof.LocalProbRates
public import Review.ExpansionProof.TwoSideRelax

@[expose] public section

/-!
# Localization along the inherited sequence of entry laws

All smaller positive pairs of deficits use the very same square at t+1.
A common multiplicative factor R in the base passes through deletion of
a predicted line. This gives both the strict transfer at R = 1 and the
coarse estimate for the preceding rank tail.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter LocalProb

variable {a b m l : ℕ} {D : Bool} {R T : ℝ} {ρ δ : ℕ → ℝ}

/-- Unbordered estimate along a single sequence, at all positive deficits. -/
def Borders (R : ℝ) (ρ δ : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ s : ℕ,
    Below (R * (1/2 : ℝ)^(a+b-1)) (fun t => prob (ρ t) (pos (ρ t) (δ t)) (neg (ρ t) (δ t))
      (unbordered t s (m := t+a) (l := t+b)))

theorem borders_of_square (H : Admissible D T ρ δ)
    (h : Below (1/2) (fun t => sigma (t+1) (ρ t) (δ t))) : Borders 1 ρ δ := by
  obtain ⟨γ, hγ, hγ', hsq⟩ := h
  intro a b ha hb
  obtain ⟨β, hβ, hβ', hgap⟩ := TwoSide.exists_strip_base hγ' ((a-1)+(b-1))
  rw [show (a-1)+(b-1)+1 = a+b-1 by omega] at hgap
  obtain ⟨γ', hγγ, hγb⟩ := exists_between ((lt_div_iff₀
    (pow_pos (show 0 < β by linarith) _)).mpr hgap)
  have hgap' := (lt_div_iff₀ (pow_pos (show 0 < β by linarith) _)).mp hγb
  obtain ⟨s, c, w, _, hc, hc', hw, _, ht⟩ :=
    TwoSide.transfer ha hb H.budget (hγ.trans hγγ) hβ hβ' hgap'
  refine ⟨s, c, hc, by simpa using hc', ?_⟩
  filter_upwards [H.window hw, ht, hsq, eventually_shift_pow hγ hγγ 1] with t hwin h hs hrate
  exact h _ _ hwin.1 hwin.2.1 hwin.2.2.1 (hs.trans hrate)

theorem borders_relaxed (H : Admissible D T ρ δ) (hR : 1 < R) : Borders R ρ δ := by
  intro a b ha hb
  obtain ⟨s, c, w, _, hc, hc', hw, ht⟩ := two_side_relax R hR a b ha hb T H.budget
  refine ⟨s, c, hc, hc', ?_⟩
  filter_upwards [H.window hw, ht] with t hwin h
  exact h _ _ hwin.1 hwin.2.1 hwin.2.2.1

/-- Localization for one pair of deficits. -/
def Localized (R : ℝ) (ρ δ : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∃ s : ℕ, Below (R * (1/2 : ℝ)^(a+b-1)) (fun t =>
    prob (ρ t) (pos (ρ t) (δ t)) (neg (ρ t) (δ t))
      (unlocalized t a b s (m := t+a) (l := t+b)))

private def short (t a b s : ℕ) (x : Sample m l) : Prop :=
  unlocalized t a b s x ∧ rowLocal 1 s x

private theorem short_rate (H : Admissible D T ρ δ) (hR : 0 < R) (ha : 0 < a)
    (ih : 2 ≤ a → Localized R ρ δ (a-1) b) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, Below (R * (1/2 : ℝ)^(a+b-1)) (fun t =>
      prob (ρ t) (pos (ρ t) (δ t)) (neg (ρ t) (δ t))
        (short t a b s (m := t+a) (l := t+b))) := by
  obtain _ | a := a
  · omega
  by_cases ha' : 0 < a
  case neg =>
    have hzero : a = 0 := by omega
    subst a
    obtain ⟨c, hc, hc'⟩ := exists_between (by positivity : 0 < R * (1/2:ℝ)^((0+1)+b-1))
    refine ⟨0, fun s _ => ⟨c, hc, hc', Eventually.of_forall fun t => ?_⟩⟩
    have he : short t 1 b s (m := t+1) (l := t+b) = fun _ => False := by
      ext x
      exact iff_false_intro fun h => h.1.2.1 h.2
    simp only [Nat.zero_add, he, prob_false]
    exact pow_nonneg hc.le _
  obtain ⟨s₀, c, hc, hc', htail⟩ : Localized R ρ δ a b := ih (by omega)
  let B := R * (1/2 : ℝ)^((a+1)+b-1)
  have hgap : (1/2)*c < B := by
    unfold B
    rw [show (a+1)+b-1 = (a+b-1)+1 by omega, pow_succ, ← mul_assoc, mul_comm (1/2 : ℝ)]
    exact mul_lt_mul_of_pos_right hc' (by norm_num)
  obtain ⟨q, hq, hq'⟩ := exists_between
    (lt_min (by norm_num : (1/2 : ℝ) < 1) ((lt_div_iff₀ hc).mpr hgap))
  obtain ⟨hq₁, hqB⟩ := lt_min_iff.mp hq'
  have hq₀ : 0 < q := by linarith
  obtain ⟨d, hd, hd'⟩ := exists_between ((lt_div_iff₀ hc).mp hqB)
  refine ⟨s₀, fun s hs => ⟨d, (mul_pos hq₀ hc).trans hd, hd', ?_⟩⟩
  filter_upwards [htail, H.window (show (0:ℝ) < 1/2 by norm_num), eventually_entry_bound T hq,
    eventually_forecast_bound hq₀.le hq₁.le hc.le hd (a+1) b s] with t ht hwin hlaw hcount
  obtain ⟨hr, hr', hb, _⟩ := hwin
  obtain ⟨hp, hn, hentry⟩ := hlaw _ _ hr hr' hb
  let P := unlocalized t a b s₀ (m := t+a) (l := t+b)
  refine le_trans ?_ (le_trans (prob_forecast_le hr hp hn hentry s P) ?_)
  · apply prob_mono hr hp hn
    intro x hx
    obtain ⟨i, w, f, hy, hf⟩ := (local_extract ha hx.1 hx.2).2
    exact ⟨i, w, f, unlocalized_anti hs hy, hf⟩
  · exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (pow_nonneg hq₀.le _)) (by positivity)).trans hcount

theorem localized (H : Admissible D T ρ δ) (hR : 0 < R) (hB : Borders R ρ δ)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Localized R ρ δ a b := by
  obtain ⟨s₀, h₀⟩ := hB a b ha hb
  obtain ⟨s₁, h₁⟩ := short_rate (b := b) H hR ha
    (fun _ => localized H hR hB (a-1) b (by omega) hb)
  obtain ⟨s₂, h₂⟩ := short_rate (b := a) H hR hb
    (fun _ => localized H hR hB (b-1) a (by omega) ha)
  let s := max s₀ (max s₁ s₂)
  have hs₀ : s₀ ≤ s := le_max_left _ _
  have hs₁ : s₁ ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs₂ : s₂ ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have hcol := h₂ s hs₂
  rw [Nat.add_comm b a] at hcol
  refine ⟨s, (h₀.add ((h₁ s hs₁).add hcol)).mono ?_⟩
  filter_upwards [H.law] with t ht
  obtain ⟨hr, hp, hn, _⟩ := ht
  let U := unbordered t s₀ (m := t+a) (l := t+b)
  let L := short t a b s (m := t+a) (l := t+b)
  let C := short t b a s (m := t+b) (l := t+a)
  have hcov (x : Sample (t+a) (t+b)) (hx : unlocalized t a b s x) :
      U x ∨ L x ∨ C (transpose x) := by
    by_cases hl : rowLocal 1 s x
    · exact Or.inr (Or.inl ⟨hx, hl⟩)
    by_cases hc : rowLocal 1 s (transpose x)
    · exact Or.inr (Or.inr ⟨unlocalized_transpose hx, hc⟩)
    exact Or.inl (unbordered_anti hs₀ ⟨hx.1, hl, hc⟩)
  refine (prob_mono hr hp hn hcov).trans ((prob_or_le hr hp hn U _).trans ?_)
  refine add_le_add le_rfl ((prob_or_le hr hp hn L (fun x => C (transpose x))).trans ?_)
  rw [prob_transpose C]
termination_by a+b
decreasing_by all_goals omega

end FiniteMath.Boundary.Converse
end

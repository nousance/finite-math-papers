module

public import Review.ExpansionProof.ConverseAdaptive
public import Review.ExpansionProof.ConverseExceptional
public import Review.ExpansionProof.ConverseShort
public import Review.ExpansionProof.ExpansionRank
public import Review.ExpansionProof.Support

@[expose] public section

/-!
# A quantitative lower bound for the unlisted event

Once the common support bound is fixed, the duplication argument applies to
every rank target. The fair law pays exactly one factor 1/2 per additional
entry. For the ternary law every fixed smaller factor is available eventually.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Expansion
open scoped Classical

variable {t a b h S : ℕ} {D : Bool} {T d c K : ℝ} {ρ δ : ℕ → ℝ}

/-- Number of new positions in a (t+a) by (t+b) completion. -/
def added (a b t : ℕ) : ℕ := (t+1)*(a-1) + (t+1)*(b-1) + (a-1)*(b-1)

theorem added_area (ha : 0 < a) (hb : 0 < b) (t : ℕ) :
    added a b t = (t+a)*(t+b) - (t+1)^2 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  apply Nat.eq_sub_of_add_eq
  simp only [added, Nat.succ_sub_one]
  simp only [Nat.succ_eq_add_one]
  ring

/-- Extra positions grow by a+b−2 per unit increase in the rank target. -/
theorem added_linear (a b t : ℕ) :
    added a b t = ((a-1)+(b-1))*t + added a b 0 := by
  unfold added
  ring

theorem duplicate_unlisted
    (hs : ∀ m (V : Core.Space m), (1/2 : ℝ)^h ≤ fair V → (active V).card ≤ S)
    {x : Sample (t+1) (t+1)}
    (hx : unbordered t (max ((a+1)*S) ((b+1)*S)) x) (i j : Fin (t+1)) :
    unlisted D h t (a+1) (b+1) (duplicate a b i j x) := by
  have hu := duplicate_unlocalized i j (a := a) (b := b) (s := S)
    (le_max_left _ _) (le_max_right _ _) hx
  refine ⟨hu.1, ?_⟩
  rintro (hw | hw)
  · exact hu.2.1 (witnessed_rowLocal hs (Nat.succ_pos _) hw)
  · exact hu.2.2 (witnessed_rowLocal hs (Nat.succ_pos _) hw)

/-- The completion may choose its row and column separately for each input.
The cost comparison is only needed on the selected square event. -/
theorem completion_le {r e : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ pos r e) (hq : 0 ≤ neg r e)
    (hs : ∀ m (V : Core.Space m), (1/2 : ℝ)^h ≤ fair V → (active V).card ≤ S)
    {E : Sample (t+1) (t+1) → Prop}
    (he : ∀ x, E x → unbordered t (max ((a+1)*S) ((b+1)*S)) x)
    {i j : Sample (t+1) (t+1) → Fin (t+1)}
    (hk : ∀ x, E x → K * weight r (pos r e) (neg r e) x ≤
      weight r (pos r e) (neg r e) (duplicate a b (i x) (j x) x)) :
    K * prob r (pos r e) (neg r e) E ≤ outside D h (a+1) (b+1) t r e := by
  unfold outside
  rw [show t+(a+1) = (t+1)+a by omega, show t+(b+1) = (t+1)+b by omega]
  exact prob_lower_of_completion hr hp hq (duplicate_injective a b i j)
    (fun x hx => duplicate_unlisted hs (he x hx) _ _) hk

/-- The exact fair-sign completion, with the first row and column copied. -/
theorem fair_finite (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ m (V : Core.Space m), (1/2 : ℝ)^h ≤ fair V → (active V).card ≤ S) (t : ℕ) :
    (1/2 : ℝ)^(added a b t) * prob 0 (1/2) (1/2)
      (unbordered t (max (a*S) (b*S)) (m := t+1) (l := t+1)) ≤
        outside D h a b t 0 0 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hp : pos 0 0 = 1/2 := by simp [pos]
  have hq : neg 0 0 = 1/2 := by simp [neg]
  let E := unbordered t (max ((a+1)*S) ((b+1)*S)) (m := t+1) (l := t+1)
  have h := completion_le (a := a) (b := b) (D := D) (E := E)
    (K := (1/2 : ℝ)^(added (a+1) (b+1) t))
    (i := fun _ => 0) (j := fun _ => 0) (r := 0) (e := 0) le_rfl
    (by rw [hp]; norm_num) (by rw [hq]; norm_num) hs (fun _ h => h) (by
      intro x _
      rw [hp, hq]
      exact (weight_duplicate_fair a b _ _ x).symm.le)
  rwa [hp, hq] at h

/-- Quantitative lower bound with the full cost 2^(-(mn−u²)) for the
fair-sign law, for any fixed support cutoff exponent h. -/
theorem fair_lower (D : Bool) (h : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 3/8 < c) :
    ∀ᶠ t : ℕ in atTop,
      (1/2 : ℝ)^(added a b t) * (sigma (t+1) 0 0 - c^(t+1)) ≤ outside D h a b t 0 0 := by
  obtain ⟨S, hs⟩ := exists_active_bound h
  filter_upwards [sigma_trim (Admissible.fair D) (max (a*S) (b*S)) hc] with t ht
  simp only [pos, neg, sub_zero, add_zero, one_mul] at ht
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (fair_finite ha hb hs t)

theorem adaptive_finite {r e : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ pos r e) (hq : 0 ≤ neg r e)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (hs : ∀ m (V : Core.Space m), (1/2 : ℝ)^h ≤ fair V → (active V).card ≤ S) (t : ℕ) :
    d^(added a b t) * (prob r (pos r e) (neg r e)
      (unbordered t (max (a*S) (b*S)) (m := t+1) (l := t+1)) -
      prob r (pos r e) (neg r e) (fun x : Sample (t+1) (t+1) =>
        weight r (pos r e) (neg r e) x < d^((t+1)*(t+1)))) ≤ outside D h a b t r e := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨i, j, hk⟩ := adaptive_choice (Nat.succ_pos t) hr hp hq hd a b
  let U := unbordered t (max ((a+1)*S) ((b+1)*S)) (m := t+1) (l := t+1)
  let F := fun x : Sample (t+1) (t+1) => weight r (pos r e) (neg r e) x < d^((t+1)*(t+1))
  let E := fun x => U x ∧ ¬F x
  have hcover (x) (hx : U x) : E x ∨ F x :=
    or_iff_not_imp_right.mpr (fun hf => ⟨hx, hf⟩)
  have hprob := (prob_mono hr hp hq hcover).trans (prob_or_le hr hp hq E F)
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hprob) (pow_nonneg hd _)).trans
    (completion_le (a := a) (b := b) (i := i) (j := j) hr hp hq hs
      (fun _ hx => hx.1) (fun x hx => hk x (le_of_not_gt hx.2)))

/-- Under a vanishing zero mass, every fixed per-entry factor below
one half is available without any restriction on how fast it vanishes. -/
theorem adaptive_lower (H : Admissible D T ρ δ) (h : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hd' : d < 1/2) (hc : 3/8 < c) :
    ∀ᶠ t : ℕ in atTop,
      d^(added a b t) * (sigma (t+1) (ρ t) (δ t) - c^(t+1)) ≤
        outside D h a b t (ρ t) (δ t) := by
  obtain ⟨S, hs⟩ := exists_active_bound h
  obtain ⟨e, he, hec⟩ := exists_between hc
  have he₀ : 0 < e := by linarith
  filter_upwards [H.law, sigma_trim H (max (a*S) (b*S)) he,
    light_eventually hd hd' H.vanish H.law he₀,
    (tendsto_add_atTop_nat 1).eventually (Square.eventually_poly_mul_pow he₀.le hec 2 0)]
    with t hL htrim hlight hrate
  obtain ⟨hr, hp, hq, _⟩ := hL
  refine le_trans ?_ (adaptive_finite hr hp hq ha hb hd hs t)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd _)
  simp only [pow_zero, mul_one] at hrate
  linarith only [htrim, hlight, hrate]

end FiniteMath.Boundary.Converse
end

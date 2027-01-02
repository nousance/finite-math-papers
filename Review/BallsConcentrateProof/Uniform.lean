module

public import Review.BallsConcentrateProof.Gap
public import Review.BallsConcentrateProof.Shapes
public import Review.BallsSharedLine.Solution

@[expose] public section

/-! # The gaps below the third and the fourth value are uniform -/

noncomputable section
namespace BallsConc
open Finset BallsRect
open scoped Classical

variable {r a b n : ℕ}

/-- A pattern with at most 13 cells that is at least as likely as H, but less than v. -/
def Below (r : ℕ) (H : Finset (Fin a × Fin b)) (v : ℝ) : Prop :=
  ∃ (a' b' : ℕ) (K : Finset (Fin a' × Fin b')), #K ≤ 13 ∧ P r H ≤ P r K ∧ P r K < v

lemma below_tr {H : Finset (Fin a × Fin b)} {v : ℝ} (h : Below r (tr H) v) : Below r H v := by
  obtain ⟨a', b', K, h1, h2, h3⟩ := h
  exact ⟨a', b', K, h1, by rwa [P_tr] at h2, h3⟩

lemma six_rows_below (hr : 1 ≤ r) {H : Finset (Fin a × Fin b)} {s : Fin a → Bool} {t : Fin b → Bool}
    (hB : Balanced H s t) (h : 6 ≤ #{i | ∃ k, (i, k) ∈ H}) : IsRect 6 H ∨ Below r H (z r 6) := by
  have hr' : Side (fun i k => (i, k) ∈ H) t := side_of fun i => by convert hB.1 i
  have h6 : 6 ≤ #{i | 2 ≤ #{k | (i, k) ∈ H}} := by
    refine h.trans (card_le_card fun i hi => ?_)
    obtain ⟨k, hk⟩ := (mem_filter.mp hi).2
    obtain ⟨k', h1, h2⟩ := hr'.one hk
    refine mem_filter.mpr ⟨mem_univ _, one_lt_card.mpr ⟨k, by simp [hk], k', by simp [h1], ?_⟩⟩
    rintro rfl; exact h2 rfl
  by_cases he : P r H = z r 6
  · exact Or.inl ((rectangle_bound hr (by norm_num) H h6).2.mp he)
  · obtain ⟨K, h1, h2, h3⟩ := sub_rect hr (by norm_num) h6 he
    exact Or.inr ⟨_, _, K, h2, P_mono hr h1, h3⟩

lemma has_below (hr : 1 ≤ r) {H : Finset (Fin a × Fin b)}
    (h : Has (fun i k => (i, k) ∈ H) shared) : Copy shared H ∨ Below r H (P r shared) := by
  obtain ⟨e, f, he, hf, hs⟩ := h
  have sub : place shared e f ⊆ H := by
    intro p hp
    obtain ⟨p', h1, rfl⟩ := mem_image.mp hp
    exact hs p' h1
  have pp := P_place hr shared he hf
  by_cases hE : place shared e f = H
  · exact Or.inl ⟨e, f, he, hf, hE.symm⟩
  · obtain ⟨K, h1, h2, h3⟩ := one_more hr sub (more_edges hr (ssubset_of_subset_of_ne sub hE)).ne
    have c : #(place shared e f) ≤ 8 := card_image_le.trans (by decide)
    exact Or.inr ⟨_, _, K, by omega, P_mono hr h1, pp ▸ h3⟩

theorem core (hr : 1 ≤ r) (hn : 12 ≤ n) {X : Fin n → Fin n → Bool} (hX : HalfFull X)
    {s t : Fin n → Bool} (hb : Best X s t) (hne : (errs X s t).Nonempty)
    (h2 : ¬ Rect 2 (errs X s t)) (h4 : ¬ Rect 4 (errs X s t)) :
    Rect 6 (errs X s t) ∨ (Copy shared (errs X s t) ∨ Copy shared (tr (errs X s t))) ∨
      Below r (errs X s t) (z r 6) ∨ Below r (errs X s t) (P r shared) ∨
      P r (errs X s t) ≤ z r 2 ^ 2 := by
  have col {X : Fin n → Fin n → Bool} {s t : Fin n → Bool} (hX : HalfFull X) (hb : Best X s t)
      (ht : 2 * #{k | t k = true} ≠ n) : Below r (errs X s t) (z r 6) := by
    obtain ⟨K, h1, h2, h3⟩ := sub_every_row hr (all_rows hX ht) (best_col hb) (j := 6) (by norm_num) hn
    exact ⟨_, _, K, by omega, P_mono hr h1, h3⟩
  by_cases ht : 2 * #{k | t k = true} = n
  swap
  · exact Or.inr (Or.inr (Or.inl (col hX hb ht)))
  by_cases hs : 2 * #{i | s i = true} = n
  swap
  · have := col (half_tr hX) (best_tr hb) hs
    rw [← tr_errs] at this
    exact Or.inr (Or.inr (Or.inl (below_tr this)))
  have hB := balanced_errs hX hs ht
  set H := errs X s t
  by_cases c1 : 6 ≤ #{i | ∃ k, (i, k) ∈ H}
  · rcases six_rows_below hr hB c1 with h | h
    exacts [Or.inl (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  by_cases c2 : 6 ≤ #{k | ∃ i, (i, k) ∈ H}
  · rcases six_rows_below (H := tr H) hr (balanced_tr hB) (by simpa only [mem_tr] using c2) with h | h
    exacts [Or.inl (Or.inr h), Or.inr (Or.inr (Or.inl (below_tr h)))]
  right
  rcases small_case hB hne (by omega) (by omega) h2 h4 with h | h | h | h
  · rcases has_below hr h with h | h
    exacts [Or.inl (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  · have h' : Has (fun k i => (k, i) ∈ tr H) shared := by simpa only [mem_tr] using h
    rcases has_below hr h' with h | h
    exacts [Or.inl (Or.inr h), Or.inr (Or.inr (Or.inl (below_tr h)))]
  · have g := (has_le hr h).1
    rw [squares_value] at g
    exact Or.inr (Or.inr (Or.inr g))
  · exact Or.inr (Or.inr (Or.inr ((has_le hr h).1.trans (eight_bound hr))))

lemma cmp (hr : 1 ≤ r) : (r ≤ 2 → P r shared < z r 6) ∧ (3 ≤ r → z r 6 < P r shared) := by
  have := FiniteMath.Verification.BallsSharedLine.comparison r hr
  rw [show FiniteMath.Verification.BallsSharedLine.P r (univ : Finset (Fin 6 × Fin 2)) =
    z r 6 from rect_value r 6] at this
  exact this

/-- One gap for all orders. -/
theorem uniform (hr : 1 ≤ r) : ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {X : Fin n → Fin n → Bool}
    {s t : Fin n → Bool}, 12 ≤ n → HalfFull X → Best X s t → (errs X s t).Nonempty →
    ¬ Rect 2 (errs X s t) → ¬ Rect 4 (errs X s t) →
      P r (errs X s t) ≤ z r 4 - δ ∧
      (r ≤ 2 → ¬ Rect 6 (errs X s t) → P r (errs X s t) ≤ z r 6 - δ) ∧
      (3 ≤ r → ¬ (Copy shared (errs X s t) ∨ Copy shared (tr (errs X s t))) →
        P r (errs X s t) ≤ P r shared - δ) := by
  obtain ⟨δ₁, d1, g1⟩ := gap hr 13 (z r 6)
  obtain ⟨δ₂, d2, g2⟩ := gap hr 13 (P r shared)
  have h64 : z r 6 < z r 4 := z_anti hr (by norm_num)
  have hs4 := shared_lt hr
  have hzs := shared_larger hr
  have hne : z r 6 ≠ P r shared := by
    rcases le_or_gt r 2 with h | h
    exacts [((cmp hr).1 h).ne', ((cmp hr).2 h).ne]
  obtain ⟨δ, h0, l1, l2, l3, l4, l5, l6⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ z r 4 - z r 6 ∧
      δ ≤ z r 4 - P r shared ∧ δ ≤ P r shared - z r 2 ^ 2 ∧ δ ≤ |z r 6 - P r shared| := by
    refine ⟨min δ₁ (min δ₂ (min (z r 4 - z r 6) (min (z r 4 - P r shared)
      (min (P r shared - z r 2 ^ 2) |z r 6 - P r shared|)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := abs_pos.mpr (sub_ne_zero.mpr hne)
      simp only [lt_min_iff]
      exact ⟨d1, d2, by linarith, by linarith, by linarith, this⟩
    all_goals simp
  refine ⟨δ, h0, fun {n X s t} hn hX hb h1 h2 h4 => ?_⟩
  have c := core hr hn hX hb h1 h2 h4
  have low6 (r2 : r ≤ 2) : P r shared ≤ z r 6 - δ := by
    have := (cmp hr).1 r2
    rw [abs_of_pos (by linarith)] at l6; linarith
  have low3 (r3 : 3 ≤ r) : z r 6 ≤ P r shared - δ := by
    have := (cmp hr).2 r3
    rw [abs_of_neg (by linarith)] at l6; linarith
  rcases c with h | h | ⟨a', b', K, k1, k2, k3⟩ | ⟨a', b', K, k1, k2, k3⟩ | h
  · have e := rect_P hr h
    exact ⟨by linarith, fun _ hc => absurd h hc, fun r3 _ => by have := low3 r3; linarith⟩
  · have e := copy_P hr h
    exact ⟨by linarith, fun r2 _ => by have := low6 r2; linarith, fun _ hc => absurd h hc⟩
  · have g := g1 K k1 k3
    exact ⟨by linarith, fun _ _ => by linarith, fun r3 _ => by have := low3 r3; linarith⟩
  · have g := g2 K k1 k3
    exact ⟨by linarith, fun r2 _ => by have := low6 r2; linarith, fun _ _ => by linarith⟩
  · exact ⟨by linarith, fun r2 _ => by have := low6 r2; linarith, fun _ _ => by linarith⟩

end BallsConc

module

public import Review.BallsConcentrateProof.Stars
public import Review.BallsSharedLineProof.Shared
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # The bounds averaged over the two orientations -/

noncomputable section
namespace BallsConc
open Finset BallsRect
open scoped Classical

variable {r a b : ℕ}

theorem rectangle_bound (hr : 1 ≤ r) {j : ℕ} (hj : 1 ≤ j) (H : Finset (Fin a × Fin b))
    (h : j ≤ #{i | 2 ≤ #{k | (i, k) ∈ H}}) : P r H ≤ z r j ∧
      (P r H = z r j ↔ ∃ (J : Finset (Fin a)) (w w' : Fin b), #J = j ∧ w ≠ w' ∧ H = J ×ˢ {w, w'}) := by
  obtain ⟨J, hJ, hc⟩ := exists_subset_card_eq h
  have hJ0 : J.Nonempty := card_pos.mp (by omega)
  have ch : ∀ i, ∃ u v : Fin b, i ∈ J → u ≠ v ∧ (i, u) ∈ H ∧ (i, v) ∈ H := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨u, hu, v, hv, hne⟩ := one_lt_card.mp (show 1 < _ from (mem_filter.mp (hJ hi)).2)
      exact ⟨u, v, fun _ => ⟨hne, (mem_filter.mp hu).2, (mem_filter.mp hv).2⟩⟩
    · obtain ⟨i₀, hi₀⟩ := hJ0
      obtain ⟨u, -⟩ := card_pos.mp (lt_of_lt_of_le two_pos (mem_filter.mp (hJ hi₀)).2)
      exact ⟨u, u, fun h => absurd h hi⟩
  choose u v huv using ch
  have c1 := concentrate (alph_A hr) H hJ0 u v huv
  have c2 := concentrate (alph_Q hr) H hJ0 u v huv
  rw [hc] at c1 c2
  have zm := z_mean r j
  constructor
  · unfold P; linarith [c1.1, c2.1]
  · constructor
    · intro he
      unfold P at he
      have h1 : compatible (A r) (Q r) H = mm (A r) (Q r) #J := by rw [hc]; linarith [c1.1, c2.1]
      obtain ⟨w, w', hw, hH⟩ := concentrate_eq (alph_A hr) H hJ0 u v huv h1
      exact ⟨J, w, w', hc, hw, hH⟩
    · rintro ⟨J', w, w', hc', hw, rfl⟩
      unfold P
      rw [rect_mean (alph_A hr) hw, rect_mean (alph_Q hr) hw, hc', zm]

theorem unbalanced (hr : 1 ≤ r) {j : ℕ} (hj : 1 ≤ j) (H : Finset (Fin a × Fin b))
    (E : Finset (Fin a)) (hE : #E = 2 * j) (u : Fin a → Fin b) (hu : ∀ i ∈ E, (i, u i) ∈ H)
    (load : ∀ k, #{i ∈ E | u i = k} ≤ j) : P r H < z r j := by
  have h1 := stars (alph_A hr) H hj E hE u hu load
  have h2 := stars (alph_Q hr) H hj E hE u hu load
  rw [z_mean]; unfold P; linarith

theorem eight_bound (hr : 1 ≤ r) : P r eight ≤ z r 2 ^ 2 := by
  have h1 := eight_le (alph_A hr)
  have h2 := eight_le (alph_Q hr)
  rw [z_both.1] at h1; rw [z_both.2] at h2
  unfold P; linarith

theorem squares_value (r : ℕ) : P r squares = z r 2 ^ 2 := by
  unfold P; rw [squares_eq, squares_eq, z_both.1, z_both.2]; ring

theorem shared_larger (hr : 1 ≤ r) : z r 2 ^ 2 < P r shared := by
  rw [shared_value, z_two]
  unfold f
  have r0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [div_pow, mul_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) < 13 * r ^ 3 + 96 * r ^ 2 + 179 * r := by positivity
  have p : (0 : ℝ) < ((r : ℝ) + 1) ^ 4 := by positivity
  have := mul_pos this p
  nlinarith

theorem more_edges (hr : 1 ≤ r) {H H' : Finset (Fin a × Fin b)} (h : H ⊂ H') : P r H' < P r H := by
  have h1 := extra (alph_A hr) h
  have h2 := extra (alph_Q hr) h
  unfold P; linarith

end BallsConc

module

public import Review.BallsConcentrateProof.Center
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! # Gaps that do not depend on the size of the table -/

noncomputable section
namespace BallsConc
open Finset BallsRect
open scoped Classical

variable {r a b : ℕ}

/-- Few cells stand in few rows and columns. -/
lemma compress (H : Finset (Fin a × Fin b)) : ∃ (m m' : ℕ) (H' : Finset (Fin m × Fin m'))
    (e : Fin m → Fin a) (f : Fin m' → Fin b), m ≤ #H ∧ m' ≤ #H ∧ Function.Injective e ∧
      Function.Injective f ∧ H = place H' e f := by
  let e := (H.image Prod.fst).orderEmbOfFin rfl
  let f := (H.image Prod.snd).orderEmbOfFin rfl
  refine ⟨_, _, univ.filter fun p => (e p.1, f p.2) ∈ H, e, f, card_image_le, card_image_le,
    e.injective, f.injective, ?_⟩
  ext ⟨i, k⟩
  unfold place
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    have h1 : i ∈ Set.range e := by
      rw [range_orderEmbOfFin]; exact mem_coe.mpr (mem_image_of_mem Prod.fst h)
    have h2 : k ∈ Set.range f := by
      rw [range_orderEmbOfFin]; exact mem_coe.mpr (mem_image_of_mem Prod.snd h)
    obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy⟩ := h2
    exact ⟨(x, y), by simp only [hx, hy]; exact h, by simp only [hx, hy]⟩
  · rintro ⟨p, h, h'⟩; rwa [h'] at h

lemma gap (hr : 1 ≤ r) (M : ℕ) (v : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ {a b : ℕ} (H : Finset (Fin a × Fin b)),
    #H ≤ M → P r H < v → P r H ≤ v - δ := by
  let W : Finset ℝ := (range (M + 1)).biUnion fun m => (range (M + 1)).biUnion fun m' =>
    univ.image fun H' : Finset (Fin m × Fin m') => P r H'
  have key : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ W, x < v → x ≤ v - δ := by
    rcases (W.filter (· < v)).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun x hx hv => ?_⟩
      have : x ∈ W.filter (· < v) := mem_filter.mpr ⟨hx, hv⟩
      rw [h] at this; simp at this
    · obtain ⟨x, hx, hm⟩ := exists_max_image _ id h
      refine ⟨v - x, sub_pos.mpr (mem_filter.mp hx).2, fun y hy hv => ?_⟩
      have := hm y (show y ∈ W.filter (· < v) from mem_filter.mpr ⟨hy, hv⟩)
      simp only [id] at this; linarith
  obtain ⟨δ, h0, h⟩ := key
  refine ⟨δ, h0, fun {a b} H hM hv => h _ ?_ hv⟩
  obtain ⟨m, m', H', e, f, h1, h2, he, hf, hH⟩ := compress H
  simp only [W, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  exact ⟨m, by omega, m', by omega, H', by rw [hH, P_place hr H' he hf]⟩

lemma P_mono (hr : 1 ≤ r) {K H : Finset (Fin a × Fin b)} (h : K ⊆ H) : P r H ≤ P r K := by
  rcases eq_or_ssubset_of_subset h with rfl | h
  exacts [le_rfl, (more_edges hr h).le]

/-- One more cell. -/
lemma one_more (hr : 1 ≤ r) {K H : Finset (Fin a × Fin b)} (h : K ⊆ H) (hne : P r H ≠ P r K) :
    ∃ K' ⊆ H, #K' ≤ #K + 1 ∧ P r K' < P r K := by
  have hs : K ⊂ H := ssubset_of_subset_of_ne h (by rintro rfl; exact hne rfl)
  obtain ⟨c, hc, hc'⟩ := exists_of_ssubset hs
  exact ⟨insert c K, insert_subset hc h, card_insert_le _ _, more_edges hr (ssubset_insert hc')⟩

lemma sub_rect (hr : 1 ≤ r) {j : ℕ} (hj : 1 ≤ j) {H : Finset (Fin a × Fin b)}
    (h : j ≤ #{i | 2 ≤ #{k | (i, k) ∈ H}}) (hne : P r H ≠ z r j) :
    ∃ K ⊆ H, #K ≤ 2 * j + 1 ∧ P r K < z r j := by
  obtain ⟨J, hJ, hc⟩ := exists_subset_card_eq h
  have ch (i : Fin a) : ∃ W ⊆ ({k | (i, k) ∈ H} : Finset (Fin b)), i ∈ J → #W = 2 := by
    by_cases hi : i ∈ J
    · obtain ⟨W, h1, h2⟩ := exists_subset_card_eq (mem_filter.mp (hJ hi)).2
      exact ⟨W, h1, fun _ => h2⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hi⟩
  choose W hW cW using ch
  let K : Finset (Fin a × Fin b) := J.biUnion fun i => (W i).image fun k => (i, k)
  have mK {i k} : (i, k) ∈ K ↔ i ∈ J ∧ k ∈ W i := by simp [K]
  have sK : K ⊆ H := by
    rintro ⟨i, k⟩ hik
    exact (mem_filter.mp (hW i (mK.mp hik).2)).2
  have cK : #K ≤ 2 * j := by
    refine card_biUnion_le.trans ((sum_le_sum fun i hi => card_image_le.trans (cW i hi).le).trans ?_)
    rw [sum_const, hc, smul_eq_mul, mul_comm]
  have rK : j ≤ #{i | 2 ≤ #{k | (i, k) ∈ K}} := by
    rw [← hc]
    refine card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← cW i hi]
    exact card_le_card fun k hk => mem_filter.mpr ⟨mem_univ _, mK.mpr ⟨hi, hk⟩⟩
  have b := (rectangle_bound hr hj K rK).1
  rcases b.lt_or_eq with h1 | h1
  · exact ⟨K, sK, by omega, h1⟩
  · obtain ⟨K', g1, g2, g3⟩ := one_more hr sK (by rw [h1]; exact hne)
    exact ⟨K', g1, by omega, h1 ▸ g3⟩

/-- Unbalanced signs, with few cells. -/
lemma sub_every_row (hr : 1 ≤ r) {n : ℕ} {H : Finset (Fin n × Fin b)} (h1 : ∀ i, ∃ k, (i, k) ∈ H)
    (h2 : ∀ k, 2 * #{i | (i, k) ∈ H} ≤ n) {j : ℕ} (hj : 1 ≤ j) (hn : 2 * j ≤ n) :
    ∃ K ⊆ H, #K ≤ 2 * j ∧ P r K < z r j := by
  obtain ⟨E, u, hE, hu, load⟩ := pick_rows h1 h2 hn (by omega)
  refine ⟨E.image fun i => (i, u i), ?_, card_image_le.trans hE.le, ?_⟩
  · intro c hc
    obtain ⟨i, -, rfl⟩ := mem_image.mp hc
    exact hu i
  · exact unbalanced hr hj _ E hE u (fun i hi => mem_image_of_mem _ hi) load

end BallsConc

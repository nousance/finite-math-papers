module

public import Review.BallsLeadersProof.Tables
public import Review.BallsLeadersProof.Center

@[expose] public section

/-! Theorem 1.1. -/

noncomputable section
namespace BallsLeaders
open Finset BallsWeights Filter Topology
open BallsSigns (Table)
open BallsConc (HalfFull errs Best mem_errs blocks switched Half Copy place tr all_rows Rect IsRect)
open scoped Classical
open BallsRect (A Q P z shared)

variable {r n h : ℕ}

/-- The size relative to the largest ball. -/
def frac (r : ℕ) (X : Table n) : ℝ := (#(ball r X) : ℝ) / #(ball r (center n))

theorem frac_lt {X Y : Table n} : frac r X < frac r Y ↔ #(ball r X) < #(ball r Y) := by
  have : (0 : ℝ) < #(ball r (center n)) := by exact_mod_cast ball_pos (r := r) (center n)
  unfold frac; rw [div_lt_div_iff_of_pos_right this]; exact Nat.cast_lt

theorem frac_center (r n : ℕ) : frac r (center n) = 1 := by
  have : (0 : ℝ) < #(ball r (center n)) := by exact_mod_cast ball_pos (r := r) (center n)
  exact div_self this.ne'

/-- For large orders the relative size is close to P of the errors. -/
theorem close (hr : 1 ≤ r) {ε : ℝ} (e0 : 0 < ε) : ∃ N : ℕ, ∀ h : ℕ, N ≤ h → 1 ≤ h → ∀ X : Table (2 * h), HalfFull X →
    ∀ s t, Best X s t → |frac r X - P r (errs X s t)| < ε := by
  obtain ⟨C, C0, H⟩ := transfer hr
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N, fun h hh h1 X hX s t hb => (H (2 * h) (by omega) (even_two_mul h) X hX s t hb).trans_lt ?_⟩
  have a : (N : ℝ) ≤ h := by exact_mod_cast hh
  have b : (1 : ℝ) ≤ h := by exact_mod_cast h1
  rw [div_lt_iff₀ e0] at hN
  rw [div_lt_iff₀ (by positivity)]
  push_cast
  nlinarith

theorem turned_half {k : ℕ} (hk : k ≤ h) (h1 : 1 ≤ h) : HalfFull (turned (2 * h) (2 * k)) := by
  rw [turned_eq]; exact switched_half (rows_half hk) (rows_half h1)

/-- The value of P at X_j. -/
theorem turned_P (hr : 1 ≤ r) {k : ℕ} (hk : 8 * k < 2 * h) {s t : Fin (2 * h) → Bool}
    (hb : Best (turned (2 * h) (2 * k)) s t) : P r (errs (turned (2 * h) (2 * k)) s t) = z r (2 * k) := by
  have hI := rows_half (h := h) (k := k) (by omega)
  have hJ := rows_half (h := h) (k := 1) (by omega)
  rw [turned_eq] at hb ⊢
  rw [BallsConc.switched_errs hk hI hJ hb]
  obtain ⟨w, w', hw, e⟩ := card_eq_two.mp ((BallsConc.half_card hJ).trans (by norm_num))
  exact BallsConc.rect_P hr (.inl ⟨rowsOf h k, w, w', BallsConc.half_card hI, hw, by rw [e]⟩)

theorem from_none {X : Table (2 * h)} (hX : HalfFull X) {s t : Fin (2 * h) → Bool} (hH : errs X s t = ∅) :
    Equivalent X (turned (2 * h) 0) := by
  obtain ⟨e, f, g⟩ := BallsConc.no_errs hX hH
  exact .inl ⟨e, f, fun i j => by rw [turned_zero, center_blocks]; exact g i j⟩

theorem from_rect {k : ℕ} (k1 : 1 ≤ k) (hk : 2 * k < 2 * h) {X : Table (2 * h)} (hX : HalfFull X)
    {s t : Fin (2 * h) → Bool} (hR : Rect (2 * k) (errs X s t)) : Equivalent X (turned (2 * h) (2 * k)) := by
  have key {X : Table (2 * h)} (hX : HalfFull X) {s t : Fin (2 * h) → Bool} (hR : IsRect (2 * k) (errs X s t)) :
      Same X (turned (2 * h) (2 * k)) := by
    obtain ⟨k', I, J, e, f, hk', hI, hJ, g⟩ := BallsConc.rect_errs (by omega) hk (by omega) hX hR
    obtain rfl : k = k' := by omega
    rw [turned_eq]
    exact Same.trans ⟨e, f, g⟩ (switched_same hI (rows_half (by omega)) hJ (rows_half (by omega)))
  rcases hR with h | h
  · exact .inl (key hX h)
  · rw [BallsConc.tr_errs] at h
    exact .inr (key (BallsConc.half_tr hX) h)

/-- The three largest sizes. -/
theorem three (hr : 1 ≤ r) : ∃ N : ℕ, ∀ h : ℕ, N ≤ h →
    (HalfFull (turned (2 * h) 0) ∧ HalfFull (turned (2 * h) 2) ∧ HalfFull (turned (2 * h) 4)) ∧
    #(ball r (turned (2 * h) 2)) < #(ball r (turned (2 * h) 0)) ∧
    #(ball r (turned (2 * h) 4)) < #(ball r (turned (2 * h) 2)) ∧
    ∀ X : Table (2 * h), HalfFull X → Equivalent X (turned (2 * h) 0) ∨ Equivalent X (turned (2 * h) 2) ∨
      Equivalent X (turned (2 * h) 4) ∨ #(ball r X) < #(ball r (turned (2 * h) 4)) := by
  obtain ⟨δ, d0, gap⟩ := BallsConc.uniform hr
  have z02 : z r 2 < 1 := by
    have := BallsRect.z_anti hr (show 0 < 2 by norm_num)
    have e := BallsConc.rect_P hr (j := 0) (H := (∅ : Finset (Fin 2 × Fin 2))) (.inl ⟨∅, 0, 1, rfl, by decide, by simp⟩)
    rw [BallsWeights.P_empty] at e; linarith
  have z24 : z r 4 < z r 2 := BallsRect.z_anti hr (by norm_num)
  obtain ⟨ε, e0, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ δ ∧ 2 * ε ≤ 1 - z r 2 ∧ 2 * ε ≤ z r 2 - z r 4 :=
    ⟨min (δ / 2) (min ((1 - z r 2) / 2) ((z r 2 - z r 4) / 2)), by
      simp only [lt_min_iff]; exact ⟨by linarith, by linarith, by linarith⟩,
      by have := min_le_left (δ / 2) (min ((1 - z r 2) / 2) ((z r 2 - z r 4) / 2)); linarith,
      by have := (min_le_right (δ / 2) (min ((1 - z r 2) / 2) ((z r 2 - z r 4) / 2))).trans (min_le_left _ _); linarith,
      by have := (min_le_right (δ / 2) (min ((1 - z r 2) / 2) ((z r 2 - z r 4) / 2))).trans (min_le_right _ _); linarith⟩
  obtain ⟨N, hN⟩ := close hr e0
  refine ⟨max N 10, fun h hh => ?_⟩
  have hn : N ≤ h := (le_max_left _ _).trans hh
  have h10 : 10 ≤ h := (le_max_right _ _).trans hh
  have at_ (k : ℕ) (hk : k ≤ 2) : |frac r (turned (2 * h) (2 * k)) - z r (2 * k)| < ε := by
    obtain ⟨s, t, hb⟩ := best_exists (turned (2 * h) (2 * k))
    have := hN h hn (by omega) _ (turned_half (by omega) (by omega)) s t hb
    rwa [turned_P hr (by omega) hb] at this
  have a2 := abs_lt.mp (at_ 1 (by norm_num))
  have a4 := abs_lt.mp (at_ 2 le_rfl)
  norm_num at a2 a4
  have a0 : frac r (turned (2 * h) 0) = 1 := by rw [turned_zero, frac_center]
  refine ⟨⟨turned_half (k := 0) (by omega) (by omega), turned_half (k := 1) (by omega) (by omega),
    turned_half (k := 2) (by omega) (by omega)⟩, frac_lt.mp (by rw [a0]; linarith), frac_lt.mp (by linarith),
    fun X hX => ?_⟩
  obtain ⟨s, t, hb⟩ := best_exists X
  rcases (errs X s t).eq_empty_or_nonempty with g | g
  · exact .inl (from_none hX g)
  by_cases g2 : Rect 2 (errs X s t)
  · exact .inr (.inl (from_rect (k := 1) le_rfl (by omega) hX g2))
  by_cases g4 : Rect 4 (errs X s t)
  · exact .inr (.inr (.inl (from_rect (k := 2) (by norm_num) (by omega) hX g4)))
  refine .inr (.inr (.inr (frac_lt.mp ?_)))
  have u := (gap (by omega) hX hb g g2 g4).1
  have v := abs_lt.mp (hN h hn (by omega) X hX s t hb)
  linarith

/-- The first limit in (1). -/
theorem limit_center (hr : 1 ≤ r) : Tendsto (fun h : ℕ => (#(ball r (turned (2 * h) 0)) : ℝ) / leading r (2 * h)) atTop (𝓝 1) := by
  obtain ⟨C, C0, H⟩ := size hr
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_ge_atTop 1] with h hh
  rw [Real.dist_eq, turned_zero]
  refine (H (2 * h) (by omega) (even_two_mul h)).trans ?_
  have : (0 : ℝ) < h := by exact_mod_cast hh
  push_cast
  gcongr
  linarith

/-- The second limit in (1). -/
theorem limit_turned (hr : 1 ≤ r) (k : ℕ) : Tendsto (fun h : ℕ => (#(ball r (turned (2 * h) (2 * k))) : ℝ) /
    #(ball r (turned (2 * h) 0))) atTop (𝓝 (z r (2 * k))) := by
  rw [Metric.tendsto_atTop]
  intro ε e0
  obtain ⟨N, hN⟩ := close hr e0
  refine ⟨max N (4 * k + 1), fun h hh => ?_⟩
  have hn : N ≤ h := (le_max_left _ _).trans hh
  have hk : 4 * k + 1 ≤ h := (le_max_right _ _).trans hh
  obtain ⟨s, t, hb⟩ := best_exists (turned (2 * h) (2 * k))
  have := hN h hn (by omega) _ (turned_half (by omega) (by omega)) s t hb
  rw [turned_P hr (by omega) hb] at this
  rw [Real.dist_eq, turned_zero]; exact this

end BallsLeaders

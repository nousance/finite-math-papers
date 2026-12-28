module

public import Review.Tikhomirov.Levy
public import Review.Tikhomirov.Statements
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The threshold `T_p(x, L)`: first properties

For the threshold of TeX 1529-1532 (`threshold` in `Defs.lean`):

* `0 ≤ T_p(x, L) ≤ 1`;
* `bernLevy_le_of_threshold_lt`: `L(∑ b_i x_i, t) ≤ L t` for `T_p(x, L) < t ≤ 1`;
* `bernLevy_le_of_threshold_le`: the same for all `t ≥ T_p(x, L)` when `L ≥ 1`
  (the step "by the definition of the threshold" of TeX 1786-1788);
* `mul_threshold_le_bernLevy`: `L(∑ b_i x_i, T) ≥ L T` at `T = T_p(x, L)`, the
  inequality behind the third property of the vector `Y(p, x, L, s)`
  (TeX 1797-1800);
* `min_le_threshold`: `T_p(x, L) ≥ min(1, (1-p)^n / L)`, the correct form of
  the remark in TeX 1533 (`thresholdLower_holds`);
* `not_threshold_ge_literal`: the remark as literally written,
  `T_p(x, L) ≥ (1-p)^n / L` for all `L > 0`, is false (take `n = 1`, `p = 1/2`,
  `L = 1/4`: the right-hand side is `2` and the threshold is at most `1`).
-/

namespace Tikhomirov

noncomputable section

variable {n : ℕ}

theorem threshold_le_one (p : ℝ) (x : Fin n → ℝ) (L : ℝ) : threshold p x L ≤ 1 :=
  Real.sSup_le (fun _ ht => ht.2.1) zero_le_one

theorem threshold_nonneg (p : ℝ) (x : Fin n → ℝ) (L : ℝ) : 0 ≤ threshold p x L :=
  Real.sSup_nonneg fun _ ht => ht.1.le

theorem le_threshold_of_mem {p L : ℝ} {x : Fin n → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    (h : L * t < bernLevy p x t) : t ≤ threshold p x L :=
  le_csSup ⟨1, fun _ ht => ht.2.1⟩ ⟨h0, h1, h⟩

/-- Above the threshold the concentration function is at most `L t`. -/
theorem bernLevy_le_of_threshold_lt {p L : ℝ} {x : Fin n → ℝ} {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) (h : threshold p x L < t) : bernLevy p x t ≤ L * t := by
  by_contra hc
  exact absurd (le_threshold_of_mem h0 h1 (not_le.mp hc)) (not_le.mpr h)

/-- From the threshold on, the concentration function is at most `L t`, for
`L ≥ 1`: `L(∑ b_i x_i, t) ≤ L t` for every `t ≥ T_p(x, L)` (also for `t > 1`
and at `t = T_p(x, L)`). This is the step "by the definition of the threshold"
of TeX 1786-1788. Only monotonicity in `t` is used. -/
theorem bernLevy_le_of_threshold_le {p L : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 1 ≤ L)
    (x : Fin n → ℝ) {t : ℝ} (h : threshold p x L ≤ t) : bernLevy p x t ≤ L * t := by
  have hLpos : 0 < L := by linarith
  rcases le_or_gt 1 t with h1 | h1
  · have := bernLevy_le_one hp0 hp1 x t
    nlinarith
  · by_contra hc
    rw [not_le] at hc
    have hu : t < (t + bernLevy p x t / L) / 2 := by
      have : t < bernLevy p x t / L := by
        rw [lt_div_iff₀ hLpos]; linarith
      linarith
    have hu' : t < min 1 ((t + bernLevy p x t / L) / 2) := lt_min h1 hu
    have ht0 : 0 ≤ t := (threshold_nonneg p x L).trans h
    have h2 := bernLevy_le_of_threshold_lt (p := p) (L := L) (x := x)
      (lt_of_le_of_lt ht0 hu') (min_le_left _ _) (lt_of_le_of_lt h hu')
    have h3 := bernLevy_mono hp0 hp1 x hu'.le
    have h4 : L * min 1 ((t + bernLevy p x t / L) / 2)
        ≤ L * ((t + bernLevy p x t / L) / 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hLpos.le
    have h5 : L * ((t + bernLevy p x t / L) / 2) = (L * t + bernLevy p x t) / 2 := by
      field_simp
    linarith

/-- At the threshold the concentration function is at least `L T`. -/
theorem mul_threshold_le_bernLevy {p L : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 0 ≤ L)
    (x : Fin n → ℝ) : L * threshold p x L ≤ bernLevy p x (threshold p x L) := by
  by_cases hne : {t : ℝ | 0 < t ∧ t ≤ 1 ∧ L * t < bernLevy p x t}.Nonempty
  · by_contra hc
    rw [not_le] at hc
    have hT0 := threshold_nonneg p x L
    have hLpos : 0 < L := by
      rcases eq_or_lt_of_le hL with h | h
      · rw [← h, zero_mul] at hc
        exact absurd (bernLevy_nonneg hp0 hp1 x _) (not_le.mpr hc)
      · exact h
    set d := (L * threshold p x L - bernLevy p x (threshold p x L)) / L with hd
    have hdpos : 0 < d := div_pos (by linarith) hLpos
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hne
      (show threshold p x L - d < threshold p x L by linarith)
    have htT : t ≤ threshold p x L := le_threshold_of_mem ht.1 ht.2.1 ht.2.2
    have hmono := bernLevy_mono hp0 hp1 x htT
    have hLd : L * d = L * threshold p x L - bernLevy p x (threshold p x L) := by
      rw [hd]; field_simp
    have h3 : L * (threshold p x L - d) < L * t := mul_lt_mul_of_pos_left hlt hLpos
    have h4 := ht.2.2
    nlinarith
  · have hempty : {t : ℝ | 0 < t ∧ t ≤ 1 ∧ L * t < bernLevy p x t} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have hT : threshold p x L = 0 := by
      unfold threshold
      rw [hempty, Real.sSup_empty]
    rw [hT, mul_zero]
    exact bernLevy_nonneg hp0 hp1 x 0

/-- `T_p(x, L) ≥ min(1, (1-p)^n / L)` for `0 ≤ p ≤ 1` and `L > 0`. -/
theorem min_le_threshold {p L : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 0 < L)
    (x : Fin n → ℝ) : min 1 ((1 - p) ^ n / L) ≤ threshold p x L := by
  refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
  rcases le_or_gt t 0 with h | h
  · exact h.trans (threshold_nonneg p x L)
  · have ht1 : t < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : t < (1 - p) ^ n / L := lt_of_lt_of_le ht (min_le_right _ _)
    refine le_threshold_of_mem h ht1.le ?_
    have h1 := one_sub_pow_le_bernLevy hp0 hp1 x h.le
    rw [Fintype.card_fin] at h1
    have h2 : t * L < (1 - p) ^ n := (lt_div_iff₀ hL).mp ht2
    linarith

/-- The remark of TeX 1533 in its correct form is proved. -/
theorem thresholdLower_holds : Statements.thresholdLower :=
  fun _ _ _ x hp0 hp1 hL _ => min_le_threshold hp0.le (by linarith) hL x

/-- The remark of TeX 1533 as literally written fails for small `L`. -/
theorem not_threshold_ge_literal :
    ¬∀ (n : ℕ) (p L : ℝ) (x : Fin n → ℝ), 0 < p → p ≤ 1 / 2 → 0 < L → x ∈ sphere n →
      (1 - p) ^ n / L ≤ threshold p x L := by
  intro h
  have h1 := h 1 (1 / 2) (1 / 4) (fun _ => 1) (by norm_num) le_rfl (by norm_num)
    (by simp [sphere])
  have h2 := threshold_le_one (1 / 2) (fun _ : Fin 1 => (1 : ℝ)) (1 / 4)
  norm_num at h1
  linarith

end

end Tikhomirov

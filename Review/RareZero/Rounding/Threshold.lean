module

public import Review.RareZero.Rounding.Basic

@[expose] public section

/-! # Concentration thresholds for arbitrary finite linear-form laws -/

namespace RareZero.Rounding
open Finset Tikhomirov
noncomputable section

variable {n : ℕ} {Ω : Type*} [Fintype Ω]
variable {μ : Ω → ℝ} {coeff : Ω → Fin n → ℝ}

def threshold (μ : Ω → ℝ) (coeff : Ω → Fin n → ℝ) (x : Fin n → ℝ) (L : ℝ) : ℝ :=
  sSup {t : ℝ | 0 < t ∧ t ≤ 1 ∧ L * t < coefficientLevy μ coeff x t}

theorem threshold_le_one (μ : Ω → ℝ) (coeff : Ω → Fin n → ℝ) (x : Fin n → ℝ) (L : ℝ) : threshold μ coeff x L ≤ 1 :=
  Real.sSup_le (fun _ ht => ht.2.1) zero_le_one

theorem threshold_nonneg (μ : Ω → ℝ) (coeff : Ω → Fin n → ℝ) (x : Fin n → ℝ) (L : ℝ) : 0 ≤ threshold μ coeff x L :=
  Real.sSup_nonneg fun _ ht => ht.1.le

theorem le_threshold_of_mem {L : ℝ} {x : Fin n → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    (h : L * t < coefficientLevy μ coeff x t) : t ≤ threshold μ coeff x L :=
  le_csSup ⟨1, fun _ ht => ht.2.1⟩ ⟨h0, h1, h⟩

/-- Above the threshold the concentration function is at most `L t`. -/
theorem coefficientLevy_le_of_threshold_lt {L : ℝ} {x : Fin n → ℝ} {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) (h : threshold μ coeff x L < t) : coefficientLevy μ coeff x t ≤ L * t := by
  by_contra hc
  exact absurd (le_threshold_of_mem h0 h1 (not_le.mp hc)) (not_le.mpr h)

/-- From the threshold on, the concentration function is at most `L t` for
`L ≥ 1`, including equality with the threshold and radii larger than one.
Only the law bound and monotonicity in the radius are used. -/
theorem coefficientLevy_le_of_threshold_le {L : ℝ} (hμ : IsLaw μ) (hL : 1 ≤ L)
    (x : Fin n → ℝ) {t : ℝ} (h : threshold μ coeff x L ≤ t) : coefficientLevy μ coeff x t ≤ L * t := by
  have hLpos : 0 < L := by linarith
  rcases le_or_gt 1 t with h1 | h1
  · have := coefficientLevy_le_one hμ coeff x t
    nlinarith
  · by_contra hc
    rw [not_le] at hc
    have hu : t < (t + coefficientLevy μ coeff x t / L) / 2 := by
      have : t < coefficientLevy μ coeff x t / L := by
        rw [lt_div_iff₀ hLpos]; linarith
      linarith
    have hu' : t < min 1 ((t + coefficientLevy μ coeff x t / L) / 2) := lt_min h1 hu
    have ht0 : 0 ≤ t := (threshold_nonneg μ coeff x L).trans h
    have h2 := coefficientLevy_le_of_threshold_lt (μ := μ) (coeff := coeff) (L := L) (x := x)
      (lt_of_le_of_lt ht0 hu') (min_le_left _ _) (lt_of_le_of_lt h hu')
    have h3 := coefficientLevy_mono hμ coeff x hu'.le
    have h4 : L * min 1 ((t + coefficientLevy μ coeff x t / L) / 2)
        ≤ L * ((t + coefficientLevy μ coeff x t / L) / 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hLpos.le
    have h5 : L * ((t + coefficientLevy μ coeff x t / L) / 2) = (L * t + coefficientLevy μ coeff x t) / 2 := by
      field_simp
    linarith

/-- At the threshold the concentration function is at least `L T`. -/
theorem mul_threshold_le_coefficientLevy {L : ℝ} (hμ : IsLaw μ) (hL : 0 ≤ L)
    (x : Fin n → ℝ) : L * threshold μ coeff x L ≤ coefficientLevy μ coeff x (threshold μ coeff x L) := by
  by_cases hne : {t : ℝ | 0 < t ∧ t ≤ 1 ∧ L * t < coefficientLevy μ coeff x t}.Nonempty
  · by_contra hc
    rw [not_le] at hc
    have hT0 := threshold_nonneg μ coeff x L
    have hLpos : 0 < L := by
      rcases eq_or_lt_of_le hL with h | h
      · rw [← h, zero_mul] at hc
        exact absurd (coefficientLevy_nonneg hμ coeff x _) (not_le.mpr hc)
      · exact h
    set d := (L * threshold μ coeff x L - coefficientLevy μ coeff x (threshold μ coeff x L)) / L with hd
    have hdpos : 0 < d := div_pos (by linarith) hLpos
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hne
      (show threshold μ coeff x L - d < threshold μ coeff x L by linarith)
    have htT : t ≤ threshold μ coeff x L := le_threshold_of_mem ht.1 ht.2.1 ht.2.2
    have hmono := coefficientLevy_mono hμ coeff x htT
    have hLd : L * d = L * threshold μ coeff x L - coefficientLevy μ coeff x (threshold μ coeff x L) := by
      rw [hd]; field_simp
    have h3 : L * (threshold μ coeff x L - d) < L * t := mul_lt_mul_of_pos_left hlt hLpos
    have h4 := ht.2.2
    nlinarith
  · have hempty : {t : ℝ | 0 < t ∧ t ≤ 1 ∧ L * t < coefficientLevy μ coeff x t} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have hT : threshold μ coeff x L = 0 := by
      unfold threshold
      rw [hempty, Real.sSup_empty]
    rw [hT, mul_zero]
    exact coefficientLevy_nonneg hμ coeff x 0


/-- Any positive outcome supplies a lower bound on the threshold. -/
theorem min_weight_div_le_threshold (hμ : IsLaw μ) {L : ℝ} (hL : 0 < L)
    (x : Fin n → ℝ) (v : Ω) : min 1 (μ v / L) ≤ threshold μ coeff x L := by
  refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
  rcases le_or_gt t 0 with h | h
  · exact h.trans (threshold_nonneg μ coeff x L)
  · have ht1 : t < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : t < μ v / L := lt_of_lt_of_le ht (min_le_right _ _)
    refine le_threshold_of_mem h ht1.le ?_
    have h1 := weight_le_levy hμ.nonneg (fun w => linearSum (coeff w) x) h.le v
    have h2 : t * L < μ v := (lt_div_iff₀ hL).mp ht2
    change μ v ≤ coefficientLevy μ coeff x t at h1
    linarith

theorem threshold_pos (hμ : IsLaw μ) {L : ℝ} (hL : 0 < L) (x : Fin n → ℝ) :
    0 < threshold μ coeff x L := by
  obtain ⟨v, hv⟩ := exists_pos_weight hμ
  exact (lt_min one_pos (div_pos hv hL)).trans_le (min_weight_div_le_threshold hμ hL x v)

theorem threshold_le_of_upper (x : Fin n → ℝ) (L : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, a < t → t ≤ 1 → coefficientLevy μ coeff x t ≤ L * t) :
    threshold μ coeff x L ≤ a := by
  apply Real.sSup_le _ ha
  intro t ht
  by_contra hta
  exact (not_lt_of_ge (h t (not_le.mp hta) ht.2.1)) ht.2.2

theorem atom_le_of_threshold_le (hμ : IsLaw μ) {L : ℝ} (hL : 1 ≤ L)
    (x : Fin n → ℝ) {t : ℝ} (ht : threshold μ coeff x L ≤ t) (z : ℝ) :
    prob μ (fun v => linearSum (coeff v) x = z) ≤ L * t := by
  have ht0 := (threshold_nonneg μ coeff x L).trans ht
  exact (prob_eq_le_levy hμ.nonneg _ ht0 z).trans
    (coefficientLevy_le_of_threshold_le hμ hL x ht)

end
end RareZero.Rounding

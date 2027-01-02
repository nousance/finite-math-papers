module

public import Review.ExpansionSuppMoreProof.Average
public import Review.ExpansionSuppMoreProof.Upper

@[expose] public section

/-! # The explicit lower bounds from the two witnesses -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore.B

open Module Finset Filter Topology Correction Window
open scoped Classical

variable {m n d j : ℕ}

/-- The space of solutions of witness I, and of witness II. -/
def U5 (d : ℕ) : Core.Space (2*d+3) := Supp.perp (V.five d)
def U2 (d : ℕ) : Core.Space (d+2) := Supp.perp (V.average d)

theorem U5_facts (hd : 1 ≤ d) : finrank ℝ (U5 d) + d = 2*d+3 ∧ fair (U5 d) = cutoff d ∧
    active (U5 d) = univ ∧ gain (U5 d) = 3/2 ∧ Core.signSpan (U5 d) = U5 d := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := five_facts hd
  have hf : finrank ℝ (U5 d) + d = 2*d+3 := Supp.finrank_perp_iff.mpr h1
  have hm : fair (U5 d) = cutoff d := (fair_eq _).symm.trans h2
  have ha : active (U5 d) = univ := (active_eq _).symm.trans h3
  refine ⟨hf, hm, ha, (gain_eq _).symm.trans h5, ?_⟩
  by_contra hn
  have := Supp.active_unspanned hf hm hn
  rw [ha, card_univ, Fintype.card_fin] at this
  omega

theorem U5_mem (hd : 1 ≤ d) : U5 d ∈ Leaders.middle (2*d+3) d := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := U5_facts hd
  exact Leaders.middle_full.mpr ⟨mem_spanned.mpr ⟨h5, h1, h2⟩, h3, h4⟩

theorem U2_facts (hd : 1 ≤ d) : finrank ℝ (U2 d) + d = d+2 ∧ fair (U2 d) = cutoff d ∧
    active (U2 d) = univ ∧ gain (U2 d) = 2 ∧ Core.signSpan (U2 d) ≠ U2 d ∧ closed true (U2 d) := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := average_facts hd
  refine ⟨Supp.finrank_perp_iff.mpr h1, (fair_eq _).symm.trans h2, (active_eq _).symm.trans h3,
    (gain_eq _).symm.trans h5, ?_, ?_⟩
  · intro he
    have hz : ∀ x ∈ Core.signSpan (U2 d), x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := by
      intro x hx
      unfold Core.signSpan at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, hy, rfl⟩ := hx
        have := (h6 _ fun i => sg_cases (y i)).mp (Core.mem_accepted.mp (mem_coe.mp hy))
        rcases this with h | h
        · exact (h _).trans (h _).symm
        · exact (h _).trans (h _).symm
      | zero => rfl
      | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy]
      | smul a x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx]
    rw [he] at hz
    have := hz _ ((h7 _).mpr (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    norm_num at this
  · refine le_antisymm (gridSpan_le _ _) fun x hx => ?_
    have hx := (h7 x).mp hx
    refine Submodule.span_le.mpr ?_ hx
    have aux : ∀ w : Word (d+2), ∀ v : Fin (d+2) → ℝ, wordVec w = v → V.Satisfies (V.average d) v →
        v ∈ gridSpan true (U2 d) := by
      rintro w _ rfl hv
      exact mem_gridSpan (Or.inl rfl) hv
    rintro v (rfl | rfl)
    · refine aux (fun _ => 1) _ ?_ ((h7 _).mpr (Submodule.subset_span (Set.mem_insert _ _)))
      rw [Supp.S.word_apply]
      rfl
    · refine aux (fun i => if i.val = 1 then 2 else if i.val = 2 then 0 else 1) _ ?_
        ((h7 _).mpr (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      rw [Supp.S.word_apply]
      funext i
      by_cases h1 : i.val = 1
      · simp only [h1, ite_true]
        rfl
      · by_cases h2 : i.val = 2
        · simp only [h2, ite_true]
          rfl
        · simp only [h1, h2, ite_false]
          rfl

theorem U2_mem (hd : 1 ≤ d) : U2 d ∈ markedAt (d+2) d (d+2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := U2_facts hd
  exact (mem_markedAt_full _).mpr ⟨mem_principal.mpr ⟨h6, h1, h2.ge⟩, h5, h4, h3⟩

/-- The leading sum contains one placement of each witness on every set of labels. -/
theorem main_ge (hd : 1 ≤ d) {ρ δ : ℝ} (hp : ∀ {m : ℕ} (U : Core.Space m), 0 ≤ power n ρ δ U) :
    (n-j).choose (2*d+3) * power n ρ δ (U5 d) ≤ main d j n ρ δ ∧
      (n-j).choose (d+2) * power n ρ δ (U2 d) ≤ main d j n ρ δ := by
  have hL : 0 ≤ ∑ U ∈ Leaders.large (n-j) d, power n ρ δ U := sum_nonneg fun U _ => hp U
  have hU : 0 ≤ ∑ U ∈ Leaders.middle (n-j) d, power n ρ δ U := sum_nonneg fun U _ => hp U
  have hM : 0 ≤ markedSum (n-j) d n ρ δ := sum_nonneg fun _ _ => sum_nonneg fun U _ => hp U
  have hc : 1 ≤ c j := by unfold c; split <;> norm_num
  have hsum := le_mul_of_one_le_left (add_nonneg (add_nonneg hL hU) hM) hc
  have h1 : (n-j).choose (2*d+3) * power n ρ δ (U5 d) ≤
      ∑ U ∈ Leaders.middle (n-j) d, power n ρ δ U := by
    have := Leaders.sum_middle (pos_neg_sum ρ δ) (n-j) d (· ^ n)
    change ∑ U ∈ Leaders.middle (n-j) d, power n ρ δ U =
      _ * ∑ U ∈ Leaders.middle (2*d+3) d, power n ρ δ U at this
    rw [this]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun U _ => hp U) (U5_mem hd)) (Nat.cast_nonneg _)
  have h2 : (n-j).choose (d+2) * power n ρ δ (U2 d) ≤ markedSum (n-j) d n ρ δ := by
    refine le_trans ?_ (LowerBound.marked_le d (d+2) fun U => hp U)
    rw [power_markedAt]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun U _ => hp U) (U2_mem hd)) (Nat.cast_nonneg _)
  unfold main
  constructor <;> linarith

/-- The missed probability is at least almost the leading sum, uniformly in the law. -/
theorem missed_ge (hd : 1 ≤ d) (hj : 2 ≤ d+j) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ) * δ^2 ≤ T →
      0 < main d j n ρ δ ∧ ∀ point, (1 - ε) * main d j n ρ δ ≤ V.missed point d j n ρ δ := by
  obtain ⟨K, w, hK, hw, h⟩ := relative d j hd hj T
  refine ⟨min 1 w, by positivity, min_le_left _ _, ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, K * (n:ℝ)^(-rate d) ≤ ε := by
    have ht := ((tendsto_rpow_neg_atTop (rate_pos d)).comp tendsto_natCast_atTop_atTop).const_mul K
    rw [mul_zero] at ht
    exact ht.eventually (ge_mem_nhds hε)
  filter_upwards [h, hsmall, Square.eventually_bias_small T, eventually_ge_atTop 1]
    with n h1 h2 h3 hn ρ δ h0 hw' hδ
  obtain ⟨k0, k1⟩ := le_min_iff.mp hw'
  obtain ⟨hM, ha, hb⟩ := h1 ρ δ h0 k1 hδ
  refine ⟨hM, fun point => ?_⟩
  have he := (Supp.S.excess (d := d) (j := j) hn h0 k0 (h3 δ hδ) point).1
  have aux : ∀ r : ℝ, |r / main d j n ρ δ - 1| ≤ K * (n:ℝ)^(-rate d) →
      (1 - ε) * main d j n ρ δ ≤ r := by
    intro r hr
    have := (abs_le.mp (hr.trans h2)).1
    rw [← le_div_iff₀ hM]
    linarith
  have hr : (1 - ε) * main d j n ρ δ ≤ Supp.S.remainder point d j n ρ δ := by
    rw [Supp.S.remainder_eq]
    cases point
    · exact aux _ ha
    · exact aux _ hb
  change _ ≤ Supp.S.missed point d j n ρ δ
  linarith

theorem lower_count (hd : 1 ≤ d) (hj : 2 ≤ d+j) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ) * δ^2 ≤ T →
      ∀ point, (1 - ε) * ((n-j).choose (2*d+3) * V.mass ρ δ (V.five d) ^ n) ≤
          V.missed point d j n ρ δ ∧
        (1 - ε) * ((n-j).choose (d+2) * V.mass ρ δ (V.average d) ^ n) ≤
          V.missed point d j n ρ δ := by
  obtain ⟨w, hw, hw1, h⟩ := missed_ge hd hj T (lt_min hε one_pos)
  refine ⟨w, hw, ?_⟩
  filter_upwards [h, Square.eventually_bias_small T] with n h1 h2 ρ δ h0 hρ hδ point
  obtain ⟨hM, hm⟩ := h1 ρ δ h0 hρ hδ
  have hp : ∀ {m : ℕ} (U : Core.Space m), 0 ≤ power n ρ δ U := fun U =>
    Supp.power_nonneg h0 (hρ.trans hw1) (h2 δ hδ) n U
  obtain ⟨ha, hb⟩ := main_ge (n := n) (j := j) hd hp
  rw [mass_eq, mass_eq]
  have aux : ∀ r : ℝ, 0 ≤ r → r ≤ main d j n ρ δ → (1-ε) * r ≤ V.missed point d j n ρ δ := by
    intro r hr0 hr
    have h3 : (1-ε) * r ≤ (1 - min ε 1) * r :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) hr0
    exact h3.trans ((mul_le_mul_of_nonneg_left hr (by linarith [min_le_right ε 1])).trans (hm point))
  exact ⟨aux _ (mul_nonneg (Nat.cast_nonneg _) (hp _)) ha, aux _ (mul_nonneg (Nat.cast_nonneg _) (hp _)) hb⟩

theorem lower (hd : 1 ≤ d) (hj : 2 ≤ d+j) (T : ℝ) : ∃ c C w : ℝ, 0 < c ∧ 0 < C ∧ 0 < w ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ) * δ^2 ≤ T → ∀ point,
      V.bound d n (2*d+3) (3/2) c C ρ ≤ V.missed point d j n ρ δ ∧
      V.bound d n (d+2) 2 c C ρ ≤ V.missed point d j n ρ δ := by
  obtain ⟨w₁, hw₁, h₁⟩ := lower_count hd hj T (one_half_pos)
  obtain ⟨C, w₂, hC, hw₂, h₂⟩ := power_bounds (2*d+3) T
  let F := 2 * ((2*d+3).factorial : ℝ)
  have hF : 0 < F := by unfold F; positivity
  refine ⟨1 / (2*F), C, min w₁ w₂, by positivity, hC, by positivity, ?_⟩
  filter_upwards [h₁, h₂, LowerBound.choose_bound j (2*d+3)] with n g₁ g₂ g₃ ρ δ h0 hρ hδ point
  obtain ⟨k1, k2⟩ := le_min_iff.mp hρ
  obtain ⟨a, b⟩ := g₁ ρ δ h0 k1 hδ point
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  have aux : ∀ {s : ℕ} {g : ℝ} (H : V.Plane s), s ≤ 2*d+3 → fair (Supp.perp H) = cutoff d →
      active (Supp.perp H) = univ → gain (Supp.perp H) = g →
      (1 - 1/2) * ((n-j).choose s * V.mass ρ δ H ^ n) ≤ V.missed point d j n ρ δ →
      V.bound d n s g (1 / (2*F)) C ρ ≤ V.missed point d j n ρ δ := by
    intro s g H hs hf ha hg hle
    have h3 := (g₂ ρ δ h0 k2 hδ (Supp.perp H) (by rw [ha, card_univ, Fintype.card_fin]; exact hs)
      (by rw [hf]; exact hc)).1
    rw [ha, card_univ, Fintype.card_fin, hf, hg] at h3
    rw [mass_eq] at hle
    refine le_trans ?_ hle
    have h4 := g₃ s hs
    have h5 := mul_le_mul h4 h3 (by positivity) (by positivity)
    unfold V.bound
    change _ ≤ (1 - 1/2) * ((n-j).choose s * power n ρ δ (Supp.perp H))
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 / (2*F) by positivity)
    refine le_trans (le_of_eq ?_) (h6.trans (le_of_eq ?_))
    · unfold cutoff
      ring
    · change 1 / (2*F) * (F * _ * _) = _
      field_simp
      ring
  obtain ⟨-, a2, a3, a4, -⟩ := U5_facts hd
  obtain ⟨-, b2, b3, b4, -⟩ := U2_facts hd
  exact ⟨aux (V.five d) le_rfl a2 a3 a4 a, aux (V.average d) (by omega) b2 b3 b4 b⟩

end FiniteMath.Boundary.Expansion.SuppMore.B
end

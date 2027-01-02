module

public import Review.ExpansionSuppMoreProof.Conditional

@[expose] public section

/-! # The conditional probability of the exact event for the two witnesses -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore.B

open Module Finset Filter Topology Correction Window
open scoped Classical

variable {m n d j : ℕ} {ρ δ : ℝ}

/-- All other listed spaces of the next deficiency on the same side. -/
theorem same_side (d j S : ℕ) (T : ℝ) : ∃ θ w : ℝ, 0 < θ ∧ θ < cutoff d ∧ 0 < w ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      ∀ U : Core.Space (n-j), (active U).card ≤ S → fair U = cutoff d →
        ∑ W ∈ strict (n-j) (d+1), power n ρ δ (U ⊓ W) ≤
          θ^n + if Core.signSpan U ∈ copies (n-j) d then power n ρ δ (Core.signSpan U) else 0 := by
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  obtain ⟨S', hS'⟩ := exists_active_bound (d+2)
  obtain ⟨γ, η, hγ, hγB, hη, hgap⟩ := actual_gap (cutoff d) hc (S+S')
  obtain ⟨θ, h1, h2⟩ := exists_between hγB
  refine ⟨θ, min 1 η, hγ.trans h1, h2, by positivity, ?_⟩
  filter_upwards [sum_small S' hγ h1, eventually_bias_le T hη, Square.eventually_bias_small T]
    with n g₁ g₂ g₃ ρ δ h0 hw hδ U hs hU
  obtain ⟨k0, k1⟩ := le_min_iff.mp hw
  have hδ' := g₃ δ hδ
  have hp : ∀ {m : ℕ} (A : Core.Space m), 0 ≤ power n ρ δ A := fun A => Supp.power_nonneg h0 k0 hδ' n A
  rw [← sum_filter_add_sum_filter_not (strict (n-j) (d+1)) fun W => fair (U ⊓ W) < cutoff d]
  refine add_le_add (g₁ (Nat.sub_le n j) _ _ fun W hW => ?_) ?_
  · obtain ⟨hW, hf⟩ := mem_filter.mp hW
    have ha := hS' _ _ (Supp.strict_witness hW).2.2
    refine ⟨closed_of_sign (mem_strict.mp hW).1, ha, hp _, ?_⟩
    have hb : 0 ≤ actual ρ (pos ρ δ) (neg ρ δ) (U ⊓ W) := by
      have := Supp.power_nonneg h0 k0 hδ' 1 (U ⊓ W)
      rwa [power, pow_one] at this
    refine pow_le_pow_left₀ hb (hgap _ ?_ hf ρ δ h0 k1 (g₂ δ hδ)) n
    exact (card_le_card (active_inf _ _)).trans ((card_union_le _ _).trans (Nat.add_le_add hs ha))
  · by_cases hc : Core.signSpan U ∈ copies (n-j) d
    · rw [ite_eq_left hc, ← sum_singleton (fun W => power n ρ δ W) (Core.signSpan U)]
      have hsub : (strict (n-j) (d+1)).filter (fun W => ¬ fair (U ⊓ W) < cutoff d) ⊆
          {Core.signSpan U} := fun W hW => mem_singleton.mpr
        (heavy hU (mem_filter.mp hW).1 (mem_filter.mp hW).2).2.1
      refine (sum_le_sum fun W hW => le_of_eq ?_).trans
        (sum_le_sum_of_subset_of_nonneg hsub fun W _ _ => hp W)
      rw [mem_singleton.mp (hsub hW), inf_eq_right.mpr (Core.signSpan_le U)]
    · rw [ite_eq_right hc]
      refine le_of_eq (sum_eq_zero fun W hW => ?_)
      obtain ⟨a, b, -⟩ := heavy hU (mem_filter.mp hW).1 (mem_filter.mp hW).2
      exact absurd (b ▸ a) hc

/-- All listed spaces on the other side of a square. -/
theorem other_side (hj : 2 ≤ d+j) (S : ℕ) (T : ℝ) : ∃ θ w : ℝ, 0 < θ ∧ θ < cutoff d ∧ 0 < w ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      ∀ U : Core.Space (n-j), (active U).card ≤ S → finrank ℝ U + d = n-j →
        (if n-j = n then ∑ K ∈ rights n d, prob ρ (pos ρ δ) (neg ρ δ)
          (fun x : Sample (n-j) n => occurs U x ∧ occurs K (transpose x)) else 0) ≤ θ^n := by
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  by_cases hj0 : j = 0
  · subst hj0
    obtain ⟨S₁, hS₁⟩ := exists_active_bound (d+1)
    obtain ⟨S₂, hS₂⟩ := exists_active_bound (d+2)
    obtain ⟨γ, η, hγ, hγB, hη, hgap⟩ := opposite_gap d d (by omega) (by omega) (S + (S₁ + S₂))
    have hB : γ < cutoff d := hγB.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show d+1 ≤ d+d-1 by omega))
    obtain ⟨γ', h1, h2⟩ := exists_between hB
    obtain ⟨θ, h3, h4⟩ := exists_between h2
    refine ⟨θ, min 1 η, hγ.trans (h1.trans h3), h4, by positivity, ?_⟩
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hgap
    filter_upwards [sum_small (S₁+S₂) (hγ.trans h1) h3, eventually_bias_le T hη,
      Square.eventually_bias_small T, Strips.pow_sub_eventually hγ h1 d, eventually_ge_atTop (t₀+d)]
      with n g₁ g₂ g₃ g₄ hn ρ δ h0 hw hδ U hs hU
    obtain ⟨k0, k1⟩ := le_min_iff.mp hw
    have hδ' := g₃ δ hδ
    rw [ite_eq_left (Nat.sub_zero n)]
    refine g₁ le_rfl (rights n d) _ fun K hK => ?_
    have hK' : closed true K ∧ (active K).card ≤ S₁ + S₂ ∧ finrank ℝ K + d ≤ n := by
      rcases mem_union.mp hK with h | h
      · have := Supp.strict_witness h
        exact ⟨closed_of_sign (mem_strict.mp h).1, (hS₁ _ _ this.2.2).trans (Nat.le_add_right _ _),
          (mem_strict.mp h).2.1.le⟩
      · have := Supp.strict_witness h
        have h5 := (mem_strict.mp h).2.1
        exact ⟨closed_of_sign (mem_strict.mp h).1, (hS₂ _ _ this.2.2).trans (Nat.le_add_left _ _),
          by omega⟩
    refine ⟨hK'.1, hK'.2.1, ?_, ?_⟩
    · have := Supp.S.pr_eq ρ δ {x : Supp.S.Draw (n-0) n | occurs U (Supp.S.flip x) ∧
        occurs K (transpose (Supp.S.flip x))} (fun x => occurs U x ∧ occurs K (transpose x)) fun x => Iff.rfl
      rw [← this]
      exact sum_nonneg fun x _ => by
        have := Supp.S.law_nonneg h0 k0 hδ' x
        split <;> linarith
    · obtain ⟨t, ht, rfl⟩ : ∃ t, t₀ ≤ t ∧ n = t + d := ⟨n - d, by omega, by omega⟩
      have hUt : finrank ℝ U ≤ t := by omega
      have h5 := ht₀ t ht ρ δ h0 k1 (g₂ δ hδ) U K (hs.trans (Nat.le_add_right _ _))
        (hK'.2.1.trans (Nat.le_add_left _ _)) hUt (by omega)
      rw [Nat.add_sub_cancel] at g₄
      exact h5.trans g₄
  · refine ⟨cutoff d / 2, 1, half_pos hc, half_lt_self hc, one_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn ρ δ _ _ _ U _ _
    rw [ite_eq_right (by omega)]
    positivity

/-- The probability of a fixed witness beats every smaller base if ρ is small. -/
theorem power_ge (S : ℕ) (T : ℝ) {θ K : ℝ} (hθ : 0 < θ) (h : θ < cutoff d) : ∃ w : ℝ, 0 < w ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      ∀ {m : ℕ} (U : Core.Space m), (active U).card ≤ S → 0 ≤ gain U → fair U = cutoff d →
        K * θ^n ≤ power n ρ δ U := by
  have hc : 0 < cutoff d := hθ.trans h
  obtain ⟨C, w₁, hC, hw₁, h₁⟩ := power_bounds S T
  obtain ⟨q, a1, a2⟩ := exists_between h
  obtain ⟨q', a3, a4⟩ := exists_between a2
  have hq := hθ.trans a1
  have ht : Tendsto (fun w : ℝ => cutoff d * Real.exp (-((S + C) * w))) (𝓝[>] 0) (𝓝 (cutoff d)) := by
    have : Continuous fun w : ℝ => cutoff d * Real.exp (-((S + C) * w)) := by fun_prop
    have := this.tendsto 0
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨w₂, hw₂, hpos⟩ := ((ht.eventually (lt_mem_nhds a4)).and self_mem_nhdsWithin).exists
  have hpos : 0 < w₂ := hpos
  refine ⟨min 1 (min w₁ w₂), by positivity, ?_⟩
  filter_upwards [h₁, Square.eventually_poly_mul_pow hθ.le a1 (|K| * Real.exp C) 0]
    with n g₁ g₂ ρ δ h0 hw hδ m U hs hg hf
  simp only [le_min_iff] at hw
  obtain ⟨k0, k1, k2⟩ := hw
  refine le_trans ?_ (g₁ ρ δ h0 k1 hδ U hs (by rw [hf]; exact hc)).1
  rw [hf]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have e1 : ((active U).card - gain U) * (n * ρ) ≤ S * (n * w₂) := by
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left k2 hn) (by positivity) (Nat.cast_nonneg S)
    have : ((active U).card : ℝ) ≤ S := Nat.cast_le.mpr hs
    linarith
  have e2 : C * (n * ρ^2) ≤ C * (n * w₂) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hn) hC.le
    nlinarith
  have e3 : q^n * Real.exp (-C) ≤ cutoff d ^ n *
      Real.exp (-(((active U).card - gain U) * (n * ρ)) - C * (1 + n * ρ^2)) := by
    calc _ ≤ (cutoff d * Real.exp (-((S + C) * w₂)))^n * Real.exp (-C) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le (a3.trans hw₂).le n) (Real.exp_pos _).le
      _ = cutoff d ^ n * Real.exp (n * (-((S + C) * w₂)) + -C) := by
          rw [mul_pow, ← Real.exp_natCast_mul, Real.exp_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  refine le_trans ?_ e3
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have g₂ := g₂.le
  rw [pow_zero, mul_one] at g₂
  refine le_trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos C).le) (pow_nonneg hθ.le n))) g₂

/-- A common form for both witnesses. The last summand is absent for the first witness. -/
theorem good_ge (hj : 2 ≤ d+j) (S : ℕ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      ∀ H : V.Plane (n-j), finrank ℝ H = d → (active (Supp.perp H)).card ≤ S →
        0 ≤ gain (Supp.perp H) → fair (Supp.perp H) = cutoff d →
        (1 - ε) * power n ρ δ (Supp.perp H) -
          (if Core.signSpan (Supp.perp H) ∈ copies (n-j) d
            then power n ρ δ (Core.signSpan (Supp.perp H)) else 0) ≤
          V.pr ρ δ ({x | V.leftKernel x = H} ∩ (V.union (V.full d (n-j) n))ᶜ) := by
  obtain ⟨θ₁, w₁, a₁, b₁, c₁, h₁⟩ := missed_next hj T
  obtain ⟨θ₂, w₂, a₂, b₂, c₂, h₂⟩ := same_side d j S T
  obtain ⟨θ₃, w₃, a₃, b₃, c₃, h₃⟩ := other_side hj S T
  obtain ⟨w₄, c₄, h₄⟩ := power_ge (d := d) S T (θ := max θ₁ (max θ₂ θ₃)) (K := 5/ε)
    (lt_max_of_lt_left a₁) (max_lt b₁ (max_lt b₂ b₃))
  refine ⟨min 1 (min w₁ (min w₂ (min w₃ w₄))), by positivity, ?_⟩
  filter_upwards [h₁, h₂, h₃, h₄, Square.eventually_bias_small T] with n g₁ g₂ g₃ g₄ g₅ ρ δ h0 hw hδ H hH hs hg hf
  simp only [le_min_iff] at hw
  obtain ⟨k0, k1, k2, k3, k4⟩ := hw
  have hbad := bad_le (n := n) h0 k0 (g₅ δ hδ) hH hf
  have e₁ := (g₁ ρ δ h0 k1 hδ).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ a₁.le (le_max_left θ₁ (max θ₂ θ₃)) n) (by norm_num : (0:ℝ) ≤ 3))
  have e₂ := (g₂ ρ δ h0 k2 hδ (Supp.perp H) hs hf).trans (add_le_add (pow_le_pow_left₀ a₂.le
    ((le_max_left θ₂ θ₃).trans (le_max_right θ₁ _)) n) le_rfl)
  have e₃ := (g₃ ρ δ h0 k3 hδ (Supp.perp H) hs (Supp.finrank_perp_iff.mpr hH)).trans
    (pow_le_pow_left₀ a₃.le ((le_max_right θ₂ θ₃).trans (le_max_right θ₁ _)) n)
  have e₄ := g₄ ρ δ h0 k4 hδ (Supp.perp H) hs hg hf
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at e₄
  change Supp.S.pr ρ δ (Supp.S.target false (d+1) (n-j) n ∩
    (Supp.S.union (Supp.S.full (d+1) (n-j) n))ᶜ) ≤ _ at e₁
  change _ ≤ Supp.S.pr ρ δ ({x | Supp.S.leftKernel x = H} ∩ (Supp.S.union (Supp.S.full d (n-j) n))ᶜ)
  linarith

/-- If `n ρ ≥ log n`, the copy system inside the second witness is negligible. -/
theorem copy_small (d : ℕ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop,
    ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T → Real.log n ≤ n * ρ → ∀ {m : ℕ} (U W : Core.Space m),
      (active U).card = d+2 → gain U = 2 → fair U = cutoff d → W ∈ copies m d →
        power n ρ δ W ≤ ε * power n ρ δ U := by
  obtain ⟨C, w, hC, hw, h⟩ := power_bounds (2*d+2) T
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  refine ⟨min w (1/(2*C)), by positivity, ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.exp (2*C) / n ≤ ε :=
    (tendsto_const_div_atTop_nhds_zero_nat (Real.exp (2*C))).eventually (ge_mem_nhds hε)
  filter_upwards [h, hsmall, eventually_ge_atTop 1] with n g₁ g₂ hn ρ δ h0 hρ hδ hl m U W ha hg hf hW
  obtain ⟨k1, k2⟩ := le_min_iff.mp hρ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨s1, s2⟩ := copies_support hW
  have u := (g₁ ρ δ h0 k1 hδ W s2 (by rw [fair_copies hW]; positivity)).2
  have v := (g₁ ρ δ h0 k1 hδ U (by omega) (by rw [hf]; exact hc)).1
  rw [fair_copies hW, Correction.copies_gain hW, sub_zero] at u
  rw [hf, ha, hg] at v
  refine u.trans (le_trans ?_ (mul_le_mul_of_nonneg_left v hε.le))
  change cutoff d ^ n * _ ≤ _
  rw [mul_left_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc.le n)
  have hx : 0 ≤ (n:ℝ) * ρ := by positivity
  have e1 : ((d+2 : ℕ):ℝ) * (n * ρ) ≤ (active W).card * (n * ρ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s1) hx
  have e2 : 2 * C * (n * ρ^2) ≤ n * ρ := by
    rw [le_div_iff₀ (by positivity)] at k2
    calc _ = (ρ * (2 * C)) * (n * ρ) := by ring
      _ ≤ 1 * (n * ρ) := mul_le_mul_of_nonneg_right k2 hx
      _ = _ := one_mul _
  calc _ ≤ Real.exp ((2*C + -Real.log n) + (-(((d+2 : ℕ) - 2) * (n * ρ)) - C * (1 + n * ρ^2))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (2*C) / n * Real.exp (-(((d+2 : ℕ) - 2) * (n * ρ)) - C * (1 + n * ρ^2)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_neg (Real.log n), Real.exp_log hn', ← div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_right g₂ (Real.exp_pos _).le

theorem signSpan_idem (U : Core.Space m) (h : finrank ℝ U + d = m)
    (hc : Core.signSpan U ∈ copies m d) : Core.signSpan U ≠ U := by
  intro he
  have := (copies_iff.mp hc).1
  rw [he] at this
  omega

theorem conditional (hd : 1 ≤ d) (hj : 2 ≤ d+j) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ) * δ^2 ≤ T →
      (∀ e : Fin (2*d+3) ↪ Fin (n-j), (1 - ε) * V.mass ρ δ (V.five d) ^ n ≤
        V.pr ρ δ ({x | V.leftKernel x = V.place e (V.five d)} ∩ (V.union (V.full d (n-j) n))ᶜ)) ∧
      (Real.log n ≤ n * ρ → ∀ e : Fin (d+2) ↪ Fin (n-j), (1 - ε) * V.mass ρ δ (V.average d) ^ n ≤
        V.pr ρ δ ({x | V.leftKernel x = V.place e (V.average d)} ∩
          (V.union (V.full d (n-j) n))ᶜ)) := by
  obtain ⟨w₁, c₁, h₁⟩ := good_ge hj (2*d+3) T (half_pos hε)
  obtain ⟨w₂, c₂, h₂⟩ := copy_small d T (half_pos hε)
  refine ⟨min 1 (min w₁ w₂), by positivity, ?_⟩
  filter_upwards [h₁, h₂, Square.eventually_bias_small T] with n g₁ g₂ g₃ ρ δ h0 hw hδ
  simp only [le_min_iff] at hw
  obtain ⟨k0, k1, k2⟩ := hw
  obtain ⟨p1, p2, p3, p4, p5⟩ := U5_facts hd
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := U2_facts hd
  -- the invariants of a placed witness
  have aux : ∀ {s : ℕ} (H : V.Plane s) (e : Fin s ↪ Fin (n-j)),
      power n ρ δ (Supp.perp (V.place e H)) = V.mass ρ δ H ^ n ∧
      fair (Supp.perp (V.place e H)) = fair (Supp.perp H) ∧
      (active (Supp.perp (V.place e H))).card = (active (Supp.perp H)).card ∧
      gain (Supp.perp (V.place e H)) = gain (Supp.perp H) := by
    intro s H e
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [power, ← mass_eq, mass_place]
    · rw [← fair_eq, ← fair_eq, mass_place]
    · rw [← active_eq, ← active_eq, active_place, card_map]
    · rw [← gain_eq, ← gain_eq, gain_place]
  constructor
  · intro e
    obtain ⟨a, b, c, f⟩ := aux (V.five d) e
    have b' : fair (Supp.perp (V.place e (V.five d))) = cutoff d := b.trans p2
    have c' : (active (Supp.perp (V.place e (V.five d)))).card = 2*d+3 := by
      rw [c]
      change (active (U5 d)).card = _
      rw [p3, card_univ, Fintype.card_fin]
    have f' : gain (Supp.perp (V.place e (V.five d))) = 3/2 := f.trans p4
    have hr : finrank ℝ (V.place e (V.five d)) = d := (finrank_place e _).trans (five_facts hd).1
    have hdim := Supp.finrank_perp_iff.mpr hr
    have h := g₁ ρ δ h0 k1 hδ _ hr c'.le (by rw [f']; norm_num) b'
    have hns : Core.signSpan (Supp.perp (V.place e (V.five d))) ∉ copies (n-j) d := by
      intro hc
      refine signSpan_idem _ hdim hc ?_
      by_contra hne
      have := Supp.active_unspanned hdim b' hne
      omega
    rw [ite_eq_right hns, sub_zero, a] at h
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith) ?_) h
    rw [← a]
    exact Supp.power_nonneg h0 k0 (g₃ δ hδ) n _
  · intro hl e
    obtain ⟨a, b, c, f⟩ := aux (V.average d) e
    have b' : fair (Supp.perp (V.place e (V.average d))) = cutoff d := b.trans q2
    have c' : (active (Supp.perp (V.place e (V.average d)))).card = d+2 := by
      rw [c]
      change (active (U2 d)).card = _
      rw [q3, card_univ, Fintype.card_fin]
    have f' : gain (Supp.perp (V.place e (V.average d))) = 2 := f.trans q4
    have hr : finrank ℝ (V.place e (V.average d)) = d := (finrank_place e _).trans (average_facts hd).1
    have h := g₁ ρ δ h0 k1 hδ _ hr (by omega) (by rw [f']; norm_num) b'
    rw [a] at h
    refine le_trans ?_ h
    have hle : (if Core.signSpan (Supp.perp (V.place e (V.average d))) ∈ copies (n-j) d
        then power n ρ δ (Core.signSpan (Supp.perp (V.place e (V.average d)))) else 0) ≤
        ε/2 * V.mass ρ δ (V.average d) ^ n := by
      split
      · rename_i hc
        have := g₂ ρ δ h0 k2 hδ hl _ _ c' f' b' hc
        rwa [a] at this
      · rw [← a]
        exact mul_nonneg (half_pos hε).le (Supp.power_nonneg h0 k0 (g₃ δ hδ) n _)
    linarith

end FiniteMath.Boundary.Expansion.SuppMore.B
end

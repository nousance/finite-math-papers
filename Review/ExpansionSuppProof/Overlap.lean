module

public import Review.ExpansionSuppProof.Pairs

@[expose] public section

/-! # Overlaps of witnesses are negligible

The next rank tail, all pairs of witnesses on one side and all pairs on opposite
sides are bounded by a negative power of n times the leading sum.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Filter Real Core Correction Window
open scoped Classical

variable {m n d j : ℕ} {ρ δ θ : ℝ}

/-- Comparison of every negligible scale with the leading sum. -/
theorem small (hd : 0 < d) (hj : 2 ≤ d+j) (T : ℝ) (hθ : 0 < θ) (hθ' : θ < cutoff d) :
    ∃ K w : ℝ, 0 < K ∧ 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w →
      (n:ℝ)*δ^2 ≤ T → 0 < main d j n ρ δ ∧
        θ^n ≤ K * (n:ℝ)^(-rate d) * main d j n ρ δ ∧
        ∀ s g, discarded false d s g →
          scale d n ρ s g * exp (slack n ρ) ≤ K * (n:ℝ)^(-rate d) * main d j n ρ δ := by
  obtain ⟨A, w₁, hA, hw₁, hL⟩ := lower d j hd hj T
  obtain ⟨w₂, hw₂, habs⟩ := absorb hθ hθ'
  refine ⟨A, min w₁ w₂, hA, lt_min hw₁ hw₂, ?_⟩
  filter_upwards [hL, eventually_ge_atTop (1 : ℕ)] with n hL' hn ρ δ hr hρ hδ
  obtain ⟨h1, h2⟩ := le_min_iff.mp hρ
  have low := hL' ρ δ hr h1 hδ
  have hmin := low (d+2) 2 (Or.inr (Or.inr ⟨le_rfl, by omega, rfl⟩))
  have hpos : 0 < main d j n ρ δ :=
    pos_of_mul_pos_right ((mul_pos (scale_pos _ _ _ _ _) (exp_pos _)).trans_le hmin) hA.le
  have he : (n:ℝ)^(-rate d) = exp (-(rate d * log n)) := by
    rw [Real.rpow_def_of_pos (by positivity : (0:ℝ) < n), mul_neg, mul_comm (log n)]
  have hmul : ∀ {x y : ℝ}, y ≤ A * main d j n ρ δ → x ≤ y * exp (-(rate d * log n)) →
      x ≤ A * (n:ℝ)^(-rate d) * main d j n ρ δ := by
    intro x y hy hx
    rw [he]
    exact hx.trans ((mul_le_mul_of_nonneg_right hy (exp_pos _).le).trans_eq (by ring))
  refine ⟨hpos, hmul hmin (habs n hn ρ hr h2 _ (rate_le_one d)), fun s g hsg => ?_⟩
  obtain ⟨t, f, htf, hc⟩ := compare hd hr hsg n
  exact hmul (low t f htf) hc

/-- The expected number of pairs of witnesses on opposite sides of a square. -/
def cross (d n : ℕ) (ρ δ : ℝ) : ℝ :=
  ∑ V ∈ strict n d, ∑ U ∈ strict n d,
    prob ρ (pos ρ δ) (neg ρ δ) fun x : Sample n n => occurs V x ∧ occurs U (transpose x)

theorem strict_witness {V : Space m} (h : V ∈ strict m d) :
    listed false ((1/2)^(d+1)) d V := by
  obtain ⟨hs, hd, hf⟩ := mem_strict.mp h
  exact ⟨by rw [closed, gridSpan_sign, hs], hd.le, hf.le⟩

theorem card_strict (m d : ℕ) :
    ((strict m d).card : ℝ) ≤ Fintype.card (Witness false ((1/2)^(d+1)) m d) := by
  refine Nat.cast_le.mpr ?_
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun V : strict m d =>
    (OrderDual.toDual ⟨V.val, strict_witness V.property⟩ : Witness false ((1/2)^(d+1)) m d)) ?_
  intro V U h
  exact Subtype.ext (congrArg (fun w => (OrderDual.ofDual w).val) h)

theorem cross_rate (hd : 2 ≤ d) (T : ℝ) :
    StrictRate true ((1/2)^(d+1)) T fun t ρ δ => cross d (t+d) ρ δ := by
  obtain ⟨S, hS⟩ := exists_active_bound (d+1)
  obtain ⟨c, ε, hpos, hc', hε, hgap⟩ := opposite_gap d d (by omega) (by omega) S
  have hB := hc'.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (show d+1 ≤ d+d-1 by omega))
  refine StrictRate.of_poly ((polynomial_witness false (d+1) d d).mul
    (polynomial_witness false (d+1) d d)) hpos hB hε ?_
  filter_upwards [hgap] with t ht ρ δ hρ hρε hδ hp hn _ _
  have hb : ∀ V ∈ strict (t+d) d, ∀ U ∈ strict (t+d) d, prob ρ (pos ρ δ) (neg ρ δ)
      (fun x : Sample (t+d) (t+d) => occurs V x ∧ occurs U (transpose x)) ≤ c^t := by
    intro V hV U hU
    exact ht ρ δ hρ hρε hδ V U (hS _ _ (strict_witness hV).2.2) (hS _ _ (strict_witness hU).2.2)
      (Nat.le_of_add_le_add_right (strict_witness hV).2.1)
      (Nat.le_of_add_le_add_right (strict_witness hU).2.1)
  have h1 := card_strict (t+d) d
  unfold cross
  refine (sum_le_card_nsmul _ _ _ fun V hV => sum_le_card_nsmul _ _ _ fun U hU => hb V hV U hU).trans ?_
  rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg hpos.le _)

theorem gap_rate (d a b : ℕ) (T : ℝ) :
    StrictRate true ((1/2)^(d+1)) T fun t ρ δ => ((strict (t+a) d).card : ℝ)^2 *
      sSup (insert 0 {x | ∃ V ∈ strict (t+a) d, ∃ V' ∈ strict (t+a) d,
        fair (V ⊓ V') < cutoff d ∧ x = power (t+b) ρ δ (V ⊓ V')}) := by
  obtain ⟨S, hS⟩ := exists_active_bound (d+1)
  obtain ⟨c, ε, hc, hcB, hε, hgap⟩ := actual_gap ((1/2)^(d+1)) (by positivity) (S+S)
  have hc₁ := hcB.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine StrictRate.of_poly ((polynomial_witness false (d+1) a d).mul
    (polynomial_witness false (d+1) a d)) hc hcB hε ?_
  refine Eventually.of_forall fun t ρ δ hρ hρε hδ hp hn _ _ => ?_
  have h1 := card_strict (t+a) d
  rw [sq]
  refine mul_le_mul (mul_le_mul h1 h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ ?_ (by positivity)
  · refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
    rintro x (rfl | ⟨V, hV, V', hV', hf, rfl⟩)
    · positivity
    · have hs : (active (V ⊓ V')).card ≤ S+S :=
        (card_le_card (active_inf _ _)).trans ((card_union_le _ _).trans
          (Nat.add_le_add (hS _ _ (strict_witness hV).2.2) (hS _ _ (strict_witness hV').2.2)))
      exact (pow_le_pow_left₀ (Strips.mass_nonneg hρ hp hn _)
        (hgap _ hs hf ρ δ hρ hρε hδ) _).trans (pow_le_pow_of_le_one hc.le hc₁ (Nat.le_add_right _ _))
  · refine Real.sSup_nonneg ?_
    rintro x (rfl | ⟨V, hV, V', hV', hf, rfl⟩)
    · exact le_rfl
    · exact pow_nonneg (Strips.mass_nonneg hρ hp hn _) _

theorem prob_next (d : ℕ) (r p q : ℝ) :
    prob r p q (fun x : Sample m n => (realMat x).rank + (d+1) ≤ m) =
      prob r p q (fun x : Sample m n => (realMat x).rank + d ≤ m) -
      prob r p q (fun x : Sample m n => (realMat x).rank + d = m) := by
  simp only [prob, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (realMat x).rank + d = m
  · rw [ite_eq_left h.le, ite_eq_left h, ite_eq_right (by omega), sub_self]
  · by_cases h' : (realMat x).rank + d ≤ m
    · rw [ite_eq_left h', ite_eq_right h, ite_eq_left (by omega), sub_zero]
    · rw [ite_eq_right h', ite_eq_right h, ite_eq_right (by omega), sub_zero]

/-- The next rank tail together with all expected pairs of witnesses. -/
def overlap (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n-j) n => (realMat x).rank + (d+1) ≤ n-j) +
    c j * pairs (n-j) d n ρ δ + if j = 0 then cross d n ρ δ else 0

theorem overlap_small (hd : 0 < d) (hj : 2 ≤ d+j) (T : ℝ) :
    ∃ K w : ℝ, 0 < K ∧ 0 < w ∧ w ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w →
      (n:ℝ)*δ^2 ≤ T → 0 < main d j n ρ δ ∧
        overlap d j n ρ δ ≤ K * (n:ℝ)^(-rate d) * main d j n ρ δ := by
  obtain ⟨θ₁, η₁, hθ₁, hB₁, hη₁, he₁⟩ := (gap_rate d d (d+j) T).shift (d+j)
  have hcr : ∃ θ₂ η₂ : ℝ, 0 < θ₂ ∧ θ₂ < cutoff d ∧ 0 < η₂ ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ η₂ → (n:ℝ)*δ^2 ≤ T → (if j = 0 then cross d n ρ δ else 0) ≤ θ₂^n := by
    by_cases h0 : j = 0
    · obtain ⟨θ, η, hθ, hB, hη, he⟩ := (cross_rate (d := d) (by omega) T).shift d
      refine ⟨θ, η, hθ, hB, hη, ?_⟩
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp he
      refine eventually_atTop.mpr ⟨t₀ + d, fun n hn ρ δ h1 h2 h3 => ?_⟩
      obtain ⟨t, ht, rfl⟩ : ∃ t, t₀ ≤ t ∧ n = t + d := ⟨n - d, by omega, by omega⟩
      rw [ite_eq_left h0]
      exact ht₀ t ht ρ δ h1 h2 ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Nat.le_add_right t d)) (sq_nonneg δ)).trans h3) (Or.inl rfl)
    · have hc : 0 < cutoff d := by unfold cutoff; positivity
      refine ⟨cutoff d / 2, 1, half_pos hc, half_lt_self hc, one_pos,
        Eventually.of_forall fun n ρ δ _ _ _ => ?_⟩
      rw [ite_eq_right h0]
      unfold cutoff
      positivity
  obtain ⟨θ₂, η₂, hθ₂, hB₂, hη₂, he₂⟩ := hcr
  obtain ⟨C, w₁, hC, hw₁, hf⟩ := UpperBounds.families false d T
  obtain ⟨K, w₂, hK, hw₂, hs⟩ := small (θ := max θ₁ θ₂) hd hj T (lt_max_of_lt_left hθ₁) (max_lt hB₁ hB₂)
  obtain ⟨L, w₃, hL, hw₃, hr⟩ := relative d j hd hj T
  have hcap : 0 < UpperBounds.coeffCap d := by unfold UpperBounds.coeffCap; positivity
  refine ⟨2*L + 2*(UpperBounds.coeffCap d * (C*K) + K) + K,
    min 1 (min η₁ (min η₂ (min w₁ (min w₂ w₃)))), by positivity, by positivity, min_le_left _ _, ?_⟩
  have he₁' : ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ η₁ → (n:ℝ)*δ^2 ≤ T → ∃ t,
      n = t + (d+j) ∧ ((strict (t+d) d).card : ℝ)^2 *
      sSup (insert 0 {x | ∃ V ∈ strict (t+d) d, ∃ V' ∈ strict (t+d) d,
        fair (V ⊓ V') < cutoff d ∧ x = power (t+(d+j)) ρ δ (V ⊓ V')}) ≤ θ₁^n := by
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp he₁
    refine eventually_atTop.mpr ⟨t₀ + (d+j), fun n hn ρ δ h1 h2 h3 => ?_⟩
    obtain ⟨t, ht, rfl⟩ : ∃ t, t₀ ≤ t ∧ n = t + (d+j) := ⟨n - (d+j), by omega, by omega⟩
    exact ⟨t, rfl, ht₀ t ht ρ δ h1 h2 ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Nat.le_add_right t (d+j))) (sq_nonneg δ)).trans h3) (Or.inl rfl)⟩
  filter_upwards [he₁', he₂, hf, hs, hr, Square.eventually_bias_small T]
    with n h₁ h₂ h₃ h₄ h₅ h₆ ρ δ hρ hw hδ
  simp only [le_min_iff] at hw
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hw
  obtain ⟨hm, hθn, hscale⟩ := h₄ ρ δ hρ k4 hδ
  obtain ⟨-, htail, hpoint⟩ := h₅ ρ δ hρ k5 hδ
  obtain ⟨s, g, hdisc, hX⟩ := h₃ ρ δ hρ k3 hδ
  have hδ' := h₆ δ hδ
  set q := (n:ℝ)^(-rate d) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set M := main d j n ρ δ
  refine ⟨hm, ?_⟩
  have a1 : prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n-j) n =>
      (realMat x).rank + (d+1) ≤ n-j) ≤ 2 * L * q * M := by
    rw [prob_next]
    have e1 : prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n-j) n => (realMat x).rank + d ≤ n-j) -
        prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n-j) n => (realMat x).rank + d = n-j) =
        (tailR d j n ρ δ / M - 1) * M - (pointR d j n ρ δ / M - 1) * M := by
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hm.ne', div_mul_cancel₀ _ hm.ne', tailR, pointR]
      ring
    rw [e1]
    have b1 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans htail) hm.le
    have b2 := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hpoint) hm.le
    linarith
  have a2 : pairs (n-j) d n ρ δ ≤ (UpperBounds.coeffCap d * (C*K) + K) * q * M := by
    obtain ⟨t, ht, hgap⟩ := h₁ ρ δ hρ k1 hδ
    have hmt : n - j = t + d := by omega
    have hX' : C * scale d n ρ s g * exp (slack n ρ) ≤ C * (K * q * M) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hscale s g hdisc) hC.le
    rw [← ht] at hgap
    rw [← hmt] at hgap
    have hbdd : BddAbove (insert 0 {x | ∃ V ∈ strict (n-j) d, ∃ V' ∈ strict (n-j) d,
        fair (V ⊓ V') < cutoff d ∧ x = power n ρ δ (V ⊓ V')}) := by
      refine (Set.Finite.insert _ ?_).bddAbove
      refine ((strict (n-j) d ×ˢ strict (n-j) d).image fun p => power n ρ δ (p.1 ⊓ p.2)).finite_toSet.subset ?_
      rintro x ⟨V, hV, V', hV', -, rfl⟩
      exact mem_coe.mpr (mem_image.mpr ⟨(V, V'), mem_product.mpr ⟨hV, hV'⟩, rfl⟩)
    have hp := pairs_le (Nat.sub_le n j) hρ k0 hδ' hX
      (fun V hV V' hV' hf => le_csSup hbdd (Set.mem_insert_of_mem _ ⟨V, hV, V', hV', hf, rfl⟩))
      (le_csSup hbdd (Set.mem_insert _ _))
    have hθ' := (pow_le_pow_left₀ hθ₁.le (le_max_left θ₁ θ₂) n).trans hθn
    have := mul_le_mul_of_nonneg_left hX' hcap.le
    linarith
  have a3 := (h₂ ρ δ hρ k2 hδ).trans ((pow_le_pow_left₀ hθ₂.le (le_max_right θ₁ θ₂) n).trans hθn)
  have a4 : c j * pairs (n-j) d n ρ δ ≤ 2 * ((UpperBounds.coeffCap d * (C*K) + K) * q * M) := by
    refine mul_le_mul (by unfold c; split <;> norm_num) a2 ?_ (by norm_num)
    exact sum_nonneg fun _ _ => power_nonneg hρ k0 hδ' _ _
  unfold overlap
  linarith

end FiniteMath.Boundary.Expansion.Supp
end

module

public import Review.ExpansionSuppProof.Overlap

@[expose] public section

/-! # Exponential bases of the leading sum -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Filter Topology Real Core Correction Window
open scoped Classical

variable {m n d j : ℕ} {ρ δ : ℕ → ℝ}

/-- The nth roots converge to b. -/
def Rate (f : ℕ → ℝ) (b : ℝ) : Prop := Tendsto (fun n : ℕ => f n ^ (1/(n:ℝ))) atTop (𝓝 b)

theorem Rate.of_ratio {f g : ℕ → ℝ} {b : ℝ} (hf : Rate f b) (hp : ∀ᶠ n in atTop, 0 < f n)
    (h : Tendsto (fun n => g n / f n) atTop (𝓝 1)) : Rate g b := by
  have h0 : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => (g n / f n) ^ (1/(n:ℝ))) atTop (𝓝 1) := by
    have := h.rpow h0 (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at this
  have h2 := hf.mul h1
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [hp, h.eventually (lt_mem_nhds one_half_lt_one)] with n hn hq
  rw [← Real.mul_rpow hn.le (by linarith), mul_div_cancel₀ _ hn.ne']

theorem rate_of_bounds {f : ℕ → ℝ} {b : ℝ} (hb : 0 < b) (hp : ∀ᶠ n in atTop, 0 ≤ f n)
    (hu : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, f n ≤ (b+ε)^n)
    (hl : ∀ ε > 0, ε < b → ∀ᶠ n : ℕ in atTop, (b-ε)^n ≤ f n) : Rate f b := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hm : max a (b/2) < b := max_lt ha (by linarith)
    obtain ⟨c, hc, hcb⟩ := exists_between hm
    have hc0 : 0 < c := by linarith [le_max_right a (b/2)]
    filter_upwards [hl (b-c) (by linarith) (by linarith), eventually_gt_atTop 0, hp] with n hn hn0 h0
    rw [sub_sub_cancel] at hn
    have := Real.rpow_le_rpow (pow_nonneg hc0.le n) hn (z := 1/(n:ℝ)) (by positivity)
    rw [one_div, Real.pow_rpow_inv_natCast hc0.le hn0.ne', ← one_div] at this
    exact ((le_max_left _ _).trans_lt hc).trans_le this
  · obtain ⟨c, hc, hca⟩ := exists_between ha
    filter_upwards [hu (c-b) (by linarith), eventually_gt_atTop 0, hp] with n hn hn0 h0
    rw [add_sub_cancel] at hn
    have := Real.rpow_le_rpow h0 hn (z := 1/(n:ℝ)) (by positivity)
    rw [one_div, Real.pow_rpow_inv_natCast (by linarith) hn0.ne', ← one_div] at this
    exact this.trans_lt hca

/-- All spaces with bounded support and mass at most B contribute at most base B. -/
theorem family_rate (S : ℕ) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) (T : ℝ) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      ∀ {m : ℕ}, m ≤ n → ∀ F : Finset (Space m),
        (∀ V ∈ F, closed true V ∧ (active V).card ≤ S ∧ fair V ≤ B) →
        ∑ V ∈ F, power n ρ δ V ≤ (B+ε)^n := by
  obtain ⟨γ, η, hγ, hγB, hη, hgap⟩ := actual_gap (B+ε) (by positivity) S
  refine ⟨min 1 η, by positivity, ?_⟩
  filter_upwards [Square.eventually_poly_mul_pow hγ.le hγB
    (((S+1:ℕ):ℝ) * UpperBounds.countFactor S) S, eventually_bias_le T hη,
    Square.eventually_bias_small T, eventually_gt_atTop 0] with n hn hδ₁ hδ₂ hn0
  intro ρ δ h0 hw hT m hm F hF
  obtain ⟨h1, h2⟩ := le_min_iff.mp hw
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hcf := UpperBounds.countFactor_pos S
  refine (le_abs_self _).trans ((UpperBounds.support_sum (S := S) hn0 hm
    (by positivity : 0 ≤ (n:ℝ)^S * γ^n) F _ fun V hV => ?_).trans (le_of_eq_of_le ?_ hn.le))
  · obtain ⟨hc, hs, hf⟩ := hF V hV
    refine ⟨hc, hs, ?_⟩
    rw [abs_of_nonneg (power_nonneg h0 h1 (hδ₂ δ hT) n V)]
    exact mul_le_mul (pow_le_pow_right₀ hn1 hs) (pow_le_pow_left₀ (Strips.mass_nonneg h0
      (pos_nonneg h1 (hδ₂ δ hT)) (neg_nonneg h1 (hδ₂ δ hT)) V)
      (hgap V hs (by linarith) ρ δ h0 h2 (hδ₁ δ hT)) n)
      (power_nonneg h0 h1 (hδ₂ δ hT) n V) (by positivity)
  · ring

/-- The leading families, each space once. -/
def leaders (m d : ℕ) : Finset (Space m) := (copies m d).biUnion marked

theorem marked_sum (m d n : ℕ) (r t : ℝ) :
    markedSum m d n r t = ∑ V ∈ leaders m d, power n r t V := by
  unfold markedSum leaders
  rw [sum_biUnion]
  intro W hW W' hW' hne
  refine disjoint_left.mpr fun V hV hV' => hne ?_
  rw [← extra_span hW (mem_filter.mp hV).1, ← extra_span hW' (mem_filter.mp hV').1]

theorem main_upper (d j : ℕ) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      main d j n ρ δ ≤ (cutoff d + ε)^n := by
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  obtain ⟨w, hw, h⟩ := family_rate (2*d+4) hc (half_pos hε) T
  refine ⟨w, hw, ?_⟩
  filter_upwards [h, Square.eventually_poly_mul_pow (by positivity : 0 ≤ cutoff d + ε/2)
    (by linarith : cutoff d + ε/2 < cutoff d + ε) 6 0] with n hn hp ρ δ h0 hw hT
  have h1 := hn ρ δ h0 hw hT (Nat.sub_le n j) (Leaders.large (n-j) d) fun V hV => by
    have hs := (Leaders.mem_large.mp hV).1
    exact ⟨closed_of_sign (mem_spanned.mp hs).1, Lift.active_spanned_le hs, (mem_spanned.mp hs).2.2.le⟩
  have h2 := hn ρ δ h0 hw hT (Nat.sub_le n j) (Leaders.middle (n-j) d) fun V hV => by
    have hs := (Leaders.mem_middle.mp hV).1
    exact ⟨closed_of_sign (mem_spanned.mp hs).1, Lift.active_spanned_le hs, (mem_spanned.mp hs).2.2.le⟩
  have h3 := hn ρ δ h0 hw hT (Nat.sub_le n j) (leaders (n-j) d) fun V hV => by
    obtain ⟨W, hW, hV⟩ := mem_biUnion.mp hV
    have hx := (mem_filter.mp hV).1
    exact ⟨(mem_extra.mp hx).2.2.1, (extra_support hW hx).2.trans (by omega), (extra_fair hW hx).le⟩
  rw [← marked_sum] at h3
  have hs : (∑ V ∈ Leaders.large (n-j) d, power n ρ δ V) +
      (∑ V ∈ Leaders.middle (n-j) d, power n ρ δ V) + markedSum (n-j) d n ρ δ ≤
      3 * (cutoff d + ε/2)^n := by linarith
  have hq : 0 ≤ (cutoff d + ε/2)^n := by positivity
  unfold main c
  rw [pow_zero, mul_one] at hp
  split <;> linarith

theorem main_lower (hd : 0 < d) (hj : 2 ≤ d+j) (T : ℝ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < cutoff d) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      (cutoff d - ε)^n ≤ main d j n ρ δ := by
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  obtain ⟨θ, h1, h2⟩ := exists_between (show cutoff d - ε < cutoff d by linarith)
  have h0 : 0 < θ := by linarith
  obtain ⟨K, w, hK, hw, h⟩ := small hd hj T h0 h2
  refine ⟨w, hw, ?_⟩
  filter_upwards [h, Square.eventually_poly_mul_pow (by linarith : 0 ≤ cutoff d - ε) h1 K 0,
    eventually_ge_atTop 1] with n hn hp hn1 ρ δ a b c
  obtain ⟨hm, ht, -⟩ := hn ρ δ a b c
  have hr : (n:ℝ)^(-rate d) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hn1) (by linarith [rate_pos d])
  rw [pow_zero, mul_one] at hp
  have h3 : K * (n:ℝ)^(-rate d) * main d j n ρ δ ≤ K * main d j n ρ δ :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le hr) hm.le
  exact le_of_mul_le_mul_left (hp.le.trans (ht.trans h3)) hK

theorem main_rate (hd : 0 < d) (hj : 2 ≤ d+j) (h0 : ∀ n, 0 ≤ ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    {T : ℝ} (hT : ∀ n : ℕ, (n:ℝ) * δ n ^ 2 ≤ T) :
    Rate (fun n => main d j n (ρ n) (δ n)) (cutoff d) := by
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  have hl : ∀ ε > 0, ε < cutoff d → ∀ᶠ n : ℕ in atTop, (cutoff d - ε)^n ≤ main d j n (ρ n) (δ n) := by
    intro ε hε hε'
    obtain ⟨w, hw, h⟩ := main_lower hd hj T hε hε'
    filter_upwards [h, hρ.eventually (ge_mem_nhds hw)] with n hn hwn
    exact hn _ _ (h0 n) hwn (hT n)
  refine rate_of_bounds hc ?_ (fun ε hε => ?_) hl
  · filter_upwards [hl (cutoff d / 2) (half_pos hc) (half_lt_self hc)] with n hn
    exact (pow_nonneg (by linarith) n).trans hn
  · obtain ⟨w, hw, h⟩ := main_upper d j hε T
    filter_upwards [h, hρ.eventually (ge_mem_nhds hw)] with n hn hwn
    exact hn _ _ (h0 n) hwn (hT n)

end FiniteMath.Boundary.Expansion.Supp
end

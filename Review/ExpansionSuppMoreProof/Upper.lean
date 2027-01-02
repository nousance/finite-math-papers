module

public import Review.ExpansionSuppMoreProof.BoundsBasic

@[expose] public section

/-! # The explicit upper bound on overlaps -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore.B

open Module Finset Filter Topology Correction Window
open scoped Classical

variable {m n d j : ℕ}

/-- The mass of n columns for every space of bounded support. -/
theorem power_bounds (S : ℕ) (T : ℝ) : ∃ C w : ℝ, 0 < C ∧ 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ,
    0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T → ∀ {m : ℕ} (U : Core.Space m), (active U).card ≤ S → 0 < fair U →
      fair U ^ n * Real.exp (-(((active U).card - gain U) * (n * ρ)) - C * (1 + n * ρ^2)) ≤
        power n ρ δ U ∧
      power n ρ δ U ≤
        fair U ^ n * Real.exp (-(((active U).card - gain U) * (n * ρ)) + C * (1 + n * ρ^2)) := by
  obtain ⟨K, w, hw, h⟩ := column S
  refine ⟨(|K|+1) * (|T|+1), w, by positivity, hw, ?_⟩
  filter_upwards [eventually_bias_le T hw] with n hn ρ δ h0 h1 hδ m U hs hf
  have hp : Supp.perp (Supp.perp U) = U := Supp.perp_perp U
  obtain ⟨h2, h3⟩ := h m (Supp.perp U) (by rwa [active_eq, hp]) (by rwa [fair_eq, hp]) ρ δ h0 h1 (hn δ hδ)
  rw [mass_eq, hp] at h2
  rw [mass_eq, fair_eq, active_eq, gain_eq, hp] at h3
  set A := actual ρ (pos ρ δ) (neg ρ δ) U
  set L := Real.log (A / fair U)
  have hA : power n ρ δ U = fair U ^ n * Real.exp (n * L) := by
    rw [Real.exp_natCast_mul, Real.exp_log (div_pos h2 hf), ← mul_pow, mul_div_cancel₀ _ hf.ne']
    rfl
  have hq : 0 ≤ (n:ℝ) * ρ^2 := by positivity
  have hq' : 0 ≤ (n:ℝ) * δ^2 := by positivity
  have h4 : |n * L + ((active U).card - gain U) * (n * ρ)| ≤ (|K|+1) * (|T|+1) * (1 + n * ρ^2) := by
    have e : n * L + ((active U).card - gain U) * (n * ρ) = n * (L + ((active U).card - gain U) * ρ) := by
      ring
    rw [e, abs_mul, Nat.abs_cast]
    calc _ ≤ (n:ℝ) * (K * (ρ^2 + δ^2)) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
      _ = K * (n * ρ^2 + n * δ^2) := by ring
      _ ≤ |K| * (n * ρ^2 + |T|) := mul_le_mul (le_abs_self K)
        (add_le_add le_rfl (hδ.trans (le_abs_self T))) (by positivity) (abs_nonneg K)
      _ ≤ _ := by nlinarith [abs_nonneg K, abs_nonneg T, mul_nonneg (abs_nonneg K) (abs_nonneg T),
        mul_nonneg (mul_nonneg (abs_nonneg K) (abs_nonneg T)) hq, mul_nonneg (abs_nonneg T) hq,
        mul_nonneg (abs_nonneg K) hq]
  obtain ⟨h5, h6⟩ := abs_le.mp h4
  rw [hA]
  constructor <;> refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hf.le n) <;> linarith

theorem copySum_nonneg (d n : ℕ) (l : ℝ) : 0 ≤ V.copySum d n l :=
  sum_nonneg fun _ _ => by positivity

/-- All copy systems of defect `d+1` together. -/
theorem copies_sum (d : ℕ) (T : ℝ) : ∃ C w : ℝ, 0 < C ∧ 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ,
    0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T → ∀ {m : ℕ}, m ≤ n →
      ∑ W ∈ copies m d, power n ρ δ W ≤ C * ((1/2)^(d+1)) ^ n * Real.exp (C * (1 + n * ρ^2)) *
        V.copySum d n (n * ρ) := by
  obtain ⟨C, w, hC, hw, h⟩ := power_bounds (2*d+2) T
  have hcf := UpperBounds.countFactor_pos (2*d+2)
  refine ⟨max C (UpperBounds.countFactor (2*d+2)), w, lt_max_of_lt_left hC, hw, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn0 ρ δ h0 h1 hδ m hm
  set K := max C (UpperBounds.countFactor (2*d+2))
  have hmap : ∀ W ∈ copies m d, (active W).card ∈ Icc (d+2) (2*d+2) :=
    fun W hW => mem_Icc.mpr (copies_support hW)
  rw [← sum_fiberwise_of_maps_to hmap, V.copySum, mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨-, hs2⟩ := mem_Icc.mp hs
  have hone : ∀ W ∈ (copies m d).filter (fun W => (active W).card = s), power n ρ δ W ≤
      ((1/2)^(d+1)) ^ n * Real.exp (-(s * (n * ρ)) + K * (1 + n * ρ^2)) := by
    intro W hW
    obtain ⟨hW, he⟩ := mem_filter.mp hW
    have hf : fair W = (1/2)^(d+1) := fair_copies hW
    have := (hn ρ δ h0 h1 hδ W (he.le.trans hs2) (by rw [hf]; positivity)).2
    rw [hf, he, Correction.copies_gain hW, sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have : C * (1 + n * ρ^2) ≤ K * (1 + n * ρ^2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  have hc := UpperBounds.cardinality hn0 hm hs2 ((copies m d).filter fun W => (active W).card = s)
    fun W hW => ⟨closed_copies (mem_filter.mp hW).1, (mem_filter.mp hW).2⟩
  refine (sum_le_card_nsmul _ _ _ hone).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_right (le_max_right C _)
    (by positivity))) (by positivity)).trans_eq ?_
  rw [Real.exp_add]
  ring

/-- Pairs of listed planes on one side. -/
theorem pairs_split {ρ δ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) {c : ℝ}
    (hc : ∀ A ∈ strict m d, ∀ B ∈ strict m d, fair (A ⊓ B) < cutoff d → power n ρ δ (A ⊓ B) ≤ c)
    (hc0 : 0 ≤ c) : Supp.pairs m d n ρ δ ≤
      UpperBounds.coeffCap d ^ 2 * ∑ W ∈ copies m d, power n ρ δ W + ((strict m d).card : ℝ)^2 * c := by
  unfold Supp.pairs
  rw [← sum_filter_add_sum_filter_not _ (fun p => p.1 ⊓ p.2 ∈ copies m d)]
  refine add_le_add ?_ ?_
  · rw [← sum_fiberwise_of_maps_to (t := copies m d) (g := fun p : Core.Space m × Core.Space m => p.1 ⊓ p.2)
      (fun p hp => (mem_filter.mp hp).2), mul_sum]
    refine sum_le_sum fun W hW => ?_
    rw [sum_congr rfl fun p hp => congrArg (power n ρ δ) (mem_filter.mp hp).2, sum_const,
      nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Supp.power_nonneg h0 h1 hδ n W)
    have hr : (r W : ℝ) ≤ UpperBounds.coeffCap d := by
      have h := coefficient_le hW (Or.inl rfl : (0:ℝ) = 0 ∨ (0:ℝ) = 1)
      change _ ≤ UpperBounds.coeffCap d at h
      have := (abs_le.mp h).1
      linarith [Nat.cast_nonneg (α := ℝ) (extra W).card]
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg (r W)) hr 2)
    rw [← Nat.cast_pow]
    refine Nat.cast_le.mpr ((card_le_card ?_).trans (Supp.fiber_card hW))
    exact filter_subset_filter _ (filter_subset _ _)
  · refine (sum_le_card_nsmul _ _ c fun p hp => ?_).trans ?_
    · obtain ⟨hp, hn⟩ := mem_filter.mp hp
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hp
      exact hc _ h1 _ h2 ((Supp.inf_cases h1 h2 h3).resolve_left hn)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hc0
      rw [← Nat.cast_pow]
      refine Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans ?_)
      rw [offDiag_card, sq]
      exact Nat.sub_le _ _

theorem value_gap {b : ℝ} (hb : b ∈ Supp.S.values d) (h : b ≠ 1) : b ≤ 3/4 := by
  rcases hb with hb | ⟨-, hb | hb | hb⟩ | ⟨-, hb⟩ | ⟨l, h3, -, hb⟩
  · exact absurd hb h
  · exact hb.le
  · rw [hb]; norm_num
  · rw [hb]; norm_num
  · rw [hb]; norm_num
  · rw [hb]
    have : (1:ℝ)/2^l ≤ 1/2^3 := one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_right₀ (by norm_num) h3)
    norm_num at this ⊢
    linarith

/-- At the next deficiency only copy systems have base b. -/
theorem next_tail (hj : 2 ≤ d+j) (T : ℝ) : ∃ θ w : ℝ, 0 < θ ∧ θ < cutoff d ∧ 0 < w ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n-j) n => (realMat x).rank + (d+1) ≤ n-j) ≤
        2 * ∑ W ∈ copies (n-j) d, power n ρ δ W + 4 * θ^n := by
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  have hcc : cutoff (d+1) = cutoff d / 2 := by
    unfold cutoff
    rw [pow_succ _ (d+1)]
    ring
  obtain ⟨K, w₁, hK, hw₁, h₁⟩ := relative (d+1) j (Nat.succ_pos d) (by omega) T
  obtain ⟨w₂, hw₂, h₂⟩ := Supp.main_upper (d+1) j (ε := cutoff d / 4) (by positivity) T
  obtain ⟨S, hS⟩ := exists_active_bound (d+2)
  obtain ⟨w₃, hw₃, h₃⟩ := Supp.family_rate S (B := 3/4 * cutoff d) (ε := cutoff d / 8)
    (by positivity) (by positivity) T
  refine ⟨7/8 * cutoff d, min 1 (min w₁ (min w₂ w₃)), by positivity, by linarith, by positivity, ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, K * (n:ℝ)^(-rate (d+1)) ≤ 1 := by
    have ht := ((tendsto_rpow_neg_atTop (rate_pos (d+1))).comp tendsto_natCast_atTop_atTop).const_mul K
    rw [mul_zero] at ht
    exact ht.eventually (ge_mem_nhds one_pos)
  filter_upwards [h₁, h₂, h₃, hsmall, Square.eventually_bias_small T] with n g₁ g₂ g₃ g₄ g₅ ρ δ h0 hw hδ
  simp only [le_min_iff] at hw
  obtain ⟨k0, k1, k2, k3⟩ := hw
  have hδ' := g₅ δ hδ
  obtain ⟨hM, htail, -⟩ := g₁ ρ δ h0 k1 hδ
  have hmu := g₂ ρ δ h0 k2 hδ
  have hq : (0:ℝ) ≤ (7/8 * cutoff d)^n := by positivity
  have hp1 : main (d+1) j n ρ δ ≤ (7/8 * cutoff d)^n :=
    hmu.trans (pow_le_pow_left₀ (by rw [hcc]; positivity) (by rw [hcc]; linarith) n)
  have ht : tailR (d+1) j n ρ δ ≤ 2 * (7/8 * cutoff d)^n := by
    have h := (le_abs_self _).trans (htail.trans g₄)
    have : tailR (d+1) j n ρ δ / main (d+1) j n ρ δ ≤ 2 := by linarith
    rw [div_le_iff₀ hM] at this
    linarith
  have hsub : ∑ U ∈ strict (n-j) (d+1), power n ρ δ U ≤
      ∑ W ∈ copies (n-j) d, power n ρ δ W + (7/8 * cutoff d)^n := by
    rw [← sum_filter_add_sum_filter_not (strict (n-j) (d+1)) fun U => 2^(d+1) * fair U = 1]
    refine add_le_add ?_ ?_
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun U _ _ => Supp.power_nonneg h0 k0 hδ' n U
      intro U hU
      obtain ⟨hU, he⟩ := mem_filter.mp hU
      refine copies_iff.mpr ⟨(mem_strict.mp hU).2.1, ?_⟩
      rw [cutoff, one_div_pow, div_le_iff₀ (by positivity), mul_comm, he]
    · refine (g₃ ρ δ h0 k3 hδ (Nat.sub_le n j) _ fun U hU => ?_).trans_eq (by congr 1; ring)
      obtain ⟨hU, he⟩ := mem_filter.mp hU
      have hw := Supp.strict_witness hU
      refine ⟨closed_of_sign (mem_strict.mp hU).1, hS _ _ hw.2.2, ?_⟩
      have hv := value_gap (Supp.S.strict_value hU) he
      have hp : (0:ℝ) < 2^(d+1) := by positivity
      rw [cutoff, one_div_pow, mul_one_div, le_div_iff₀ hp, mul_comm]
      exact hv
  have hcop : 0 ≤ ∑ W ∈ copies (n-j) d, power n ρ δ W :=
    sum_nonneg fun W _ => Supp.power_nonneg h0 k0 hδ' n W
  have hst : strictTerms (d+1) j (n-j) n ρ δ ≤
      2 * (∑ W ∈ copies (n-j) d, power n ρ δ W + (7/8 * cutoff d)^n) := by
    unfold strictTerms
    refine mul_le_mul (by unfold c; split <;> norm_num) hsub
      (sum_nonneg fun W _ => Supp.power_nonneg h0 k0 hδ' n W) (by norm_num)
  unfold tailR at ht
  linarith

/-- Witnesses on opposite sides of a square. -/
theorem cross_small (hj : 2 ≤ d+j) (T : ℝ) : ∃ θ w : ℝ, 0 < θ ∧ θ < cutoff d ∧ 0 < w ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      (if j = 0 then Supp.cross d n ρ δ else 0) ≤ θ^n := by
  by_cases h0 : j = 0
  · obtain ⟨θ, η, hθ, hB, hη, he⟩ := (Supp.cross_rate (d := d) (by omega) T).shift d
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
    positivity

/-- Intersections with less than the cutoff mass. -/
theorem gap_small (d j : ℕ) (T : ℝ) : ∃ θ w : ℝ, 0 < θ ∧ θ < cutoff d ∧ 0 < w ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T → ρ ≤ 1 → |δ| ≤ 1/2 →
      Supp.pairs (n-j) d n ρ δ ≤
        UpperBounds.coeffCap d ^ 2 * ∑ W ∈ copies (n-j) d, power n ρ δ W + θ^n := by
  obtain ⟨θ, η, hθ, hB, hη, he⟩ := (Supp.gap_rate d d (d+j) T).shift (d+j)
  refine ⟨θ, η, hθ, hB, hη, ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp he
  refine eventually_atTop.mpr ⟨t₀ + (d+j), fun n hn ρ δ h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, t₀ ≤ t ∧ n = t + (d+j) := ⟨n - (d+j), by omega, by omega⟩
  have hgap := ht₀ t ht ρ δ h1 h2 ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Nat.le_add_right t (d+j))) (sq_nonneg δ)).trans h3) (Or.inl rfl)
  have hmt : t + (d+j) - j = t + d := by omega
  rw [← hmt] at hgap
  have hbdd : BddAbove (insert 0 {x | ∃ A ∈ strict (t+(d+j)-j) d, ∃ B ∈ strict (t+(d+j)-j) d,
      fair (A ⊓ B) < cutoff d ∧ x = power (t+(d+j)) ρ δ (A ⊓ B)}) := by
    refine (Set.Finite.insert _ ?_).bddAbove
    refine ((strict (t+(d+j)-j) d ×ˢ strict (t+(d+j)-j) d).image
      fun p => power (t+(d+j)) ρ δ (p.1 ⊓ p.2)).finite_toSet.subset ?_
    rintro x ⟨A, hA, B, hB, -, rfl⟩
    exact mem_coe.mpr (mem_image.mpr ⟨(A, B), mem_product.mpr ⟨hA, hB⟩, rfl⟩)
  exact (pairs_split h1 h4 h5
    (fun A hA B hB hf => le_csSup hbdd (Set.mem_insert_of_mem _ ⟨A, hA, B, hB, hf, rfl⟩))
    (le_csSup hbdd (Set.mem_insert _ _))).trans (add_le_add le_rfl hgap)

theorem upper (_hd : 1 ≤ d) (hj : 2 ≤ d+j) (T : ℝ) : ∃ C b' w : ℝ, 0 < C ∧ 0 < b' ∧
    b' < (1/2)^(d+1) ∧ 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ) * δ^2 ≤ T →
      V.overlap d j n ρ δ ≤ C * ((1/2)^(d+1)) ^ n * Real.exp (C * (1 + n * ρ^2)) *
        V.copySum d n (n * ρ) + C * b' ^ n := by
  obtain ⟨θ₁, w₁, a₁, b₁, c₁, h₁⟩ := next_tail hj T
  obtain ⟨θ₂, w₂, a₂, b₂, c₂, h₂⟩ := cross_small hj T
  obtain ⟨θ₃, w₃, a₃, b₃, c₃, h₃⟩ := gap_small d j T
  obtain ⟨C, w₄, hC, c₄, h₄⟩ := copies_sum d T
  set G := 2 + 2 * UpperBounds.coeffCap d ^ 2 with hG
  have hG2 : 2 ≤ G := by have := sq_nonneg (UpperBounds.coeffCap d); linarith
  refine ⟨max (G*C) 7, max θ₁ (max θ₂ θ₃), min 1 (min w₁ (min w₂ (min w₃ w₄))), by positivity,
    lt_max_of_lt_left a₁, max_lt b₁ (max_lt b₂ b₃), by positivity, ?_⟩
  filter_upwards [h₁, h₂, h₃, h₄, Square.eventually_bias_small T, eventually_ge_atTop 1]
    with n g₁ g₂ g₃ g₄ g₅ hn ρ δ h0 hw hδ
  simp only [le_min_iff] at hw
  obtain ⟨k0, k1, k2, k3, k4⟩ := hw
  have hδ' := g₅ δ hδ
  set Q := ∑ W ∈ copies (n-j) d, power n ρ δ W
  set t := max θ₁ (max θ₂ θ₃) with ht
  have hcop : 0 ≤ Q := sum_nonneg fun W _ => Supp.power_nonneg h0 k0 hδ' n W
  have e₁ := (g₁ ρ δ h0 k1 hδ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ a₁.le (le_max_left θ₁ (max θ₂ θ₃)) n) (by norm_num : (0:ℝ) ≤ 4)))
  have e₂ := (g₂ ρ δ h0 k2 hδ).trans (pow_le_pow_left₀ a₂.le
    ((le_max_left θ₂ θ₃).trans (le_max_right θ₁ _)) n)
  have e₃ := (g₃ ρ δ h0 k3 hδ k0 hδ').trans (add_le_add le_rfl (pow_le_pow_left₀ a₃.le
    ((le_max_right θ₂ θ₃).trans (le_max_right θ₁ _)) n))
  have e₄ := g₄ ρ δ h0 k4 hδ (Nat.sub_le n j)
  have hp : 0 ≤ Supp.pairs (n-j) d n ρ δ := sum_nonneg fun _ _ => Supp.power_nonneg h0 k0 hδ' _ _
  have hcp : c j * Supp.pairs (n-j) d n ρ δ ≤ 2 * Supp.pairs (n-j) d n ρ δ :=
    mul_le_mul_of_nonneg_right (by unfold c; split <;> norm_num) hp
  have htn : 0 ≤ t^n := pow_nonneg (a₁.le.trans (le_max_left _ _)) n
  have h : V.overlap d j n ρ δ ≤ G * Q + 7 * t^n := by
    refine (Supp.S.overlap_le hn h0 k0 hδ').trans ?_
    unfold Supp.overlap
    rw [hG]
    linarith
  refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) htn))
  have hs := copySum_nonneg d n (n * ρ)
  have hle : C ≤ max (G*C) 7 := le_max_of_le_left (by nlinarith)
  refine (mul_le_mul_of_nonneg_left e₄ (by linarith)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hs
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (by positivity))) (Real.exp_pos _).le (by positivity)

end FiniteMath.Boundary.Expansion.SuppMore.B
end

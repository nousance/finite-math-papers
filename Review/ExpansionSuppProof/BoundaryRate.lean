module

public import Review.ExpansionSuppProof.Boundary
public import Review.ExpansionProof.Localization

@[expose] public section

/-! # The probability of a full relation space at the cutoff -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.S

open Module Finset Filter Topology Correction Window Asymptotics
open scoped Classical

variable {m n d j : ℕ}

theorem leading_pos (d j : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < leading d j n := by
  have h1 := constant_pos d j
  have h2 : 0 < cutoff d := by unfold cutoff; positivity
  have h3 : (0:ℝ) < n := by exact_mod_cast hn
  unfold leading
  positivity

theorem pow_leading {θ : ℝ} (h0 : 0 < θ) (hθ : θ < cutoff d) (j : ℕ) :
    Tendsto (fun n : ℕ => θ^n / leading d j n) atTop (𝓝 0) := by
  have hc := constant_pos d j
  have hb : 0 < cutoff d := h0.trans hθ
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ θ / cutoff d)
    ((div_lt_one hb).mpr hθ)).const_mul (constant d j)⁻¹
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (by positivity) (leading_pos d j hn).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (1:ℝ) ≤ (n:ℝ)^exponent d := one_le_pow₀ hn1
    rw [div_le_iff₀ (leading_pos d j hn), leading, div_pow]
    have hx : (constant d j)⁻¹ * (θ^n / cutoff d^n) * (constant d j * (n:ℝ)^exponent d * cutoff d^n) =
        θ^n * (n:ℝ)^exponent d := by
      field_simp
    rw [hx]
    exact le_mul_of_one_le_right (by positivity) hp

/-- Copy systems on the longer side are too few to matter. -/
theorem copies_leading (d j : ℕ) :
    Tendsto (fun n : ℕ => ((copies n d).card : ℝ) * cutoff d^(n-1) / leading d j n) atTop (𝓝 0) := by
  have hc := constant_pos d j
  have hb : 0 < cutoff d := by unfold cutoff; positivity
  let C : ℝ := ((2*d+2+1:ℕ):ℝ) * UpperBounds.countFactor (2*d+2)
  have hC : 0 < C := mul_pos (by positivity) (UpperBounds.countFactor_pos _)
  have h1 : Tendsto (fun n : ℕ => C / cutoff d / constant d j * (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (C / cutoff d / constant d j)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (by positivity) (leading_pos d j hn).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) < n := by linarith
    have hcard : ((copies n d).card : ℝ) ≤ C * (n:ℝ)^(2*d+2) := by
      have h := UpperBounds.support_sum (S := 2*d+2) (X := (n:ℝ)^(2*d+2)) (by omega) le_rfl
        (by positivity) (copies n d) (fun _ => 1) fun W hW =>
          ⟨closed_copies hW, active_copies_le hW, by
            rw [abs_one, mul_one]
            exact pow_le_pow_right₀ hn1 (active_copies_le hW)⟩
      rw [sum_const, nsmul_eq_mul, mul_one, abs_of_nonneg (Nat.cast_nonneg _)] at h
      exact h
    have hpow : (n:ℝ)^(2*d+2) * n ≤ (n:ℝ)^exponent d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hn1 (exponent_gt d)
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    rw [div_le_iff₀ (leading_pos d j hn), leading, Nat.add_sub_cancel, pow_succ]
    have hx : C / cutoff d / constant d j * (1/((k+1:ℕ):ℝ)) *
        (constant d j * ((k+1:ℕ):ℝ)^exponent d * (cutoff d^k * cutoff d)) =
        C * (((k+1:ℕ):ℝ)^exponent d / ((k+1:ℕ):ℝ)) * cutoff d^k := by
      field_simp
    rw [hx]
    refine mul_le_mul_of_nonneg_right (hcard.trans (mul_le_mul_of_nonneg_left ?_ hC.le)) (by positivity)
    rwa [le_div_iff₀ hn0]

theorem fair_power (V : Core.Space m) (k : ℕ) : power k 0 0 V = fair V ^ k := by
  rw [power, show pos 0 0 = 1/2 by norm_num [pos], show neg 0 0 = 1/2 by norm_num [neg]]
  exact congrArg (· ^ k) (Core.column_fair V)

theorem unlisted_fair (hd : 1 ≤ d) (hj : 2 ≤ d+j) :
    ∃ θ : ℝ, 0 < θ ∧ θ < cutoff d ∧ ∀ᶠ n : ℕ in atTop, ∀ m, m + j = n →
      prob 0 (pos 0 0) (neg 0 0) (fun x : Sample m n => (realMat x).rank + d ≤ m ∧
        ¬ eitherSide true ((1/2)^(d+1)) d (d+j) x) ≤ θ^n := by
  obtain ⟨θ, η, h0, hB, hη, h⟩ := (unlisted_rate localized_deficit (d+1) d (d+j) hd (by omega)
    (by omega) 0 true).shift (d+j)
  refine ⟨θ, h0, hB, ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨t₀ + (d+j), fun n hn m hm => ?_⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, t₀ ≤ t ∧ n = t + (d+j) := ⟨n - (d+j), by omega, by omega⟩
  obtain rfl : m = t+d := by omega
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans
    (ht₀ t ht 0 0 le_rfl hη.le (by simp) (Or.inl rfl)))
  simp only [prob, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : eitherSide true ((1/2)^(d+1)) d (d+j) x
  · rw [ite_eq_right (fun h => h.2 he), ite_eq_left (rank_le_of_eitherSide he), ite_eq_left he,
      sub_self]
  · rw [ite_eq_right he, sub_zero]
    by_cases hr : (realMat x).rank ≤ t
    · rw [ite_eq_left ⟨by omega, he⟩, ite_eq_left hr]
    · rw [ite_eq_right fun h => hr (by have := h.1; omega), ite_eq_right hr]

theorem both_fair (hd : 2 ≤ d) :
    ∃ θ : ℝ, 0 < θ ∧ θ < cutoff d ∧ ∀ᶠ n : ℕ in atTop,
      prob 0 (pos 0 0) (neg 0 0) (fun x : Sample n n => witnessed true ((1/2)^(d+1)) d x ∧
        witnessed true ((1/2)^(d+1)) d (transpose x)) ≤ θ^n := by
  obtain ⟨θ, η, h0, hB, hη, h⟩ := (overlap_rate (d+1) d d (by omega) (by omega) (by omega) 0 true).shift d
  refine ⟨θ, h0, hB, ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨t₀ + d, fun n hn => ?_⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, t₀ ≤ t ∧ n = t + d := ⟨n - d, by omega, by omega⟩
  exact ht₀ t ht 0 0 le_rfl hη.le (by simp) (Or.inl rfl)

theorem fair_nonneg : 0 ≤ pos 0 0 ∧ 0 ≤ neg 0 0 := by norm_num [pos, neg]

theorem pr_mono {ρ δ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) {E F : Set (Draw m n)}
    (h : E ⊆ F) : pr ρ δ E ≤ pr ρ δ F := by
  refine sum_le_sum fun x _ => ?_
  have := law_nonneg h0 h1 hδ x
  by_cases hx : x ∈ E
  · rw [ite_eq_left hx, ite_eq_left (h hx)]
  · rw [ite_eq_right hx]
    split <;> simp [this]

theorem pr_diff (ρ δ : ℝ) (E F : Set (Draw m n)) : pr ρ δ E - pr ρ δ (E ∩ F) = pr ρ δ (E ∩ Fᶜ) := by
  unfold pr
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ E <;> by_cases h' : x ∈ F <;> simp [h, h']

/-- Missed matrices of exact rank whose full relation space is not at the cutoff. -/
theorem others (hd : 1 ≤ d) (hj : 2 ≤ d+j) :
    ∃ θ : ℝ, 0 < θ ∧ θ < cutoff d ∧ ∀ᶠ n : ℕ in atTop,
      pr 0 0 (target true d (n-j) n ∩ (union (full d (n-j) n))ᶜ ∩ (boundary d (n-j) n)ᶜ) ≤
        θ^n + (copies n d).card * cutoff d^(n-1) := by
  obtain ⟨θ, h0, hB, h⟩ := unlisted_fair hd hj
  refine ⟨θ, h0, hB, ?_⟩
  filter_upwards [h, eventually_ge_atTop j] with n hn hjn
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  obtain ⟨p0, p1⟩ := fair_nonneg
  let P := fun x : Sample (n-j) n => (realMat x).rank + d ≤ n-j ∧
    ¬ eitherSide true ((1/2)^(d+1)) d (d+j) x
  let C := fun x : Sample (n-j) n => ∃ W ∈ copies n d, j = 1 ∧ occurs W (transpose x)
  rw [pr_eq 0 0 _ (fun y : Sample (n-j) n => (flipEquiv (n-j) n).symm y ∈
    target true d (n-j) n ∩ (union (full d (n-j) n))ᶜ ∩ (boundary d (n-j) n)ᶜ) (fun x => Iff.rfl)]
  refine (prob_mono le_rfl p0 p1 (F := fun x => P x ∨ C x) ?_).trans
    ((prob_or_le le_rfl p0 p1 P C).trans (add_le_add (hn _ (by omega)) ?_))
  · intro y hy
    obtain ⟨⟨ht, hu⟩, hb⟩ := hy
    have ht' : (real ((flipEquiv (n-j) n).symm y)).rank + d = n-j := ht
    by_cases he : eitherSide true ((1/2)^(d+1)) d (d+j) y
    · exact Or.inr (missed_cases (by omega) ht' hu hb he)
    · refine Or.inl ⟨?_, he⟩
      rw [← real_flip] at ht'
      exact ht'.le
  · by_cases h1 : j = 1
    · refine (prob_exists_mem_le le_rfl p0 p1 (copies n d)
        fun W x => j = 1 ∧ occurs W (transpose x)).trans ?_
      refine (sum_le_card_nsmul _ _ (cutoff d^(n-1)) fun W hW => ?_).trans_eq (nsmul_eq_mul _ _)
      refine (prob_mono le_rfl p0 p1 (F := fun x : Sample (n-j) n => occurs W (transpose x))
        fun x hx => hx.2).trans_eq ?_
      rw [prob_transpose, prob_occurs, h1]
      exact (fair_power W (n-1)).trans (by rw [fair_copies hW])
    · have : prob 0 (pos 0 0) (neg 0 0) C = 0 := by
        rw [prob_congr (F := fun _ => False) fun x => ⟨fun ⟨_, _, h, _⟩ => h1 h, False.elim⟩]
        exact prob_false _ _ _ _ _
      rw [this]
      positivity

theorem overlap_boundary (hj : 2 ≤ d+j) :
    ∃ θ : ℝ, 0 < θ ∧ θ < cutoff d ∧ ∀ᶠ n : ℕ in atTop,
      pr 0 0 (boundary d (n-j) n ∩ union (full d (n-j) n)) ≤ θ^n := by
  obtain ⟨p0, p1⟩ := fair_nonneg
  by_cases h0 : j = 0
  · subst h0
    obtain ⟨θ, h0, hB, h⟩ := both_fair (d := d) hj
    refine ⟨θ, h0, hB, h.mono fun n hn => ?_⟩
    refine le_trans ?_ hn
    rw [pr_eq 0 0 _ (fun y : Sample (n-0) n => (flipEquiv (n-0) n).symm y ∈
      boundary d (n-0) n ∩ union (full d (n-0) n)) (fun x => Iff.rfl)]
    exact prob_mono le_rfl p0 p1 fun y hy => (both_sides hy.1 hy.2).2
  · have hc : 0 < cutoff d := by unfold cutoff; positivity
    refine ⟨cutoff d/2, half_pos hc, half_lt_self hc, ?_⟩
    filter_upwards [eventually_ge_atTop (1+j)] with n hn
    have : boundary d (n-j) n ∩ union (full d (n-j) n) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have := (both_sides hx.1 hx.2).1
      omega
    rw [this]
    refine le_trans (le_of_eq ?_) (pow_nonneg (half_pos hc).le n)
    simp [pr]

theorem fair_regime : Regime (fun _ => 0) (fun _ => 0) where
  prob := fun _ => by norm_num
  zero := tendsto_const_nhds
  bias := ⟨0, fun _ => by norm_num⟩

theorem fair_remainder (hd : 1 ≤ d) (hj : 2 ≤ d+j) (point : Bool) :
    Tendsto (fun n => remainder point d j n 0 0 / leading d j n) atTop (𝓝 1) := by
  have h := after_strict finite_rank_expansion hd hj
  have hl : ∀ᶠ n in atTop, leading d j n ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn => (leading_pos d j hn).ne'
  simp only [remainder_eq]
  cases point
  · exact (isEquivalent_iff_tendsto_one hl).mp h.1
  · exact (isEquivalent_iff_tendsto_one hl).mp h.2

/-- The probability assertions after Theorem F, for fair signs. -/
theorem boundary_probability (hd : 1 ≤ d) (hj : 2 ≤ d+j) :
    Tendsto (fun n => pr 0 0 (boundary d (n-j) n) / leading d j n) atTop (𝓝 1) ∧
    Tendsto (fun n => pr 0 0 (boundary d (n-j) n ∩ (union (full d (n-j) n))ᶜ) / leading d j n)
      atTop (𝓝 1) := by
  have hl : ∀ᶠ n in atTop, 0 < leading d j n :=
    (eventually_ge_atTop 1).mono fun n hn => leading_pos d j hn
  have hr := fair_remainder hd hj true
  obtain ⟨hm, h1, -, h2⟩ := ratios hd hj fair_regime true
  have hR := eventually_pos hm h1
  have h3 := ratio_of hm h2 h1
  have h4 : Tendsto (fun n => missed true d j n 0 0 / leading d j n) atTop (𝓝 1) := by
    have := h3.mul hr
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hR] with n hn
    exact div_mul_div_cancel₀ hn.ne'
  obtain ⟨θ, h0, hB, ho⟩ := others hd hj
  obtain ⟨θ', h0', hB', ho'⟩ := overlap_boundary hj
  have hb : Tendsto (fun n => pr 0 0 (boundary d (n-j) n ∩ (union (full d (n-j) n))ᶜ) / leading d j n)
      atTop (𝓝 1) := by
    have hz : Tendsto (fun n => pr 0 0 (target true d (n-j) n ∩ (union (full d (n-j) n))ᶜ ∩
        (boundary d (n-j) n)ᶜ) / leading d j n) atTop (𝓝 0) := by
      have hs := (pow_leading h0 hB j).add (copies_leading d j)
      rw [add_zero] at hs
      refine squeeze_zero' ?_ ?_ hs
      · filter_upwards [hl] with n hn
        refine div_nonneg (sum_nonneg fun x _ => ?_) hn.le
        split
        · exact law_nonneg le_rfl zero_le_one (by norm_num) x
        · exact le_rfl
      · filter_upwards [hl, ho] with n hn hn'
        rw [← add_div]
        exact div_le_div_of_nonneg_right hn' hn.le
    have := h4.sub hz
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [← sub_div, missed]
    congr 1
    have := pr_diff 0 0 (target true d (n-j) n ∩ (union (full d (n-j) n))ᶜ) (boundary d (n-j) n)
    rw [← this, sub_sub_cancel]
    congr 1
    ext x
    constructor
    · exact fun ⟨⟨_, hu⟩, hb⟩ => ⟨hb, hu⟩
    · exact fun ⟨hb, hu⟩ => ⟨⟨hb.1, hu⟩, hb⟩
  refine ⟨?_, hb⟩
  have hz : Tendsto (fun n => pr 0 0 (boundary d (n-j) n ∩ union (full d (n-j) n)) / leading d j n)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (pow_leading h0' hB' j)
    · filter_upwards [hl] with n hn
      refine div_nonneg (sum_nonneg fun x _ => ?_) hn.le
      split
      · exact law_nonneg le_rfl zero_le_one (by norm_num) x
      · exact le_rfl
    · filter_upwards [hl, ho'] with n hn hn'
      exact div_le_div_of_nonneg_right hn' hn.le
  have := hb.add hz
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [← add_div, ← pr_diff 0 0 (boundary d (n-j) n) (union (full d (n-j) n)), sub_add_cancel]

end FiniteMath.Boundary.Expansion.Supp.S
end

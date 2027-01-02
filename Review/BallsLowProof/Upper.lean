module

public import Review.BallsLowProof.Pair
public import Review.BallsLowProof.Means

@[expose] public section

/-! # The one-sided upper bound -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsLow
open Finset MeasureTheory Filter Topology
open BallsNormal (Nonaffine res)
open BallsGumbel (Q phi mills phi_pos)
open BallsGroup (Table Grouped W M Frequent places width log_top)
open BallsRows (tables env given Only Admissible level rate)
open scoped Classical

/-- The event of the proof: the conditional mean shifts the level by at most log(1 + u^2). -/
def cap (u z : ℝ) : ℝ := min z (Real.log (1 + u ^ 2))

lemma cap_exp {u z : ℝ} (hz : z ≤ u ^ 2) : 1 + z ≤ Real.exp (cap u z) := by
  unfold cap
  rcases le_total z (Real.log (1 + u ^ 2)) with h | h
  · rw [min_eq_left h]; linarith [Real.add_one_le_exp z]
  · rw [min_eq_right h, Real.exp_log (by positivity)]; linarith

lemma cap_abs {u z : ℝ} (hz : -1 < z) : -1 < cap u z ∧ cap u z ≤ Real.log (1 + u ^ 2) :=
  ⟨lt_min hz (lt_of_lt_of_le (by norm_num) (Real.log_nonneg (by nlinarith [sq_nonneg u]))), min_le_right _ _⟩

/-- log(1 + u^2) is small compared with u. -/
lemma log_small {δ : ℝ} (hδ : 0 < δ) : ∃ U : ℝ, 1 ≤ U ∧ ∀ u, U ≤ u → (1 + Real.log (1 + u ^ 2)) ^ 2 ≤ δ * u ^ 2 := by
  have t : Tendsto (fun x : ℝ => (1 + Real.log x) ^ 2 / x) atTop (𝓝 0) := by
    have a := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
    have b := (Real.isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
    have c := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have := (c.add (b.const_mul 2)).add a
    simp only [id, mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    rw [pow_one]; ring
  obtain ⟨X, hX⟩ := eventually_atTop.1 (t.eventually_le_const (show 0 < δ / 2 by positivity))
  refine ⟨max 1 X, le_max_left _ _, fun u hu => ?_⟩
  have u1 : 1 ≤ u := (le_max_left _ _).trans hu
  have uX : X ≤ u := (le_max_right _ _).trans hu
  have := hX (1 + u ^ 2) (by nlinarith)
  rw [div_le_iff₀ (by positivity)] at this
  have u2 : 1 ≤ u ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left u2 hδ.le]

/-- The normal tail at the shifted level. -/
lemma shifted {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ U : ℝ, 1 ≤ U ∧ ∀ u z, U ≤ u → -1 < z →
    u / 2 ≤ u - cap u z / u ∧ u - cap u z / u ≤ 2 * u ∧ u ^ 2 - 2 * cap u z ≤ (u - cap u z / u) ^ 2 ∧
      (1 - ε) * (Q u * Real.exp (cap u z)) ≤ Q (u - cap u z / u) := by
  obtain ⟨U, U1, hU⟩ := log_small (δ := ε / 16) (by positivity)
  refine ⟨max U (16 / ε), le_max_of_le_left U1, fun u z hu hz => ?_⟩
  have u1 : 1 ≤ u := U1.trans ((le_max_left _ _).trans hu)
  have u0 : 0 < u := by linarith
  have ue : 16 / ε ≤ u := (le_max_right _ _).trans hu
  have ue' : 16 ≤ ε * u := by rw [div_le_iff₀ hε] at ue; linarith
  have L := hU u ((le_max_left _ _).trans hu)
  obtain ⟨y1, y2⟩ := cap_abs (u := u) hz
  set y := cap u z
  set l := Real.log (1 + u ^ 2)
  have l0 : 0 ≤ l := Real.log_nonneg (by nlinarith [sq_nonneg u])
  have ysq : y ^ 2 ≤ ε / 16 * u ^ 2 := le_trans (by nlinarith) L
  have yu : |y| ≤ u / 4 := by
    refine abs_le_of_sq_le_sq (a := y) (b := u / 4) ?_ (by positivity)
    nlinarith
  obtain ⟨yl, yr⟩ := abs_le.1 yu
  set t := u - y / u with ht
  have d1 : |y / u| ≤ 1 / 4 := by rw [abs_div, abs_of_pos u0, div_le_iff₀ u0]; linarith
  obtain ⟨dl, dr⟩ := abs_le.1 d1
  have t1 : u / 2 ≤ t := by linarith
  have t0 : 0 < t := by linarith
  have tsq : t ^ 2 = u ^ 2 - 2 * y + (y / u) ^ 2 := by rw [ht]; field_simp; ring
  refine ⟨t1, by linarith, by rw [tsq]; nlinarith [sq_nonneg (y / u)], ?_⟩
  have m1 := (mills u0).1
  have m2 := (mills t0).2
  have q0 := Q_pos t0
  have p0 := phi_pos u
  have yy : (y / u) ^ 2 ≤ ε / 16 := by rw [div_pow, div_le_iff₀ (by positivity)]; exact ysq
  have e1 : phi t = phi u * (Real.exp y * Real.exp (-((y / u) ^ 2 / 2))) := by
    rw [phi_ratio u t, ← Real.exp_add]; congr 2; rw [tsq]; ring
  have e2 : 1 - ε / 16 ≤ Real.exp (-((y / u) ^ 2 / 2)) := by linarith [Real.add_one_le_exp (-((y / u) ^ 2 / 2))]
  have e3 : 1 / t ^ 2 ≤ ε / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have : u ^ 2 / 4 ≤ t ^ 2 := by nlinarith
    nlinarith
  have e4 : 1 - ε / 16 ≤ u / t := by
    rw [le_div_iff₀ t0]
    have : t ≤ u + 1 / u := by
      have : -(1 / u) ≤ y / u := by rw [← neg_div]; gcongr
      linarith
    have : 1 / u ≤ ε / 16 := by rw [div_le_iff₀ u0]; linarith
    nlinarith
  have big : Q u * Real.exp y * ((1 - ε / 16) * (1 - ε / 16)) ≤ (1 + ε / 16) * Q t := by
    calc _ ≤ phi u / u * Real.exp y * (Real.exp (-((y / u) ^ 2 / 2)) * (u / t)) := by
          have : 0 ≤ 1 - ε / 16 := by linarith
          have q1 := (Q_pos u0).le
          gcongr
      _ = phi t / t := by rw [e1]; field_simp
      _ ≤ (1 + 1 / t ^ 2) * Q t := m2
      _ ≤ _ := by gcongr
  have q2 : 0 ≤ Q u * Real.exp y := mul_nonneg (Q_pos u0).le (Real.exp_pos _).le
  have c1 : (1 - ε) * (1 + ε / 16) ≤ (1 - ε / 16) * (1 - ε / 16) := by nlinarith
  have : (1 + ε / 16) * ((1 - ε) * (Q u * Real.exp y)) ≤ (1 + ε / 16) * Q t := by
    calc _ = (1 - ε) * (1 + ε / 16) * (Q u * Real.exp y) := by ring
      _ ≤ (1 - ε / 16) * (1 - ε / 16) * (Q u * Real.exp y) := by gcongr
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- The level in the whole range of x. -/
lemma level_range {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ x₁ →
    1 / 2 * √(Real.log n) ≤ level h n x ∧ level h n x ≤ 2 * h * √(Real.log n) ∧ (2 * h - 1 - ε) * Real.log n ≤ level h n x ^ 2 ∧
      level h n x ^ 2 ≤ (2 * h - 1 + ε) * Real.log n := by
  have t : Tendsto (fun n : ℕ => (2 * Real.log (Real.log n) + 1 + |x₁|) / Real.log n) atTop (𝓝 0) := by
    have a : Tendsto (fun L : ℝ => (2 * Real.log L + 1 + |x₁|) / L) atTop (𝓝 0) := by
      have b := (Real.isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
      have c := tendsto_inv_atTop_zero (𝕜 := ℝ)
      have := (b.const_mul 2).add (c.const_mul (1 + |x₁|))
      simp only [id, mul_zero, add_zero, pow_one] at this
      refine this.congr fun x => ?_; ring
    exact a.comp log_top
  set e := min (ε / 4) (1 / 4) with he
  have e0 : 0 < e := by positivity
  filter_upwards [t.eventually_le_const e0, log_top.eventually_ge_atTop 1] with n hn l1 x x1 x2
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set L := Real.log n
  have L0 : 0 < L := by linarith
  have ll : 0 ≤ Real.log L := Real.log_nonneg l1
  rw [div_le_iff₀ L0] at hn
  have xa : |x| ≤ e * L := by
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) hn
    · have := (Int.ceil_lt_add_one (2 * Real.log L)).le
      have := abs_nonneg x₁
      linarith
    · have := le_abs_self x₁; linarith
  set u0 := √((2 * h - 1) * L) with hu0
  have us : u0 ^ 2 = (2 * h - 1) * L := Real.sq_sqrt (by nlinarith)
  have sL : √L ^ 2 = L := Real.sq_sqrt L0.le
  have sL0 : 0 < √L := Real.sqrt_pos.2 L0
  have ul : √L ≤ u0 := Real.sqrt_le_sqrt (by nlinarith)
  have up : 0 < u0 := by linarith
  have uh : u0 ≤ (2 * h - 1) * √L := by
    refine abs_le_of_sq_le_sq' ?_ (by nlinarith) |>.2
    rw [us, mul_pow, sL]; nlinarith
  have q : |x / u0| ≤ e * √L := by
    rw [abs_div, abs_of_pos up, div_le_iff₀ up]
    calc _ ≤ e * L := xa
      _ = e * √L * √L := by rw [mul_assoc, ← sq, sL]
      _ ≤ _ := by gcongr
  obtain ⟨q1, q2⟩ := abs_le.1 q
  have e4 : e ≤ 1 / 4 := min_le_right _ _
  have e5 : e ≤ ε / 4 := min_le_left _ _
  obtain ⟨xl, xr⟩ := abs_le.1 xa
  have lv : level h n x = u0 + x / u0 := rfl
  have lsq : level h n x ^ 2 = (2 * h - 1) * L + 2 * x + (x / u0) ^ 2 := by rw [lv, ← us]; field_simp; ring
  have q3 : (x / u0) ^ 2 ≤ e * L := by
    rw [← sq_abs]
    calc _ ≤ (e * √L) ^ 2 := by gcongr
      _ = e * e * L := by rw [mul_pow, sL]; ring
      _ ≤ _ := by nlinarith [mul_pos e0 L0]
  refine ⟨by rw [lv]; nlinarith, by rw [lv]; nlinarith, ?_, ?_⟩
  · rw [lsq]; nlinarith [sq_nonneg (x / u0), mul_pos e0 L0]
  · rw [lsq]; nlinarith [sq_nonneg (x / u0), mul_pos e0 L0]

/-- The groups that an index meets. -/
def meets {n : ℕ} {G : Type} [Fintype G] (ρ : Fin n → Option G) (I : Finset (Fin n)) : Finset G := {g | ∃ i ∈ I, ρ i = some g}

variable {n d h : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {X₀ : Table n} {p : ℝ} {f : ℕ → ℝ}

lemma meets_card (I : Finset (Fin n)) : #(meets ρ I) ≤ #I := by
  have : meets ρ I ⊆ I.biUnion fun i => univ.filter fun g => ρ i = some g := by
    intro g hg; obtain ⟨i, hi, e⟩ := (mem_filter.1 hg).2
    exact mem_biUnion.2 ⟨i, hi, by simp [e]⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  rw [card_eq_sum_ones]
  exact sum_le_sum fun i _ => card_le_one.2 fun a ha b hb => Option.some.inj ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2)

lemma meets_only {I : Finset (Fin n)} (hI : I ∈ places ρ h) (c : ℝ) : Only ρ (meets ρ I) fun X => c < W h p f X I - M h p f ρ X₀ I := by
  intro X Y hXY
  have : W h p f X I = W h p f Y I := by
    unfold W
    refine sum_congr rfl fun j _ => ?_
    congr 2; refine filter_congr fun i hi => ?_
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 ((mem_filter.1 hI).2.2 i hi)
    rw [hXY i g (mem_filter.2 ⟨mem_univ _, i, hi, hg⟩) hg]
  change c < W h p f X I - _ ↔ c < W h p f Y I - _
  rw [this]

/-- Indices that meet a given set of rows. -/
lemma touching (Z : Finset (Fin n)) (l : ℕ) (hl : 1 ≤ l) (h0 : l ≤ h) : #{J ∈ powersetCard h (univ : Finset (Fin n)) | l ≤ #(Z ∩ J)} ≤ #Z ^ l * n ^ (h - l) := by
  have sub : {J ∈ powersetCard h (univ : Finset (Fin n)) | l ≤ #(Z ∩ J)} ⊆
      (powersetCard l Z ×ˢ powersetCard (h - l) (univ : Finset (Fin n))).image fun q => q.1 ∪ q.2 := by
    intro J hJ
    obtain ⟨h1, h2⟩ := mem_filter.1 hJ
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h2
    have TJ : T ⊆ J := hT.trans inter_subset_right
    refine mem_image.2 ⟨(T, J \ T), mem_product.2 ⟨mem_powersetCard.2 ⟨hT.trans inter_subset_left, hTc⟩, mem_powersetCard.2 ⟨subset_univ _, ?_⟩⟩, union_sdiff_of_subset TJ⟩
    rw [card_sdiff_of_subset TJ, (mem_powersetCard.1 h1).2, hTc]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)

end BallsLow

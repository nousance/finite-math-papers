module

public import Review.LawMoreProof.Shares
public import FiniteMath.FiniteLaw.JSSLimit

@[expose] public section

/-! Which of the two leading terms wins, for one fixed law. -/

noncomputable section
namespace FiniteMath.LawExamples
open Finset Filter Matrix
open scoped Classical Topology

variable {k : ℕ}

theorem choose_succ_le (n k : ℕ) : (n.choose (k + 1) : ℝ) ≤ n * n.choose k := by
  have h := Nat.choose_succ_right_eq n k
  have h2 : n.choose (k + 1) ≤ n * n.choose k := by
    calc _ ≤ n.choose (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      _ = n.choose k * (n - k) := h
      _ ≤ n.choose k * n := Nat.mul_le_mul_left _ (Nat.sub_le n k)
      _ = _ := Nat.mul_comm _ _
  exact_mod_cast h2

theorem small_after {c z : ℝ} (hc : 0 ≤ c) (hcz : c < z) (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose (k + 1) : ℝ) * c ^ n / (n.choose k * z ^ n)) atTop (𝓝 0) := by
  have hz := hc.trans_lt hcz
  have h := tendsto_self_mul_const_pow_of_lt_one (div_nonneg hc hz.le) ((div_lt_one hz).2 hcz)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop k] with n hn
  have h0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn
  rw [div_le_iff₀ (by positivity), div_pow]
  calc _ ≤ (n * n.choose k : ℝ) * c ^ n := by gcongr; exact choose_succ_le n k
    _ = _ := by field_simp

theorem small_before {c z : ℝ} (hz : 0 ≤ z) (hzc : z ≤ c) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) * z ^ n / (n.choose (k + 1) * c ^ n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((k : ℝ) + 1) / ((n : ℝ) - k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop k] with n hn
  have h0 : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hn
  have h1 : (0 : ℝ) < (n : ℝ) - k := by rw [sub_pos]; exact_mod_cast hn
  have h2 : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * (n - k) := by
    have := Nat.choose_succ_right_eq n k
    rw [← Nat.cast_sub hn.le]
    exact_mod_cast this
  rw [div_le_div_iff₀ (by positivity) h1]
  calc _ = (n.choose (k + 1) : ℝ) * (k + 1) * z ^ n := by rw [h2]; ring
    _ ≤ (n.choose (k + 1) : ℝ) * (k + 1) * c ^ n := by gcongr
    _ = _ := by ring

theorem small_rest {B z : ℝ} (hB : 0 ≤ B) (hz : B < z) (k : ℕ) :
    Tendsto (fun n : ℕ => B ^ n / (n.choose k * z ^ n)) atTop (𝓝 0) := by
  have hz0 := hB.trans_lt hz
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hB hz0.le) ((div_lt_one hz0).2 hz)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop k] with n hn
  have h0 : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos hn
  rw [div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_mul_of_one_le_left (by positivity) h0)

/-- A relative error that tends to zero. -/
theorem ratio_one {T L e : ℕ → ℝ} (hL : ∀ᶠ n in atTop, 0 < L n) (h : ∀ᶠ n in atTop, |T n - L n| ≤ e n * L n)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto (fun n => T n / L n) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ he
  filter_upwards [hL, h] with n h1 h2
  rw [Real.norm_eq_abs, div_sub_one h1.ne', abs_div, abs_of_pos h1]
  exact (div_le_iff₀ h1).2 h2

variable {ι : Type} [Fintype ι] {a : ι → ℂ} {w : ι → ℝ}

theorem zmass_nonneg (a : ι → ℂ) (hw : ∀ x, 0 < w x) : 0 ≤ zmass a w :=
  sum_nonneg fun x _ => by split_ifs; exacts [(hw x).le, le_rfl]

theorem coll_pos [Nonempty ι] (hw : ∀ x, 0 < w x) (k : ℕ) : 0 < coll w k :=
  sum_pos (fun x _ => pow_pos (hw x) _) univ_nonempty

omit [Fintype ι] in
theorem nontrivial_of_ne (hn : ∃ x y, w x ≠ w y) : Nontrivial ι := by
  obtain ⟨x, y, hxy⟩ := hn
  exact ⟨x, y, fun h => hxy (congrArg w h)⟩

theorem nonzero_letter [Nontrivial ι] (ha : Function.Injective a) : ∃ x, a x ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne ι
  by_contra! h
  exact hxy (ha ((h x).trans (h y).symm))

/-- The leading term when zero lines have the larger base. -/
theorem leading_zero (ha : Function.Injective a) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
    (hn : ∃ x y, w x ≠ w y) (hk : 0 < k) (h : coll w k < zmass a w ^ k) :
    Tendsto (fun n : ℕ => prob (n := n) a w (atLeast k) / (2 * (n.choose k : ℝ) * zmass a w ^ (k * n)))
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => prob (n := n) a w (exactly k) / (2 * (n.choose k : ℝ) * zmass a w ^ (k * n)))
      atTop (𝓝 1) := by
  have := nontrivial_of_ne hn
  obtain ⟨B, hB, hBM, hb⟩ := JSS.Multiplicity.multiplicative_asymptotics a ha w hw hs hn k hk
  have hB' : B < zmass a w ^ k := by rwa [JSS.Exact.base, max_eq_left h.le] at hBM
  have hc := coll_pos hw k
  set z := zmass a w with hz
  set c := coll w k with hc'
  set H : ℝ := (JSS.Multiplicity.symmetryCount w a : ℝ) ^ k
  have hZ : 0 < z ^ k := hc.trans h
  have he := ((small_after hc.le h k).const_mul H).add (small_rest hB.le hB' k)
  rw [mul_zero, add_zero] at he
  have hL : ∀ᶠ n : ℕ in atTop, 0 < 2 * (n.choose k : ℝ) * z ^ (k * n) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    have h0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn
    rw [pow_mul]
    positivity
  have key : ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, |T - JSS.Multiplicity.mainTerm n k (JSS.Multiplicity.symmetryCount w a)
      z c| ≤ B ^ n → |T - 2 * (n.choose k : ℝ) * z ^ (k * n)| ≤
        (H * ((n.choose (k + 1) : ℝ) * c ^ n / (n.choose k * (z ^ k) ^ n)) +
          B ^ n / (n.choose k * (z ^ k) ^ n)) * (2 * (n.choose k : ℝ) * z ^ (k * n)) := by
    filter_upwards [eventually_ge_atTop k] with n hn T hT
    have h0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn
    have hzn : 0 < (z ^ k) ^ n := by positivity
    have e : (H * ((n.choose (k + 1) : ℝ) * c ^ n / (n.choose k * (z ^ k) ^ n)) +
          B ^ n / (n.choose k * (z ^ k) ^ n)) * (2 * (n.choose k : ℝ) * z ^ (k * n)) =
        2 * H * n.choose (k + 1) * c ^ n + 2 * B ^ n := by
      rw [pow_mul]
      field_simp
    rw [e]
    have hm : JSS.Multiplicity.mainTerm n k (JSS.Multiplicity.symmetryCount w a) z c =
        2 * (n.choose k : ℝ) * z ^ (k * n) + 2 * H * n.choose (k + 1) * c ^ n := rfl
    rw [hm] at hT
    have h3 : 0 ≤ 2 * H * n.choose (k + 1) * c ^ n := by positivity
    have h4 : 0 < B ^ n := by positivity
    rw [abs_le] at hT ⊢
    constructor <;> linarith [hT.1, hT.2]
  constructor
  · refine ratio_one hL ?_ he
    filter_upwards [hb, key] with n h1 h2
    rw [prob_tail]
    exact h2 _ h1.1
  · refine ratio_one hL ?_ he
    filter_upwards [hb, key] with n h1 h2
    rw [prob_exact]
    exact h2 _ h1.2

/-- The leading term when proportional lines have the larger base. -/
theorem leading_prop (ha : Function.Injective a) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
    (hn : ∃ x y, w x ≠ w y) (hk : 0 < k) (h : zmass a w ^ k < coll w k) :
    Tendsto (fun n : ℕ => prob (n := n) a w (atLeast k) /
      (2 * (JSS.Multiplicity.symmetryCount w a : ℝ) ^ k * (n.choose (k + 1) : ℝ) * coll w k ^ n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => prob (n := n) a w (exactly k) /
      (2 * (JSS.Multiplicity.symmetryCount w a : ℝ) ^ k * (n.choose (k + 1) : ℝ) * coll w k ^ n)) atTop (𝓝 1) := by
  have := nontrivial_of_ne hn
  obtain ⟨B, hB, hBM, hb⟩ := JSS.Multiplicity.multiplicative_asymptotics a ha w hw hs hn k hk
  have hB' : B < coll w k := by rwa [JSS.Exact.base, max_eq_right h.le] at hBM
  have hc := coll_pos hw k
  have hz0 := zmass_nonneg a hw
  have hsym : 1 ≤ JSS.Multiplicity.symmetryCount w a := by
    rw [← JSS.Multiplicity.lawScalars_card w a (nonzero_letter ha), Nat.succ_le_iff, card_pos]
    exact ⟨1, (JSS.Shannon.Counting.mem_lawScalars _ 1).2 (JSS.Multiplicity.one_isLawMultiplier w a)⟩
  set z := zmass a w with hz
  set c := coll w k with hc'
  set H : ℝ := (JSS.Multiplicity.symmetryCount w a : ℝ) ^ k
  have hH : 1 ≤ H := one_le_pow₀ (by exact_mod_cast hsym)
  have he := (small_before (pow_nonneg hz0 k) h.le hc k).add (small_rest hB.le hB' (k + 1))
  rw [add_zero] at he
  have hL : ∀ᶠ n : ℕ in atTop, 0 < 2 * H * (n.choose (k + 1) : ℝ) * c ^ n := by
    filter_upwards [eventually_gt_atTop k] with n hn
    have h0 : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hn
    positivity
  have key : ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, |T - JSS.Multiplicity.mainTerm n k (JSS.Multiplicity.symmetryCount w a)
      z c| ≤ B ^ n → |T - 2 * H * (n.choose (k + 1) : ℝ) * c ^ n| ≤
        ((n.choose k : ℝ) * (z ^ k) ^ n / (n.choose (k + 1) * c ^ n) +
          B ^ n / (n.choose (k + 1) * c ^ n)) * (2 * H * (n.choose (k + 1) : ℝ) * c ^ n) := by
    filter_upwards [eventually_gt_atTop k] with n hn T hT
    have h0 : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hn
    have e : ((n.choose k : ℝ) * (z ^ k) ^ n / (n.choose (k + 1) * c ^ n) +
          B ^ n / (n.choose (k + 1) * c ^ n)) * (2 * H * (n.choose (k + 1) : ℝ) * c ^ n) =
        H * (2 * (n.choose k : ℝ) * z ^ (k * n)) + H * (2 * B ^ n) := by
      rw [pow_mul]
      field_simp
    rw [e]
    have hm : JSS.Multiplicity.mainTerm n k (JSS.Multiplicity.symmetryCount w a) z c =
        2 * (n.choose k : ℝ) * z ^ (k * n) + 2 * H * n.choose (k + 1) * c ^ n := rfl
    rw [hm] at hT
    have h3 : 0 ≤ 2 * (n.choose k : ℝ) * z ^ (k * n) := by positivity
    have h4 : 0 < B ^ n := by positivity
    have h5 := le_mul_of_one_le_left h3 hH
    have h6 := le_mul_of_one_le_left (mul_pos two_pos h4).le hH
    rw [abs_le] at hT ⊢
    constructor <;> linarith [hT.1, hT.2]
  constructor
  · refine ratio_one hL ?_ he
    filter_upwards [hb, key] with n h1 h2
    rw [prob_tail]
    exact h2 _ h1.1
  · refine ratio_one hL ?_ he
    filter_upwards [hb, key] with n h1 h2
    rw [prob_exact]
    exact h2 _ h1.2

/-- The exponential rate, uniform laws included. -/
theorem log_rate [Nontrivial ι] (ha : Function.Injective a) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
    (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.log (prob (n := n) a w (atLeast k)) / n) atTop
      (𝓝 (Real.log (max (zmass a w ^ k) (coll w k)))) ∧
    Tendsto (fun n : ℕ => Real.log (prob (n := n) a w (exactly k)) / n) atTop
      (𝓝 (Real.log (max (zmass a w ^ k) (coll w k)))) := by
  have hM : 0 < max (zmass a w ^ k) (coll w k) := (coll_pos hw k).trans_le (le_max_right _ _)
  have h1 : Tendsto (fun n : ℕ => JSS.Exact.tail a w k n ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max (zmass a w ^ k) (coll w k))) := JSS.fixed_corank_limit a ha w hw hs k hk
  have h2 : Tendsto (fun n : ℕ => JSS.Exact.mass a w k n ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max (zmass a w ^ k) (coll w k))) := JSS.exact_corank_limit a ha w hw hs k hk
  have key {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
      (h : Tendsto (fun n : ℕ => f n ^ (n : ℝ)⁻¹) atTop (𝓝 (max (zmass a w ^ k) (coll w k)))) :
      Tendsto (fun n : ℕ => Real.log (f n) / n) atTop (𝓝 (Real.log (max (zmass a w ^ k) (coll w k)))) := by
    refine (h.log hM.ne').congr' ?_
    filter_upwards [h.eventually (lt_mem_nhds hM), eventually_gt_atTop 0] with n hn hn0
    have hf0 : 0 < f n := by
      refine lt_of_le_of_ne (hf n) fun h0 => ?_
      rw [← h0, Real.zero_rpow (by positivity)] at hn
      exact lt_irrefl _ hn
    rw [Real.log_rpow hf0, div_eq_mul_inv, mul_comm]
  constructor
  · simp only [prob_tail]
    exact key (fun n => JSS.Exact.tail_nonneg a hw k n) h1
  · simp only [prob_exact]
    refine key (fun n => ?_) h2
    rw [← prob_exact]
    exact sum_nonneg fun X _ => by split_ifs; exacts [weight_nonneg hw X, le_rfl]

end FiniteMath.LawExamples

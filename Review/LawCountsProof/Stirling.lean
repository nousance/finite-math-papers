module

public import Review.LawExtraProof.HistCount
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The local estimate for the multinomial law, by Stirling's formula. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Counts

open Finset Filter Topology
open scoped Classical Nat

variable {ι : Type} [Fintype ι]

def countW (w : ι → ℝ) (N : ℕ) (c : ι → ℕ) : ℝ :=
  ∑ f : Fin N → ι, if ∀ x, #{i | f i = x} = c x then ∏ i, w (f i) else 0

theorem countW_eq (w : ι → ℝ) {N : ℕ} {c : ι → ℕ} (hc : ∑ x, c x = N) :
    countW w N c = (N ! : ℝ) / (∏ x, ((c x)! : ℝ)) * ∏ x, w x^(c x) := by
  have h1 : countW w N c = #(FiniteMath.LawHistogram.words (Fin N) c) * ∏ x, w x^(c x) := by
    unfold countW
    rw [← sum_filter,← nsmul_eq_mul,← sum_const]
    apply sum_congr
    · ext f
      unfold FiniteMath.LawHistogram.words FiniteMath.LawHistogram.hist
      simp [funext_iff]
    · intro f hf
      have hf : ∀ x, #{i | f i = x} = c x := fun x => congrFun (mem_filter.mp hf).2 x
      rw [← prod_fiberwise (s := univ) (g := f)]
      apply prod_congr rfl
      intro x _
      rw [prod_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]),prod_const,← hf x]
  have h2 := FiniteMath.LawHistogram.card_words_fin N c
  rw [ite_eq_left hc] at h2
  have h3 : (∏ x, ((c x)! : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun x _ => by positivity
  have h4 : (#(FiniteMath.LawHistogram.words (Fin N) c) : ℝ) * ∏ x, ((c x)! : ℝ) = N ! := by
    exact_mod_cast h2
  rw [h1,← h4,mul_div_cancel_right₀ _ h3]

/-- A factorial by its Stirling quotient, in logarithmic form for the power. -/
theorem factorial_stirling {m : ℕ} (hm : m ≠ 0) :
    (m ! : ℝ) = Stirling.stirlingSeq m * (Real.sqrt (2*m) * Real.exp (m * Real.log m - m)) := by
  have h0 : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 : Real.exp (m * Real.log m - m) = (m / Real.exp 1)^m := by
    rw [Real.exp_sub,Real.exp_natCast_mul,Real.exp_log h0,div_pow,← Real.exp_natCast_mul,mul_one]
  rw [h1]
  unfold Stirling.stirlingSeq
  have h2 : Real.sqrt (2*m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : ((m:ℝ) / Real.exp 1)^m ≠ 0 := by positivity
  field_simp

/-- `(1+t) log (1+t)` to second order. -/
theorem entropy_second {t : ℝ} (ht : |t| ≤ 1/2) : |(1+t) * Real.log (1+t) - t - t^2/2| ≤ 4 * |t|^3 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 2
  rw [sum_range_succ,sum_range_one,abs_neg] at h1
  simp only [Nat.cast_zero,Nat.cast_one,zero_add,pow_one,sub_neg_eq_add] at h1
  have h0 := abs_nonneg t
  have h2 : |t|^(2+1) / (1 - |t|) ≤ 2 * |t|^3 := by
    rw [div_le_iff₀ (by linarith)]
    have h3 : 0 ≤ |t|^3 := by positivity
    have h4 : 0 ≤ |t|^3 * (1 - 2*|t|) := mul_nonneg h3 (by linarith)
    have h5 : |t|^(2+1) = |t|^3 := rfl
    rw [h5]
    linarith
  set L := Real.log (1+t)
  have h3 : |L - (t - t^2/2)| ≤ 2 * |t|^3 := by
    refine le_trans (le_of_eq ?_) (h1.trans h2)
    congr 1
    norm_num
    ring
  have e : (1+t) * L - t - t^2/2 = (1+t) * (L - (t - t^2/2)) - t^3/2 := by ring
  rw [e]
  have h4 : |1+t| ≤ 3/2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  calc _ ≤ |(1+t) * (L - (t - t^2/2))| + |t^3/2| := abs_sub _ _
    _ ≤ 3/2 * (2 * |t|^3) + |t|^3/2 := by
      rw [abs_mul,abs_div,abs_pow,abs_two]
      exact add_le_add (mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)) le_rfl
    _ ≤ _ := by have : 0 ≤ |t|^3 := by positivity
                linarith

theorem gaussian_prefix {w : ι → ℝ} (hw : ∀ x, 0 < w x) {Q : ℝ} (hQ : 0 < Q) :
    Q^(-((Fintype.card ι : ℝ) - 1)/2) * (∏ x, w x)^(-(1/2) : ℝ) =
      Real.sqrt Q * ∏ x, (Real.sqrt Q * Real.sqrt (w x))⁻¹ := by
  have h1 : Q^(-((Fintype.card ι : ℝ) - 1)/2) = Real.sqrt Q * ((Real.sqrt Q)⁻¹)^(Fintype.card ι) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hQ.le,← Real.rpow_mul_natCast hQ.le,← Real.rpow_add hQ]
    congr 1
    ring
  have h2 : (∏ x, w x)^(-(1/2) : ℝ) = ∏ x, (Real.sqrt (w x))⁻¹ := by
    rw [← Real.finsetProd_rpow _ _ (fun x _ => (hw x).le)]
    exact prod_congr rfl fun x _ => by rw [Real.sqrt_eq_rpow,← Real.rpow_neg (hw x).le]
  rw [h1,h2]
  simp_rw [mul_inv]
  rw [prod_mul_distrib,prod_const,card_univ]
  ring

/-- The mass of the counts by Stirling quotients. -/
theorem countW_stirling {w : ι → ℝ} (hw : ∀ x, 0 < w x) {N : ℕ} (hN : N ≠ 0) {c : ι → ℕ}
    (hc : ∑ x, c x = N) (h0 : ∀ x, c x ≠ 0) {t : ι → ℝ} (ht : ∀ x, 0 < 1 + t x)
    (h : ∀ x, (c x : ℝ) = N * w x * (1 + t x)) :
    countW w N c = Stirling.stirlingSeq N * Real.sqrt (2*N) *
      (∏ x, (Stirling.stirlingSeq (c x) * (Real.sqrt (2*N) * Real.sqrt (w x) * Real.sqrt (1 + t x)))⁻¹) *
        Real.exp (-∑ x, (N * w x) * ((1 + t x) * Real.log (1 + t x))) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hc' : ∑ x, (c x : ℝ) = N := by exact_mod_cast hc
  have e1 (x : ι) : ((c x)! : ℝ) = (Stirling.stirlingSeq (c x) *
      (Real.sqrt (2*N) * Real.sqrt (w x) * Real.sqrt (1 + t x))) * Real.exp (c x * Real.log (c x) - c x) := by
    rw [factorial_stirling (h0 x)]
    have : Real.sqrt (2 * c x) = Real.sqrt (2*N) * Real.sqrt (w x) * Real.sqrt (1 + t x) := by
      rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by have := hw x; positivity),h x]
      congr 1
      ring
    rw [this]
    ring
  have e2 (x : ι) : w x^(c x) = Real.exp (c x * Real.log (w x)) := by
    rw [Real.exp_natCast_mul,Real.exp_log (hw x)]
  have e3 (x : ι) : (N * w x) * ((1 + t x) * Real.log (1 + t x)) =
      c x * Real.log (c x) - c x * Real.log N - c x * Real.log (w x) := by
    have h1 : Real.log (c x) = Real.log N + Real.log (w x) + Real.log (1 + t x) := by
      rw [h x,Real.log_mul (mul_pos hN0 (hw x)).ne' (ht x).ne',Real.log_mul hN0.ne' (hw x).ne']
    have h2 : Real.log (1 + t x) = Real.log (c x) - Real.log N - Real.log (w x) := by linarith
    rw [h2,← mul_assoc,← h x]
    ring
  rw [countW_eq w hc,factorial_stirling hN]
  simp_rw [e1,e2,e3]
  rw [prod_mul_distrib,← Real.exp_sum,← Real.exp_sum,prod_inv_distrib]
  have e4 : Real.exp (-∑ x, (c x * Real.log (c x) - c x * Real.log N - c x * Real.log (w x))) =
      Real.exp (N * Real.log N - N) * (Real.exp (∑ x, (c x * Real.log (c x) - c x)))⁻¹ *
        Real.exp (∑ x, c x * Real.log (w x)) := by
    rw [← Real.exp_neg,← Real.exp_add,← Real.exp_add]
    congr 1
    simp only [sum_sub_distrib,← sum_mul,hc']
    ring
  rw [e4]
  field_simp

variable {T : Type*} {l : Filter T}

/-- The estimate along any filter for which `n` tends to infinity. -/
theorem local_tendsto {w : ι → ℝ} (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) {D R : ℝ}
    {n N : T → ℕ} {c : T → ι → ℕ} {y : T → ι → ℝ} (hn : Tendsto n l atTop)
    (hN : ∀ᶠ s in l, |(N s : ℝ) - (n s : ℝ)^2| ≤ D * n s) (hc : ∀ᶠ s in l, ∑ x, c s x = N s)
    (hy : ∀ᶠ s in l, ∀ x, (c s x : ℝ) = N s * w x + n s * y s x) (hR : ∀ᶠ s in l, ∀ x, |y s x| ≤ R) :
    Tendsto (fun s => countW w (N s) (c s) / ((2 * Real.pi * N s)^(-((Fintype.card ι : ℝ) - 1)/2) *
      (∏ x, w x)^(-(1/2) : ℝ) * Real.exp (-(∑ x, y s x^2 / w x) / 2))) l (𝓝 1) := by
  have hnR : Tendsto (fun s => (n s : ℝ)) l atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hinv : Tendsto (fun s => (n s : ℝ)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hnR
  have hn1 : ∀ᶠ s in l, 1 ≤ n s := hn.eventually_ge_atTop 1
  -- the quotient `N/n²`
  have hq : Tendsto (fun s => (N s : ℝ) * ((n s : ℝ)⁻¹)^2) l (𝓝 1) := by
    have h1 : Tendsto (fun s => (N s : ℝ) * ((n s : ℝ)⁻¹)^2 - 1) l (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun s => D * (n s : ℝ)⁻¹)
      · filter_upwards [hN,hn1] with s h1 h2
        have h0 : (0:ℝ) < n s := by exact_mod_cast h2
        have e : (N s : ℝ) * ((n s : ℝ)⁻¹)^2 - 1 = ((N s : ℝ) - (n s : ℝ)^2) * ((n s : ℝ)⁻¹)^2 := by field_simp
        rw [Real.norm_eq_abs,e,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ ((n s : ℝ)⁻¹)^2)]
        calc _ ≤ D * n s * ((n s : ℝ)⁻¹)^2 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := by field_simp
      · simpa using hinv.const_mul D
    simpa using h1.add_const 1
  have hN2 : ∀ᶠ s in l, (n s : ℝ)^2 / 2 ≤ N s := by
    filter_upwards [hq.eventually_const_le (by norm_num : (1/2:ℝ) < 1),hn1] with s h1 h2
    have h0 : (0:ℝ) < n s := by exact_mod_cast h2
    have : (N s : ℝ) = N s * ((n s : ℝ)⁻¹)^2 * (n s : ℝ)^2 := by field_simp
    rw [this]
    have : 0 < (n s : ℝ)^2 := by positivity
    nlinarith
  have hNR : Tendsto (fun s => (N s : ℝ)) l atTop := by
    apply tendsto_atTop_mono' l _ hnR
    filter_upwards [hN2,hn.eventually_ge_atTop 2] with s h1 h2
    have : (2:ℝ) ≤ n s := by exact_mod_cast h2
    nlinarith
  have hNt : Tendsto N l atTop := tendsto_natCast_atTop_iff.mp hNR
  let t (s : T) (x : ι) : ℝ := n s * y s x / (N s * w x)
  have ht : ∀ x, ∀ᶠ s in l, |t s x| ≤ 2 * |R| / w x * (n s : ℝ)⁻¹ := by
    intro x
    filter_upwards [hN2,hn1,hR] with s h1 h2 h3
    have h0 : (0:ℝ) < n s := by exact_mod_cast h2
    have hN0 : (0:ℝ) < N s := lt_of_lt_of_le (by positivity) h1
    have hwx := hw x
    simp only [t]
    rw [abs_div,abs_mul,abs_of_pos (mul_pos hN0 hwx),abs_of_pos h0,div_le_iff₀ (mul_pos hN0 hwx)]
    calc _ ≤ n s * |R| := mul_le_mul_of_nonneg_left ((h3 x).trans (le_abs_self R)) h0.le
      _ = 2 * |R| / w x * (n s : ℝ)⁻¹ * ((n s : ℝ)^2/2 * w x) := by field_simp
      _ ≤ _ := by gcongr
  have ht0 (x : ι) : Tendsto (fun s => t s x) l (𝓝 0) := by
    apply squeeze_zero_norm' (ht x)
    simpa using hinv.const_mul (2 * |R| / w x)
  have hct (x : ι) : ∀ᶠ s in l, (c s x : ℝ) = N s * w x * (1 + t s x) := by
    filter_upwards [hy,hN2,hn1] with s h1 h2 h3
    have h0 : (0:ℝ) < n s := by exact_mod_cast h3
    have hN0 : (0:ℝ) < N s := lt_of_lt_of_le (by positivity) h2
    have := hw x
    rw [h1 x]
    simp only [t]
    field_simp
  have hcR (x : ι) : Tendsto (fun s => (c s x : ℝ)) l atTop := by
    have h1 : Tendsto (fun s => (N s : ℝ) * (w x * (1 + t s x))) l atTop := by
      apply hNR.atTop_mul_pos (hw x)
      simpa using ((ht0 x).const_add 1).const_mul (w x)
    exact h1.congr' ((hct x).mono fun s hs => by dsimp only; rw [hs]; ring)
  have hcN (x : ι) : Tendsto (fun s => c s x) l atTop := tendsto_natCast_atTop_iff.mp (hcR x)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have st {m : T → ℕ} (hm : Tendsto m l atTop) :
      Tendsto (fun s => Stirling.stirlingSeq (m s) / Real.sqrt Real.pi) l (𝓝 1) := by
    have := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm).div_const (Real.sqrt Real.pi)
    rwa [div_self hpi] at this
  -- the exponent
  let G (s : T) : ℝ := -(∑ x, (N s * w x) * ((1 + t s x) * Real.log (1 + t s x))) + (∑ x, y s x^2 / w x) / 2
  have hG : Tendsto G l (𝓝 0) := by
    have hsum0 : ∀ᶠ s in l, ∑ x, y s x = 0 := by
      filter_upwards [hy,hc,hn1] with s h1 h2 h3
      have h0 : (0:ℝ) < n s := by exact_mod_cast h3
      have h4 : ∑ x, (c s x : ℝ) = N s := by exact_mod_cast h2
      simp_rw [h1] at h4
      rw [sum_add_distrib,← mul_sum,← mul_sum,hs,mul_one] at h4
      have : (n s : ℝ) * ∑ x, y s x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h0.ne'
    -- error terms
    have e1 (x : ι) : Tendsto (fun s => (N s * w x) * ((1 + t s x) * Real.log (1 + t s x) - t s x - t s x^2/2)) l
        (𝓝 0) := by
      have hb : Tendsto (fun s => (N s * ((n s : ℝ)⁻¹)^2) * (w x * 4 * (2 * |R| / w x)^3) * (n s : ℝ)⁻¹) l (𝓝 0) := by
        simpa using (hq.mul_const (w x * 4 * (2 * |R| / w x)^3)).mul hinv
      apply squeeze_zero_norm' _ hb
      have hs1 : ∀ᶠ s in l, |t s x| ≤ 1/2 := by
        have := (ht0 x).abs
        rw [abs_zero] at this
        exact this.eventually_le_const (by norm_num)
      filter_upwards [hs1,ht x] with s h1 h2
      have hw0 := hw x
      have hNn : (0:ℝ) ≤ N s := Nat.cast_nonneg _
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hNn hw0.le)]
      calc _ ≤ (N s * w x) * (4 * (2 * |R| / w x * (n s : ℝ)⁻¹)^3) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hNn hw0.le)
            refine (entropy_second h1).trans ?_
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2 3) (by norm_num)
        _ = _ := by ring
    have e2 (x : ι) : Tendsto (fun s => y s x^2 / w x / 2 - (N s * w x) * (t s x^2/2)) l (𝓝 0) := by
      have hq' : Tendsto (fun s => 1 - (N s * ((n s : ℝ)⁻¹)^2)⁻¹) l (𝓝 0) := by
        have := (hq.inv₀ one_ne_zero).const_sub 1
        simpa using this
      have hb := (hq'.abs).const_mul (R^2 / w x / 2)
      rw [abs_zero,mul_zero] at hb
      apply squeeze_zero_norm' _ hb
      filter_upwards [hN2,hn1,hR] with s h1 h2 h3
      have h0 : (0:ℝ) < n s := by exact_mod_cast h2
      have hN0 : (0:ℝ) < N s := lt_of_lt_of_le (by positivity) h1
      have hw0 := hw x
      have e : y s x^2 / w x / 2 - (N s * w x) * (t s x^2/2) =
          (y s x^2 / w x / 2) * (1 - (N s * ((n s : ℝ)⁻¹)^2)⁻¹) := by
        simp only [t]
        field_simp
      rw [Real.norm_eq_abs,e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ y s x^2 / w x / 2)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have : y s x^2 ≤ R^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h3 x) 2
      gcongr
    have e3 := (tendsto_finsetSum univ fun x _ => (e2 x).sub (e1 x))
    simp only [sub_zero,sum_const_zero] at e3
    apply e3.congr'
    filter_upwards [hsum0,hN2,hn1] with s h1 h2 h3
    have h0 : (0:ℝ) < n s := by exact_mod_cast h3
    have hN0 : (0:ℝ) < N s := lt_of_lt_of_le (by positivity) h2
    have h4 : ∑ x, (N s * w x) * t s x = 0 := by
      have : ∀ x, (N s * w x) * t s x = n s * y s x := fun x => by
        have := hw x
        simp only [t]
        field_simp
      simp_rw [this]
      rw [← mul_sum,h1,mul_zero]
    simp only [G]
    rw [sum_div]
    have h5 : ∑ x, (y s x^2 / w x / 2 - (N s * w x) * (t s x^2/2) -
        (N s * w x) * ((1 + t s x) * Real.log (1 + t s x) - t s x - t s x^2/2)) =
        ∑ x, (y s x^2 / w x / 2) - ∑ x, (N s * w x) * ((1 + t s x) * Real.log (1 + t s x)) +
          ∑ x, (N s * w x) * t s x := by
      rw [← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [h5,h4]
    ring
  -- assemble
  have hexp := (Real.continuous_exp.tendsto _).comp hG
  rw [Real.exp_zero] at hexp
  have hsqrt (x : ι) : Tendsto (fun s => (Real.sqrt (1 + t s x))⁻¹) l (𝓝 1) := by
    have h1 : Tendsto (fun s => Real.sqrt (1 + t s x)) l (𝓝 (Real.sqrt (1 + 0))) :=
      (Real.continuous_sqrt.tendsto _).comp ((ht0 x).const_add 1)
    simpa using h1.inv₀ (by simp)
  have hall := (((st hNt).mul (tendsto_finsetProd univ fun x _ => (st (hcN x)).inv₀ one_ne_zero)).mul
    (tendsto_finsetProd univ fun x _ => hsqrt x)).mul hexp
  simp only [inv_one,prod_const_one,mul_one] at hall
  apply hall.congr'
  have hpos : ∀ᶠ s in l, ∀ x, c s x ≠ 0 := eventually_all.mpr fun x =>
    (hcN x).eventually_ge_atTop 1 |>.mono fun s hs => by omega
  filter_upwards [hc,hpos,eventually_all.mpr hct,hN2,hn1] with s h1 h2 h3 h4 h5
  have h0 : (0:ℝ) < n s := by exact_mod_cast h5
  have hN0 : (0:ℝ) < N s := lt_of_lt_of_le (by positivity) h4
  have hNn : N s ≠ 0 := by
    intro h; rw [h] at hN0; simp at hN0
  have h6 (x : ι) : 0 < 1 + t s x := by
    have h7 : (0:ℝ) < c s x := by exact_mod_cast Nat.pos_of_ne_zero (h2 x)
    rw [h3 x] at h7
    exact pos_of_mul_pos_right h7 (mul_pos hN0 (hw x)).le
  have hQ : 0 < 2 * Real.pi * N s := by have := Real.pi_pos; positivity
  have hS {m : ℕ} (hm : m ≠ 0) : Stirling.stirlingSeq m ≠ 0 := by
    obtain ⟨m',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    exact (Stirling.stirlingSeq'_pos m').ne'
  rw [countW_stirling hw hNn h1 h2 h6 h3,gaussian_prefix hw hQ]
  have hsq : Real.sqrt (2 * Real.pi * N s) = Real.sqrt (2 * N s) * Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have ha : Real.sqrt (2 * N s) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hprod : ∏ x, (Stirling.stirlingSeq (c s x) *
      (Real.sqrt (2 * N s) * Real.sqrt (w x) * Real.sqrt (1 + t s x)))⁻¹ =
      (∏ x, (Stirling.stirlingSeq (c s x) / Real.sqrt Real.pi)⁻¹) * (∏ x, (Real.sqrt (1 + t s x))⁻¹) *
        ∏ x, (Real.sqrt (2 * Real.pi * N s) * Real.sqrt (w x))⁻¹ := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_congr rfl
    intro x _
    have h7 := hS (h2 x)
    have h8 : Real.sqrt (w x) ≠ 0 := (Real.sqrt_pos.mpr (hw x)).ne'
    have h9 : Real.sqrt (1 + t s x) ≠ 0 := (Real.sqrt_pos.mpr (h6 x)).ne'
    rw [hsq]
    field_simp
  rw [hprod,hsq]
  have h10 : (∏ x, (Real.sqrt (2 * N s) * Real.sqrt Real.pi * Real.sqrt (w x))⁻¹) ≠ 0 :=
    prod_ne_zero_iff.mpr fun x _ => inv_ne_zero (mul_ne_zero (mul_ne_zero ha hpi)
      (Real.sqrt_pos.mpr (hw x)).ne')
  simp only [Function.comp,G]
  rw [Real.exp_add]
  have h11 : Real.exp (-(∑ x, y s x^2 / w x) / 2) * Real.exp ((∑ x, y s x^2 / w x) / 2) = 1 := by
    rw [← Real.exp_add]
    simp [neg_div]
  set A := ∏ x, (Real.sqrt (2 * N s) * Real.sqrt Real.pi * Real.sqrt (w x))⁻¹
  set B := ∏ x, (Stirling.stirlingSeq (c s x) / Real.sqrt Real.pi)⁻¹
  set C := ∏ x, (Real.sqrt (1 + t s x))⁻¹
  set X := Real.exp (-∑ x, (N s * w x) * ((1 + t s x) * Real.log (1 + t s x)))
  have h12 := Real.exp_ne_zero (-(∑ x, y s x^2 / w x) / 2)
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hpi) h10) h12)]
  calc _ = Stirling.stirlingSeq (N s) / Real.sqrt Real.pi * B * C * X * (Real.sqrt (2 * N s) * Real.sqrt Real.pi * A) *
        (Real.exp (-(∑ x, y s x^2 / w x) / 2) * Real.exp ((∑ x, y s x^2 / w x) / 2)) := by ring
    _ = _ := by
      rw [h11,mul_one]
      field_simp

/-- The uniform form. -/
theorem local_uniform {w : ι → ℝ} (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (D R ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, |(N:ℝ) - (n:ℝ)^2| ≤ D * n → ∀ c : ι → ℕ, ∑ x, c x = N →
      ∀ y : ι → ℝ, (∀ x, (c x : ℝ) = N * w x + n * y x) → (∀ x, |y x| ≤ R) →
        |countW w N c / ((2 * Real.pi * N)^(-((Fintype.card ι : ℝ) - 1)/2) *
          (∏ x, w x)^(-(1/2) : ℝ) * Real.exp (-(∑ x, y x^2 / w x) / 2)) - 1| ≤ ε := by
  let T := ℕ × ℕ × (ι → ℕ) × (ι → ℝ)
  let P : Set T := {s | |(s.2.1:ℝ) - (s.1:ℝ)^2| ≤ D * s.1 ∧ ∑ x, s.2.2.1 x = s.2.1 ∧
    (∀ x, (s.2.2.1 x : ℝ) = s.2.1 * w x + s.1 * s.2.2.2 x) ∧ ∀ x, |s.2.2.2 x| ≤ R}
  let l : Filter T := comap Prod.fst atTop ⊓ 𝓟 P
  have hP : ∀ᶠ s in l, s ∈ P := Filter.Eventually.filter_mono inf_le_right (mem_principal_self P)
  have h := local_tendsto (l := l) hw hs (D := D) (R := R) (n := fun s => s.1) (N := fun s => s.2.1)
    (c := fun s => s.2.2.1) (y := fun s => s.2.2.2) (tendsto_comap.mono_left inf_le_left)
    (hP.mono fun s h => h.1) (hP.mono fun s h => h.2.1) (hP.mono fun s h => h.2.2.1) (hP.mono fun s h => h.2.2.2)
  have h1 := (h.sub_const 1).abs
  rw [sub_self,abs_zero] at h1
  have h2 := h1.eventually_le_const hε
  rw [eventually_inf_principal,eventually_comap,eventually_atTop] at h2
  obtain ⟨n₀,h2⟩ := h2
  exact ⟨n₀,fun n hn N h3 c h4 y h5 h6 => h2 n hn (n,N,c,y) rfl ⟨h3,h4,h5,h6⟩⟩

end JSS.Counts

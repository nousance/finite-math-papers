module

public import Review.LawExtraProof.HistCount
public import Review.LawExtraProof.HistFalling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Prescribed letter counts `n²w + nz` with bounded `z`: the change of law on `O(n)` positions, and a lower
bound for the probability of the counts under independent letters. -/

noncomputable section
namespace FiniteMath.LawHistogram
open Finset Filter
open scoped Classical Nat Topology

variable {ι : Type} [Fintype ι]

def dev (w : ι → ℝ) (n : ℕ) (N : ι → ℕ) (x : ι) : ℝ := (N x - (n : ℝ) ^ 2 * w x) / n

def Near (w : ι → ℝ) (B : ℝ) (n : ℕ) (N : ι → ℕ) : Prop :=
  ∑ x, N x = n ^ 2 ∧ ∀ x, |dev w n N x| ≤ B

/-- The exponent `(‖z‖² - ‖z - (β - s w)‖²)/2`, expanded. -/
def expo (w : ι → ℝ) (s : ℕ) (z β : ι → ℝ) : ℝ :=
  ∑ x, (β x * z x / w x - β x ^ 2 / (2 * w x)) + (s : ℝ) ^ 2 / 2

def normSq (w u : ι → ℝ) : ℝ := ∑ x, u x ^ 2 / w x

omit [Fintype ι] in
theorem count_eq {w : ι → ℝ} {n : ℕ} (hn : 0 < n) (N : ι → ℕ) (x : ι) :
    (N x : ℝ) = (n : ℝ) ^ 2 * w x + n * dev w n N x := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold dev
  field_simp
  ring

theorem sum_dev {w : ι → ℝ} (hs : ∑ x, w x = 1) {n : ℕ} {N : ι → ℕ} (hN : ∑ x, N x = n ^ 2) :
    ∑ x, dev w n N x = 0 := by
  unfold dev
  rw [← sum_div, sum_sub_distrib, ← mul_sum, hs]
  have : ∑ x, (N x : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast hN
  rw [this]
  simp

theorem expo_eq {w : ι → ℝ} (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) {s : ℕ} {z β : ι → ℝ}
    (hz : ∑ x, z x = 0) (hβ : ∑ x, β x = s) :
    expo w s z β = (normSq w z - normSq w fun x => z x - (β x - s * w x)) / 2 := by
  have h (x : ι) : z x ^ 2 / w x - (z x - (β x - s * w x)) ^ 2 / w x =
      2 * (β x * z x / w x - β x ^ 2 / (2 * w x)) - 2 * s * z x + 2 * s * β x - s ^ 2 * w x := by
    have := (hw x).ne'
    field_simp
    ring
  unfold expo normSq
  rw [← sum_sub_distrib]
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hz, hβ, hs]
  ring

/-- Sampling `sn` letters without replacement: the letter weights times a bounded factor. -/
theorem draw_estimate {w : ι → ℝ} (hw : ∀ x, 0 < w x) {B : ℝ} (hB : 0 ≤ B) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N → ∀ b : ι → ℕ, ∑ x, b x = s * n →
      ∃ e : ℝ, |e| ≤ C / n ∧
        draw N b = (∏ x, w x ^ b x) * Real.exp (expo w s (dev w n N) (fun x => b x / n) + e) := by
  choose C hC hL using fun x => log_letter (hw x) hB s
  obtain ⟨C', hC', hT⟩ := log_total s
  refine ⟨∑ x, C x + C', add_nonneg (sum_nonneg fun x _ => hC x) hC', ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ x, 2 * B / w x ≤ n :=
    eventually_all.2 fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h2 : ∀ᶠ n : ℕ in atTop, ∀ x, 4 * s / w x ≤ (n : ℝ) :=
    eventually_all.2 fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_gt_atTop 0, eventually_ge_atTop (2 * s)] with n h1 h2 hn hs
  intro N hN b hb
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbx (x : ι) : b x ≤ s * n := by
    rw [← hb]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
  have hx (x : ι) := hL x n hn (h1 x) (h2 x) (N x) (b x) (dev w n N x) (hN.2 x)
    (count_eq hn N x) (hbx x)
  obtain ⟨hT0, hT1⟩ := hT n hn hs
  have hpos (x : ι) : (0 : ℝ) < (N x).descFactorial (b x) := by exact_mod_cast (hx x).2.1
  have hT0' : (0 : ℝ) < (n ^ 2).descFactorial (s * n) := by exact_mod_cast hT0
  have hd : 0 < draw N b := by
    rw [draw, hN.1, hb]
    exact div_pos (prod_pos fun x _ => hpos x) hT0'
  have hw' : 0 < ∏ x, w x ^ b x := prod_pos fun x _ => pow_pos (hw x) _
  set E := expo w s (dev w n N) (fun x => b x / n) with hE
  refine ⟨Real.log (draw N b) - Real.log (∏ x, w x ^ b x) - E, ?_, ?_⟩
  · have hlog : Real.log (draw N b) =
        ∑ x, Real.log ((N x).descFactorial (b x)) - Real.log ((n ^ 2).descFactorial (s * n)) := by
      rw [draw, hN.1, hb, Real.log_div (prod_pos fun x _ => hpos x).ne' hT0'.ne',
        Real.log_prod fun x _ => (hpos x).ne']
    have hlw : Real.log (∏ x, w x ^ b x) = ∑ x, b x * Real.log (w x) := by
      rw [Real.log_prod fun x _ => (pow_pos (hw x) _).ne']
      simp_rw [Real.log_pow]
    have hsum : ∑ x, (b x : ℝ) = ((s * n : ℕ) : ℝ) := by exact_mod_cast hb
    have hmain : Real.log (draw N b) - Real.log (∏ x, w x ^ b x) - E =
        ∑ x, (Real.log ((N x).descFactorial (b x)) - (b x * Real.log ((n : ℝ) ^ 2 * w x) +
          ((b x : ℝ) / n * dev w n N x / w x - ((b x : ℝ) / n) ^ 2 / (2 * w x)))) -
        (Real.log ((n ^ 2).descFactorial (s * n)) -
          ((s * n : ℕ) * Real.log ((n : ℝ) ^ 2) - (s : ℝ) ^ 2 / 2)) := by
      have h3 (x : ι) : (b x : ℝ) * Real.log ((n : ℝ) ^ 2 * w x) =
          b x * Real.log ((n : ℝ) ^ 2) + b x * Real.log (w x) := by
        rw [Real.log_mul (by positivity) (hw x).ne']
        ring
      rw [hlog, hlw, hE, expo]
      simp only [h3, sum_sub_distrib, sum_add_distrib, ← sum_mul, hsum]
      ring
    rw [hmain, add_div]
    refine (abs_sub _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) hT1)
    rw [sum_div]
    exact sum_le_sum fun x _ => (hx x).2.2
  · rw [show E + (Real.log (draw N b) - Real.log (∏ x, w x ^ b x) - E) =
      Real.log (draw N b) - Real.log (∏ x, w x ^ b x) by ring, Real.exp_sub, Real.exp_log hd,
      Real.exp_log hw']
    field_simp

/-! ## The factor is bounded and Lipschitz -/

theorem abs_exp_sub_exp_le {a b K : ℝ} (ha : a ≤ K) (hb : b ≤ K) :
    |Real.exp a - Real.exp b| ≤ Real.exp K * |a - b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
  have h1 : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
    rw [mul_sub, ← Real.exp_add]
    ring_nf
  have h2 : 1 - Real.exp (b - a) ≤ a - b := by linarith [Real.add_one_le_exp (b - a)]
  rw [h1]
  calc _ ≤ Real.exp a * (a - b) := by gcongr
    _ ≤ _ := by
      have : 0 ≤ a - b := by linarith
      gcongr

def expoBound (w : ι → ℝ) (s : ℕ) (B : ℝ) : ℝ := ∑ x, (s * B / w x + s ^ 2 / (2 * w x)) + (s : ℝ) ^ 2 / 2

theorem abs_expo_le {w : ι → ℝ} (hw : ∀ x, 0 < w x) {B : ℝ} {s : ℕ} {z β : ι → ℝ}
    (hz : ∀ x, |z x| ≤ B) (hβ : ∀ x, 0 ≤ β x ∧ β x ≤ s) : |expo w s z β| ≤ expoBound w s B := by
  unfold expo expoBound
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_)
    (abs_of_nonneg (by positivity)).le)
  refine sum_le_sum fun x _ => (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_of_nonneg (hβ x).1, abs_of_pos (hw x)]
    have := (hβ x).2
    have := hz x
    have := hw x
    gcongr
  · rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [hw x]))]
    have := (hβ x).2
    have := (hβ x).1
    have := hw x
    gcongr

theorem expo_lipschitz {w : ι → ℝ} (hw : ∀ x, 0 < w x) {B : ℝ} (hB : 0 ≤ B) {s : ℕ} {z β γ : ι → ℝ}
    (hz : ∀ x, |z x| ≤ B) (hβ : ∀ x, 0 ≤ β x ∧ β x ≤ s) (hγ : ∀ x, 0 ≤ γ x ∧ γ x ≤ s) :
    |expo w s z β - expo w s z γ| ≤ (∑ x, (B + s) / w x) * ∑ x, |β x - γ x| := by
  have h (x : ι) : (β x * z x / w x - β x ^ 2 / (2 * w x)) - (γ x * z x / w x - γ x ^ 2 / (2 * w x)) =
      (β x - γ x) * ((z x - (β x + γ x) / 2) / w x) := by
    have := (hw x).ne'
    field_simp
    ring
  unfold expo
  rw [add_sub_add_right_eq_sub, ← sum_sub_distrib]
  simp_rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : |(z x - (β x + γ x) / 2) / w x| ≤ (B + s) / w x := by
    rw [abs_div, abs_of_pos (hw x)]
    have := hw x
    gcongr
    obtain ⟨h1, h2⟩ := abs_le.1 (hz x)
    rw [abs_le]
    constructor <;> linarith [(hβ x).1, (hβ x).2, (hγ x).1, (hγ x).2]
  refine h1.trans (single_le_sum (f := fun x => (B + s) / w x) (fun y _ => ?_) (mem_univ x))
  have := hw y
  positivity

/-! ## The probability of the prescribed counts -/

theorem log_factorial_upper {m : ℕ} (hm : 0 < m) :
    Real.log (m !) ≤ m * Real.log m - m + Real.log m + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : Real.log ((m + 1)! : ℕ) = Real.log (m + 1) + Real.log (m !) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : 1 ≤ (m + 1) * (Real.log (m + 1) - Real.log m) := by
      rw [← Real.log_div (by positivity) hm0.ne']
      have := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < (m + 1) / m)
      have h3 : 1 - ((m + 1 : ℝ) / m)⁻¹ = 1 / (m + 1) := by field_simp; ring
      rw [h3] at this
      calc (1 : ℝ) = (m + 1) * (1 / (m + 1)) := by field_simp
        _ ≤ _ := by gcongr
    rw [h1]
    push_cast
    nlinarith

theorem log_factorial_lower (m : ℕ) : m * Real.log m - m ≤ Real.log (m !) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow] at h'
  linarith

/-- Under independent letters of law `w`, the prescribed counts have at most polynomially small probability. -/
theorem counts_not_rare {w : ι → ℝ} (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) {B : ℝ}
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N → ∀ (α : Type) [Fintype α] [DecidableEq α],
      Fintype.card α = n ^ 2 → Real.exp (-η * n) ≤ #(words α N) * ∏ x, w x ^ N x := by
  have hlog : Tendsto (fun n : ℕ => (∑ x, B ^ 2 / w x + Fintype.card ι) * (1 / (n : ℝ)) +
      2 * Fintype.card ι * (Real.log n / n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
      have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using this
    simpa using (h1.const_mul (∑ x, B ^ 2 / w x + Fintype.card ι)).add
      (h2.const_mul (2 * Fintype.card ι : ℝ))
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ x, (B + 1) / w x ≤ n :=
    eventually_all.2 fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hlog.eventually (gt_mem_nhds hη), h1, eventually_gt_atTop 0] with n hsmall h1 hn
  intro N hN α _ _ hα
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNpos (x : ι) : 0 < N x := by
    have h2 := h1 x
    rw [div_le_iff₀ (hw x)] at h2
    have h3 := (abs_le.1 (hN.2 x)).1
    have h4 := count_eq (w := w) hn N x
    have : (0 : ℝ) < N x := by rw [h4]; nlinarith
    exact_mod_cast this
  have hNR (x : ι) : (0 : ℝ) < N x := by exact_mod_cast hNpos x
  have hcard : 0 < #(words α N) := card_words_pos (by rw [hN.1, hα])
  have hcR : (0 : ℝ) < #(words α N) := by exact_mod_cast hcard
  have hprod : 0 < ∏ x, w x ^ N x := prod_pos fun x _ => pow_pos (hw x) _
  rw [← Real.log_le_log_iff (Real.exp_pos _) (mul_pos hcR hprod), Real.log_exp,
    Real.log_mul hcR.ne' hprod.ne', Real.log_prod fun x _ => (pow_pos (hw x) _).ne']
  simp_rw [Real.log_pow]
  have hword : Real.log #(words α N) = Real.log ((n ^ 2)! : ℕ) - ∑ x, Real.log (N x)! := by
    have h := card_words (α := α) N
    rw [ite_eq_left (by rw [hN.1, hα]), hα] at h
    rw [← h]
    push_cast
    rw [Real.log_mul hcR.ne' (prod_pos fun x _ => by positivity).ne',
      Real.log_prod fun x _ => by positivity]
    ring
  have hlow := log_factorial_lower (n ^ 2)
  have hup (x : ι) := log_factorial_upper (hNpos x)
  have hsum : ∑ x, (N x : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast hN.1
  -- one letter
  have hletter (x : ι) : -(n * dev w n N x + B ^ 2 / w x) - (2 * Real.log n + 1) ≤
      N x * Real.log (w x) - Real.log (N x)! + N x * Real.log ((n : ℝ) ^ 2) - N x := by
    have hm : (0 : ℝ) < (n : ℝ) ^ 2 * w x := mul_pos (by positivity) (hw x)
    have h2 := Real.log_le_sub_one_of_pos (div_pos (hNR x) hm)
    rw [Real.log_div (hNR x).ne' hm.ne', Real.log_mul (by positivity) (hw x).ne'] at h2
    have h3 : (N x : ℝ) * ((N x : ℝ) / ((n : ℝ) ^ 2 * w x) - 1) =
        n * dev w n N x + dev w n N x ^ 2 / w x := by
      have := (hw x).ne'
      rw [count_eq (w := w) hn N x]
      field_simp
      ring
    have h4 : dev w n N x ^ 2 / w x ≤ B ^ 2 / w x := by
      have := hw x
      have h5 := hN.2 x
      rw [← sq_abs]
      gcongr
    have h6 : Real.log (N x) ≤ 2 * Real.log n := by
      have : (N x : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [← hsum]
        exact single_le_sum (f := fun x => (N x : ℝ)) (fun _ _ => by positivity) (mem_univ x)
      have := Real.log_le_log (hNR x) this
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have h7 := mul_le_mul_of_nonneg_left h2 (hNR x).le
    have := hup x
    nlinarith
  have htotal := sum_le_sum fun x (_ : x ∈ (univ : Finset ι)) => hletter x
  have hz := sum_dev hs hN.1
  simp only [sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← sum_mul, hz, hsum,
    sum_const, card_univ, nsmul_eq_mul] at htotal
  push_cast at hlow
  have hsm : (∑ x, B ^ 2 / w x + Fintype.card ι) + 2 * Fintype.card ι * Real.log n ≤ η * n := by
    have h := mul_le_mul_of_nonneg_right hsmall.le hn0.le
    refine le_trans (le_of_eq ?_) h
    field_simp
  rw [hword]
  linarith

end FiniteMath.LawHistogram

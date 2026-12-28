module

public import Review.Tikhomirov.Prob
public import Review.Tikhomirov.Statements
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Lemma 3.2: the tensorization lemma

Both assertions of Lemma 3.2 (TeX 358-374) for independent random variables
with finitely many values, in the model of `Defs.lean`.

* Assertion (2), `tensorization_two_holds`. The paper's remark (TeX 375-379)
  proposes to count the coordinates with `|ξ_i| > η` and to take a union bound
  over the sets of such coordinates. The proof here uses the same observation
  (`card_small_ge`: at least `m - ε m` coordinates have `|ξ_i| ≤ η`) followed
  by an exponential-moment (Chernoff) bound for the number of such
  coordinates, which gives the stated right-hand side `(e/ε)^{εm} τ^{m-εm}`
  directly, with real exponents and no estimate of binomial coefficients.
* Assertion (1), `tensorization_one_holds`, with `C = 4e`. The paper refers
  to Rudelson–Vershynin for the proof. The proof here is the usual one in
  discrete form: `1_{Σ ξ_k² ≤ ε² m} ≤ e^m ∏_k exp(-ξ_k²/ε²)`, independence,
  and `E exp(-ξ²/ε²) ≤ Σ_j 2^{-j} P{|ξ| ≤ (j+1) ε} ≤ 4 K ε`.
-/

namespace Tikhomirov

open Finset

noncomputable section

/-! ## Assertion (2) -/

/-- `(1 - ε) log(1 - ε) ≥ -ε` for `ε ≤ 1`. -/
theorem neg_le_one_sub_mul_log {ε : ℝ} (h1 : ε ≤ 1) : -ε ≤ (1 - ε) * Real.log (1 - ε) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simp
  · have hpos : 0 < 1 - ε := by linarith
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : (1 - ε) * (1 - (1 - ε)⁻¹) ≤ (1 - ε) * Real.log (1 - ε) :=
      mul_le_mul_of_nonneg_left h hpos.le
    have h3 : (1 - ε) * (1 - (1 - ε)⁻¹) = -ε := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne']; ring
    linarith

open Classical in
/-- The observation of TeX 376-378: if `‖y‖₂ ≤ η √(ε m)` then at most `ε m`
coordinates have `|y_k| > η`, so at least `m - ε m` have `|y_k| ≤ η`. -/
theorem card_small_ge {m : ℕ} (y : Fin m → ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε)
    (h : l2norm y ≤ η * Real.sqrt (ε * m)) :
    (m : ℝ) - ε * m ≤ ((univ.filter fun k => |y k| ≤ η).card : ℝ) := by
  have hm : (0 : ℝ) ≤ ε * m := mul_nonneg hε (Nat.cast_nonneg m)
  have hS : ∑ k, y k ^ 2 ≤ η ^ 2 * (ε * m) := by
    have h' := (Real.sqrt_le_left (mul_nonneg hη.le (Real.sqrt_nonneg _))).mp h
    rwa [mul_pow, Real.sq_sqrt hm] at h'
  set big := univ.filter fun k => ¬|y k| ≤ η with hbig
  have h1 : (big.card : ℝ) * η ^ 2 ≤ ∑ k ∈ big, y k ^ 2 := by
    have := card_nsmul_le_sum big (fun k => y k ^ 2) (η ^ 2) (fun k hk => by
      have hk' : η < |y k| := not_le.mp (mem_filter.mp hk).2
      rw [← sq_abs (y k)]
      exact pow_le_pow_left₀ hη.le hk'.le 2)
    rwa [nsmul_eq_mul] at this
  have h2 : ∑ k ∈ big, y k ^ 2 ≤ ∑ k, y k ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => sq_nonneg _
  have h3 : (big.card : ℝ) ≤ ε * m := by
    have h4 : (big.card : ℝ) * η ^ 2 ≤ (ε * m) * η ^ 2 := by linarith
    exact le_of_mul_le_mul_right h4 (pow_pos hη 2)
  have h5 : (univ.filter fun k => |y k| ≤ η).card + big.card = m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) fun k => |y k| ≤ η
    rwa [card_univ, Fintype.card_fin] at this
  have h6 : ((univ.filter fun k => |y k| ≤ η).card : ℝ) + (big.card : ℝ) = m := by
    exact_mod_cast h5
  linarith

/-- Exponential-moment bound for the number of small coordinates: for
`θ ≥ 1`, `P{‖ξ‖₂ ≤ η √(ε m)} θ^{m - ε m} ≤ (1 + (θ - 1) τ)^m`. -/
theorem tensorization_two_chernoff {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    {μ : ∀ k, α k → ℝ} (hμ : ∀ k, IsLaw (μ k)) (ξ : ∀ k, α k → ℝ) {η τ θ ε : ℝ}
    (hη : 0 < η) (hθ : 1 ≤ θ) (hε : 0 ≤ ε)
    (h : ∀ k, prob (μ k) (fun a => |ξ k a| ≤ η) ≤ τ) :
    prob (piW μ) (fun ω => l2norm (fun k => ξ k (ω k)) ≤ η * Real.sqrt (ε * m))
        * θ ^ ((m : ℝ) - ε * m)
      ≤ (1 + (θ - 1) * τ) ^ m := by
  classical
  have hθ0 : 0 ≤ θ - 1 := by linarith
  let g : ∀ k, α k → ℝ := fun k a => 1 + (θ - 1) * ind (|ξ k a| ≤ η)
  have hg0 : ∀ k a, 0 ≤ g k a := fun k a =>
    add_nonneg zero_le_one (mul_nonneg hθ0 (ind_nonneg _))
  have hg : ∀ k a, g k a = if |ξ k a| ≤ η then θ else 1 := by
    intro k a
    by_cases hka : |ξ k a| ≤ η
    · simp [g, ind, hka]
    · simp [g, ind, hka]
  have hpt : ∀ ω : ∀ k, α k,
      ind (l2norm (fun k => ξ k (ω k)) ≤ η * Real.sqrt (ε * m)) * θ ^ ((m : ℝ) - ε * m)
        ≤ ∏ k, g k (ω k) := by
    intro ω
    by_cases hE : l2norm (fun k => ξ k (ω k)) ≤ η * Real.sqrt (ε * m)
    · rw [ind_of hE, one_mul]
      have hc := card_small_ge (fun k => ξ k (ω k)) hη hε hE
      have hprod : ∏ k, g k (ω k) = θ ^ (univ.filter fun k => |ξ k (ω k)| ≤ η).card := by
        simp_rw [hg]
        rw [prod_ite, prod_const, prod_const_one, mul_one]
      rw [hprod, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hθ hc
    · rw [ind_of_not hE, zero_mul]
      exact prod_nonneg fun k _ => hg0 k _
  have hsum : ∀ k, ∑ a, μ k a * g k a ≤ 1 + (θ - 1) * τ := by
    intro k
    have h1 : ∑ a, μ k a * g k a
        = (∑ a, μ k a) + (θ - 1) * prob (μ k) (fun a => |ξ k a| ≤ η) := by
      unfold prob
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by simp only [g]; ring
    rw [h1, (hμ k).sum_one]
    have := mul_le_mul_of_nonneg_left (h k) hθ0
    linarith
  calc prob (piW μ) (fun ω => l2norm (fun k => ξ k (ω k)) ≤ η * Real.sqrt (ε * m))
        * θ ^ ((m : ℝ) - ε * m)
      = ∑ ω : ∀ k, α k, piW μ ω *
          (ind (l2norm (fun k => ξ k (ω k)) ≤ η * Real.sqrt (ε * m))
            * θ ^ ((m : ℝ) - ε * m)) := by
        unfold prob
        rw [sum_mul]
        exact sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ ω : ∀ k, α k, piW μ ω * ∏ k, g k (ω k) :=
        sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hpt ω) (piW_nonneg (fun k => (hμ k).nonneg) ω)
    _ = ∏ k, ∑ a, μ k a * g k a := sum_piW_mul_prod μ g
    _ ≤ ∏ _k : Fin m, (1 + (θ - 1) * τ) :=
        prod_le_prod₀
          (fun k _ => sum_nonneg fun a _ => mul_nonneg ((hμ k).nonneg a) (hg0 k a))
          (fun k _ => hsum k)
    _ = (1 + (θ - 1) * τ) ^ m := by rw [prod_const, card_univ, Fintype.card_fin]

/-- **Lemma 3.2 (2)** (TeX 368-372) is proved. -/
theorem tensorization_two_holds : Statements.tensorizationTwo := by
  intro m α _ μ hμ ξ η τ hη hτ h ε hε0 hε1
  have hlaw : IsLaw (piW μ) := IsLaw.pi hμ
  have hP1 := hlaw.prob_le_one
    (fun ω => l2norm (fun k => ξ k (ω k)) ≤ η * Real.sqrt (ε * m))
  have he : 0 < Real.exp 1 / ε := div_pos (Real.exp_pos 1) hε0
  have hR : (Real.exp 1 / ε) ^ (ε * m) * τ ^ ((m : ℝ) - ε * m)
      = Real.exp (ε * m * (1 - Real.log ε) + ((m : ℝ) - ε * m) * Real.log τ) := by
    rw [Real.rpow_def_of_pos he, Real.rpow_def_of_pos hτ, ← Real.exp_add,
      Real.log_div (Real.exp_pos 1).ne' hε0.ne', Real.log_exp]
    congr 1
    ring
  rw [hR]
  have hK := neg_le_one_sub_mul_log hε1
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  by_cases hcase : 1 - ε < ε * τ
  · -- the right-hand side is at least one
    refine hP1.trans (Real.one_le_exp ?_)
    have h1 : (1 - ε) * (Real.log (1 - ε) - Real.log ε) ≤ (1 - ε) * Real.log τ := by
      rcases eq_or_lt_of_le hε1 with rfl | hlt
      · simp
      · have hpos : 0 < 1 - ε := by linarith
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        rw [← Real.log_div hpos.ne' hε0.ne']
        refine Real.log_le_log (div_pos hpos hε0) ?_
        rw [div_le_iff₀ hε0]
        linarith
    have h2 : 0 ≤ ε * (1 - Real.log ε) + (1 - ε) * Real.log τ := by linarith
    have h3 : ε * m * (1 - Real.log ε) + ((m : ℝ) - ε * m) * Real.log τ
        = m * (ε * (1 - Real.log ε) + (1 - ε) * Real.log τ) := by ring
    rw [h3]
    exact mul_nonneg hm h2
  · -- Chernoff with `θ = (1 - ε) / (ε τ) ≥ 1`
    rw [not_lt] at hcase
    have hετ : 0 < ε * τ := mul_pos hε0 hτ
    have hlt : 0 < 1 - ε := by linarith
    have hθ : 1 ≤ (1 - ε) / (ε * τ) := by
      rw [le_div_iff₀ hετ]; linarith
    have hθpos : 0 < (1 - ε) / (ε * τ) := by linarith
    have hch := tensorization_two_chernoff hμ ξ hη hθ hε0.le h
    have h3 : 1 + ((1 - ε) / (ε * τ) - 1) * τ ≤ 1 / ε := by
      have e1 : (1 - ε) / (ε * τ) * τ = (1 - ε) / ε := by field_simp
      have e2 : 1 / ε = 1 + (1 - ε) / ε := by field_simp; ring
      rw [e2, sub_mul, e1]
      linarith
    have h30 : 0 ≤ 1 + ((1 - ε) / (ε * τ) - 1) * τ :=
      add_nonneg zero_le_one (mul_nonneg (by linarith) hτ.le)
    have h4 := hch.trans (pow_le_pow_left₀ h30 h3 m)
    have h5 : (1 / ε) ^ m = Real.exp (-(m * Real.log ε)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (one_div_pos.mpr hε0), one_div,
        Real.log_inv]
      congr 1
      ring
    have h6 : ((1 - ε) / (ε * τ)) ^ ((m : ℝ) - ε * m)
        = Real.exp (Real.log ((1 - ε) / (ε * τ)) * ((m : ℝ) - ε * m)) :=
      Real.rpow_def_of_pos hθpos _
    have hlogθ : Real.log ((1 - ε) / (ε * τ))
        = Real.log (1 - ε) - Real.log ε - Real.log τ := by
      rw [Real.log_div hlt.ne' hετ.ne', Real.log_mul hε0.ne' hτ.ne']
      ring
    have h7 : prob (piW μ) (fun ω => l2norm (fun k => ξ k (ω k)) ≤ η * Real.sqrt (ε * m))
        ≤ Real.exp (-(m * Real.log ε)
            - Real.log ((1 - ε) / (ε * τ)) * ((m : ℝ) - ε * m)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), ← h5, ← h6]
      exact h4
    refine h7.trans (Real.exp_le_exp.mpr ?_)
    rw [hlogθ]
    have h8 : 0 ≤ (m : ℝ) * (ε + (1 - ε) * Real.log (1 - ε)) :=
      mul_nonneg hm (by linarith)
    linarith

/-! ## Assertion (1) -/

theorem sum_succ_mul_half_pow (J : ℕ) :
    ∑ j ∈ range J, ((j : ℝ) + 1) * (1 / 2) ^ j = 4 - (2 * J + 4) * (1 / 2) ^ J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    ring

theorem exp_neg_sq_le_half_pow (j : ℕ) : Real.exp (-((j : ℝ) ^ 2)) ≤ (1 / 2) ^ j := by
  have h1 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
    have := Nat.le_self_pow two_ne_zero j
    exact_mod_cast this
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    have h := Real.add_one_le_exp 1
    exact inv_anti₀ (by norm_num) (by linarith)
  calc Real.exp (-((j : ℝ) ^ 2)) ≤ Real.exp ((j : ℝ) * (-1)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-1) ^ j := Real.exp_natCast_mul _ _
    _ ≤ (1 / 2) ^ j := pow_le_pow_left₀ (Real.exp_pos _).le h2 j

/-- One variable: if `P{|ξ| ≤ ε'} ≤ K ε'` for all `ε' ≥ ε₀` then
`E exp(-(ξ/ε)²) ≤ 4 K ε` for `ε ≥ ε₀`. -/
theorem expect_exp_neg_sq_le {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsLaw μ) (ξ : α → ℝ)
    {ε₀ K ε : ℝ} (hε₀ : 0 < ε₀) (hK : 0 < K)
    (h : ∀ ε' : ℝ, ε₀ ≤ ε' → prob μ (fun a => |ξ a| ≤ ε') ≤ K * ε') (hε : ε₀ ≤ ε) :
    ∑ a, μ a * Real.exp (-(ξ a / ε) ^ 2) ≤ 4 * K * ε := by
  have hεpos : 0 < ε := lt_of_lt_of_le hε₀ hε
  let jj : α → ℕ := fun a => ⌊|ξ a| / ε⌋₊
  let J : ℕ := (univ.sup jj) + 1
  have hJ : ∀ a, jj a ∈ range J := fun a =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := jj) (mem_univ a)))
  have hpt : ∀ a, Real.exp (-(ξ a / ε) ^ 2)
      ≤ ∑ j ∈ range J, (1 / 2 : ℝ) ^ j * ind (|ξ a| ≤ ((j : ℝ) + 1) * ε) := by
    intro a
    have hq : 0 ≤ |ξ a| / ε := div_nonneg (abs_nonneg _) hεpos.le
    have hfl : (jj a : ℝ) ≤ |ξ a| / ε := Nat.floor_le hq
    have hlt : |ξ a| / ε < (jj a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hin : |ξ a| ≤ ((jj a : ℝ) + 1) * ε := ((div_lt_iff₀ hεpos).mp hlt).le
    have hsq : (jj a : ℝ) ^ 2 ≤ (ξ a / ε) ^ 2 := by
      rw [← sq_abs (ξ a / ε), abs_div, abs_of_pos hεpos]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
    calc Real.exp (-(ξ a / ε) ^ 2) ≤ Real.exp (-((jj a : ℝ) ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ (1 / 2 : ℝ) ^ jj a := exp_neg_sq_le_half_pow _
      _ = (1 / 2 : ℝ) ^ jj a * ind (|ξ a| ≤ ((jj a : ℝ) + 1) * ε) := by
          rw [ind_of hin, mul_one]
      _ ≤ ∑ j ∈ range J, (1 / 2 : ℝ) ^ j * ind (|ξ a| ≤ ((j : ℝ) + 1) * ε) :=
          single_le_sum (f := fun j : ℕ => (1 / 2 : ℝ) ^ j * ind (|ξ a| ≤ ((j : ℝ) + 1) * ε))
            (fun j _ => mul_nonneg (by positivity) (ind_nonneg _)) (hJ a)
  calc ∑ a, μ a * Real.exp (-(ξ a / ε) ^ 2)
      ≤ ∑ a, μ a * ∑ j ∈ range J, (1 / 2 : ℝ) ^ j * ind (|ξ a| ≤ ((j : ℝ) + 1) * ε) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hμ.nonneg a)
    _ = ∑ j ∈ range J, (1 / 2 : ℝ) ^ j * prob μ (fun a => |ξ a| ≤ ((j : ℝ) + 1) * ε) := by
        unfold prob
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
    _ ≤ ∑ j ∈ range J, (1 / 2 : ℝ) ^ j * (K * (((j : ℝ) + 1) * ε)) := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _ ?_) (by positivity)
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
    _ = K * ε * ∑ j ∈ range J, ((j : ℝ) + 1) * (1 / 2) ^ j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ K * ε * 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK.le hεpos.le)
        rw [sum_succ_mul_half_pow]
        have : (0 : ℝ) ≤ (2 * J + 4) * (1 / 2) ^ J := by positivity
        linarith
    _ = 4 * K * ε := by ring

/-- **Lemma 3.2 (1)** (TeX 362-366) is proved, with `C = 4e`. -/
theorem tensorization_one_holds : Statements.tensorizationOne := by
  refine ⟨4 * Real.exp 1, by positivity, ?_⟩
  intro m α _ μ hμ ξ ε₀ K hε₀ hK h ε hε
  have hεpos : 0 < ε := lt_of_lt_of_le hε₀ hε
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpt : ∀ ω : ∀ k, α k,
      ind (l2norm (fun k => ξ k (ω k)) ≤ ε * Real.sqrt m)
        ≤ Real.exp m * ∏ k, Real.exp (-(ξ k (ω k) / ε) ^ 2) := by
    intro ω
    refine ind_le_of_imp (by positivity) fun hE => ?_
    have hS : ∑ k, ξ k (ω k) ^ 2 ≤ ε ^ 2 * m := by
      have h' := (Real.sqrt_le_left (mul_nonneg hεpos.le (Real.sqrt_nonneg _))).mp hE
      rwa [mul_pow, Real.sq_sqrt hm] at h'
    rw [← Real.exp_sum, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have h1 : ∑ k, -(ξ k (ω k) / ε) ^ 2 = -((∑ k, ξ k (ω k) ^ 2) / ε ^ 2) := by
      rw [div_eq_mul_inv, sum_mul, ← sum_neg_distrib]
      exact sum_congr rfl fun k _ => by rw [div_pow, div_eq_mul_inv]
    rw [h1]
    have h2 : (∑ k, ξ k (ω k) ^ 2) / ε ^ 2 ≤ m := by
      rw [div_le_iff₀ (pow_pos hεpos 2)]
      linarith
    linarith
  have hexp : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
    rw [← Real.rpow_natCast, Real.exp_one_rpow]
  calc prob (piW μ) (fun ω => l2norm (fun k => ξ k (ω k)) ≤ ε * Real.sqrt m)
      ≤ ∑ ω : ∀ k, α k, piW μ ω * (Real.exp m * ∏ k, Real.exp (-(ξ k (ω k) / ε) ^ 2)) :=
        prob_le_expect (piW_nonneg fun k => (hμ k).nonneg) hpt
    _ = Real.exp m * ∑ ω : ∀ k, α k, piW μ ω * ∏ k, Real.exp (-(ξ k (ω k) / ε) ^ 2) := by
        rw [mul_sum]
        exact sum_congr rfl fun ω _ => by ring
    _ = Real.exp m * ∏ k, ∑ a, μ k a * Real.exp (-(ξ k a / ε) ^ 2) := by
        rw [sum_piW_mul_prod μ fun k a => Real.exp (-(ξ k a / ε) ^ 2)]
    _ ≤ Real.exp m * ∏ _k : Fin m, (4 * K * ε) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact prod_le_prod₀
          (fun k _ => sum_nonneg fun a _ => mul_nonneg ((hμ k).nonneg a) (Real.exp_pos _).le)
          (fun k _ => expect_exp_neg_sq_le (hμ k) (ξ k) hε₀ hK (fun ε' hε' => h ε' hε' k) hε)
    _ = (4 * Real.exp 1 * K * ε) ^ m := by
        rw [prod_const, card_univ, Fintype.card_fin, hexp, ← mul_pow]
        congr 1
        ring

/-- **Lemma 3.2** (TeX 358-374) is proved. -/
theorem tensorization_holds : Statements.tensorization :=
  ⟨tensorization_one_holds, tensorization_two_holds⟩

end

end Tikhomirov

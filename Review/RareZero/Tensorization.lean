module

public import Review.Tikhomirov.TheoremA.Level
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Explicit tensorization at the corrected rare-zero radius

The inherited net estimate is now stated at radius `τ`, rather than `2τ`.
We prove the `3e` finite-law tensorization constant and its rectangular
specialization directly, so the factor `6e` in the corrected paper is
checked without an opaque constant or a distribution-specific assumption.
The proof sharpens the elementary geometric-series argument already used
in `Review.Tikhomirov.Tensorization`.
-/

namespace FiniteMath.RareZero

open Finset Tikhomirov

noncomputable section

theorem sum_succ_mul_two_fifths_pow (J : ℕ) :
    ∑ j ∈ range J, ((j : ℝ) + 1) * (2 / 5) ^ j = 25 / 9 - (5 / 3 * J + 25 / 9) * (2 / 5) ^ J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    ring

theorem exp_neg_sq_le_two_fifths_pow (j : ℕ) : Real.exp (-((j : ℝ) ^ 2)) ≤ (2 / 5) ^ j := by
  have h1 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
    have := Nat.le_self_pow two_ne_zero j
    exact_mod_cast this
  have h2 : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg]
    have h : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (Real.exp 1)⁻¹ ≤ (5 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 / 5 := by norm_num
  calc Real.exp (-((j : ℝ) ^ 2)) ≤ Real.exp ((j : ℝ) * (-1)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-1) ^ j := Real.exp_natCast_mul _ _
    _ ≤ (2 / 5) ^ j := pow_le_pow_left₀ (Real.exp_pos _).le h2 j

/-- One variable: if `P{|ξ| ≤ ε'} ≤ K ε'` for all `ε' ≥ ε₀` then
`E exp(-(ξ/ε)²) ≤ 3 K ε` for `ε ≥ ε₀`. -/
theorem expect_exp_neg_sq_le {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsLaw μ) (ξ : α → ℝ)
    {ε₀ K ε : ℝ} (hε₀ : 0 < ε₀) (hK : 0 < K)
    (h : ∀ ε' : ℝ, ε₀ ≤ ε' → prob μ (fun a => |ξ a| ≤ ε') ≤ K * ε') (hε : ε₀ ≤ ε) :
    ∑ a, μ a * Real.exp (-(ξ a / ε) ^ 2) ≤ 3 * K * ε := by
  have hεpos : 0 < ε := lt_of_lt_of_le hε₀ hε
  let jj : α → ℕ := fun a => ⌊|ξ a| / ε⌋₊
  let J : ℕ := (univ.sup jj) + 1
  have hJ : ∀ a, jj a ∈ range J := fun a =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := jj) (mem_univ a)))
  have hpt : ∀ a, Real.exp (-(ξ a / ε) ^ 2)
      ≤ ∑ j ∈ range J, (2 / 5 : ℝ) ^ j * ind (|ξ a| ≤ ((j : ℝ) + 1) * ε) := by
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
      _ ≤ (2 / 5 : ℝ) ^ jj a := exp_neg_sq_le_two_fifths_pow _
      _ = (2 / 5 : ℝ) ^ jj a * ind (|ξ a| ≤ ((jj a : ℝ) + 1) * ε) := by
          rw [ind_of hin, mul_one]
      _ ≤ ∑ j ∈ range J, (2 / 5 : ℝ) ^ j * ind (|ξ a| ≤ ((j : ℝ) + 1) * ε) :=
          single_le_sum (f := fun j : ℕ => (2 / 5 : ℝ) ^ j * ind (|ξ a| ≤ ((j : ℝ) + 1) * ε))
            (fun j _ => mul_nonneg (by positivity) (ind_nonneg _)) (hJ a)
  calc ∑ a, μ a * Real.exp (-(ξ a / ε) ^ 2)
      ≤ ∑ a, μ a * ∑ j ∈ range J, (2 / 5 : ℝ) ^ j * ind (|ξ a| ≤ ((j : ℝ) + 1) * ε) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hμ.nonneg a)
    _ = ∑ j ∈ range J, (2 / 5 : ℝ) ^ j * prob μ (fun a => |ξ a| ≤ ((j : ℝ) + 1) * ε) := by
        unfold prob
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
    _ ≤ ∑ j ∈ range J, (2 / 5 : ℝ) ^ j * (K * (((j : ℝ) + 1) * ε)) := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _ ?_) (by positivity)
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
    _ = K * ε * ∑ j ∈ range J, ((j : ℝ) + 1) * (2 / 5) ^ j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ K * ε * 3 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK.le hεpos.le)
        rw [sum_succ_mul_two_fifths_pow]
        have : (0 : ℝ) ≤ (5 / 3 * J + 25 / 9) * (2 / 5) ^ J := by positivity
        linarith
    _ = 3 * K * ε := by ring

/-- Tensorization with the explicit constant `3e`, for arbitrary finite laws. -/
theorem tensorization_three_exp : TheoremA.TensWith (3 * Real.exp 1) := by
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
    _ ≤ Real.exp m * ∏ _k : Fin m, (3 * K * ε) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact prod_le_prod₀
          (fun k _ => sum_nonneg fun a _ => mul_nonneg ((hμ k).nonneg a) (Real.exp_pos _).le)
          (fun k _ => expect_exp_neg_sq_le (hμ k) (ξ k) hε₀ hK (fun ε' hε' => h ε' hε' k) hε)
    _ = (3 * Real.exp 1 * K * ε) ^ m := by
        rw [prod_const, card_univ, Fintype.card_fin, hexp, ← mul_pow]
        congr 1
        ring


/-- Independent rows with a linear small-ball bound at radii at least `√n`.
The norm threshold is `B n`, and `n ≤ 4m` is the only aspect-ratio condition. -/
theorem row_tensorization {m n : ℕ} {Ω : Type} [Fintype Ω]
    {μ : Ω → ℝ} (hμ : IsLaw μ) (ξ : Ω → ℝ) {B κ : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ 4 * m) (hB : 1 ≤ B) (hκ : 0 < κ)
    (hsmall : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob μ (fun a => |ξ a| ≤ t) ≤ κ * t) :
    prob (piW (fun _ : Fin m => μ))
      (fun ω => l2norm (fun i => ξ (ω i)) ≤ B * n)
      ≤ (6 * Real.exp 1 * B * κ * Real.sqrt n) ^ m := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hB0 : 0 ≤ B := by linarith
  have hε : Real.sqrt (n : ℝ) ≤ 2 * B * Real.sqrt n := by
    nlinarith [hs.le]
  have ht := tensorization_three_exp m (fun _ => Ω) (fun _ => μ)
    (fun _ => hμ) (fun _ => ξ) (Real.sqrt n) κ hs hκ
    (fun t h i => hsmall t h) (2 * B * Real.sqrt n) hε
  have hroot : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt m := by
    have hcast : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hnm
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt hcast
      _ = 2 * Real.sqrt m := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
  have hbound : B * (n : ℝ) ≤ 2 * B * Real.sqrt n * Real.sqrt m := by
    calc B * (n : ℝ) = B * (Real.sqrt n * Real.sqrt n) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ ≤ B * (Real.sqrt n * (2 * Real.sqrt m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hs.le) hB0
      _ = 2 * B * Real.sqrt n * Real.sqrt m := by ring
  have hm : prob (piW (fun _ : Fin m => μ))
      (fun ω => l2norm (fun i => ξ (ω i)) ≤ B * n) ≤
      prob (piW (fun _ : Fin m => μ))
      (fun ω => l2norm (fun i => ξ (ω i)) ≤ 2 * B * Real.sqrt n * Real.sqrt m) :=
    prob_mono (IsLaw.pi (fun _ : Fin m => hμ)).nonneg (fun ω hω => hω.trans hbound)
  have hc : 3 * Real.exp 1 * κ * (2 * B * Real.sqrt (n : ℝ)) =
      6 * Real.exp 1 * B * κ * Real.sqrt n := by ring
  rw [hc] at ht
  exact hm.trans ht

/-- The corrected Step 5 constant: the one-row bound is at radius `t`,
so `C₂ = max 1 (6e B Cb L)` suffices, uniformly over the coefficient law. -/
theorem rounded_net_tensorization {m n : ℕ} {Ω : Type} [Fintype Ω]
    {μ : Ω → ℝ} (hμ : IsLaw μ) (ξ : Ω → ℝ) {B Cb L T : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ 4 * m) (hB : 1 ≤ B)
    (hCb : 0 < Cb) (hL : 0 < L) (hT : 0 < T)
    (hsmall : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob μ (fun a => |ξ a| ≤ t) ≤ Cb * L * T * t / Real.sqrt n) :
    prob (piW (fun _ : Fin m => μ))
      (fun ω => l2norm (fun i => ξ (ω i)) ≤ B * n)
      ≤ (max 1 (6 * Real.exp 1 * B * Cb * L) * T) ^ m := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsmall' : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob μ (fun a => |ξ a| ≤ t) ≤ (Cb * L * T / Real.sqrt n) * t := by
    intro t ht
    convert hsmall t ht using 1; ring
  have ht := row_tensorization hμ ξ hn hnm hB
    (div_pos (mul_pos (mul_pos hCb hL) hT) hs) hsmall'
  have he : 6 * Real.exp 1 * B * (Cb * L * T / Real.sqrt (n : ℝ)) * Real.sqrt n =
      (6 * Real.exp 1 * B * Cb * L) * T := by field_simp
  rw [he] at ht
  refine ht.trans (pow_le_pow_left₀ (by positivity) ?_ m)
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hT.le

end

end FiniteMath.RareZero

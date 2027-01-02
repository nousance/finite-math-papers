module

public import Review.BallsTypicalProof.Phase
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # The product of the character sums against its Gaussian -/

noncomputable section
namespace BallsTypical
open Finset BallsFill
open scoped Classical

lemma prod_first {κ : Type} (T : Finset κ) (w : κ → ℂ) : ‖∏ j ∈ T, (1 + w j) - 1‖ ≤ Real.exp (∑ j ∈ T, ‖w j‖) - 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [prod_insert ha, sum_insert ha]
    set P := ∏ j ∈ T, (1 + w j)
    set R := ∑ j ∈ T, ‖w j‖
    have h1 : ‖P‖ ≤ Real.exp R := by
      have := norm_add_le (P - 1) 1
      rw [sub_add_cancel, norm_one] at this; linarith
    have e : (1 + w a) * P - 1 = (P - 1) + w a * P := by ring
    rw [e]
    have h2 : ‖w a * P‖ ≤ ‖w a‖ * Real.exp R := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add ih h2).trans ?_)
    rw [Real.exp_add]
    have h3 := Real.add_one_le_exp ‖w a‖
    have h4 := Real.exp_pos R
    nlinarith

lemma prod_second {κ : Type} (T : Finset κ) (w : κ → ℂ) :
    ‖∏ j ∈ T, (1 + w j) - 1 - ∑ j ∈ T, w j‖ ≤ Real.exp (∑ j ∈ T, ‖w j‖) - 1 - ∑ j ∈ T, ‖w j‖ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    set P := ∏ j ∈ T, (1 + w j)
    set S := ∑ j ∈ T, w j
    set R := ∑ j ∈ T, ‖w j‖
    have h1 : ‖P - 1‖ ≤ Real.exp R - 1 := prod_first T w
    have e : (1 + w a) * P - 1 - (w a + S) = (P - 1 - S) + w a * (P - 1) := by ring
    rw [e]
    have h2 : ‖w a * (P - 1)‖ ≤ ‖w a‖ * (Real.exp R - 1) := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add ih h2).trans ?_)
    rw [Real.exp_add]
    have h3 := Real.add_one_le_exp ‖w a‖
    have h4 := Real.exp_pos R
    nlinarith

lemma poly_exp {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u → (u ^ 2 + u ^ 3) * Real.exp (-(c * u)) ≤ K * Real.exp (-(c / 2 * u)) := by
  refine ⟨2 / (c / 2) ^ 2 + 6 / (c / 2) ^ 3, by positivity, fun u hu => ?_⟩
  have a := Real.pow_div_factorial_le_exp (x := c / 2 * u) (by positivity) 2
  have b := Real.pow_div_factorial_le_exp (x := c / 2 * u) (by positivity) 3
  have e : Real.exp (-(c * u)) = Real.exp (-(c / 2 * u)) * Real.exp (-(c / 2 * u)) := by rw [← Real.exp_add]; congr 1; ring
  have f : Real.exp (c / 2 * u) * Real.exp (-(c / 2 * u)) = 1 := by rw [← Real.exp_add]; simp
  have g : u ^ 2 + u ^ 3 ≤ (2 / (c / 2) ^ 2 + 6 / (c / 2) ^ 3) * Real.exp (c / 2 * u) := by
    rw [add_mul]
    refine add_le_add ?_ ?_
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at a
      norm_num [Nat.factorial] at a ⊢; nlinarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at b
      norm_num [Nat.factorial] at b ⊢; nlinarith
  have p := Real.exp_pos (-(c / 2 * u))
  calc _ ≤ (2 / (c / 2) ^ 2 + 6 / (c / 2) ^ 3) * Real.exp (c / 2 * u) * Real.exp (-(c * u)) := mul_le_mul_of_nonneg_right g (Real.exp_pos _).le
    _ = (2 / (c / 2) ^ 2 + 6 / (c / 2) ^ 3) * (Real.exp (c / 2 * u) * Real.exp (-(c / 2 * u))) * Real.exp (-(c / 2 * u)) := by rw [e]; ring
    _ = _ := by rw [f]; ring

variable {H : Type} [Fintype H]

lemma vari_bounds (h2 : 2 ≤ Fintype.card H) {t : ℕ} (ht : t ≤ Fintype.card H) : 0 ≤ vari (Fintype.card H) t ∧ vari (Fintype.card H) t ≤ 1 := by
  have a : (2 : ℝ) ≤ Fintype.card H := by exact_mod_cast h2
  have b : (t : ℝ) ≤ Fintype.card H := by exact_mod_cast ht
  have c : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  unfold vari
  constructor
  · apply div_nonneg <;> apply mul_nonneg <;> linarith
  · rw [div_le_one (by nlinarith)]
    rcases Nat.eq_zero_or_pos t with q | q
    · subst q; simp; nlinarith
    · have : (1 : ℝ) ≤ t := by exact_mod_cast q
      nlinarith

/-- The quadratic form lies between s/h and s, when one coordinate vanishes. -/
lemma quad_bounds {i0 : H} {z : H → ℝ} (h0 : z i0 = 0) : (∑ i, z i ^ 2) / Fintype.card H ≤ quad z ∧ quad z ≤ ∑ i, z i ^ 2 := by
  have hpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i0⟩
  have cs := sq_sum_le_card_mul_sum_sq (s := univ.erase i0) (f := z)
  have e1 := add_sum_erase univ z (mem_univ i0)
  have e2 := add_sum_erase univ (fun i => z i ^ 2) (mem_univ i0)
  simp only [h0] at e1 e2
  rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i0⟩), Nat.cast_one] at cs
  have e1 : ∑ i ∈ univ.erase i0, z i = ∑ i, z i := by linarith
  have e2 : ∑ i ∈ univ.erase i0, z i ^ 2 = ∑ i, z i ^ 2 := by linarith
  rw [e1, e2] at cs
  unfold quad
  constructor
  · rw [← sub_nonneg]
    have : ∑ i, z i ^ 2 - (∑ i, z i) ^ 2 / Fintype.card H - (∑ i, z i ^ 2) / Fintype.card H =
        ((Fintype.card H - 1) * (∑ i, z i ^ 2) - (∑ i, z i) ^ 2) / Fintype.card H := by field_simp; ring
    rw [this]; exact div_nonneg (by linarith) hpos.le
  · have : 0 ≤ (∑ i, z i) ^ 2 / Fintype.card H := by positivity
    linarith

/-- One factor over its Gaussian. -/
lemma factor (h2 : 2 ≤ Fintype.card H) {t : ℕ} (ht : t ≤ Fintype.card H) {z : H → ℝ} {i0 : H} (h0 : z i0 = 0) {s : ℝ} (s0 : 0 ≤ s) (hq : ∑ i, z i ^ 2 = s ^ 2)
    (hs : Fintype.card H * s ≤ 1) :
    ‖psi t z * Real.exp (vari (Fintype.card H) t * quad z / 2) - 1‖ ≤ 6 * (Fintype.card H * s) ^ 3 ∧
      |(psi t z * Real.exp (vari (Fintype.card H) t * quad z / 2) - 1).re| ≤ 4 * (Fintype.card H * s) ^ 4 := by
  have hz : ∀ i, |z i| ≤ s := fun i => by
    rw [← Real.sqrt_sq s0, ← hq]; exact Real.abs_le_sqrt (single_le_sum (f := fun i => z i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
  obtain ⟨a, b⟩ := psi_near h2 ht hz hs
  obtain ⟨v0, v1⟩ := vari_bounds h2 ht
  obtain ⟨q0, q1⟩ := quad_bounds h0
  have hh : (2 : ℝ) ≤ Fintype.card H := by exact_mod_cast h2
  set r : ℝ := Fintype.card H * s with hr
  have r0 : 0 ≤ r := by positivity
  have sr : s ^ 2 ≤ r ^ 2 / 4 := by
    have : 2 * s ≤ r := by rw [hr]; exact mul_le_mul_of_nonneg_right hh s0
    nlinarith
  set w := vari (Fintype.card H) t * quad z / 2 with hw
  have qn : 0 ≤ quad z := le_trans (by positivity) q0
  have w0 : 0 ≤ w := by positivity
  have w1 : w ≤ r ^ 2 / 8 := by
    have : vari (Fintype.card H) t * quad z ≤ 1 * quad z := mul_le_mul_of_nonneg_right v1 qn
    rw [hq] at q1; rw [hw]; linarith
  have r1 : r ^ 2 ≤ 1 := pow_le_one₀ r0 hs
  have E1 := Real.abs_exp_sub_one_sub_id_le (x := w) (by rw [abs_of_nonneg w0]; linarith)
  have wsq : w ^ 2 ≤ r ^ 4 / 64 := by
    have := pow_le_pow_left₀ w0 w1 2
    calc w ^ 2 ≤ _ := this
      _ = _ := by ring
  have r4 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one r0 hs (by norm_num)
  have r4' : 0 ≤ r ^ 4 := by positivity
  have E2 : Real.exp w ≤ 2 := by
    have := (abs_le.1 E1).2; nlinarith
  have re : (psi t z * Real.exp w - 1).re = (psi t z).re * Real.exp w - 1 := by
    rw [Complex.sub_re, Complex.re_mul_ofReal, Complex.one_re]
  have im : (psi t z * Real.exp w - 1).im = (psi t z).im * Real.exp w := by
    rw [Complex.sub_im, Complex.im_mul_ofReal, Complex.one_im, sub_zero]
  have reb : |(psi t z).re * Real.exp w - 1| ≤ 4 * r ^ 4 := by
    have e : (psi t z).re * Real.exp w - 1 = ((psi t z).re - (1 - w)) * Real.exp w + ((1 - w) * (Real.exp w - 1 - w) - w ^ 2) := by ring
    have a' : |(psi t z).re - (1 - w)| ≤ r ^ 4 := a
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have A : |((psi t z).re - (1 - w)) * Real.exp w| ≤ r ^ 4 * 2 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul a' E2 (Real.exp_pos _).le r4'
    have B : |(1 - w) * (Real.exp w - 1 - w) - w ^ 2| ≤ 1 * w ^ 2 + w ^ 2 := by
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_nonneg (sq_nonneg w)).le)
      rw [abs_mul]
      refine mul_le_mul ?_ E1 (abs_nonneg _) zero_le_one
      rw [abs_le]; constructor <;> linarith
    linarith
  refine ⟨?_, by rw [re]; exact reb⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [re, im, abs_mul, abs_of_pos (Real.exp_pos w)]
  have : |(psi t z).im| * Real.exp w ≤ r ^ 3 * 2 := mul_le_mul b E2 (Real.exp_pos _).le (by positivity)
  linarith

variable {κ : Type} [Fintype κ]

/-- The total variance. -/
def variance (h : ℕ) (t : κ → ℕ) : ℝ := ∑ j, vari h (t j)

lemma variance_bounds (h2 : 2 ≤ Fintype.card H) {t : κ → ℕ} (ht : ∀ j, t j ≤ Fintype.card H) {ρ : ℝ} (hρ : ρ * Fintype.card κ ≤ #{j | t j = 1}) :
    ρ * Fintype.card κ / Fintype.card H ≤ variance (Fintype.card H) t ∧ variance (Fintype.card H) t ≤ Fintype.card κ := by
  have hh : (2 : ℝ) ≤ Fintype.card H := by exact_mod_cast h2
  constructor
  · have : ∑ j with t j = 1, vari (Fintype.card H) (t j) ≤ variance (Fintype.card H) t :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => (vari_bounds h2 (ht j)).1
    refine le_trans ?_ this
    rw [sum_congr rfl fun j hj => show vari (Fintype.card H) (t j) = 1 / Fintype.card H by
      rw [(mem_filter.1 hj).2]; unfold vari
      have : (Fintype.card H : ℝ) - 1 ≠ 0 := by linarith
      push_cast; field_simp, sum_const, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right hρ (by linarith)
  · unfold variance
    refine (sum_le_sum fun j _ => (vari_bounds h2 (ht j)).2).trans (by simp)

/-- The pointwise comparison on the whole box, with a Gaussian error of relative order 1/n. -/
theorem pointwise {h : ℕ} (h2 : 2 ≤ h) {ρ : ℝ} (hρ : 0 < ρ) : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (H κ : Type) [Fintype H] [Fintype κ], Fintype.card H = h → 0 < Fintype.card κ → ∀ t : κ → ℕ, (∀ j, t j ≤ h) → ρ * Fintype.card κ ≤ #{j | t j = 1} →
      ∀ (i0 : H) (z : H → ℝ), z i0 = 0 →
        ((∀ i, |z i| ≤ Real.pi) → |(∏ j, psi (t j) z).re - Real.exp (-(variance h t * quad z / 2))| ≤ K / Fintype.card κ * Real.exp (-(c * (Fintype.card κ * ∑ i, z i ^ 2)))) ∧
        ((∃ i, Real.pi ≤ |z i|) → Real.exp (-(variance h t * quad z / 2)) ≤ K / Fintype.card κ * Real.exp (-(c * (Fintype.card κ * ∑ i, z i ^ 2)))) := by
  have hh : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hh0 : (0 : ℝ) < h := by linarith
  set c1 : ℝ := ρ / (2 * h ^ 2) with hc1
  set c2 : ℝ := 2 * ρ / (Real.pi ^ 2 * h ^ 2) with hc2
  have c2p : 0 < c2 := by have := Real.pi_pos; positivity
  have c1p : 0 < c1 := by positivity
  set c0 := min c1 c2 with hc0
  have c0p : 0 < c0 := lt_min c1p c2p
  obtain ⟨K, K0, hK⟩ := poly_exp c0p
  set A : ℝ := 12 * h ^ 4 + 40 * h ^ 6 with hA
  set B : ℝ := 2 * (12 * h ^ 3) ^ 2 with hB
  have hh1 : (1 : ℝ) ≤ h := by linarith
  have pA : 0 ≤ A := by positivity
  have pB : 0 ≤ B := by positivity
  refine ⟨K * (A + B), c0 / 2, by positivity, by positivity, ?_⟩
  intro H κ _ _ hH hκ t ht hone i0 z h0
  subst hH
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have n1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast hκ
  have n0 : 0 < n := by linarith
  set q := ∑ i, z i ^ 2 with hq
  have q0 : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  set s := Real.sqrt q with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have sq' : q = s ^ 2 := (Real.sq_sqrt q0).symm
  obtain ⟨Q0, Q1⟩ := quad_bounds h0
  obtain ⟨V0, V1⟩ := variance_bounds h2 ht hone
  set u := n * q with hu
  have u0 : 0 ≤ u := by positivity
  have gau : Real.exp (-(variance (Fintype.card H) t * quad z / 2)) ≤ Real.exp (-(c0 * u)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have : ρ * n / Fintype.card H * (q / Fintype.card H) ≤ variance (Fintype.card H) t * quad z := mul_le_mul V0 Q0 (by positivity) (le_trans (by positivity) V0)
    have e : ρ * n / Fintype.card H * (q / Fintype.card H) / 2 = c1 * u := by rw [hc1, hu]; field_simp
    have : c0 * u ≤ c1 * u := mul_le_mul_of_nonneg_right (min_le_left _ _) u0
    linarith
  have fin : ∀ x : ℝ, x ≤ (A + B) / n * ((u ^ 2 + u ^ 3) * Real.exp (-(c0 * u))) → x ≤ K * (A + B) / n * Real.exp (-(c0 / 2 * u)) := fun x hx => by
    refine hx.trans ((mul_le_mul_of_nonneg_left (hK u u0) (by positivity)).trans (le_of_eq (by ring)))
  have big : 1 < (12 * (Fintype.card H : ℝ) ^ 3) * (n * s ^ 3) → 2 * Real.exp (-(c0 * u)) ≤ (A + B) / n * ((u ^ 2 + u ^ 3) * Real.exp (-(c0 * u))) := fun hb => by
    have : 2 ≤ B / n * u ^ 3 := by
      have e : B / n * u ^ 3 = 2 * ((12 * (Fintype.card H : ℝ) ^ 3) * (n * s ^ 3)) ^ 2 := by rw [hB, hu, sq']; field_simp
      rw [e]; nlinarith
    have p := Real.exp_pos (-(c0 * u))
    have : 2 ≤ (A + B) / n * (u ^ 2 + u ^ 3) := by
      refine this.trans (mul_le_mul (div_le_div_of_nonneg_right (by linarith) n0.le) (by nlinarith [sq_nonneg u]) (by positivity) (by positivity))
    calc _ ≤ (A + B) / n * (u ^ 2 + u ^ 3) * Real.exp (-(c0 * u)) := mul_le_mul_of_nonneg_right this p.le
      _ = _ := by ring
  constructor
  · intro hz
    by_cases sm : (12 * (Fintype.card H : ℝ) ^ 3) * (n * s ^ 3) ≤ 1
    · apply fin
      set r : ℝ := Fintype.card H * s with hr
      have r0 : 0 ≤ r := by positivity
      have r3 : 12 * (n * r ^ 3) ≤ 1 := by rw [hr]; calc _ = (12 * (Fintype.card H : ℝ) ^ 3) * (n * s ^ 3) := by ring
                                                  _ ≤ 1 := sm
      have r1 : r ≤ 1 := by
        by_contra q; push Not at q
        have : 1 < r ^ 3 := one_lt_pow₀ q (by norm_num)
        nlinarith
      set E : κ → ℝ := fun j => vari (Fintype.card H) (t j) * quad z / 2 with hE
      set w : κ → ℂ := fun j => psi (t j) z * Real.exp (E j) - 1 with hw
      have F := fun j => factor h2 (ht j) h0 s0 sq' r1
      have S1 : ∑ j, ‖w j‖ ≤ n * (6 * r ^ 3) := by
        refine (sum_le_card_nsmul _ _ _ fun j _ => (F j).1).trans (le_of_eq ?_); rw [card_univ, nsmul_eq_mul]
      have S2 : |(∑ j, w j).re| ≤ n * (4 * r ^ 4) := by
        rw [Complex.re_sum]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => (F j).2).trans (le_of_eq ?_)); rw [card_univ, nsmul_eq_mul]
      have S0 : 0 ≤ ∑ j, ‖w j‖ := sum_nonneg fun _ _ => norm_nonneg _
      have P := prod_second univ w
      have X := Real.abs_exp_sub_one_sub_id_le (x := ∑ j, ‖w j‖) (by rw [abs_of_nonneg S0]; linarith)
      have P2 : |(∏ j, (1 + w j) - 1 - ∑ j, w j).re| ≤ (n * (6 * r ^ 3)) ^ 2 :=
        (Complex.abs_re_le_norm _).trans (P.trans ((le_abs_self _).trans (X.trans (pow_le_pow_left₀ S0 S1 2))))
      have ew : ∏ j, (1 + w j) = (∏ j, psi (t j) z) * Real.exp (variance (Fintype.card H) t * quad z / 2) := by
        have : variance (Fintype.card H) t * quad z / 2 = ∑ j, E j := by unfold variance; rw [hE, sum_mul, sum_div]
        rw [this, Real.exp_sum, Complex.ofReal_prod, ← prod_mul_distrib]
        exact prod_congr rfl fun j _ => by rw [hw]; ring
      rw [ew, Complex.sub_re, Complex.sub_re, Complex.re_mul_ofReal, Complex.one_re] at P2
      set T := variance (Fintype.card H) t * quad z / 2
      set R := (∏ j, psi (t j) z).re
      have m : |R * Real.exp T - 1| ≤ n * (4 * r ^ 4) + (n * (6 * r ^ 3)) ^ 2 := by
        have : R * Real.exp T - 1 = (R * Real.exp T - 1 - (∑ j, w j).re) + (∑ j, w j).re := by ring
        rw [this]; refine (abs_add_le _ _).trans (by linarith)
      have e : R - Real.exp (-T) = (R * Real.exp T - 1) * Real.exp (-T) := by
        rw [sub_mul, mul_assoc, ← Real.exp_add]; simp
      rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
      have t1 : n * (4 * r ^ 4) + (n * (6 * r ^ 3)) ^ 2 ≤ (A + B) / n * (u ^ 2 + u ^ 3) := by
        have e1 : n * (4 * r ^ 4) = 4 * (Fintype.card H : ℝ) ^ 4 / n * u ^ 2 := by rw [hr, hu, sq']; field_simp
        have e2 : (n * (6 * r ^ 3)) ^ 2 = 36 * (Fintype.card H : ℝ) ^ 6 / n * u ^ 3 := by rw [hr, hu, sq']; field_simp; ring
        have h4 : (0 : ℝ) ≤ (Fintype.card H : ℝ) ^ 4 := by positivity
        have h6 : (0 : ℝ) ≤ (Fintype.card H : ℝ) ^ 6 := by positivity
        rw [e1, e2, mul_add]
        refine add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ n0.le) (by positivity)) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ n0.le) (by positivity)) <;> linarith
      calc _ ≤ (A + B) / n * (u ^ 2 + u ^ 3) * Real.exp (-(c0 * u)) := mul_le_mul (m.trans t1) gau (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    · push Not at sm
      apply fin
      refine le_trans ?_ (big sm)
      have pr : ‖∏ j, psi (t j) z‖ ≤ Real.exp (-(c0 * u)) := by
        have one : ‖psi 1 z‖ ≤ Real.exp (-(2 / (Real.pi ^ 2 * (Fintype.card H : ℝ) ^ 2) * q)) := by
          have a := psi_single h0 hz
          have b := Real.add_one_le_exp (-(4 / (Real.pi ^ 2 * (Fintype.card H : ℝ) ^ 2) * q))
          refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
          rw [← Real.exp_natCast_mul]
          refine a.trans (le_trans (by linarith) (b.trans (le_of_eq ?_)))
          congr 1; push_cast; ring
        rw [norm_prod]
        calc _ ≤ ∏ j with t j = 1, ‖psi (t j) z‖ := by
              rw [← prod_filter_mul_prod_filter_not univ (fun j => t j = 1)]
              exact mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => psi_le_one _ _)
          _ ≤ ∏ j with t j = 1, Real.exp (-(2 / (Real.pi ^ 2 * (Fintype.card H : ℝ) ^ 2) * q)) :=
              prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => by rw [(mem_filter.1 hj).2]; exact one
          _ = Real.exp (-((#{j | t j = 1} : ℝ) * (2 / (Real.pi ^ 2 * (Fintype.card H : ℝ) ^ 2) * q))) := by
              rw [prod_const, ← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ _ := by
              rw [Real.exp_le_exp, neg_le_neg_iff]
              have pp := Real.pi_pos
              have a1 : c0 * u ≤ c2 * u := mul_le_mul_of_nonneg_right (min_le_right _ _) u0
              have a2 : c2 * u = ρ * n * (2 / (Real.pi ^ 2 * (Fintype.card H : ℝ) ^ 2) * q) := by rw [hc2, hu]; ring
              rw [a2] at a1
              exact a1.trans (mul_le_mul_of_nonneg_right hone (by positivity))
      have a1 := (Complex.abs_re_le_norm _).trans pr
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (Real.exp_pos _)]; linarith
  · rintro ⟨i, hi⟩
    apply fin
    refine le_trans (gau.trans ?_) (big ?_)
    · linarith [Real.exp_pos (-(c0 * u))]
    · have a : |z i| ≤ s := Real.abs_le_sqrt (single_le_sum (f := fun i => z i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
      have s1 : 1 < s := by linarith [Real.two_le_pi]
      have s3 : 1 < s ^ 3 := one_lt_pow₀ s1 (by norm_num)
      have h3 : (1 : ℝ) ≤ (Fintype.card H : ℝ) ^ 3 := one_le_pow₀ hh1
      have : 1 ≤ n * s ^ 3 := by nlinarith
      nlinarith

end BallsTypical

module

public import Review.BallsFillingProof.Fiber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-! # The centered character sum over words of a given weight -/

noncomputable section
namespace BallsTypical
open Finset BallsFill
open scoped Classical

variable {H : Type} [Fintype H]

/-- The phase of the word x of weight t at the frequency z, centered. -/
def phase (t : ℕ) (z : H → ℝ) (x : H → Bool) : ℝ := ∑ i, z i * ((val (x i) : ℝ) - t / Fintype.card H)

/-- The quadratic form. -/
def quad (z : H → ℝ) : ℝ := ∑ i, z i ^ 2 - (∑ i, z i) ^ 2 / Fintype.card H

def vari (h t : ℕ) : ℝ := (t : ℝ) * (h - t) / (h * (h - 1))

lemma phase_mean [Nonempty H] (t : ℕ) (z : H → ℝ) : ∑ x ∈ words H t, phase t z x = 0 := by
  unfold phase; rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← mul_sum, first_letter, mul_zero]

lemma pair_letter (h2 : 2 ≤ Fintype.card H) (t : ℕ) (i k : H) :
    ∑ x ∈ words H t, ((val (x i) : ℝ) - t / Fintype.card H) * ((val (x k) : ℝ) - t / Fintype.card H) =
      #(words H t) * vari (Fintype.card H) t * ((if i = k then 1 else 0) - 1 / Fintype.card H) := by
  haveI : Nonempty H := Fintype.card_pos_iff.1 (by omega)
  set h : ℝ := (Fintype.card H : ℝ) with hh
  have h2' : (2 : ℝ) ≤ h := by rw [hh]; exact_mod_cast h2
  have h0 : h ≠ 0 := by linarith
  have h1 : h - 1 ≠ 0 := by linarith
  set c : H → ℝ := fun k => ∑ x ∈ words H t, ((val (x i) : ℝ) - t / h) * ((val (x k) : ℝ) - t / h) with hc
  have dia : c i = #(words H t) * (t * (h - t) / h ^ 2) := by
    have e : ∀ x : H → Bool, ((val (x i) : ℝ) - t / h) * ((val (x i) : ℝ) - t / h) =
        (1 - 2 * (t / h)) * ((val (x i) : ℝ) - t / h) + (t / h - (t / h) ^ 2) := by
      intro x; have := val_sq (x i); linear_combination this
    simp only [hc]
    rw [sum_congr rfl fun x _ => e x, sum_add_distrib, ← mul_sum, first_letter, sum_const, nsmul_eq_mul]
    field_simp; ring
  have eqs : ∀ k k', k ≠ i → k' ≠ i → c k = c k' := fun k k' a b => by
    simp only [hc]
    rw [words_swap k k' t]
    refine sum_congr rfl fun x _ => ?_
    simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm a) (Ne.symm b)]
  have tot : ∑ k, c k = 0 := by
    simp only [hc]; rw [sum_comm]
    refine sum_eq_zero fun x hx => ?_
    rw [← mul_sum, sum_sub_distrib]
    have := sum_val x
    rw [mem_words.1 hx] at this
    have : ∑ k, (val (x k) : ℝ) = t := by exact_mod_cast this
    rw [this, sum_const, card_univ, nsmul_eq_mul, ← hh]; field_simp; ring
  change c k = _
  unfold vari
  rw [← hh]
  by_cases q : i = k
  · subst q; rw [dia, ite_eq_left rfl]; field_simp
  · rw [ite_eq_right q]
    have s : ∑ k', c k' = c i + (h - 1) * c k := by
      rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun k' hk' => eqs k' k (mem_erase.1 hk').1 (Ne.symm q), sum_const, card_erase_of_mem (mem_univ i),
        card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [tot, dia] at s
    have : c k = -(#(words H t) * (t * (h - t) / h ^ 2)) / (h - 1) := by rw [eq_div_iff h1]; linarith
    rw [this]; field_simp; ring

lemma phase_square (h2 : 2 ≤ Fintype.card H) (t : ℕ) (z : H → ℝ) :
    ∑ x ∈ words H t, phase t z x ^ 2 = #(words H t) * (vari (Fintype.card H) t * quad z) := by
  have e : ∀ x : H → Bool, phase t z x ^ 2 = ∑ i, ∑ k, z i * z k *
      (((val (x i) : ℝ) - t / Fintype.card H) * ((val (x k) : ℝ) - t / Fintype.card H)) := fun x => by
    unfold phase; rw [sq, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [sum_comm]
  have : ∀ i, ∑ x ∈ words H t, ∑ k, z i * z k * (((val (x i) : ℝ) - t / Fintype.card H) * ((val (x k) : ℝ) - t / Fintype.card H)) =
      #(words H t) * vari (Fintype.card H) t * (z i ^ 2 - z i * (∑ k, z k) / Fintype.card H) := fun i => by
    rw [sum_comm]
    simp only [← mul_sum, pair_letter h2]
    rw [sum_congr rfl fun k _ => show z i * z k * (#(words H t) * vari (Fintype.card H) t * ((if i = k then 1 else 0) - 1 / Fintype.card H)) =
      #(words H t) * vari (Fintype.card H) t * ((if i = k then z i * z k else 0) - z i * z k / Fintype.card H) by split_ifs <;> ring]
    rw [← mul_sum, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _), ← sum_div, ← mul_sum, sq]
  rw [sum_congr rfl fun i _ => this i, ← mul_sum, sum_sub_distrib, ← sum_div, ← sum_mul]
  unfold quad; ring

lemma phase_abs [Nonempty H] {t : ℕ} (ht : t ≤ Fintype.card H) {z : H → ℝ} {s : ℝ} (hz : ∀ i, |z i| ≤ s) (x : H → Bool) :
    |phase t z x| ≤ Fintype.card H * s := by
  have hpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have a : (t : ℝ) / Fintype.card H ≤ 1 := by rw [div_le_one hpos]; exact_mod_cast ht
  have b : (0 : ℝ) ≤ t / Fintype.card H := by positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans (le_of_eq (by simp : ∑ _i : H, s = Fintype.card H * s)))
  rw [abs_mul]
  have : |(val (x i) : ℝ) - t / Fintype.card H| ≤ 1 := by
    rw [abs_le]; cases x i <;> simp only [BallsFill.val, ite_true, ite_false, Bool.false_eq_true, Int.cast_one, Int.cast_zero] <;> constructor <;> linarith
  calc _ ≤ |z i| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ ≤ s := by rw [mul_one]; exact hz i

/-- The normalized character sum. -/
def psi (t : ℕ) (z : H → ℝ) : ℂ := (∑ x ∈ words H t, Complex.exp (phase t z x * Complex.I)) / #(words H t)

lemma words_pos {t : ℕ} (ht : t ≤ Fintype.card H) : (0 : ℝ) < #(words H t) := by
  rw [card_words]; exact_mod_cast Nat.choose_pos ht

lemma psi_re (t : ℕ) (z : H → ℝ) : (psi t z).re = (∑ x ∈ words H t, Real.cos (phase t z x)) / #(words H t) := by
  unfold psi; rw [Complex.div_natCast_re, Complex.re_sum]; simp only [Complex.exp_ofReal_mul_I_re]
lemma psi_im (t : ℕ) (z : H → ℝ) : (psi t z).im = (∑ x ∈ words H t, Real.sin (phase t z x)) / #(words H t) := by
  unfold psi; rw [Complex.div_natCast_im, Complex.im_sum]; simp only [Complex.exp_ofReal_mul_I_im]

lemma psi_le_one (t : ℕ) (z : H → ℝ) : ‖psi t z‖ ≤ 1 := by
  unfold psi; rw [norm_div, Complex.norm_natCast]
  refine div_le_one_of_le₀ ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
  simp [Complex.norm_exp_ofReal_mul_I]

/-- Near zero: the real part to fourth order and the imaginary part to third order. -/
lemma psi_near (h2 : 2 ≤ Fintype.card H) {t : ℕ} (ht : t ≤ Fintype.card H) {z : H → ℝ} {s : ℝ} (hz : ∀ i, |z i| ≤ s) (hs : Fintype.card H * s ≤ 1) :
    |(psi t z).re - (1 - vari (Fintype.card H) t * quad z / 2)| ≤ (Fintype.card H * s) ^ 4 ∧ |(psi t z).im| ≤ (Fintype.card H * s) ^ 3 := by
  haveI : Nonempty H := Fintype.card_pos_iff.1 (by omega)
  have W := words_pos (H := H) ht
  have b := fun x => phase_abs ht hz x
  constructor
  · have e : (psi t z).re - (1 - vari (Fintype.card H) t * quad z / 2) =
        (∑ x ∈ words H t, (Real.cos (phase t z x) - (1 - phase t z x ^ 2 / 2))) / #(words H t) := by
      rw [psi_re, sum_sub_distrib, sum_sub_distrib, ← sum_div, phase_square h2, sum_const, nsmul_eq_mul]; field_simp
    rw [e, abs_div, abs_of_pos W, div_le_iff₀ W]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, mul_comm])))
    refine (Real.cos_bound ((b x).trans hs)).trans ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (b x) 4
    have : 0 ≤ |phase t z x| ^ 4 := by positivity
    linarith
  · have e : (psi t z).im = (∑ x ∈ words H t, (Real.sin (phase t z x) - phase t z x)) / #(words H t) := by
      rw [psi_im, sum_sub_distrib, phase_mean, sub_zero]
    rw [e, abs_div, abs_of_pos W, div_le_iff₀ W]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, mul_comm])))
    refine (Real.abs_sin_sub_le_abs_sin_pow_three ((b x).trans hs)).trans ?_
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans (b x)) 3

/-- The column with a single one gives decay on the whole box. -/
lemma psi_single {i0 : H} {z : H → ℝ} (h0 : z i0 = 0) (hz : ∀ i, |z i| ≤ Real.pi) :
    ‖psi 1 z‖ ^ 2 ≤ 1 - 4 / (Real.pi ^ 2 * Fintype.card H ^ 2) * ∑ i, z i ^ 2 := by
  have hpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i0⟩
  have W : #(words H 1) = Fintype.card H := by rw [card_words, Nat.choose_one_right]
  have sing : ∀ F : (H → Bool) → ℝ, ∑ x ∈ words H 1, F x = ∑ i, F fun k => decide (k = i) := fun F => by
    symm
    refine sum_bij (fun i _ => fun k => decide (k = i)) (fun i _ => ?_) (fun i _ k _ e => ?_) (fun x hx => ?_) fun _ _ => rfl
    · rw [mem_words, card_eq_one]; exact ⟨i, by ext k; simp⟩
    · have := congrFun e i; simpa using this
    · obtain ⟨i, hi⟩ := card_eq_one.1 (mem_words.1 hx)
      refine ⟨i, mem_univ _, ?_⟩
      funext k
      have : k ∈ ({i | x i = true} : Finset H) ↔ k = i := by rw [hi, mem_singleton]
      simp only [mem_filter, mem_univ, true_and] at this
      by_cases q : k = i
      · rw [this.2 q]; simp [q]
      · simp only [q, decide_false]; exact (Bool.eq_false_iff.2 fun r => q (this.1 r)).symm
  have ph : ∀ i, phase 1 z (fun k => decide (k = i)) = z i - (∑ k, z k) / Fintype.card H := fun i => by
    unfold phase BallsFill.val
    simp only [decide_eq_true_eq, mul_sub, sum_sub_distrib]
    rw [← sum_mul]
    have : ∀ k, z k * (((if k = i then (1 : ℤ) else 0) : ℤ) : ℝ) = if k = i then z k else 0 := fun k => by split_ifs <;> simp
    simp only [this]; rw [sum_ite_eq' univ i, ite_eq_left (mem_univ _)]; push_cast; ring
  rw [Complex.sq_norm, Complex.normSq_apply, psi_re, psi_im, W, sing, sing]
  simp only [ph]
  set m := (∑ k, z k) / (Fintype.card H : ℝ)
  have key : (∑ i, Real.cos (z i - m)) * (∑ i, Real.cos (z i - m)) + (∑ i, Real.sin (z i - m)) * (∑ i, Real.sin (z i - m)) =
      ∑ i, ∑ k, Real.cos (z i - z k) := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← Real.cos_sub]; congr 1; ring
  have up : ∑ i, ∑ k, Real.cos (z i - z k) ≤ (Fintype.card H : ℝ) ^ 2 - 4 / Real.pi ^ 2 * ∑ i, z i ^ 2 := by
    have c1 : ∀ i, Real.cos (z i) ≤ 1 - 2 / Real.pi ^ 2 * z i ^ 2 := fun i => Real.cos_le_one_sub_mul_cos_sq (hz i)
    have r0 : ∑ k, Real.cos (z i0 - z k) ≤ Fintype.card H - 2 / Real.pi ^ 2 * ∑ i, z i ^ 2 := by
      calc _ ≤ ∑ k, (1 - 2 / Real.pi ^ 2 * z k ^ 2) := sum_le_sum fun k _ => by rw [h0, zero_sub, Real.cos_neg]; exact c1 k
        _ = _ := by rw [sum_sub_distrib, ← mul_sum]; simp
    have ri : ∀ i, ∑ k, Real.cos (z i - z k) ≤ Fintype.card H - 2 / Real.pi ^ 2 * z i ^ 2 := fun i => by
      rw [← add_sum_erase _ _ (mem_univ i0), h0, sub_zero]
      have : ∑ k ∈ univ.erase i0, Real.cos (z i - z k) ≤ Fintype.card H - 1 := by
        refine (sum_le_card_nsmul _ _ 1 fun k _ => Real.cos_le_one _).trans (le_of_eq ?_)
        rw [card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i0⟩), Nat.cast_one]
      linarith [c1 i]
    rw [← add_sum_erase _ _ (mem_univ i0)]
    have s : ∑ i ∈ univ.erase i0, ∑ k, Real.cos (z i - z k) ≤ ∑ i ∈ univ.erase i0, (Fintype.card H - 2 / Real.pi ^ 2 * z i ^ 2) := sum_le_sum fun i _ => ri i
    have s2 : ∑ i ∈ univ.erase i0, ((Fintype.card H : ℝ) - 2 / Real.pi ^ 2 * z i ^ 2) = (Fintype.card H : ℝ) ^ 2 - Fintype.card H - 2 / Real.pi ^ 2 * ∑ i, z i ^ 2 := by
      have a := add_sum_erase univ (fun i => (Fintype.card H : ℝ) - 2 / Real.pi ^ 2 * z i ^ 2) (mem_univ i0)
      simp only [h0] at a
      have b : ∑ i, ((Fintype.card H : ℝ) - 2 / Real.pi ^ 2 * z i ^ 2) = Fintype.card H * Fintype.card H - 2 / Real.pi ^ 2 * ∑ i, z i ^ 2 := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      rw [b] at a
      linear_combination a
    have : 4 / Real.pi ^ 2 * ∑ i, z i ^ 2 = 2 / Real.pi ^ 2 * ∑ i, z i ^ 2 + 2 / Real.pi ^ 2 * ∑ i, z i ^ 2 := by ring
    linarith
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, key, div_le_iff₀ (by positivity)]
  refine up.trans (le_of_eq ?_)
  have := Real.pi_pos.ne'
  field_simp

end BallsTypical

module

public import Review.ExpansionSecondProof.Laws
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-! # The difference of two typical words -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open ZMod (stdAddChar)
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {m : ℕ}

def bern (p : ℝ) : Bool → ℝ := fun b => if b then p else 1 - p

theorem law_bern {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : Law (bern p) where
  nonneg b := by cases b <;> simp [bern] <;> linarith
  sum_one := by simp [bern]

/-- The number of ones. -/
def ones (T : Fin m → Bool) : ℕ := (univ.filter fun i => T i = true).card

/-- The number of ones is within tm of its mean. -/
def Usual (p t : ℝ) (T : Fin m → Bool) : Prop := |(ones T : ℝ) - p * m| ≤ t * m

/-- The probability of a typical word. -/
def usualMass (p t : ℝ) (m : ℕ) : ℝ := mass (weight fun _ : Fin m => bern p) (Usual p t)

/-- The conditioned word law. -/
def cond (p t : ℝ) (T : Fin m → Bool) : ℝ :=
  if Usual p t T then weight (fun _ : Fin m => bern p) T / usualMass p t m else 0

/-- The letter of the doubled difference of two bits. -/
def gap (b c : Bool) : Fin 5 := if b = c then 0 else if b then 3 else 4

theorem val_gap (b c : Bool) :
    val (gap b c) = 2 * ((if b then 1 else 0) - (if c then 1 else 0)) := by
  cases b <;> cases c <;> simp [gap, val]

/-- The law of twice the difference of two independent conditioned words. -/
def diffLaw (p t : ℝ) (y : Fin m → Fin 5) : ℝ :=
  ∑ T : Fin m → Bool, ∑ T' : Fin m → Bool,
    if (fun i => gap (T i) (T' i)) = y then cond p t T * cond p t T' else 0

theorem sum_diffLaw (p t : ℝ) (f : (Fin m → Fin 5) → ℝ) :
    ∑ y, diffLaw p t y * f y =
      ∑ T : Fin m → Bool, ∑ T' : Fin m → Bool,
        cond p t T * cond p t T' * f fun i => gap (T i) (T' i) := by
  unfold diffLaw
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T' _ => ?_
  rw [Fintype.sum_eq_single (fun i => gap (T i) (T' i)) fun y hy => by
    rw [ite_eq_right (Ne.symm hy), zero_mul], ite_eq_left rfl]

theorem sum_diffLaw_complex (p t : ℝ) (f : (Fin m → Fin 5) → ℂ) :
    ∑ y, (diffLaw p t y : ℂ) * f y =
      ∑ T : Fin m → Bool, ∑ T' : Fin m → Bool,
        (cond p t T : ℂ) * cond p t T' * f fun i => gap (T i) (T' i) := by
  unfold diffLaw
  push_cast
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T' _ => ?_
  rw [Fintype.sum_eq_single (fun i => gap (T i) (T' i)) fun y hy => by
    rw [ite_eq_right (Ne.symm hy), Complex.ofReal_zero, zero_mul], ite_eq_left rfl,
    Complex.ofReal_mul]

variable {p t : ℝ}

theorem cond_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (T : Fin m → Bool) : 0 ≤ cond p t T := by
  unfold cond
  split
  · exact div_nonneg ((Law.weight fun _ => law_bern hp hp').nonneg T)
      (mass_nonneg (Law.weight fun _ => law_bern hp hp').nonneg _)
  · exact le_rfl

theorem sum_cond (hZ : 0 < usualMass p t m) : ∑ T : Fin m → Bool, cond p t T = 1 := by
  unfold cond
  have : ∀ T : Fin m → Bool, (if Usual p t T then weight (fun _ : Fin m => bern p) T /
      usualMass p t m else 0) =
      (if Usual p t T then weight (fun _ : Fin m => bern p) T else 0) / usualMass p t m := by
    intro T; split <;> simp
  simp only [this, ← sum_div]
  exact div_self hZ.ne'

theorem law_diff (hp : 0 ≤ p) (hp' : p ≤ 1) (hZ : 0 < usualMass p t m) :
    Law (diffLaw (m := m) p t) where
  nonneg y := sum_nonneg fun T _ => sum_nonneg fun T' _ => by
    split
    · exact mul_nonneg (cond_nonneg hp hp' T) (cond_nonneg hp hp' T')
    · exact le_rfl
  sum_one := by
    have := sum_diffLaw (m := m) p t fun _ => 1
    simp only [mul_one, ← mul_sum, sum_cond hZ] at this
    exact this

/-- The law is close to a product of sparse letters. -/
theorem diffLaw_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hZ : 0 < usualMass p t m) (y : Fin m → Fin 5) :
    diffLaw p t y ≤ (1 / usualMass p t m) ^ 2 *
      weight (fun _ : Fin m => sparse (1 - 2*p*(1-p))) y := by
  have hw := (Law.weight fun _ : Fin m => law_bern hp hp').nonneg
  have hc (T : Fin m → Bool) :
      cond p t T ≤ 1 / usualMass p t m * weight (fun _ : Fin m => bern p) T := by
    unfold cond
    split
    · apply le_of_eq; ring
    · exact mul_nonneg (by positivity) (hw T)
  have hprod : weight (fun _ : Fin m => sparse (1 - 2*p*(1-p))) y =
      ∑ T : Fin m → Bool, ∑ T' : Fin m → Bool, if (fun i => gap (T i) (T' i)) = y then
        weight (fun _ : Fin m => bern p) T * weight (fun _ : Fin m => bern p) T' else 0 := by
    have h₁ (a : Fin 5) : sparse (1 - 2*p*(1-p)) a =
        ∑ z : Bool × Bool, if gap z.1 z.2 = a then bern p z.1 * bern p z.2 else 0 := by
      rw [Fintype.sum_prod_type]
      fin_cases a <;> simp [sparse, gap, bern] <;> ring
    unfold weight
    simp only [h₁]
    rw [Fintype.prod_sum, ← (Equiv.arrowProdEquivProdArrow _ _ _).symm.sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun T _ => sum_congr rfl fun T' _ => ?_
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
    rw [← prod_mul_distrib]
    by_cases h : (fun i => gap (T i) (T' i)) = y
    · rw [ite_eq_left h]
      exact prod_congr rfl fun i _ => ite_eq_left (congrFun h i)
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  rw [hprod, mul_sum]
  refine sum_le_sum fun T _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun T' _ => ?_
  split
  · calc cond p t T * cond p t T' ≤ (1 / usualMass p t m * weight (fun _ : Fin m => bern p) T) *
          (1 / usualMass p t m * weight (fun _ : Fin m => bern p) T') :=
        mul_le_mul (hc T) (hc T') (cond_nonneg hp hp' T') (mul_nonneg (by positivity) (hw T))
      _ = _ := by ring
  · simp

/-- The law has no atom larger than that of one conditioned word. -/
theorem diffLaw_atom (hp : 0 ≤ p) (hp' : p ≤ 1) (hZ : 0 < usualMass p t m) {c : ℝ}
    (hc : ∀ T : Fin m → Bool, cond p t T ≤ c) (y : Fin m → Fin 5) : diffLaw p t y ≤ c := by
  have hc₀ : 0 ≤ c := (cond_nonneg hp hp' (fun _ => false)).trans (hc _)
  unfold diffLaw
  rw [sum_comm]
  calc _ ≤ ∑ T' : Fin m → Bool, cond p t T' * c := by
        refine sum_le_sum fun T' _ => ?_
        by_cases h : ∃ T : Fin m → Bool, (fun i => gap (T i) (T' i)) = y
        · obtain ⟨T, hT⟩ := h
          rw [sum_eq_single T]
          · rw [ite_eq_left hT, mul_comm]
            exact mul_le_mul_of_nonneg_left (hc T) (cond_nonneg hp hp' T')
          · intro S _ hS
            refine ite_eq_right fun hS' => hS ?_
            funext i
            have := congrFun (hS'.trans hT.symm) i
            revert this
            generalize S i = a
            generalize T i = b
            generalize T' i = d
            cases a <;> cases b <;> cases d <;> simp [gap]
          · simp
        · push Not at h
          rw [sum_eq_zero fun T _ => ite_eq_right (h T)]
          exact mul_nonneg (cond_nonneg hp hp' T') hc₀
    _ = c := by rw [← sum_mul, sum_cond hZ, one_mul]

/-! ## The transform -/

variable {q : ℕ} [NeZero q]

/-- The phase of a word. -/
def phase (v : Fin m → ZMod q) (h : ZMod q) (T : Fin m → Bool) : ℂ :=
  stdAddChar (h * ∑ i, 2 * v i * if T i then 1 else 0)

theorem norm_phase (v : Fin m → ZMod q) (h : ZMod q) (T : Fin m → Bool) :
    ‖phase v h T‖ = 1 := norm_char _

theorem trans_diff (v : Fin m → ZMod q) (h : ZMod q) :
    ∑ y, (diffLaw p t y : ℂ) * stdAddChar (h * test v y) =
      ((‖∑ T : Fin m → Bool, (cond p t T : ℂ) * phase v h T‖ ^ 2 : ℝ) : ℂ) := by
  rw [sum_diffLaw_complex]
  set A := ∑ T : Fin m → Bool, (cond p t T : ℂ) * phase v h T
  have hconj : starRingEnd ℂ A = ∑ T : Fin m → Bool, (cond p t T : ℂ) *
      starRingEnd ℂ (phase v h T) := by
    simp only [A, map_sum, map_mul, Complex.conj_ofReal]
  have : ((‖A‖ ^ 2 : ℝ) : ℂ) = A * starRingEnd ℂ A := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, hconj, sum_mul_sum]
  refine sum_congr rfl fun T _ => sum_congr rfl fun T' _ => ?_
  have h₁ : (stdAddChar (h * test v fun i => gap (T i) (T' i)) : ℂ) =
      phase v h T * starRingEnd ℂ (phase v h T') := by
    unfold phase
    rw [← char_neg, ← AddChar.map_add_eq_mul]
    congr 1
    unfold test
    rw [← sub_eq_add_neg, ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [val_gap]
    cases T i <;> cases T' i <;> push_cast <;> simp <;> ring
  rw [h₁]
  ring

theorem free_trans_sq (v : Fin m → ZMod q) (h : ZMod q) :
    ‖∑ T : Fin m → Bool, (weight (fun _ : Fin m => bern p) T : ℂ) * phase v h T‖ ^ 2 =
      ∏ i, (1 - 4*p*(1-p) * sn (h * (2 * v i))) := by
  have h₁ : ∑ T : Fin m → Bool, (weight (fun _ : Fin m => bern p) T : ℂ) * phase v h T =
      ∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * stdAddChar (h * (2 * v i))) := by
    have h₂ (i : Fin m) : ((1 - p : ℝ) : ℂ) + (p : ℂ) * stdAddChar (h * (2 * v i)) =
        ∑ b : Bool, (bern p b : ℂ) * stdAddChar (h * (2 * v i * if b then 1 else 0)) := by
      simp [bern, add_comm]
    simp only [h₂]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_mul_distrib, ← char_sum, weight, Complex.ofReal_prod, phase, mul_sum]
  rw [h₁, norm_prod, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  set z : ℂ := stdAddChar (h * (2 * v i)) with hz
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [norm_char, Complex.normSq_apply] at this
    nlinarith
  have hs : sn (h * (2 * v i)) = (1 - z.re) / 2 := rfl
  rw [Complex.sq_norm, Complex.normSq_apply, hs]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
  linear_combination p^2 * hn

theorem trans_ge (hp : 0 ≤ p) (hp' : p ≤ 1) (hZ : 0 < usualMass p t m) (v : Fin m → ZMod q)
    (h : ZMod q) :
    ∏ i, (1 - 4*p*(1-p) * sn (h * (2 * v i))) - 4 * (1 - usualMass p t m) ≤
      ‖∑ T : Fin m → Bool, (cond p t T : ℂ) * phase v h T‖ ^ 2 := by
  rw [← free_trans_sq]
  have hl := Law.weight fun _ : Fin m => law_bern hp hp'
  set A := ∑ T : Fin m → Bool, (cond p t T : ℂ) * phase v h T
  set A₀ := ∑ T : Fin m → Bool, (weight (fun _ : Fin m => bern p) T : ℂ) * phase v h T
  have hZ1 : usualMass p t m ≤ 1 := mass_le_one hl _
  have hA₀ : ‖A₀‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ?_
    rw [← hl.sum_one]
    refine sum_le_sum fun T _ => ?_
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hl.nonneg T)]
  have hd : ‖A₀ - A‖ ≤ 2 * (1 - usualMass p t m) := by
    have e : A₀ - A = ∑ T : Fin m → Bool,
        ((weight (fun _ : Fin m => bern p) T - cond p t T : ℝ) : ℂ) * phase v h T := by
      simp only [A, A₀, ← sum_sub_distrib, ← sub_mul]
      push_cast; rfl
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have h₁ (T : Fin m → Bool) :
        ‖((weight (fun _ : Fin m => bern p) T - cond p t T : ℝ) : ℂ) * phase v h T‖ ≤
        (cond p t T - if Usual p t T then weight (fun _ : Fin m => bern p) T else 0) +
          (weight (fun _ : Fin m => bern p) T -
            if Usual p t T then weight (fun _ : Fin m => bern p) T else 0) := by
      rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
      unfold cond
      split
      · have h₂ := hl.nonneg T
        have h₃ : weight (fun _ : Fin m => bern p) T ≤
            weight (fun _ : Fin m => bern p) T / usualMass p t m := by
          rw [le_div_iff₀ hZ]
          exact mul_le_of_le_one_right h₂ hZ1
        rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [sub_zero, abs_of_nonneg (hl.nonneg T)]; linarith
    refine (sum_le_sum fun T _ => h₁ T).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_cond hZ, hl.sum_one]
    unfold usualMass mass
    ring
  have h₁ : ‖A₀‖ - ‖A‖ ≤ 2 * (1 - usualMass p t m) := (norm_sub_norm_le _ _).trans hd
  have h₂ := norm_nonneg A
  have h₃ := norm_nonneg A₀
  rcases le_total ‖A₀‖ ‖A‖ with h | h
  · have := pow_le_pow_left₀ h₃ h 2
    linarith
  · have : ‖A₀‖^2 - ‖A‖^2 = (‖A₀‖ - ‖A‖) * (‖A₀‖ + ‖A‖) := by ring
    nlinarith

/-- Bernoulli's inequality in the exponent. -/
theorem factor_ge {x r : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Real.exp (r * Real.log (1 - x)) ≤ 1 - x * r := by
  have h := Real.geom_mean_le_arith_mean2_weighted hr (sub_nonneg.mpr hr')
    (show 0 ≤ 1 - x by linarith) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, Real.rpow_def_of_pos (by linarith), mul_comm] at h
  linarith

/-- The number of solutions weighted by the conditioned difference. -/
theorem mass_diff_ge (hp : 0 ≤ p) (hp' : p < 1/2) (hZ : 0 < usualMass p t m) (v : Fin m → ZMod q)
    (S : Finset (ZMod q)) {c : ℝ} (hc : -(2 * Real.log (1 - 2*p)) ≤ c) :
    ∑ h ∈ S, (Real.exp (-(c * ball (fun i => 2 * v i) h)) - 4 * (1 - usualMass p t m)) ≤
      q * mass (diffLaw p t) (fun y => test v y = 0) := by
  have hinv := inversion (diffLaw p t) (fun y : Fin m → Fin 5 => test v y)
  simp only [trans_diff] at hinv
  have hre : q * mass (diffLaw p t) (fun y => test v y = 0) =
      ∑ h : ZMod q, ‖∑ T : Fin m → Bool, (cond p t T : ℂ) * phase v h T‖ ^ 2 := by
    exact_mod_cast hinv
  rw [hre]
  refine (sum_le_sum fun h _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _)
  refine le_trans (sub_le_sub_right ?_ _) (trans_ge hp (by linarith) hZ v h)
  have e : Real.exp (-(c * ball (fun i => 2 * v i) h)) =
      ∏ i, Real.exp (-(c * sn (h * (2 * v i)))) := by
    rw [← Real.exp_sum, sum_neg_distrib, ← mul_sum]; rfl
  rw [e]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
  have h0 := sn_nonneg (h * (2 * v i))
  have h1 := sn_le_one (h * (2 * v i))
  have h₂ := factor_ge (x := 4*p*(1-p)) (by nlinarith) (by nlinarith [sq_nonneg (1-2*p)]) h0 h1
  refine le_trans (Real.exp_le_exp.mpr ?_) h₂
  have h₃ : Real.log (1 - 4*p*(1-p)) = 2 * Real.log (1 - 2*p) := by
    rw [show 1 - 4*p*(1-p) = (1-2*p)^2 by ring, Real.log_pow]; norm_num
  rw [h₃]
  nlinarith

/-! ## Typical words are typical -/

theorem exp_moment (hp : 0 ≤ p) (hp' : p ≤ 1) {x : ℝ} (hx : |x| ≤ 1) :
    ∑ T : Fin m → Bool, weight (fun _ : Fin m => bern p) T * Real.exp (x * (ones T - p*m)) ≤
      Real.exp (p * x^2 * m) := by
  have h₁ (T : Fin m → Bool) : weight (fun _ : Fin m => bern p) T *
      Real.exp (x * (ones T - p*m)) =
      ∏ i, bern p (T i) * Real.exp (x * ((if T i = true then 1 else 0) - p)) := by
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, sum_sub_distrib]
    have h : ∑ i : Fin m, (if T i = true then (1:ℝ) else 0) = ones T := by simp [ones]
    rw [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, weight, mul_comm (m:ℝ)]
  simp only [h₁]
  have h₂ := Fintype.prod_sum fun (_ : Fin m) (b : Bool) =>
    bern p b * Real.exp (x * ((if b = true then 1 else 0) - p))
  rw [← h₂, prod_const, card_univ, Fintype.card_fin]
  have h₃ : p * x^2 * m = m * (p * x^2) := by ring
  rw [h₃, Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (sum_nonneg fun b _ => mul_nonneg ((law_bern hp hp').nonneg b)
    (Real.exp_pos _).le)
  simp only [Fintype.sum_bool, bern, ite_true, Bool.false_eq_true, ite_false]
  have h₄ : Real.exp (x * (1 - p)) = Real.exp x * Real.exp (-(x*p)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h₅ : Real.exp (x * (0 - p)) = Real.exp (-(x*p)) := by congr 1; ring
  rw [h₄, h₅]
  have h₆ : Real.exp x ≤ 1 + x + x^2 := by
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
    linarith
  have h₇ : p * Real.exp x + (1 - p) ≤ Real.exp (p*x + p*x^2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith
  calc p * (Real.exp x * Real.exp (-(x*p))) + (1-p) * Real.exp (-(x*p))
      = (p * Real.exp x + (1-p)) * Real.exp (-(x*p)) := by ring
    _ ≤ Real.exp (p*x + p*x^2) * Real.exp (-(x*p)) :=
        mul_le_mul_of_nonneg_right h₇ (Real.exp_pos _).le
    _ = Real.exp (p*x^2) := by rw [← Real.exp_add]; congr 1; ring

theorem usualMass_ge (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 ≤ t) (htp : t ≤ 2*p) :
    1 - 2 * Real.exp (-(t^2/(4*p) * m)) ≤ usualMass p t m := by
  have hl := Law.weight fun _ : Fin m => law_bern hp.le hp'
  let x := t/(2*p)
  have hx₀ : 0 ≤ x := by positivity
  have hx : |x| ≤ 1 := by
    rw [abs_of_nonneg hx₀, div_le_one (by positivity)]; exact htp
  have key (σ : ℝ) (hσ : |σ| = 1) :
      mass (weight fun _ : Fin m => bern p) (fun T => t*m ≤ σ * (ones T - p*m)) ≤
        Real.exp (-(t^2/(4*p) * m)) := by
    have hσ2 : σ^2 = 1 := by rw [← sq_abs, hσ, one_pow]
    have h₁ : mass (weight fun _ : Fin m => bern p) (fun T => t*m ≤ σ * (ones T - p*m)) ≤
        mass (weight fun _ : Fin m => bern p) (fun T =>
          Real.exp (x*(t*m)) ≤ Real.exp ((σ*x) * (ones T - p*m))) := by
      refine mass_mono hl.nonneg fun T hT => Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hT hx₀
      linarith
    refine h₁.trans ((mass_markov hl.nonneg _ (fun _ => (Real.exp_pos _).le)
      (Real.exp_pos _)).trans ?_)
    rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine (exp_moment hp.le hp' (by rw [abs_mul, hσ, one_mul]; exact hx)).trans
      (Real.exp_le_exp.mpr (le_of_eq ?_))
    rw [mul_pow, hσ2]
    simp only [x]
    field_simp
    ring
  have h₁ := key 1 (by simp)
  have h₂ := key (-1) (by simp)
  have hall : (1:ℝ) = mass (weight fun _ : Fin m => bern p) (fun T => Usual p t T ∨
      (t*m ≤ 1 * (ones T - p*m) ∨ t*m ≤ -1 * (ones T - p*m))) := by
    refine hl.sum_one.symm.trans (sum_congr rfl fun T _ => (ite_eq_left ?_).symm)
    by_cases h : Usual p t T
    · exact Or.inl h
    · unfold Usual at h
      rw [not_le, lt_abs] at h
      rcases h with h | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  have h₃ : (1:ℝ) ≤ usualMass p t m +
      (mass (weight fun _ : Fin m => bern p) (fun T => t*m ≤ 1 * (ones T - p*m)) +
       mass (weight fun _ : Fin m => bern p) (fun T => t*m ≤ -1 * (ones T - p*m))) := by
    unfold usualMass
    refine le_trans hall.le ((mass_or_le hl.nonneg (Usual p t) fun T =>
      t*m ≤ 1 * (ones T - p*m) ∨ t*m ≤ -1 * (ones T - p*m)).trans
      (add_le_add_right (mass_or_le hl.nonneg _ _) _))
  linarith

/-- The largest conditional probability of a word. -/
theorem cond_le (hp : 0 < p) (hp' : p < 1/2) (hZ : 1/2 ≤ usualMass p t m)
    (T : Fin m → Bool) :
    cond p t T ≤ 2 * Real.exp ((p * Real.log p + (1-p) * Real.log (1-p) +
      t * (Real.log (1-p) - Real.log p)) * m) := by
  unfold cond
  split
  next h =>
    have hq : 0 < 1 - p := by linarith
    have hone : ones T ≤ m := by
      have := card_filter_le (univ : Finset (Fin m)) fun i => T i = true
      simpa [ones] using this
    have hw : weight (fun _ : Fin m => bern p) T =
        Real.exp (ones T * Real.log p + (m - ones T : ℕ) * Real.log (1-p)) := by
      unfold weight bern
      rw [prod_ite, prod_const, prod_const, Real.exp_add, mul_comm (ones T : ℝ),
        mul_comm ((m - ones T : ℕ) : ℝ), Real.exp_mul, Real.exp_mul, Real.exp_log hp,
        Real.exp_log hq, Real.rpow_natCast, Real.rpow_natCast]
      congr 2
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]
      simp [ones]
    rw [hw, div_le_iff₀ (by linarith)]
    have hlog : Real.log p ≤ Real.log (1-p) := Real.log_le_log hp (by linarith)
    have h₁ : Real.exp (ones T * Real.log p + (m - ones T : ℕ) * Real.log (1-p)) ≤
        Real.exp ((p * Real.log p + (1-p) * Real.log (1-p) +
          t * (Real.log (1-p) - Real.log p)) * m) := by
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub hone]
      have h₂ := (abs_le.mp h).1
      nlinarith
    have h₃ := Real.exp_pos ((p * Real.log p + (1-p) * Real.log (1-p) +
          t * (Real.log (1-p) - Real.log p)) * m)
    nlinarith
  next => positivity

end FiniteMath.SecondTerm
end

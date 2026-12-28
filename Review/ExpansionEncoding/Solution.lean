module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace FiniteMath.Review.ExpansionIndex.Encoding

open Finset
noncomputable section

variable {q : ℕ} [NeZero q]

/-- Three outcomes with probabilities 1−β/2, β/4 and β/4. -/
def letter (j : Fin 3) : ℤ := if j = 0 then 0 else if j = 1 then 1 else -1

def weight (β : ℝ) (j : Fin 3) : ℝ := if j = 0 then 1 - β / 2 else β / 4

def wordWeight {i : ℕ} (β : ℝ) (a : Fin i → Fin 3) : ℝ := ∏ j, weight β (a j)

def wordValue {i : ℕ} (v : ℕ → ZMod q) (a : Fin i → Fin 3) : ZMod q :=
  ∑ j, (letter (a j) : ZMod q) * v j.val

/-- Only the first i entries of v occur in this finite sum. -/
def mass (β : ℝ) (v : ℕ → ZMod q) (i : ℕ) (x : ZMod q) : ℝ :=
  ∑ a : Fin i → Fin 3, if wordValue v a = x then wordWeight β a else 0

def factor (β : ℝ) (x : ZMod q) : ℝ :=
  1 - β / 2 + β / 2 * (ZMod.stdAddChar x).re

open Classical in
/-- Actual probability of satisfying the modular triangular equations.
Only strict prefixes are sampled. Free positions have no test. -/
def hit (β : ℝ) (v : ℕ → ZMod q) {m : ℕ} (F : Finset (Fin m)) : ℝ :=
  ∑ a : (i : Fin m) → Fin i.val → Fin 3,
    if ∀ i, i ∉ F → wordValue v (a i) = v i.val then
      ∏ i, wordWeight β (a i)
    else 0

private lemma sum_wordWeight (β : ℝ) (i : ℕ) :
    (∑ a : Fin i → Fin 3, wordWeight β a) = 1 := by
  have h : ∑ j : Fin 3, weight β j = 1 := by
    simp [Fin.sum_univ_three, weight]
    ring
  simpa only [wordWeight, h, prod_const_one] using
    (Fintype.prod_sum (κ := fun _ : Fin i => Fin 3) (fun _ j => weight β j)).symm

omit [NeZero q] in
private lemma mass_zero (β : ℝ) (v : ℕ → ZMod q) (x : ZMod q) :
    mass β v 0 x = if 0 = x then 1 else 0 := by
  simp [mass, wordValue, wordWeight]

omit [NeZero q] in
private lemma mass_step (β : ℝ) (v : ℕ → ZMod q) (i : ℕ) (x : ZMod q) :
    mass β v (i+1) x =
      (1 - β / 2) * mass β v i x + β / 4 * mass β v i (x - v i) +
        β / 4 * mass β v i (x + v i) := by
  let g := fun a : Fin (i+1) → Fin 3 =>
    if wordValue v a = x then wordWeight β a else 0
  have aux (j : Fin 3) :
      (∑ a : Fin i → Fin 3, g (Fin.snoc a j)) =
        weight β j * mass β v i (x - (letter j : ZMod q) * v i) := by
    rw [mass, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hv : wordValue v (Fin.snoc a j) = wordValue v a + (letter j : ZMod q) * v i := by
      unfold wordValue
      rw [Fin.sum_univ_castSucc]
      simp
    have hw : wordWeight β (Fin.snoc a j) = wordWeight β a * weight β j := by
      unfold wordWeight
      rw [Fin.prod_univ_castSucc]
      simp
    simp only [g, hv, hw, ← eq_sub_iff_add_eq, ite_mul, zero_mul, mul_comm (weight β j)]
  change (∑ a, g a) = _
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (i+1) => Fin 3)) g,
    Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, aux, Fin.sum_univ_three]
  norm_num [letter, weight, sub_neg_eq_add]

private lemma orthogonal (x : ZMod q) :
    (∑ h : ZMod q, (ZMod.stdAddChar (h * x)).re) = if 0 = x then (q : ℝ) else 0 := by
  by_cases hx : 0 = x
  · subst x
    simp [ZMod.card]
  · rw [ite_eq_right hx]
    let χ : AddChar (ZMod q) ℂ :=
      ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulRight x)
    have hχ : χ ≠ 0 := by
      intro hz
      apply hx
      apply ZMod.injective_stdAddChar
      have h1 : χ 1 = ZMod.stdAddChar x := by
        change ZMod.stdAddChar (1 * x) = _
        rw [one_mul]
      rw [← h1, hz, AddChar.zero_apply, AddChar.map_zero_eq_one]
    change (∑ h : ZMod q, (χ h).re) = 0
    rw [← Complex.re_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr hχ, Complex.zero_re]

/-- Fourier inversion for the actual finite product weights. -/
theorem fourier_mass (β : ℝ) (v : ℕ → ZMod q) (i : ℕ) (x : ZMod q) :
    q * mass β v i x =
      ∑ h : ZMod q, (∏ j ∈ range i, factor β (h * v j)) * (ZMod.stdAddChar (h * x)).re := by
  induction i generalizing x with
  | zero =>
    simp only [mass_zero, range_zero, prod_empty, one_mul, orthogonal]
    split <;> simp
  | succ i ih =>
    rw [mass_step, mul_add, mul_add, mul_left_comm (q : ℝ) (1 - β/2),
      mul_left_comm (q : ℝ) (β/4), mul_left_comm (q : ℝ) (β/4),
      ih, ih, ih, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [prod_range_succ, mul_sub, mul_add, sub_eq_add_neg (h * x), AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    simp only [factor, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

private lemma factor_bounds {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (x : ZMod q) :
    0 ≤ factor β x ∧ factor β x ≤ 1 := by
  have h := Complex.abs_re_le_norm (ZMod.stdAddChar x)
  rw [AddChar.norm_apply, abs_le] at h
  unfold factor
  constructor
  · nlinarith [mul_nonneg hβ (sub_nonneg.mpr h.1)]
  · nlinarith [mul_nonneg hβ (sub_nonneg.mpr h.2)]

private lemma mass_neg (β : ℝ) (v : ℕ → ZMod q) (i : ℕ) (x : ZMod q) :
    mass β v i (-x) = mass β v i x := by
  apply mul_left_cancel₀ (show (q : ℝ) ≠ 0 by exact_mod_cast NeZero.ne q)
  simp only [fourier_mass, mul_neg, AddChar.map_neg_eq_conj, Complex.conj_re]

/-- Prefix zero atoms decrease at every step, including order two. -/
theorem mass_antitone {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (v : ℕ → ZMod q) :
    Antitone fun i => mass β v i 0 := by
  refine antitone_nat_of_succ_le fun i => ?_
  change mass β v (i+1) 0 ≤ mass β v i 0
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < q by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
  simp only [fourier_mass, mul_zero, AddChar.map_zero_eq_one, Complex.one_re, mul_one]
  refine sum_le_sum fun t _ => ?_
  rw [prod_range_succ]
  exact mul_le_of_le_one_right (prod_nonneg fun j _ => (factor_bounds hβ hβ' _).1)
    (factor_bounds hβ hβ' _).2

/-- The nonfree step probability uses the actual signed prefix law. -/
theorem nonfree_hit {β P : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    {m i : ℕ} (hi : i < m) (v : ℕ → ZMod q)
    (hlast : 4 * P ≤ mass β v m 0)
    (h : (1 - β / 4) * mass β v i 0 ≤ mass β v (i+1) 0) :
    2 * P ≤ mass β v i (v i) := by
  rw [mass_step, zero_sub, zero_add, mass_neg] at h
  have hmin : 4 * P ≤ mass β v i 0 :=
    hlast.trans (mass_antitone hβ.le hβ' v hi.le)
  apply le_of_mul_le_mul_left _ hβ
  linarith only [h, mul_le_mul_of_nonneg_left hmin hβ.le]

/-- The first nonzero entry must be free. -/
theorem first_free {β : ℝ} (hβ : 0 < β) (v : ℕ → ZMod q) (i : ℕ)
    (hz : ∀ j < i, v j = 0) (hi : v i ≠ 0) :
    mass β v (i+1) 0 < (1 - β / 4) * mass β v i 0 := by
  have he (a : Fin i → Fin 3) : wordValue v a = 0 :=
    sum_eq_zero fun j _ => by rw [hz j j.isLt, mul_zero]
  have h0 : mass β v i 0 = 1 := by simp only [mass, he, ↓reduceIte, sum_wordWeight]
  have h1 : mass β v i (v i) = 0 := by simp [mass, he, Ne.symm hi]
  rw [mass_step, zero_sub, zero_add, mass_neg, h0, h1]
  linarith

open Classical in
/-- Free positions are fixed from v and the probability law, before any sampling. -/
def cuts (β : ℝ) (v : ℕ → ZMod q) (m : ℕ) : Finset (Fin m) :=
  univ.filter (fun i => mass β v (i.val+1) 0 < (1 - β / 4) * mass β v i.val 0)

private lemma telescope {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (v : ℕ → ZMod q) (m : ℕ) :
    mass β v m 0 ≤ (1 - β / 4) ^ (cuts β v m).card := by
  classical
  let ratio (i : ℕ) : ℝ :=
    if mass β v (i+1) 0 < (1 - β / 4) * mass β v i 0 then 1 - β / 4 else 1
  have bound (j : ℕ) : mass β v j 0 ≤ ∏ i ∈ range j, ratio i := by
    induction j with
    | zero => simp [mass_zero]
    | succ j ih =>
      rw [prod_range_succ, mul_comm]
      have h : mass β v (j+1) 0 ≤ ratio j * mass β v j 0 := by
        dsimp [ratio]
        split
        · exact le_of_lt ‹_›
        · rw [one_mul]
          exact mass_antitone hβ hβ' v (Nat.le_succ j)
      exact h.trans (mul_le_mul_of_nonneg_left ih (by unfold ratio; split <;> linarith))
  refine (bound m).trans_eq ?_
  rw [← Fin.prod_univ_eq_prod_range ratio m]
  rw [← prod_const (s := cuts β v m)]
  unfold cuts
  rw [prod_filter]

/-- An explicit logarithmic bound for the number of independent coordinates. -/
theorem free_count {β κ : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (v : ℕ → ZMod q) (m : ℕ)
    (h : Real.exp (-(κ * m)) ≤ mass β v m 0) :
    ((cuts β v m).card : ℝ) * (-Real.log (1 - β / 4)) ≤ κ * m := by
  have hr := Real.log_le_log (Real.exp_pos _) (h.trans (telescope hβ hβ' v m))
  rw [Real.log_exp, Real.log_pow] at hr
  linarith

omit [NeZero q] in
private lemma hit_product (β : ℝ) (v : ℕ → ZMod q) {m : ℕ} (F : Finset (Fin m)) :
    hit β v F = ∏ i ∈ Fᶜ, mass β v i.val (v i.val) := by
  classical
  let cost (i : Fin m) (a : Fin i.val → Fin 3) :=
    if i ∉ F → wordValue v a = v i.val then wordWeight β a else 0
  have h (i : Fin m) :
      (∑ a : Fin i.val → Fin 3, cost i a) =
        if i ∈ Fᶜ then mass β v i.val (v i.val) else 1 := by
    by_cases hi : i ∈ F
    · simp [cost, hi, sum_wordWeight]
    · simp [cost, hi, mass]
  have ht : hit β v F = ∏ i, ∑ a, cost i a := by
    rw [Fintype.prod_sum]
    unfold hit
    refine sum_congr rfl fun a _ => ?_
    dsimp only [cost]
    rw [Fintype.prod_ite_zero]
    congr 1
  rw [ht]
  simp_rw [h]
  rw [prod_ite_mem, univ_inter]

/-- Joint lower bound without conditioning on the sampled matrix of letters. -/
theorem simultaneous_hit {β P : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) (hP : 0 ≤ P)
    (v : ℕ → ZMod q) (m : ℕ) (hlast : 4 * P ≤ mass β v m 0) :
    (2 * P) ^ (m - (cuts β v m).card) ≤ hit β v (cuts β v m) := by
  classical
  rw [hit_product]
  have hl : (2 * P) ^ (m - (cuts β v m).card) = ∏ _i ∈ (cuts β v m)ᶜ, 2 * P := by
    simp [card_compl]
  rw [hl]
  apply prod_le_prod₀ (fun _ _ => mul_nonneg (by norm_num) hP)
  intro i hi
  have hn := mem_compl.mp hi
  simp only [cuts, mem_filter, mem_univ, true_and, not_lt] at hn
  exact nonfree_hit hβ hβ' i.isLt v hlast hn

private lemma letter_nonneg {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (i : Fin 3) :
    0 ≤ weight β i := by
  unfold weight
  split <;> linarith

/-- Total mass and nonnegativity of the auxiliary product on all prefix choices. -/
theorem triangular_law {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (m : ℕ) :
    (∀ a : (i : Fin m) → Fin i.val → Fin 3, 0 ≤ ∏ i, wordWeight β (a i)) ∧
    (∑ a : (i : Fin m) → Fin i.val → Fin 3, ∏ i, wordWeight β (a i)) = 1 := by
  constructor
  · exact fun _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => letter_nonneg hβ hβ' _
  · rw [← Fintype.prod_sum (κ := fun i : Fin m => Fin i.val → Fin 3)
        (fun _ a => wordWeight β a)]
    simp [sum_wordWeight]

/-- Nonnegative Fourier factors force the largest atom to be at zero. -/
theorem maximal_zero {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (v : ℕ → ZMod q) (m : ℕ) (x : ZMod q) :
    mass β v m x ≤ mass β v m 0 := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < q by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
  simp only [fourier_mass, mul_zero, AddChar.map_zero_eq_one, Complex.one_re, mul_one]
  refine sum_le_sum fun t _ => ?_
  apply mul_le_of_le_one_right (prod_nonneg fun _ _ => (factor_bounds hβ hβ' _).1)
  exact (Complex.re_le_norm _).trans_eq (AddChar.norm_apply _ _)

variable {Q : ℕ} [NeZero Q]

omit [NeZero q] in
private lemma wordValue_cast (w : ℕ → ℤ) (i : ℕ) (a : Fin i → Fin 3) :
    wordValue (q := q) (fun j => w j) a = (↑(∑ j, letter (a j) * w j.val) : ZMod q) := by
  simp [wordValue]

omit [NeZero Q] in
/-- At most a factor of two is lost on passing back to the original modulus.
The integer sum is in one of at most two residue classes. -/
theorem doubled_order {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (w : ℕ → ℤ) (m : ℕ)
    (hdiv : q ∣ 2 * Q) :
    mass β (q := Q) (fun j => w j) m 0 ≤ 2 * mass β (q := q) (fun j => w j) m 0 := by
  let v : ℕ → ZMod q := fun j => w j
  let u : ℕ → ZMod Q := fun j => w j
  rw [two_mul]
  refine le_trans (b := mass β v m 0 + mass β v m (Q : ZMod q)) ?_
    (add_le_add le_rfl (maximal_zero hβ hβ' v m _))
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hp : 0 ≤ wordWeight β a := prod_nonneg fun _ _ => letter_nonneg hβ hβ' _
  have hor (hz : wordValue u a = 0) : wordValue v a = 0 ∨ wordValue v a = (Q : ZMod q) := by
    unfold u at hz
    unfold v
    rw [wordValue_cast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    rw [wordValue_cast]
    obtain ⟨k,hk⟩ := hz
    have hzero : (2 : ZMod q) * Q = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (2 * Q) q).mpr hdiv
    rw [hk, Int.cast_mul, Int.cast_natCast]
    rcases Int.even_or_odd k with ⟨l,hl⟩ | ⟨l,hl⟩
    · left
      rw [hl, Int.cast_add]
      linear_combination (l : ZMod q) * hzero
    · right
      rw [hl, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
      linear_combination (l : ZMod q) * hzero
  split_ifs <;> first | linarith | grind

open scoped Real

private lemma one_sub_re_le (x : ZMod Q) :
    1 - (ZMod.stdAddChar x).re ≤ 2 * π ^ 2 * ‖ZMod.toAddCircle x‖ ^ 2 := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, ZMod.toAddCircle_apply, UnitAddCircle.norm_eq, sq_abs]
  let t : ℝ := x.val / (Q : ℝ)
  have h := Real.one_sub_sq_div_two_le_cos (x := 2 * π * (t - ↑(round t)))
  rw [show 2 * π * (t - ↑(round t)) = 2 * π * t - ↑(round t) * (2 * π) by ring,
    Real.cos_sub_int_mul_two_pi] at h
  change 1 - Real.cos (2 * π * t) ≤ 2 * π ^ 2 * (t - ↑(round t)) ^ 2
  linarith only [h]


private lemma lower_factor {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 2)
    (x : ZMod Q) :
    Real.exp (-(2 * β * π^2) * ‖ZMod.toAddCircle x‖^2) ≤ factor β x := by
  let t := β / 2 * (1 - (ZMod.stdAddChar x).re)
  have hr := Complex.abs_re_le_norm (ZMod.stdAddChar x)
  rw [AddChar.norm_apply, abs_le] at hr
  have ht : 0 ≤ t := mul_nonneg (by linarith) (by linarith [hr.2])
  have hs : t ≤ 1 / 2 := by
    have hv := mul_le_mul_of_nonneg_left
      (show 1 - (ZMod.stdAddChar x).re ≤ 2 by linarith [hr.1]) hβ
    dsimp [t]
    linarith
  have hl : 2 * t ≤ 2 * β * π^2 * ‖ZMod.toAddCircle x‖^2 := by
    dsimp [t]
    linarith only [mul_le_mul_of_nonneg_left (one_sub_re_le x) hβ]
  calc
    _ ≤ Real.exp (-(2*t)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 - t := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      calc
        (1 : ℝ) ≤ (1-t)*(2*t+1) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
    _ = _ := by unfold factor t; ring

/-- Auxiliary lower envelope at the original modulus. -/
theorem lower_envelope {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 2)
    (w : ℕ → ℤ) (m : ℕ) (hdiv : q ∣ 2 * Q) :
    (∑ h : ZMod Q, Real.exp (-(2 * β * π^2) *
      ∑ i : Fin m, ‖ZMod.toAddCircle (h * (w i.val : ZMod Q))‖^2)) / (2 * (Q : ℝ)) ≤
      mass β (q := q) (fun j => w j) m 0 := by
  have hpos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (Q : ℝ) * mass β (q := Q) (fun j => w j) m 0 := by
      simp only [fourier_mass, mul_zero, AddChar.map_zero_eq_one, Complex.one_re, mul_one]
      refine sum_le_sum fun h _ => ?_
      rw [Finset.mul_sum, Real.exp_sum, ← Fin.prod_univ_eq_prod_range
        (fun j => factor β (h * (w j : ZMod Q))) m]
      apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      exact fun i _ => lower_factor hβ hβ' _
    _ ≤ (Q : ℝ) * (2 * mass β (q := q) (fun j => w j) m 0) :=
      mul_le_mul_of_nonneg_left (doubled_order hβ (by linarith) w m hdiv) hpos.le
    _ = _ := by ring

end

#print axioms fourier_mass
#print axioms mass_antitone
#print axioms nonfree_hit
#print axioms first_free
#print axioms free_count
#print axioms simultaneous_hit
#print axioms triangular_law
#print axioms maximal_zero
#print axioms doubled_order
#print axioms lower_envelope

end FiniteMath.Review.ExpansionIndex.Encoding

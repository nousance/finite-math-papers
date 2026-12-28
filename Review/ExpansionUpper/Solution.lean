module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Fourier upper bound for a product of ternary variables

The three letters of Fin 3 encode 0, 1 and -1 in that order. An integer
coefficient vector gives a residue modulo q. Doubling the frequencies moves
the resulting Gaussian bound to the smaller modulus q / gcd(2,q).
-/

namespace FiniteMath.Review.ExpansionIndex.Upper

open scoped Real ComplexConjugate
open Finset

private lemma average_on_same_image {G H T : Type*} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup T] [Fintype G] [Fintype H]
    (u : G →+ T) (v : H →+ T)
    (hu : ∀ x, ∃ y, u x = v y) (hv : ∀ y, ∃ x, u x = v y) (f : T → ℝ) :
    (∑ x, f (u x)) / (Fintype.card G : ℝ) =
    (∑ y, f (v y)) / (Fintype.card H : ℝ) := by
  -- Sum f(u x + v y) in the two possible orders. Each inner sum is a translate.
  have hx (y : H) : ∑ x, f (u x + v y) = ∑ x, f (u x) := by
    obtain ⟨a, ha⟩ := hv y
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => by
      change f (u x + v y) = f (u (x + a))
      rw [map_add, ha]
  have hy (x : G) : ∑ y, f (u x + v y) = ∑ y, f (v y) := by
    obtain ⟨b, hb⟩ := hu x
    exact Fintype.sum_equiv (Equiv.addLeft b) _ _ fun y => by
      change f (u x + v y) = f (v (b + y))
      rw [map_add, hb]
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
  rw [div_eq_div_iff hG.ne' hH.ne']
  calc
    _ = ∑ y : H, ∑ x, f (u x + v y) := by simp_rw [hx]; simp [mul_comm]
    _ = ∑ x : G, ∑ y, f (u x + v y) := Finset.sum_comm
    _ = _ := by simp_rw [hy]; simp [mul_comm]

variable {q Q : ℕ} [NeZero q] [NeZero Q]

/-- For every function on the unit additive circle, averaging at the
doubled frequencies modulo q equals averaging once at each frequency
modulo q / gcd(2,q). This includes q = 1 and q = 2. -/
theorem double_frequency_average (hQ : Q = q / Nat.gcd 2 q) (f : UnitAddCircle → ℝ) :
    (∑ x : ZMod q, f (ZMod.toAddCircle (2 * x))) / (q : ℝ) =
    (∑ y : ZMod Q, f (ZMod.toAddCircle y)) / (Q : ℝ) := by
  -- Cancelling the common factor makes a a unit modulo Q.
  let a := 2 / Nat.gcd 2 q
  have hcop : Nat.Coprime a Q := by
    rw [hQ]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left q (by decide))
  have hscale : 2 * Q = a * q := by
    have hq : Nat.gcd 2 q * Q = q := by rw [hQ]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right 2 q)
    have ha : Nat.gcd 2 q * a = 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left 2 q)
    calc
      _ = (Nat.gcd 2 q * a) * Q := by rw [ha]
      _ = a * (Nat.gcd 2 q * Q) := by ac_rfl
      _ = _ := by rw [hq]
  let u := (ZMod.toAddCircle (N := q)).comp (AddMonoidHom.mulLeft (2 : ZMod q))
  let v := ZMod.toAddCircle (N := Q)
  have hnat (j : ℕ) : u (j : ZMod q) = v ((a : ZMod Q) * (j : ZMod Q)) := by
    change ZMod.toAddCircle (2 * (j : ZMod q)) = ZMod.toAddCircle ((a : ZMod Q) * (j : ZMod Q))
    rw [← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.toAddCircle_natCast,
      ZMod.toAddCircle_natCast]
    apply congrArg (fun t : ℝ => (t : UnitAddCircle))
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
    rw [div_eq_div_iff hq0 hQ0]
    exact_mod_cast (show 2 * j * Q = a * j * q by
      calc
        _ = 2 * Q * j := by ac_rfl
        _ = a * q * j := by rw [hscale]
        _ = _ := by ac_rfl)
  have hu (x : ZMod q) : ∃ y, u x = v y := by
    exact ⟨_, by simpa only [ZMod.natCast_zmod_val] using hnat x.val⟩
  have hv (y : ZMod Q) : ∃ x, u x = v y := by
    let b := ZMod.unitOfCoprime a hcop
    let z := (↑b⁻¹ : ZMod Q) * y
    refine ⟨(z.val : ZMod q), ?_⟩
    rw [hnat, ZMod.natCast_zmod_val]
    change v ((b : ZMod Q) * ((↑b⁻¹ : ZMod Q) * y)) = v y
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h := average_on_same_image u v hu hv f
  rw [ZMod.card, ZMod.card] at h
  exact h

private lemma re_defect (x : ZMod q) :
    8 * ‖ZMod.toAddCircle x‖ ^ 2 ≤ 1 - (ZMod.stdAddChar x).re := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, ZMod.toAddCircle_apply, UnitAddCircle.norm_eq, sq_abs]
  let t : ℝ := x.val / (q : ℝ)
  have hab : |2 * π * (t - ↑(round t))| ≤ π := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    linarith only [mul_le_mul_of_nonneg_left (abs_sub_round t)
      (by positivity : (0 : ℝ) ≤ 2 * π)]
  have hcos := Real.cos_le_one_sub_mul_cos_sq hab
  have hshift : Real.cos (2 * π * (t - ↑(round t))) = Real.cos (2 * π * t) := by
    rw [show 2 * π * (t - ↑(round t)) = 2 * π * t - ↑(round t) * (2 * π) by ring,
      Real.cos_sub_int_mul_two_pi]
  have heq : 2 / π ^ 2 * (2 * π * (t - ↑(round t))) ^ 2 = 8 * (t - ↑(round t)) ^ 2 := by
    field_simp
    ring
  rw [hshift, heq] at hcos
  change 8 * (t - ↑(round t)) ^ 2 ≤ 1 - Real.cos (2 * π * t)
  linarith only [hcos]

private lemma norm_sq_identity (z : ℂ) (hz : ‖z‖ = 1) (r p m : ℝ)
    (hsum : r + p + m = 1) :
    ‖(r : ℂ) + p * z + m * conj z‖ ^ 2 =
      1 - 2 * p * m * (1 - (z * z).re) - 2 * r * (p + m) * (1 - z.re) := by
  have hz' : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  linear_combination (p ^ 2 + m ^ 2) * hz' + (r + p + m + 1) * hsum

/-- The modulus of one ternary Fourier factor is bounded by a Gaussian
at twice the frequency whenever both sign probabilities are at least 1/4. -/
theorem ternary_factor_bound (x : ZMod q) (r p m : ℝ)
    (hr : 0 ≤ r) (hp : 1 / 4 ≤ p) (hm : 1 / 4 ≤ m) (hsum : r + p + m = 1) :
    ‖(r : ℂ) + p * ZMod.stdAddChar x + m * ZMod.stdAddChar (-x)‖ ≤
      Real.exp (-(‖ZMod.toAddCircle (2 * x)‖ ^ 2) / 2) := by
  let z := ZMod.stdAddChar x
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hneg : ZMod.stdAddChar (-x) = conj z := by
    rw [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    rfl
  have htwo : ZMod.stdAddChar (2 * x) = z * z := by rw [two_mul, AddChar.map_add_eq_mul]
  have hD := re_defect (2 * x)
  rw [htwo] at hD
  have hpm : (1 : ℝ) / 8 ≤ 2 * p * m := by
    nlinarith only [hp, hm, mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hm)]
  have hpos : 0 ≤ 1 - (z * z).re :=
    (by positivity : 0 ≤ 8 * ‖ZMod.toAddCircle (2 * x)‖ ^ 2).trans hD
  have hf := mul_le_mul_of_nonneg_right hpm hpos
  have hr' : 0 ≤ 2 * r * (p + m) * (1 - z.re) := by
    apply mul_nonneg _ (sub_nonneg.mpr ((Complex.re_le_norm z).trans hz.le))
    exact mul_nonneg (by positivity) (by linarith only [hp, hm])
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [hneg, norm_sq_identity z hz r p m hsum, sq (Real.exp _), ← Real.exp_add]
  linarith only [hD, hf, hr', Real.add_one_le_exp (-(‖ZMod.toAddCircle (2 * x)‖ ^ 2) / 2 +
    -(‖ZMod.toAddCircle (2 * x)‖ ^ 2) / 2)]

private lemma additive_char_sum {M : Type*} [AddCommGroup M] (ψ : AddChar M ℂ)
    {ι : Type*} (S : Finset ι) (u : ι → M) :
    ψ (∑ i ∈ S, u i) = ∏ i ∈ S, ψ (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, ih, Finset.prod_insert hi]

private lemma sum_char_indicator (q : ℕ) [NeZero q] (u : ℤ) :
    ∑ h : ZMod q, ZMod.stdAddChar (h * (u : ZMod q)) =
      if (q : ℤ) ∣ u then (q : ℂ) else 0 := by
  by_cases hq : (q : ℤ) ∣ u
  · rw [ite_eq_left hq]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hq
    simp [hq, ZMod.card]
  rw [ite_eq_right hq]
  let ψ := ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulRight (u : ZMod q))
  change ∑ h : ZMod q, ψ h = 0
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  intro h
  apply hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply ZMod.injective_stdAddChar
  have hone : ψ (1 : ZMod q) = 1 := by rw [h, AddChar.zero_apply]
  change ZMod.stdAddChar (1 * (u : ZMod q)) = 1 at hone
  rwa [one_mul, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at hone

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite Fourier inversion at residue zero with the product weights
written out. The coefficient vector and the alphabet values are integers. -/
theorem product_fourier_identity (q : ℕ) [NeZero q] {α : Type*} [Fintype α]
    (v : ι → ℤ) (letter : α → ℤ) (mass : α → ℝ) :
    (q : ℝ) * (∑ w : ι → α,
      if (q : ℤ) ∣ ∑ i, v i * letter (w i) then ∏ i, mass (w i) else 0) =
    ∑ h : ZMod q, (∏ i, ∑ a, (mass a : ℂ) *
      ZMod.stdAddChar (h * (v i : ZMod q) * (letter a : ZMod q))).re := by
  have hterm (h : ZMod q) (w : ι → α) :
      (∏ i, (mass (w i) : ℂ) * ZMod.stdAddChar
        (h * (v i : ZMod q) * (letter (w i) : ZMod q))) =
      (∏ i, (mass (w i) : ℂ)) *
        ZMod.stdAddChar (h * ((∑ i, v i * letter (w i) : ℤ) : ZMod q)) := by
    rw [Finset.prod_mul_distrib, ← additive_char_sum, Int.cast_sum, Finset.mul_sum]
    simp only [Int.cast_mul, mul_assoc]
  rw [← Complex.re_sum]
  simp_rw [Fintype.prod_sum (κ := fun _ : ι => α), hterm]
  rw [Finset.sum_comm, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum, sum_char_indicator, ← Complex.ofReal_prod]
  split
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp [mul_comm]
  · simp

/-- The actual product mass of the modular zero event is bounded by the
Gaussian Fourier envelope at the reduced modulus. No primitivity or
nonzero support assumption on v is needed. -/
theorem ternary_upper_envelope (hQ : Q = q / Nat.gcd 2 q)
    (v : ι → ℤ) (r p m : ℝ)
    (hr : 0 ≤ r) (hp : 1 / 4 ≤ p) (hm : 1 / 4 ≤ m) (hsum : r + p + m = 1) :
    (∑ w : ι → Fin 3,
      if (q : ℤ) ∣ ∑ i, v i * ![(0 : ℤ), 1, -1] (w i)
      then ∏ i, ![r, p, m] (w i) else 0) ≤
    (∑ h : ZMod Q, Real.exp (-(∑ i, ‖ZMod.toAddCircle (h * (v i : ZMod Q))‖ ^ 2) / 2)) /
      (Q : ℝ) := by
  let a := ![(0 : ℤ), 1, -1]
  let b := ![r, p, m]
  let F (t : UnitAddCircle) := Real.exp (-(∑ i, ‖v i • t‖ ^ 2) / 2)
  let g (y : ZMod q) := ∑ j : Fin 3, (b j : ℂ) * ZMod.stdAddChar (y * (a j : ZMod q))
  have hf (y : ZMod q) :
      ‖g y‖ ≤ Real.exp (-(‖ZMod.toAddCircle (2 * y)‖ ^ 2) / 2) := by
    unfold g
    rw [Fin.sum_univ_three]
    simp [a, b]
    exact ternary_factor_bound y r p m hr hp hm hsum
  have hprod (h : ZMod q) :
      (∏ i, g (h * (v i : ZMod q))).re ≤ F (ZMod.toAddCircle (2 * h)) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
      (fun i _ => hf (h * (v i : ZMod q)))).trans_eq ?_
    rw [← Real.exp_sum]
    unfold F
    simp only [← Finset.sum_div, Finset.sum_neg_distrib, ← map_zsmul, zsmul_eq_mul', mul_assoc]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  calc
    _ ≤ (∑ h : ZMod q, F (ZMod.toAddCircle (2 * h))) / (q : ℝ) := by
      rw [le_div_iff₀ hq0, mul_comm, product_fourier_identity]
      exact Finset.sum_le_sum fun h _ => hprod h
    _ = (∑ h : ZMod Q, F (ZMod.toAddCircle h)) / (Q : ℝ) := double_frequency_average hQ F
    _ = _ := by simp only [F, ← map_zsmul, zsmul_eq_mul']

#print axioms double_frequency_average
#print axioms ternary_factor_bound
#print axioms product_fourier_identity
#print axioms ternary_upper_envelope

end FiniteMath.Review.ExpansionIndex.Upper

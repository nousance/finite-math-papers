module

public import Review.ExpansionProof.Mask

@[expose] public section

/-!
# Exponentially rare masks

We take an exponential moment of the zero count in each row and column.
For any fixed allowed density `a > 0`, the tilt `t = 5/a` costs at most a
factor of two per entry once `ρ ≤ exp (-t)`. The bound is uniform in the
sign bias since the mask law is independent of the signs.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter Real
open scoped Classical

variable {m l : ℕ}

private theorem sum_signWeight (δ : ℝ) :
    ∑ x : Sample m l, weight 0 (1/2+δ) (1/2-δ) x = 1 := by
  let w : Fin 3 → ℝ := ![0, 1/2+δ, 1/2-δ]
  have h : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
  unfold weight colMass
  rw [← Fintype.prod_sum (fun (_ : Fin l) (y : Word m) => ∏ i, w (y i))]
  simp_rw [← Fintype.prod_sum (fun (_ : Fin m) => w), h]
  simp

/-- The support alone has a product Bernoulli law, independent of the bias. -/
theorem prob_mask (ρ δ : ℝ) (E : Mask m l → Prop) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x => E (mask x)) =
      ∑ Z, if E Z then maskWeight ρ Z else 0 := by
  unfold prob
  have h := sum_mask ρ δ (fun x => if E (mask x) then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  refine Fintype.sum_congr _ _ fun Z => ?_
  have hh : ∀ x : Sample m l,
      (if E (mask (masked Z x)) then weight 0 (1/2+δ) (1/2-δ) x else 0) =
      if E Z then weight 0 (1/2+δ) (1/2-δ) x else 0 := by
    intro x
    by_cases hx : weight 0 (1/2+δ) (1/2-δ) x = 0
    · simp only [hx, ite_self]
    · rw [mask_masked_of_weight_ne_zero Z hx]
  simp_rw [hh]
  by_cases hZ : E Z
  · simp only [ite_eq_left hZ, sum_signWeight, mul_one]
  · simp [hZ]

private theorem mask_col_marginal (ρ : ℝ) (j : Fin l) (f : MaskCol m → ℝ) :
    ∑ Z : Mask m l, maskWeight ρ Z * f (Z j) =
      ∑ z : MaskCol m, (∏ i, if z i then 1 - ρ else ρ) * f z := by
  let w (z : MaskCol m) := ∏ i, if z i then 1-ρ else ρ
  have hw : ∑ z, w z = 1 := by
    unfold w
    rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then 1-ρ else ρ)]
    simp
  let g (k : Fin l) (z : MaskCol m) := w z * if k = j then f z else 1
  calc
    _ = ∑ Z : Mask m l, ∏ k, g k (Z k) := by
      refine Fintype.sum_congr _ _ fun Z => ?_
      simp only [g, prod_mul_distrib, Fintype.prod_ite_eq', maskWeight, w]
    _ = ∏ k, ∑ z, g k z := (Fintype.prod_sum g).symm
    _ = _ := by
      rw [prod_eq_single j]
      · simp [g, w]
      · intro k _ hk
        simp [g, hk, hw]
      · simp

private def zeroMoment (t : ℝ) (z : MaskCol m) : ℝ :=
  exp (((univ.filter fun i => z i = false).card : ℝ) * t)

private theorem mask_col_moment (ρ t : ℝ) (j : Fin l) :
    ∑ Z : Mask m l, maskWeight ρ Z * zeroMoment t (Z j) =
      (1-ρ + ρ*exp t)^m := by
  rw [mask_col_marginal ρ j (zeroMoment t)]
  let w (b : Bool) := (if b then 1-ρ else ρ) * (if b = false then exp t else 1)
  calc
    _ = ∑ z : MaskCol m, ∏ i, w (z i) := by
      refine Fintype.sum_congr _ _ fun z => ?_
      unfold w zeroMoment
      rw [prod_mul_distrib, ← prod_filter, prod_const, exp_natCast_mul]
    _ = ∏ _ : Fin m, ∑ b, w b := (Fintype.prod_sum (fun (_ : Fin m) => w)).symm
    _ = _ := by simp [w]

private theorem mask_row_moment (ρ t : ℝ) (i : Fin m) :
    ∑ Z : Mask m l, maskWeight ρ Z * zeroMoment t (fun j => Z j i) =
      (1-ρ + ρ*exp t)^l := by
  rw [← mask_col_moment (m := l) ρ t i]
  refine sum_equiv (Equiv.piComm (fun (_ : Fin l) (_ : Fin m) => Bool))
    (fun _ => by simp) (fun Z _ => ?_)
  unfold maskWeight
  rw [Finset.prod_comm]
  rfl

private def maskMoment (t : ℝ) (Z : Mask m l) : ℝ :=
  (∑ j, zeroMoment t (Z j)) + ∑ i, zeroMoment t (fun j => Z j i)

private theorem maskMoment_nonneg (t : ℝ) (Z : Mask m l) :
    0 ≤ maskMoment t Z := by
  unfold maskMoment zeroMoment
  exact add_nonneg (sum_nonneg fun _ _ => (exp_pos _).le)
    (sum_nonneg fun _ _ => (exp_pos _).le)

private theorem le_maskMoment_of_bad {a t : ℝ} (ht : 0 ≤ t)
    (Z : Mask m l) (hZ : ¬MaskGood a Z) :
    exp (a*m*t) ≤ maskMoment t Z := by
  have hc : 0 ≤ ∑ j, zeroMoment t (Z j) :=
    sum_nonneg fun _ _ => (exp_pos _).le
  have hr : 0 ≤ ∑ i, zeroMoment t (fun j => Z j i) :=
    sum_nonneg fun _ _ => (exp_pos _).le
  rcases not_and_or.mp hZ with h|h
  · obtain ⟨j, hj⟩ := not_forall.mp h
    refine le_trans (b := zeroMoment t (Z j)) ?_
      ((single_le_sum (f := fun k => zeroMoment t (Z k))
        (fun _ _ => (exp_pos _).le) (mem_univ j)).trans (le_add_of_nonneg_right hr))
    exact exp_monotone (mul_le_mul_of_nonneg_right (le_of_not_ge hj) ht)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    refine le_trans (b := zeroMoment t (fun j => Z j i)) ?_
      ((single_le_sum (f := fun k => zeroMoment t (fun j => Z j k))
        (fun _ _ => (exp_pos _).le) (mem_univ i)).trans (le_add_of_nonneg_left hc))
    exact exp_monotone (mul_le_mul_of_nonneg_right (le_of_not_ge hi) ht)

private theorem sum_maskMoment (ρ t : ℝ) :
    ∑ Z : Mask m l, maskWeight ρ Z * maskMoment t Z =
      l * (1-ρ + ρ*exp t)^m + m * (1-ρ + ρ*exp t)^l := by
  simp only [maskMoment, mul_add, mul_sum, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    simp [mask_col_moment]
  · rw [sum_comm]
    simp [mask_row_moment]

/-- Exponential Markov bound for the union of all row and column exceptions. -/
theorem prob_bad_mask_mul_exp_le {ρ t : ℝ} (a δ : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ht : 0 ≤ t) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m l => ¬MaskGood a (mask x)) *
      exp (a*m*t) ≤ l * (1-ρ + ρ*exp t)^m + m * (1-ρ + ρ*exp t)^l := by
  rw [prob_mask ρ δ (fun Z => ¬MaskGood a Z), sum_mul, ← sum_maskMoment]
  refine sum_le_sum fun Z _ => ?_
  have hw := maskWeight_nonneg hρ hρ1 Z
  split
  · exact mul_le_mul_of_nonneg_left (le_maskMoment_of_bad ht Z ‹_›) hw
  · rw [zero_mul]
    exact mul_nonneg hw (maskMoment_nonneg t Z)

private theorem moment_pow_le {ρ t : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρt : ρ ≤ exp (-t)) (k : ℕ) :
    (1-ρ + ρ*exp t)^k ≤ exp k := by
  have h₁ := mul_le_mul_of_nonneg_right hρt (exp_pos t).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h₁
  have h₂ : 0 ≤ 1-ρ + ρ*exp t :=
    add_nonneg (sub_nonneg.mpr hρ1) (mul_nonneg hρ (exp_pos _).le)
  have h₃ : 1-ρ + ρ*exp t ≤ exp 1 := by linarith [add_one_le_exp 1]
  calc
    _ ≤ exp 1 ^ k := pow_le_pow_left₀ h₂ h₃ k
    _ = _ := by rw [← exp_natCast_mul, mul_one]

/-- A finite uniform bound for every positive dimension. -/
theorem prob_bad_mask_le {a ρ : ℝ} (ha : 0 < a) (hm : 1 ≤ m) (δ : ℝ)
    (hρ : 0 ≤ ρ) (hρt : ρ ≤ exp (-(5/a))) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => ¬MaskGood a (mask x)) ≤
      exp (-(m:ℝ)) := by
  have ht : 0 ≤ 5/a := by positivity
  have hρ1 := hρt.trans (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hpow := moment_pow_le hρ hρ1 hρt
  have hn : (1:ℝ) ≤ m := by exact_mod_cast hm
  apply (mul_le_mul_iff_left₀ (exp_pos (a*m*(5/a)))).mp
  refine (prob_bad_mask_mul_exp_le a δ hρ hρ1 ht).trans ?_
  calc
    _ ≤ ((m+1:ℕ) : ℝ) * exp ((m+1:ℕ) : ℝ) + m * exp ((m+1:ℕ) : ℝ) := by
      gcongr
      · exact (hpow m).trans (exp_monotone (by simp))
      · exact hpow (m+1)
    _ = (2*m+1) * exp ((m:ℝ)+1) := by push_cast; ring
    _ ≤ exp (2*m) * exp ((m:ℝ)+1) := by
      exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
    _ ≤ exp (-(m:ℝ)) * exp (a*m*(5/a)) := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      have h : a*m*(5/a) = 5*m := by field_simp
      linarith

theorem eventually_prob_bad_mask_le (a : ℝ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε →
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => ¬MaskGood a (mask x)) ≤
        exp (-(m:ℝ)) := by
  refine ⟨exp (-(5/a)), exp_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm ρ δ hρ hρt
  exact prob_bad_mask_le ha hm δ hρ hρt

end FiniteMath.Boundary
end

module

public import FiniteMath.FiniteLaw.JSSLengths
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Absorbing the layout, row and level counts at fixed defect

The first block alone gives an exponential saving for each exceptional
row. Charge enough such rows to reach the same exponent used for the
rare graphs. Both exponential terms then fit under the full-light rate.
All the remaining polynomial factors are absorbed by a single margin.
-/

noncomputable section
namespace JSS
open Filter

variable {q k r m n R J : ℕ} {δ h : ℝ}

/-- A constant times a fixed polynomial in n+1 fits under any growing
geometric sequence. -/
theorem eventually_poly_le_pow {x C : ℝ} (hx : 1 < x) (hC : 0 ≤ C) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * ((n:ℝ)+1)^D ≤ x^n := by
  have hx' := zero_lt_one.trans hx
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt D hx).const_mul (C * 2^D)
  filter_upwards [eventually_ge_atTop 1, ht.eventually_le_const (by simp : C * 2^D * 0 < 1)]
    with n hn he
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ C * (2 * (n:ℝ))^D :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) D) hC
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul] at he
      exact he

theorem exists_exception_count (k : ℕ) (hδ : 0 < δ) (hh : 0 < h) :
    ∃ R : ℕ, 1 ≤ R ∧ 16 * ((k:ℝ) + 2) < δ*h*R := by
  obtain ⟨R, hR⟩ := exists_nat_gt (16 * ((k:ℝ)+2) / (δ*h))
  refine ⟨R, Nat.cast_pos.mp ((by positivity : (0:ℝ) < 16 * ((k:ℝ)+2)/(δ*h)).trans hR), ?_⟩
  exact (div_lt_iff₀' (by positivity)).mp hR

private theorem absorb_poly_count {P Q T : ℝ} (hT : 0 ≤ T) (hP : P ≤ T) (hQ : Q ≤ T)
    (hm : m ≤ 2*n) (hJ : J ≤ n) (R D : ℕ) :
    ((n:ℝ)+1)^D * ((m:ℝ)^R * P + ((J:ℝ)+1) * Q + R*((m:ℝ)+1)^R*T) ≤
      ((R:ℝ)+2) * 2^R * ((n:ℝ)+1)^(D+1+R) * T := by
  let x := (n:ℝ)+1
  let y := (2*x)^R
  have hx : 1 ≤ x := by unfold x; simp
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hy : 1 ≤ y := one_le_pow₀ (by linarith)
  have hy' : 0 ≤ y := zero_le_one.trans hy
  have hm' : (m:ℝ) ≤ 2*n := by exact_mod_cast hm
  have hJ' : (J:ℝ)+1 ≤ x := add_le_add_left (Nat.cast_le.mpr hJ) _
  have ht : (m:ℝ)^R ≤ y :=
    pow_le_pow_left₀ (by positivity) (by unfold x; linarith) R
  have ht' : ((m:ℝ)+1)^R ≤ y :=
    pow_le_pow_left₀ (by positivity) (by unfold x; linarith) R
  have h₁ : (m:ℝ)^R * P ≤ x*y*T :=
    (mul_le_mul_of_nonneg_left hP (by positivity)).trans
      (mul_le_mul_of_nonneg_right (ht.trans (le_mul_of_one_le_left hy' hx)) hT)
  have h₂ : ((J:ℝ)+1) * Q ≤ x*y*T :=
    (mul_le_mul_of_nonneg_left hQ (by positivity)).trans
      (mul_le_mul_of_nonneg_right (hJ'.trans (le_mul_of_one_le_right hx' hy)) hT)
  have h₃ : R*((m:ℝ)+1)^R*T ≤ R*(x*y*T) := by
    rw [← mul_assoc (R:ℝ) (x*y) T]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ht'.trans (le_mul_of_one_le_left hy' hx)) (Nat.cast_nonneg _)) hT
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃)
    (show 0 ≤ ((n:ℝ)+1)^D by positivity)).trans_eq ?_
  unfold y x
  rw [mul_pow, pow_add, pow_succ]
  ring

variable [Fact q.Prime]

theorem badCap_pow_le {a : ℕ} (hk : 1 ≤ k) (hδ : 0 < δ) (hh : 0 < h)
    (hR : 16 * ((k:ℝ)+2) < δ*h*R) (ha : (n:ℝ)/2 ≤ a) :
    badCap q k δ h a ^ R ≤ 1 / (q:ℝ)^((k+2)*n) := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_le
  have hq0 := zero_lt_one.trans_le hq
  rw [badCap, ← Real.rpow_mul_natCast hq0.le, one_div,
    ← Real.rpow_natCast, ← Real.rpow_neg hq0.le]
  apply Real.rpow_le_rpow_of_exponent_le hq
  push_cast
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ := mul_le_mul_of_nonneg_right hR.le (Nat.cast_nonneg (α := ℝ) a)
  have h₂ := mul_le_mul_of_nonneg_left ha (show 0 ≤ (k:ℝ)+2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hk' (show 0 ≤ δ*h*R*a by positivity)
  linarith only [h₁, h₂, h₃, show 0 ≤ ((k:ℝ)+2)*n by positivity]

theorem eventually_absorb (hr : 1 ≤ r) (hrk : r ≤ k)
    (hδ : 0 < δ) (hδ' : δ < 1/8) (hh : 0 < h) (hh' : h ≤ 1)
    (hR : 16*((k:ℝ)+2) < δ*h*R) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ 2*n,
      ((n:ℝ)+1)^D * ((m:ℝ)^R * (badCap q k δ h (firstLen δ r n))^R +
        ((maxLevel δ h r n : ℝ)+1) / (q:ℝ)^((k+2)*n) +
        R*((m:ℝ)+1)^R * (q:ℝ)^(-(1-2*δ)*h*r*n)) ≤ ((q:ℝ)^(-(1-3*δ)*h*r))^n := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hg : 1 < (q:ℝ)^(δ*h*r) := Real.one_lt_rpow hq (by positivity)
  filter_upwards [eventually_firstLen_half hδ hδ' r,
    eventually_poly_le_pow hg (show 0 ≤ ((R:ℝ)+2)*2^R by positivity) (D+1+R)]
    with n ha hpoly
  intro m hm
  have hJ : maxLevel δ h r n ≤ n :=
    (Nat.le_mul_of_pos_right _ hr).trans (level_mul_le_width hδ hδ' hh hh' hr le_rfl)
  have hQ : 1 / (q:ℝ)^((k+2)*n) ≤ (q:ℝ)^(-(1-2*δ)*h*r*n) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hq0.le]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    push_cast
    have hrate : (1-2*δ)*h ≤ 1 := (mul_le_of_le_one_left hh.le (by linarith)).trans hh'
    have hrate' : (1-2*δ)*h*r ≤ (k:ℝ)+2 :=
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hrate).trans
        ((Nat.cast_le.mpr hrk).trans (le_add_of_nonneg_right (by norm_num)))
    linarith only [mul_le_mul_of_nonneg_right hrate' (Nat.cast_nonneg (α := ℝ) n)]
  have hP := (badCap_pow_le (q := q) (hr.trans hrk) hδ hh hR ha).trans hQ
  rw [div_eq_mul_one_div ((maxLevel δ h r n : ℝ)+1)]
  refine (absorb_poly_count (by positivity) hP hQ hm hJ R D).trans
    ((mul_le_mul_of_nonneg_right hpoly (by positivity)).trans_eq ?_)
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0, ← Real.rpow_mul_natCast hq0.le]
  congr 1
  ring

end JSS

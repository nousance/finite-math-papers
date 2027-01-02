module

public import Review.CorankTransitionProof.Ratios
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # The limiting rate -/

noncomputable section
namespace CorankLow

open Finset Filter
open scoped Classical Topology

variable {r m n : ℕ}

section
variable (T : Hyp r m n)
include T

theorem J_le_W1 : J r m n ≤ W1 r (2^(r-2)) m (n-m) := by
  have hr := T.hr
  have r1 := T.R16
  rw [J_eq hr]
  unfold W1
  rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' T.hmn]
  refine mul_le_mul ?_ ?_ (sub_nonneg.2 (by gcongr; linarith)) (pow_nonneg (by linarith) _)
  · refine cJ_le.trans (le_of_eq ?_)
    push_cast [show 1 ≤ r by omega]; rfl
  · have : (0:ℝ) ≤ (2^(r-2))^n := by positivity
    linarith

theorem H_le_W2 : H r m n ≤ W2 r (2^(r-2)) m (n-m) := by
  have hr := T.hr
  rw [H_eq hr]
  unfold W2
  rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' T.hmn]
  refine mul_le_mul_of_nonneg_right ((cH_le hr).trans (le_of_eq ?_)) (by positivity)
  push_cast; rfl

/-- The rate of the ratio of the two principal weights. -/
def main (r : ℕ) (t : ℝ) : ℝ :=
  Real.log (2*((r:ℝ)-1)*(2^(r-2)+1) / (((r:ℝ)+1)*(3*2^(r-2)/2))) +
    t * Real.log ((2^(r-2)+1) / (3*2^(r-2)/2))

theorem near : |1 / (m:ℝ) * Real.log (J r m n / H r m n) - main r (((n - m : ℕ) : ℝ) / m)| ≤ 1 / r := by
  have hr := T.hr
  have r1 := T.R16
  have b1 := T.B1000
  have L := T.L5
  have m0 : (0:ℝ) < m := by exact_mod_cast T.mpos
  have w1 := W1_pos (m := m) (g := n-m) r1 b1
  have w2 := W2_pos (m := m) (g := n-m) r1 b1
  have j0 := J_pos T
  have h0 := H_pos T
  set c : ℝ := (4*r*Nat.clog 2 (2*r) : ℕ) * Real.log 2 with hc
  have lp : Real.log ((2:ℝ)^(4*r*Nat.clog 2 (2*r))) = c := by rw [Real.log_pow]
  have q0 : (0:ℝ) < 2^(4*r*Nat.clog 2 (2*r)) := by positivity
  have a1 := Real.log_le_log j0 (J_le_W1 T)
  have a2 := Real.log_le_log w1 (W1_le T)
  have a3 := Real.log_le_log h0 (H_le_W2 T)
  have a4 := Real.log_le_log w2 (W2_le T)
  rw [Real.log_mul q0.ne' j0.ne', lp] at a2
  rw [Real.log_mul q0.ne' h0.ne', lp] at a4
  have p1 : (0:ℝ) < 2*((r:ℝ)-1)*(2^(r-2)+1) := mul_pos (by linarith) (by positivity)
  have p2 : (0:ℝ) < ((r:ℝ)+1)*(3*2^(r-2)/2) := by positivity
  have p3 : (0:ℝ) < 2^(r-2)+1 := by positivity
  have p4 : (0:ℝ) < 3*2^(r-2)/2 := by positivity
  have e : m * main r (((n - m : ℕ) : ℝ) / m) =
      Real.log (W1 r (2^(r-2)) m (n-m)) - Real.log (W2 r (2^(r-2)) m (n-m)) := by
    unfold main W1 W2
    rw [Real.log_mul (pow_ne_zero _ p1.ne') (pow_ne_zero _ p3.ne'),
      Real.log_mul (pow_ne_zero _ p2.ne') (pow_ne_zero _ p4.ne'), Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_div p1.ne' p2.ne', Real.log_div p3.ne' p4.ne']
    field_simp
    ring
  have l2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have l0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have r0 : (0:ℝ) < r := by linarith
  have cb : c ≤ m / r := by
    rw [le_div_iff₀ r0]
    have rm := T.room
    have s : (((4*r*Nat.clog 2 (2*r) : ℕ) : ℝ)) * Real.log 2 ≤ (4*r*Nat.clog 2 (2*r) : ℕ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) l2
    have L0 : (0:ℝ) ≤ Nat.clog 2 (2*r) := Nat.cast_nonneg _
    calc c * r ≤ ((4*r*Nat.clog 2 (2*r) : ℕ) : ℝ) * r := mul_le_mul_of_nonneg_right s r0.le
      _ = 4 * r^2 * Nat.clog 2 (2*r) := by push_cast; ring
      _ ≤ m := by nlinarith [mul_nonneg (sq_nonneg (r:ℝ)) L0]
  rw [Real.log_div j0.ne' h0.ne']
  have k : 1 / (m:ℝ) * (Real.log (J r m n) - Real.log (H r m n)) - main r (((n - m : ℕ) : ℝ) / m) =
      ((Real.log (J r m n) - Real.log (H r m n)) - m * main r (((n - m : ℕ) : ℝ) / m)) / m := by
    field_simp
  rw [k, e, abs_div, abs_of_pos m0, div_le_iff₀ m0, one_div_mul_eq_div]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

theorem main_tendsto {r : ℕ → ℕ} {u : ℕ → ℝ} {t : ℝ} (hr : Tendsto r atTop atTop)
    (h16 : ∀ i, 16 ≤ r i) (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun i => main (r i) (u i)) atTop (𝓝 (Real.log (4/3) - t * Real.log (3/2))) := by
  have R : Tendsto (fun i => (r i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have inv : Tendsto (fun i => 1 / (r i : ℝ)) atTop (𝓝 0) :=
    R.inv_tendsto_atTop.congr fun i => (one_div _).symm
  have binv : Tendsto (fun i => 1 / (2:ℝ)^(r i - 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) inv
    have := big_B (r i) (h16 i)
    have r0 : (0:ℝ) < r i := by exact_mod_cast (show 0 < r i by have := h16 i; omega)
    refine one_div_le_one_div_of_le r0 ?_
    exact_mod_cast (show r i ≤ 2^(r i - 2) by omega)
  have q1 : Tendsto (fun i => ((2:ℝ)^(r i-2)+1) / (3*2^(r i-2)/2)) atTop (𝓝 (2/3)) := by
    have : Tendsto (fun i => 2/3 * (1 + 1/(2:ℝ)^(r i-2))) atTop (𝓝 (2/3 * (1+0))) :=
      (tendsto_const_nhds.add binv).const_mul _
    rw [add_zero, mul_one] at this
    refine this.congr fun i => ?_
    field_simp
  have q2 : Tendsto (fun i => 2*((r i:ℝ)-1) / ((r i:ℝ)+1)) atTop (𝓝 2) := by
    have : Tendsto (fun i => 2*(1 - 1/(r i:ℝ)) / (1 + 1/(r i:ℝ))) atTop (𝓝 (2*(1-0)/(1+0))) :=
      ((tendsto_const_nhds.sub inv).const_mul _).div (tendsto_const_nhds.add inv) (by norm_num)
    rw [show (2*(1-0)/(1+0) : ℝ) = 2 by norm_num] at this
    refine this.congr fun i => ?_
    have r0 : (0:ℝ) < r i := by exact_mod_cast (show 0 < r i by have := h16 i; omega)
    field_simp
  have q3 : Tendsto (fun i => 2*((r i:ℝ)-1)*(2^(r i-2)+1) / (((r i:ℝ)+1)*(3*2^(r i-2)/2))) atTop
      (𝓝 (4/3)) := by
    have := q2.mul q1
    rw [show (2*(2/3) : ℝ) = 4/3 by norm_num] at this
    refine this.congr fun i => ?_
    rw [div_mul_div_comm]
  have l1 := (Real.continuousAt_log (show (2/3:ℝ) ≠ 0 by norm_num)).tendsto.comp q1
  have l3 := (Real.continuousAt_log (show (4/3:ℝ) ≠ 0 by norm_num)).tendsto.comp q3
  have e : Real.log (4/3) - t * Real.log (3/2) = Real.log (4/3) + t * Real.log (2/3) := by
    rw [show (2/3:ℝ) = (3/2)⁻¹ by norm_num, Real.log_inv]; ring
  rw [e]
  exact l3.add (hu.mul l1)

theorem rate {r m n : ℕ → ℕ} {t : ℝ} (h : ∀ i, Hyp (r i) (m i) (n i)) (hr : Tendsto r atTop atTop)
    (ht : Tendsto (fun i => ((n i - m i : ℕ) : ℝ) / m i) atTop (𝓝 t)) :
    Tendsto (fun i => 1 / (m i : ℝ) * Real.log (J (r i) (m i) (n i) / H (r i) (m i) (n i))) atTop
      (𝓝 (Real.log (4 / 3) - t * Real.log (3 / 2))) := by
  have a := main_tendsto hr (fun i => (h i).hr) ht
  have R : Tendsto (fun i => (r i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have inv : Tendsto (fun i => 1 / (r i : ℝ)) atTop (𝓝 0) :=
    R.inv_tendsto_atTop.congr fun i => (one_div _).symm
  have d : Tendsto (fun i => 1 / (m i : ℝ) * Real.log (J (r i) (m i) (n i) / H (r i) (m i) (n i)) -
      main (r i) (((n i - m i : ℕ) : ℝ) / m i)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => near (h i)) inv
  have := d.add a
  rw [zero_add] at this
  refine this.congr fun i => by ring

theorem grow {x y : ℕ → ℝ} {m : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (hm : Tendsto m atTop atTop)
    (hx : ∀ i, 0 < x i) (m0 : ∀ i, 0 < m i)
    (h : Tendsto (fun i => 1 / (m i : ℝ) * Real.log (x i)) atTop (𝓝 c)) (hy : ∀ i, x i / 3 ≤ y i) :
    Tendsto y atTop atTop := by
  have M : Tendsto (fun i => (m i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have l : Tendsto (fun i => Real.log (x i)) atTop atTop := by
    refine (h.pos_mul_atTop hc M).congr fun i => ?_
    have : (m i : ℝ) ≠ 0 := by exact_mod_cast (m0 i).ne'
    field_simp
  have ex : Tendsto x atTop atTop :=
    (Real.tendsto_exp_atTop.comp l).congr fun i => Real.exp_log (hx i)
  exact tendsto_atTop_mono hy (ex.atTop_div_const (by norm_num))

theorem transition {r m n : ℕ → ℕ} {s : ℝ} (h : ∀ i, Hyp (r i) (m i) (n i))
    (hr : Tendsto r atTop atTop) (hs : Tendsto (fun i => (n i : ℝ) / m i) atTop (𝓝 s)) :
    let P := fun i => J (r i) (m i) (n i) + J (r i) (n i) (m i)
    let Q := fun i => H (r i) (m i) (n i) + H (r i) (n i) (m i)
    (s < 1 + Real.log (4 / 3) / Real.log (3 / 2) → Tendsto (fun i => P i / Q i) atTop atTop) ∧
    (1 + Real.log (4 / 3) / Real.log (3 / 2) < s → Tendsto (fun i => Q i / P i) atTop atTop) := by
  intro P Q
  have m0 (i) : 0 < m i := (h i).mpos
  have ht : Tendsto (fun i => ((n i - m i : ℕ) : ℝ) / m i) atTop (𝓝 (s - 1)) := by
    refine (hs.sub tendsto_const_nhds).congr fun i => ?_
    have : (m i : ℝ) ≠ 0 := by exact_mod_cast (m0 i).ne'
    rw [Nat.cast_sub (h i).hmn, sub_div, div_self this]
  have lim := rate h hr ht
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) hr
    have a := (h i).hm
    have b := five_le (h i).hr
    have c := (h i).hr
    calc r i ≤ 512 * (r i)^2 * 1 := by nlinarith
      _ ≤ 512 * (r i)^2 * Nat.clog 2 (2 * r i) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ m i := a
  have l0 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have j (i) := J_pos (h i)
  have k (i) := H_pos (h i)
  have jt (i) : 0 ≤ J (r i) (n i) (m i) ∧ J (r i) (n i) (m i) ≤ 2 * J (r i) (m i) (n i) := by
    refine ⟨J_nonneg (h i).hr, ?_⟩
    have a := J_turn (h i)
    rw [div_le_iff₀ (j i)] at a
    refine a.trans (mul_le_mul_of_nonneg_right ?_ (j i).le)
    have r1 := (h i).R16
    have b1 := (h i).B1000
    have : (2 * ((r i:ℝ) - 1) / (U (r i) / 2 + 1)) ^ (n i - m i) ≤ 1 := by
      rw [U_half (h i).hr]
      refine pow_le_one₀ (div_nonneg (by linarith) (by positivity)) ?_
      rw [div_le_one (by positivity)]; linarith
    linarith
  have kt (i) : 0 ≤ H (r i) (n i) (m i) ∧ H (r i) (n i) (m i) ≤ 2 * H (r i) (m i) (n i) := by
    refine ⟨H_nonneg (h i).hr, ?_⟩
    have a := H_turn (h i)
    rw [div_le_iff₀ (k i)] at a
    refine a.trans (mul_le_mul_of_nonneg_right ?_ (k i).le)
    have r1 := (h i).R16
    have b1 := (h i).B1000
    have u : 3 * U (r i) / 4 = 3 * 2^(r i - 2) / 2 := by
      have := U_half (h i).hr; linarith
    have : (((r i:ℝ) + 1) / (3 * U (r i) / 4)) ^ (n i - m i) ≤ 1 := by
      rw [u]
      refine pow_le_one₀ (by positivity) ?_
      rw [div_le_one (by positivity)]; linarith
    linarith
  constructor
  · intro lt
    have c : 0 < Real.log (4/3) - (s-1) * Real.log (3/2) := by
      have : s - 1 < Real.log (4/3) / Real.log (3/2) := by linarith
      rw [lt_div_iff₀ l0] at this
      linarith
    refine grow c hm (fun i => div_pos (j i) (k i)) m0 lim fun i => ?_
    have := jt i
    have := kt i
    have j := j i
    have k := k i
    change J (r i) (m i) (n i) / H (r i) (m i) (n i) / 3 ≤
      (J (r i) (m i) (n i) + J (r i) (n i) (m i)) / (H (r i) (m i) (n i) + H (r i) (n i) (m i))
    rw [div_div]
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  · intro lt
    have c : 0 < -(Real.log (4/3) - (s-1) * Real.log (3/2)) := by
      have : Real.log (4/3) / Real.log (3/2) < s - 1 := by linarith
      rw [div_lt_iff₀ l0] at this
      linarith
    refine grow c hm (fun i => div_pos (k i) (j i)) m0 (lim.neg.congr fun i => ?_) fun i => ?_
    · rw [← mul_neg, ← Real.log_inv, inv_div]
    · have := jt i
      have := kt i
      have j := j i
      have k := k i
      change H (r i) (m i) (n i) / J (r i) (m i) (n i) / 3 ≤
        (H (r i) (m i) (n i) + H (r i) (n i) (m i)) / (J (r i) (m i) (n i) + J (r i) (n i) (m i))
      rw [div_div]
      exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

theorem critical_ratio :
    |1 + Real.log (4 / 3) / Real.log (3 / 2) - 1.7095| ≤ 0.00005 := by
  have l0 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have a : 105 * Real.log (3/2) ≤ 148 * Real.log (4/3) := by
    have := Real.log_le_log (show (0:ℝ) < (3/2)^105 by positivity)
      (show ((3/2)^105 : ℝ) ≤ (4/3)^148 by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    exact_mod_cast this
  have b : 210 * Real.log (4/3) ≤ 149 * Real.log (3/2) := by
    have := Real.log_le_log (show (0:ℝ) < (4/3)^210 by positivity)
      (show ((4/3)^210 : ℝ) ≤ (3/2)^149 by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    exact_mod_cast this
  have a' : 105/148 ≤ Real.log (4/3) / Real.log (3/2) := by rw [le_div_iff₀ l0]; linarith
  have b' : Real.log (4/3) / Real.log (3/2) ≤ 149/210 := by rw [div_le_iff₀ l0]; linarith
  exact abs_le.2 ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩

end CorankLow

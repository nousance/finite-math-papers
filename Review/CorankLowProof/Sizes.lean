module

public import Review.CorankLowProof.Bounds

@[expose] public section

/-! # The main terms are not too small -/

noncomputable section
namespace CorankLow

open Finset
open scoped Classical

variable {r m n x y : ℕ}

def copies (r m n : ℕ) : ℝ := F r m n + F r n m

def rest (r m n : ℕ) : ℝ := (J r m n + J r n m) + (H r m n + H r n m)

theorem F_nonneg : 0 ≤ F r x y := by unfold F U; positivity

theorem J_eq (hr : 16 ≤ r) : J r x y = cJ r x * ((2^(r-2)+1)^y - (2^(r-2))^y) := by
  unfold J cJ; rw [U_half hr]

theorem H_eq (hr : 16 ≤ r) : H r x y = cH r x * (3*2^(r-2)/2)^y := by
  unfold H cH
  rw [U_three hr]
  congr 2
  rw [show r - 2 = r - 3 + 1 by omega, pow_succ]; ring

theorem J_nonneg (hr : 16 ≤ r) : 0 ≤ J r x y := by
  rw [J_eq hr]
  refine mul_nonneg cJ_nonneg (sub_nonneg.2 ?_)
  gcongr
  linarith

theorem H_nonneg (hr : 16 ≤ r) : 0 ≤ H r x y := by
  rw [H_eq hr]
  exact mul_nonneg cH_nonneg (by positivity)

section
variable (T : Hyp r m n)
include T

/-- At least half of all maps to at most `2 * r` places are onto. -/
theorem half_onto {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ 2*r) :
    (a:ℝ)^m ≤ 2 * (a.factorial * Nat.stirlingSecond m a) := by
  have r1 := T.R16
  have r0 : (0:ℝ) < r := by linarith
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast h1
  have a2 : (a:ℝ) ≤ 2*r := by exact_mod_cast h2
  have o := onto_ge m a h1
  rw [onto_eq, Nat.cast_mul] at o
  have small : (a:ℝ) * (1 - 1/a)^m ≤ 1/2 := by
    have q0 : (0:ℝ) ≤ 1 - 1/a := by
      have : 1/(a:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact a1
      linarith
    have q1 : 1 - 1/(a:ℝ) ≤ 1 - 1/(2*r) := by
      have : 1/(2*(r:ℝ)) ≤ 1/a := one_div_le_one_div_of_le (by linarith) a2
      linarith
    have p := pow_exp q0 q1 m
    have sl := T.slope
    have e : (1/(2*(r:ℝ))*m) = m/r/2 := by field_simp
    rw [e] at p
    have p2 : Real.exp (-(m/r/2 : ℝ)) ≤ Real.exp (-(1280*r)) := Real.exp_le_exp.2 (by linarith)
    have p3 : Real.exp (1280*(r:ℝ)) ≥ 1280*r := by linarith [Real.add_one_le_exp (1280*(r:ℝ))]
    have p4 : Real.exp (-(1280*(r:ℝ))) ≤ 1/(1280*r) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) p3
    calc (a:ℝ) * (1 - 1/a)^m ≤ (2*r) * (1/(1280*r)) :=
          mul_le_mul a2 (p.trans (p2.trans p4)) (pow_nonneg q0 _) (by positivity)
      _ ≤ 1/2 := by rw [show (2*(r:ℝ)) * (1/(1280*r)) = 1/640 by field_simp; norm_num]; norm_num
  have : (0:ℝ) ≤ (a:ℝ)^m := by positivity
  nlinarith

omit T in
theorem two_L {e : ℕ} (he : e ≤ 4*r*Nat.clog 2 (2*r)) : (2:ℝ)^e ≤ 2^(4*r*Nat.clog 2 (2*r)) :=
  pow_le_pow_right₀ (by norm_num) he

theorem W1_le : W1 r (2^(r-2)) m (n-m) ≤ 2^(4*r*Nat.clog 2 (2*r)) * J r m n := by
  have hr := T.hr
  have L := five_le hr
  have r1 := T.R16
  have s := half_onto T (a := 2*(r-1)) (by omega) (by omega)
  have f := fact_le (r := r) (a := r-1) (by omega)
  rw [J_eq hr]
  set B : ℝ := 2^(r-2) with hB
  have b0 : 0 < B := by positivity
  have c1 : (2*((r:ℝ)-1)) = ((2*(r-1) : ℕ) : ℝ) := by push_cast [show 1 ≤ r by omega]; ring
  have w : W1 r B m (n-m) = ((2*(r-1) : ℕ) : ℝ)^m * (B+1)^n := by
    unfold W1
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' T.hmn, c1]
  have geo : (B+1)^n ≤ (B+1) * ((B+1)^n - B^n) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := T.npos; omega⟩
    have : B^k ≤ (B+1)^k := by gcongr; linarith
    have : B * B^k ≤ B * (B+1)^k := mul_le_mul_of_nonneg_left this b0.le
    have p : (0:ℝ) ≤ (B+1)^k := by positivity
    rw [pow_succ, pow_succ]
    nlinarith
  have c : ((2*(r-1) : ℕ) : ℝ)^m ≤ (2 * (2^r * (r-1).factorial)) * cJ r m := by
    refine s.trans (le_of_eq ?_)
    unfold cJ
    field_simp
  have coef : (2 * (2^r * (r-1).factorial)) * (B+1) ≤ 2^(4*r*Nat.clog 2 (2*r)) := by
    have f' : ((r-1).factorial : ℝ) ≤ 2^(Nat.clog 2 (2*r) * (r-1)) := by exact_mod_cast f
    have b1 : B + 1 ≤ 2^r := by
      have : (2:ℝ)^r = 4 * B := by
        rw [hB, show (4:ℝ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
      have : (1:ℝ) ≤ B := one_le_pow₀ (by norm_num)
      linarith
    calc (2 * (2^r * (r-1).factorial : ℝ)) * (B+1)
        ≤ (2 * (2^r * 2^(Nat.clog 2 (2*r) * (r-1)))) * 2^r := by gcongr
      _ = 2^(1 + (r + Nat.clog 2 (2*r) * (r-1)) + r) := by rw [pow_add, pow_add, pow_add, pow_one]
      _ ≤ _ := two_L (by
        have : Nat.clog 2 (2*r) * (r-1) ≤ Nat.clog 2 (2*r) * r := Nat.mul_le_mul_left _ (by omega)
        nlinarith)
  rw [w]
  have p : 0 ≤ (B+1)^n - B^n := sub_nonneg.2 (by gcongr; linarith)
  calc _ ≤ ((2 * (2^r * (r-1).factorial)) * cJ r m) * ((B+1) * ((B+1)^n - B^n)) :=
        mul_le_mul c geo (by positivity) (mul_nonneg (by positivity) cJ_nonneg)
    _ = ((2 * (2^r * (r-1).factorial)) * (B+1)) * (cJ r m * ((B+1)^n - B^n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coef (mul_nonneg cJ_nonneg p)

theorem W2_le : W2 r (2^(r-2)) m (n-m) ≤ 2^(4*r*Nat.clog 2 (2*r)) * H r m n := by
  have hr := T.hr
  have L := five_le hr
  have s := half_onto T (a := r+1) (by omega) (by omega)
  have f := fact_le (r := r) (a := r+1) (by omega)
  rw [H_eq hr]
  set D : ℝ := 3*2^(r-2)/2 with hD
  have d0 : 0 < D := by positivity
  have w : W2 r (2^(r-2)) m (n-m) = ((r+1 : ℕ) : ℝ)^m * D^n := by
    unfold W2
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' T.hmn]
    push_cast; rfl
  have ch : (1:ℝ) ≤ (r+1).choose 4 := by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ r+1)
  have c : ((r+1 : ℕ) : ℝ)^m ≤ (2^(r+1) * (r+1).factorial) * cH r m := by
    refine s.trans ?_
    unfold cH
    have e : (2^(r+1) * ((r+1).factorial : ℝ)) * ((8 * (r+1).choose 4 * Nat.stirlingSecond m (r+1)) / 2^(r+1)) =
        (8 * (r+1).choose 4) * ((r+1).factorial * Nat.stirlingSecond m (r+1)) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have coef : (2^(r+1) * (r+1).factorial : ℝ) ≤ 2^(4*r*Nat.clog 2 (2*r)) := by
    have f' : ((r+1).factorial : ℝ) ≤ 2^(Nat.clog 2 (2*r) * (r+1)) := by exact_mod_cast f
    calc (2^(r+1) * (r+1).factorial : ℝ) ≤ 2^(r+1) * 2^(Nat.clog 2 (2*r) * (r+1)) := by gcongr
      _ = 2^(r+1 + Nat.clog 2 (2*r) * (r+1)) := by rw [← pow_add]
      _ ≤ _ := two_L (by nlinarith)
  rw [w]
  calc _ ≤ ((2^(r+1) * (r+1).factorial) * cH r m) * D^n :=
        mul_le_mul_of_nonneg_right c (by positivity)
    _ = (2^(r+1) * (r+1).factorial) * (cH r m * D^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coef (mul_nonneg cH_nonneg (by positivity))

theorem Wt_le : Wr' r m n ≤ 2^(4*r*Nat.clog 2 (2*r)) * rest r m n := by
  have hr := T.hr
  have j1 := J_nonneg (x := m) (y := n) hr
  have j2 := J_nonneg (x := n) (y := m) hr
  have h1 := H_nonneg (x := m) (y := n) hr
  have h2 := H_nonneg (x := n) (y := m) hr
  refine max_le ((W1_le T).trans ?_) ((W2_le T).trans ?_) <;>
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold rest; linarith

theorem rest_le : rest r m n ≤ 4 * Wr' r m n := by
  have hr := T.hr
  have r1 := T.R16
  have b1 := T.B1000
  have j (x y : ℕ) : J r x y ≤ (2*((r:ℝ)-1))^x * (2^(r-2)+1)^y := by
    rw [J_eq hr]
    refine mul_le_mul ?_ ?_ (sub_nonneg.2 (by gcongr; linarith)) (pow_nonneg (by linarith) _)
    · refine cJ_le.trans (le_of_eq ?_)
      push_cast [show 1 ≤ r by omega]; rfl
    · have : (0:ℝ) ≤ (2^(r-2))^y := by positivity
      linarith
  have h (x y : ℕ) : H r x y ≤ ((r:ℝ)+1)^x * (3*2^(r-2)/2)^y := by
    rw [H_eq hr]
    refine mul_le_mul_of_nonneg_right ((cH_le hr).trans (le_of_eq ?_)) (by positivity)
    push_cast; rfl
  have a0 : (0:ℝ) ≤ 2*(r-1) := by linarith
  have p0 : (0:ℝ) ≤ 2*(r-1)*(2^(r-2)+1) := mul_nonneg a0 (by positivity)
  have q1 := to_W1 (m := m) (g := n-m) r1 b1 (X := 2*(r-1)*(2^(r-2)+1)) (Y := 2^(r-2)+1) (ρ := 1)
    p0 (by positivity) zero_le_one (by linarith) le_rfl
  have q2 := to_W1 (m := m) (g := n-m) r1 b1 (X := 2*(r-1)*(2^(r-2)+1)) (Y := 2*(r-1)) (ρ := 1)
    p0 a0 zero_le_one (by linarith) (by linarith)
  have q3 := to_W2 (m := m) (g := n-m) r1 b1 (X := (r+1)*(3*2^(r-2)/2)) (Y := 3*2^(r-2)/2) (ρ := 1)
    (by positivity) (by positivity) zero_le_one (by linarith) le_rfl
  have q4 := to_W2 (m := m) (g := n-m) r1 b1 (X := (r+1)*(3*2^(r-2)/2)) (Y := r+1) (ρ := 1)
    (by positivity) (by positivity) zero_le_one (by linarith) (by linarith)
  rw [one_pow, one_mul] at q1 q2 q3 q4
  have j1 := j m n
  have j2 := j n m
  have h1 := h m n
  have h2 := h n m
  rw [sp1 T.hmn] at j1 h1
  rw [sp2 T.hmn] at j2 h2
  unfold rest
  linarith

/-- The copies are much more frequent. -/
theorem rest_copies : rest r m n ≤ Real.exp (-(m/(4*r) : ℝ)) * copies r m n := by
  have hr := T.hr
  have L := five_le hr
  have r1 := T.R16
  have b1 := T.B1000
  have r0 : (0:ℝ) < r := by linarith
  have s := half_onto T (a := r) (by omega) (by omega)
  have f := fact_le (r := r) (a := r) (by omega)
  have u : U r = 2 * 2^(r-2) := castU T
  set B : ℝ := 2^(r-2) with hB
  have b0 : 0 < B := by positivity
  have u0 : 0 < U r := by rw [u]; positivity
  have F1 : (r:ℝ)^m * U r^n ≤ (2 * (r.factorial * 2^r)) * F r m n := by
    unfold F
    calc (r:ℝ)^m * U r^n ≤ (2 * (r.factorial * Nat.stirlingSecond m r)) * U r^n :=
          mul_le_mul_of_nonneg_right s (by positivity)
      _ = _ := by field_simp
  have w : Wr' r m n ≤ Real.exp (-(m/r/2 : ℝ)) * ((r:ℝ)^m * U r^n) := by
    have e : (r:ℝ)^m * U r^n = (r * U r)^m * U r^(n-m) := sp1 T.hmn _ _
    have i2 : 1/(2*(r:ℝ)) * (r * U r) = U r / 2 := by field_simp
    have i3 : 1/(2*(r:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have pe : (1 - 1/(2*(r:ℝ)))^m ≤ Real.exp (-(m/r/2 : ℝ)) := by
      refine (pow_exp (x := 1/(2*(r:ℝ))) (by linarith) le_rfl m).trans (le_of_eq ?_)
      congr 1; field_simp
    have comp {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : X ≤ (1 - 1/(2*(r:ℝ))) * (r * U r))
        (h' : Y ≤ U r) : X^m * Y^(n-m) ≤ Real.exp (-(m/r/2 : ℝ)) * ((r:ℝ)^m * U r^n) := by
      rw [e]
      calc X^m * Y^(n-m) ≤ ((1 - 1/(2*(r:ℝ))) * (r * U r))^m * U r^(n-m) := by gcongr
        _ = (1 - 1/(2*(r:ℝ)))^m * ((r * U r)^m * U r^(n-m)) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right pe (by positivity)
    refine max_le (comp ?_ ?_ ?_ ?_) (comp ?_ ?_ ?_ ?_)
    · exact mul_nonneg (by linarith) (by positivity)
    · positivity
    · rw [sub_mul, i2, u]; nlinarith
    · rw [u]; linarith
    · positivity
    · positivity
    · rw [sub_mul, i2, u]; nlinarith
    · rw [u]; linarith
  have Fn : 0 ≤ F r n m := F_nonneg
  have Fm : 0 ≤ F r m n := F_nonneg
  have coef : (4 * (2 * (r.factorial * 2^r)) : ℝ) ≤ Real.exp (m/r/4 : ℝ) := by
    have f' : (r.factorial : ℝ) ≤ 2^(Nat.clog 2 (2*r) * r) := by exact_mod_cast f
    calc (4 * (2 * (r.factorial * 2^r)) : ℝ) ≤ 4 * (2 * (2^(Nat.clog 2 (2*r) * r) * 2^r)) := by gcongr
      _ = 2^(3 + Nat.clog 2 (2*r) * r + r) := by rw [pow_add, pow_add]; ring
      _ ≤ 2^(4*r*Nat.clog 2 (2*r)) := two_L (by nlinarith)
      _ ≤ Real.exp ((4*r*Nat.clog 2 (2*r) : ℕ) : ℝ) := two_pow_exp _
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have := T.room
        push_cast
        rw [div_div, le_div_iff₀ (by positivity)]
        have L0 : (0:ℝ) ≤ Nat.clog 2 (2*r) := Nat.cast_nonneg _
        nlinarith [mul_nonneg (sq_nonneg (r:ℝ)) L0]
  have e4 : (m/(4*r) : ℝ) = m/r/4 := by field_simp
  rw [e4]
  calc rest r m n ≤ 4 * (Real.exp (-(m/r/2 : ℝ)) * ((2 * (r.factorial * 2^r)) * F r m n)) :=
        (rest_le T).trans (mul_le_mul_of_nonneg_left (w.trans
          (mul_le_mul_of_nonneg_left F1 (Real.exp_pos _).le)) (by norm_num))
    _ = Real.exp (-(m/r/2 : ℝ)) * (4 * (2 * (r.factorial * 2^r))) * F r m n := by ring
    _ ≤ Real.exp (-(m/r/2 : ℝ)) * Real.exp (m/r/4 : ℝ) * F r m n := by gcongr
    _ = Real.exp (-(m/r/4 : ℝ)) * F r m n := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold copies; linarith) (Real.exp_pos _).le

/-- All errors together. -/
theorem total {c : ℝ} (hc : c ≤ 32) :
    c * (unit r m * Wr' r m n) ≤ Real.exp (-(m/(32*r) : ℝ)) * rest r m n := by
  have hr := T.hr
  have r1 := T.R16
  have r0 : (0:ℝ) < r := by linarith
  have L := T.L5
  have R0 : 0 ≤ rest r m n := by
    have j1 := J_nonneg (x := m) (y := n) hr
    have j2 := J_nonneg (x := n) (y := m) hr
    have h1 := H_nonneg (x := m) (y := n) hr
    have h2 := H_nonneg (x := n) (y := m) hr
    unfold rest; linarith
  have w0 := Wt_pos (m := m) (g := n-m) T.R16 T.B1000
  have c1 : c ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32:ℝ)]
  have c2 := two_pow_exp (4*r*Nat.clog 2 (2*r))
  calc c * (unit r m * Wr' r m n)
      ≤ Real.exp 32 * (unit r m * (Real.exp ((4*r*Nat.clog 2 (2*r) : ℕ) : ℝ) * rest r m n)) := by
        refine mul_le_mul c1 (mul_le_mul_of_nonneg_left ((Wt_le T).trans
          (mul_le_mul_of_nonneg_right c2 R0)) (Real.exp_pos _).le) ?_ (Real.exp_pos _).le
        exact mul_nonneg (Real.exp_pos _).le w0.le
    _ = Real.exp (32 - m/r/16 + ((4*r*Nat.clog 2 (2*r) : ℕ) : ℝ)) * rest r m n := by
        unfold unit
        rw [Real.exp_add, sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) R0
        have q : 512 * (r:ℝ) * Nat.clog 2 (2*r) ≤ m/r := by
          rw [le_div_iff₀ r0]
          have := T.room
          nlinarith
        have e : (m/(32*r) : ℝ) = m/r/32 := by field_simp
        rw [e]
        push_cast
        nlinarith

end

end CorankLow

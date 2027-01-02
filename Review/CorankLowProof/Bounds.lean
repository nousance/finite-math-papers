module

public import Review.CorankLowProof.Copies

@[expose] public section

/-! # The sizes of the principal terms and of their errors -/

noncomputable section
namespace CorankLow

open Finset
open scoped Classical

variable {r m n x y : ℕ}

theorem r_le : 2 * r ≤ 2^Nat.clog 2 (2*r) := Nat.le_pow_clog (by norm_num) _

theorem fact_le {a : ℕ} (ha : a ≤ 2 * r) : a.factorial ≤ 2^(Nat.clog 2 (2*r) * a) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow a).trans (Nat.pow_le_pow_left (ha.trans r_le) a)

/-- Weights that are small by a factor bounded away from one. -/
theorem tiny (H : Hyp r m n) {e g : ℕ} {X Y ρ c : ℝ} (he : e ≤ 2 * r^2) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 24/25) (t : X^m * Y^g ≤ ρ^m * Wt r (2^(r-2)) m g) (hc : c ≤ 2^e)
    (hX : 0 ≤ X^m * Y^g) : c * (X^m * Y^g) ≤ unit r m * Wt r (2^(r-2)) m g := by
  have w := Wt_pos (m := m) (g := g) H.R16 H.B1000
  have p : ρ^m ≤ Real.exp (-(m/25)) := by
    refine (pow_exp (x := 1/25) h0 (by linarith) m).trans (le_of_eq ?_)
    congr 1; ring
  have L := H.L5
  have q : (e:ℝ) ≤ 4 * r^2 * Nat.clog 2 (2*r) := by
    have : (e:ℝ) ≤ 2 * r^2 := by exact_mod_cast he
    nlinarith [sq_nonneg (r:ℝ)]
  calc c * (X^m * Y^g) ≤ 2^e * (Real.exp (-(m/25)) * Wt r (2^(r-2)) m g) :=
        mul_le_mul hc (t.trans (mul_le_mul_of_nonneg_right p w.le)) hX (by positivity)
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (absorb H q) w.le

theorem sp1 (h : m ≤ n) (a b : ℝ) : a^m * b^n = (a*b)^m * b^(n-m) := by
  rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

theorem sp2 (h : m ≤ n) (a b : ℝ) : a^n * b^m = (a*b)^m * a^(n-m) := by
  rw [mul_comm, sp1 h, mul_comm b]

section
variable (H : Hyp r m n)
include H

theorem castU : (2:ℝ)^(r-1) = 2 * 2^(r-2) := by
  have := H.hr
  rw [← pow_succ']; congr 1; omega

theorem castD : 3 * (2:ℝ)^(r-3) = 3 * 2^(r-2) / 2 := by
  have := H.hr
  rw [show r - 2 = r - 3 + 1 by omega, pow_succ]; ring

/-- Errors in the count of the pairs. -/
theorem errJ_le {c : ℕ} (hc : c = 2 * (r-1)) :
    (cJ r m * ((2^(r-1))^(r-2) * (2^(r-3) + 1)^n) + cJ r m * ((2^(r-1) + 2)^c * (c:ℝ)^n) ≤
      2 * (unit r m * Wr' r m n)) ∧
    (cJ r n * ((2^(r-1))^(r-2) * (2^(r-3) + 1)^m) + cJ r n * ((2^(r-1) + 2)^c * (c:ℝ)^m) ≤
      2 * (unit r m * Wr' r m n)) := by
  have hr := H.hr
  have r1 := H.R16
  have b1 := H.B1000
  have a0 : (0:ℝ) ≤ 2*(r-1) := by linarith
  have cc : (c:ℝ) = 2 * (r-1) := by rw [hc]; push_cast [show 1 ≤ r by omega]; ring
  have e3 : (2:ℝ)^(r-3) = 2^(r-2)/2 := by linarith [castD H]
  have k1 : ((2:ℝ)^(r-1))^(r-2) ≤ 2^(r*r) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (by omega) (by omega))
  have k2 : ((2:ℝ)^(r-1) + 2)^c ≤ 2^(2*r*r) := by
    have : (2:ℝ)^(r-1) + 2 ≤ 2^r := by
      have : (2:ℝ)^r = 2 * 2^(r-1) := by rw [← pow_succ']; congr 1; omega
      have := castU H
      linarith
    calc ((2:ℝ)^(r-1) + 2)^c ≤ (2^r)^c := by gcongr
      _ ≤ 2^(2*r*r) := by
        rw [← pow_mul]
        refine pow_le_pow_right₀ (by norm_num) ?_
        rw [hc]
        calc r * (2*(r-1)) ≤ r * (2 * r) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
  have main {X₁ X₂ Y₁ Y₂ : ℝ} (h1 : X₁ = 2*(r-1) * (2^(r-3) + 1)) (h2 : X₂ = 2*(r-1) * c)
      (h3 : 0 ≤ Y₁) (h4 : 0 ≤ Y₂) (h5 : Y₁ ≤ 2^(r-2) + 1) (h6 : Y₂ ≤ 2^(r-2) + 1) :
      (2^(r-1))^(r-2) * (X₁^m * Y₁^(n-m)) + (2^(r-1) + 2)^c * (X₂^m * Y₂^(n-m)) ≤
        2 * (unit r m * Wr' r m n) := by
    have x1 : 0 ≤ X₁ := by rw [h1]; exact mul_nonneg a0 (by positivity)
    have x2 : 0 ≤ X₂ := by rw [h2]; exact mul_nonneg a0 (by positivity)
    have t1 := to_W1 (m := m) (g := n-m) r1 b1 (ρ := 0.51) x1 h3 (by norm_num) (by
      rw [h1, e3, mul_left_comm (0.51:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) a0) h5
    have t2 := to_W1 (m := m) (g := n-m) r1 b1 (ρ := 0.51) x2 h4 (by norm_num) (by
      rw [h2, cc, mul_left_comm (0.51:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) a0) h6
    have s1 := tiny H (e := r*r) (by nlinarith) (by norm_num) (by norm_num) t1 k1 (by positivity)
    have s2 := tiny H (e := 2*r*r) (by nlinarith) (by norm_num) (by norm_num) t2 k2 (by positivity)
    linarith
  have cj (x : ℕ) : cJ r x ≤ (2*((r:ℝ)-1))^x := by
    refine cJ_le.trans (le_of_eq ?_)
    push_cast [show 1 ≤ r by omega]; rfl
  constructor
  · refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (cj m) (by positivity))
      (mul_le_mul_of_nonneg_right (cj m) (by positivity))) (le_trans (le_of_eq ?_)
      (main (Y₁ := 2^(r-3) + 1) (Y₂ := c) rfl rfl (by positivity) (by positivity)
        (by rw [e3]; linarith) (by rw [cc]; linarith)))
    rw [← sp1 H.hmn, ← sp1 H.hmn]; ring
  · refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (cj n) (by positivity))
      (mul_le_mul_of_nonneg_right (cj n) (by positivity))) (le_trans (le_of_eq ?_)
      (main (Y₁ := 2*(r-1)) (Y₂ := 2*(r-1)) rfl rfl a0 a0 (by linarith) (by linarith)))
    rw [← sp2 H.hmn, ← sp2 H.hmn]; ring

/-- Errors in the count of the four rows. -/
theorem errH_le {c : ℕ} (hc : c = 2 * (r-1)) :
    (cH r m * ((3 * 2^(r-2))^(r-1) * (2^(r-2))^n) + cH r m * ((3 * 2^(r-2))^c * (c:ℝ)^n) ≤
      2 * (unit r m * Wr' r m n)) ∧
    (cH r n * ((3 * 2^(r-2))^(r-1) * (2^(r-2))^m) + cH r n * ((3 * 2^(r-2))^c * (c:ℝ)^m) ≤
      2 * (unit r m * Wr' r m n)) := by
  have hr := H.hr
  have r1 := H.R16
  have b1 := H.B1000
  have a0 : (0:ℝ) ≤ r + 1 := by linarith
  have cc : (c:ℝ) = 2 * (r-1) := by rw [hc]; push_cast [show 1 ≤ r by omega]; ring
  have t3 : 3 * (2:ℝ)^(r-2) ≤ 2^r := by
    have : (2:ℝ)^r = 4 * 2^(r-2) := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
    linarith
  have k1 : (3 * (2:ℝ)^(r-2))^(r-1) ≤ 2^(r*r) := by
    calc (3 * (2:ℝ)^(r-2))^(r-1) ≤ (2^r)^(r-1) := by gcongr
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  have k2 : (3 * (2:ℝ)^(r-2))^c ≤ 2^(2*r*r) := by
    calc (3 * (2:ℝ)^(r-2))^c ≤ (2^r)^c := by gcongr
      _ ≤ 2^(2*r*r) := by
        rw [← pow_mul]
        refine pow_le_pow_right₀ (by norm_num) ?_
        rw [hc]
        calc r * (2*(r-1)) ≤ r * (2 * r) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
  have main {X₁ X₂ Y₁ Y₂ : ℝ} (h1 : X₁ = (r+1) * 2^(r-2)) (h2 : X₂ = (r+1) * c)
      (h3 : 0 ≤ Y₁) (h4 : 0 ≤ Y₂) (h5 : Y₁ ≤ 3 * 2^(r-2) / 2) (h6 : Y₂ ≤ 3 * 2^(r-2) / 2) :
      (3 * 2^(r-2))^(r-1) * (X₁^m * Y₁^(n-m)) + (3 * 2^(r-2))^c * (X₂^m * Y₂^(n-m)) ≤
        2 * (unit r m * Wr' r m n) := by
    have x1 : 0 ≤ X₁ := by rw [h1]; positivity
    have x2 : 0 ≤ X₂ := by rw [h2]; positivity
    have t1 := to_W2 (m := m) (g := n-m) r1 b1 (ρ := 2/3) x1 h3 (by norm_num) (by
      rw [h1, mul_left_comm (2/3:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) a0) h5
    have t2 := to_W2 (m := m) (g := n-m) r1 b1 (ρ := 2/3) x2 h4 (by norm_num) (by
      rw [h2, cc, mul_left_comm (2/3:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) a0) h6
    have s1 := tiny H (e := r*r) (by nlinarith) (by norm_num) (by norm_num) t1 k1 (by positivity)
    have s2 := tiny H (e := 2*r*r) (by nlinarith) (by norm_num) (by norm_num) t2 k2 (by positivity)
    linarith
  have ch (x : ℕ) : cH r x ≤ ((r:ℝ)+1)^x := by
    refine (cH_le hr).trans (le_of_eq ?_)
    push_cast; rfl
  have b0 : (0:ℝ) < 2^(r-2) := by positivity
  constructor
  · refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (ch m) (by positivity))
      (mul_le_mul_of_nonneg_right (ch m) (by positivity))) (le_trans (le_of_eq ?_)
      (main (Y₁ := 2^(r-2)) (Y₂ := c) rfl rfl (by positivity) (by positivity)
        (by linarith) (by rw [cc]; linarith)))
    rw [← sp1 H.hmn, ← sp1 H.hmn]; ring
  · refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (ch n) (by positivity))
      (mul_le_mul_of_nonneg_right (ch n) (by positivity))) (le_trans (le_of_eq ?_)
      (main (Y₁ := r+1) (Y₂ := r+1) rfl rfl a0 a0 (by linarith) (by linarith)))
    rw [← sp2 H.hmn, ← sp2 H.hmn]; ring

/-- Errors in the count of the copies. -/
theorem errF_le :
    (r:ℝ)^m * (2^r * (2^(r-1)/2)^n) ≤ unit r m * Wr' r m n ∧
    (r:ℝ)^n * (2^r * (2^(r-1)/2)^m) ≤ unit r m * Wr' r m n ∧
    2^(r*r) * ((r:ℝ)^m * (r:ℝ)^n) ≤ unit r m * Wr' r m n := by
  have hr := H.hr
  have r1 := H.R16
  have b1 := H.B1000
  have r0 : (0:ℝ) ≤ r := by linarith
  have e : (2:ℝ)^(r-1)/2 = 2^(r-2) := by rw [castU H]; ring
  rw [e]
  have b0 : (0:ℝ) < 2^(r-2) := by positivity
  have x1 : (r:ℝ) * 2^(r-2) ≤ 0.54 * (2*(r-1)*(2^(r-2)+1)) := by
    have : (r:ℝ) ≤ 0.54 * (2*(r-1)) := by linarith
    calc (r:ℝ) * 2^(r-2) ≤ (0.54 * (2*(r-1))) * (2^(r-2)+1) :=
          mul_le_mul this (by linarith) b0.le (by linarith)
      _ = _ := by ring
  have x2 : (r:ℝ) * r ≤ 0.54 * (2*(r-1)*(2^(r-2)+1)) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have t := tiny H (e := r) (c := 2^r) (by nlinarith) (by norm_num) (by norm_num)
      (to_W1 (m := m) (g := n-m) r1 b1 (X := r * 2^(r-2)) (Y := 2^(r-2)) (ρ := 0.54) (by positivity)
        b0.le (by norm_num) x1 (by linarith)) le_rfl (by positivity)
    refine le_trans (le_of_eq ?_) t
    rw [← sp1 H.hmn]; ring
  · have t := tiny H (e := r) (c := 2^r) (by nlinarith) (by norm_num) (by norm_num)
      (to_W1 (m := m) (g := n-m) r1 b1 (X := r * 2^(r-2)) (Y := r) (ρ := 0.54) (by positivity)
        r0 (by norm_num) x1 (by linarith)) le_rfl (by positivity)
    refine le_trans (le_of_eq ?_) t
    rw [← sp2 H.hmn]; ring
  · have t := tiny H (e := r*r) (c := 2^(r*r)) (by nlinarith) (by norm_num) (by norm_num)
      (to_W1 (m := m) (g := n-m) r1 b1 (X := r * r) (Y := r) (ρ := 0.54) (by positivity)
        r0 (by norm_num) x2 (by linarith)) le_rfl (by positivity)
    refine le_trans (le_of_eq ?_) t
    rw [← sp1 H.hmn]

end

end CorankLow

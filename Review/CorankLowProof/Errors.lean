module

public import Review.CorankLowProof.Weights
public import Review.CorankLowProof.Cases

@[expose] public section

/-! # The arrays outside the main families -/

noncomputable section
namespace CorankLow

open Finset
open FiniteMath.Verification.ProductSplit (Stable Clique)
open scoped Classical

variable {r m n : ℕ}

/-- The range of the theorem. -/
structure Hyp (r m n : ℕ) : Prop where
  hr : 16 ≤ r
  hmn : m ≤ n
  hm : 512 * r^2 * Nat.clog 2 (2*r) ≤ m

theorem five_le (hr : 16 ≤ r) : 5 ≤ Nat.clog 2 (2*r) := by
  by_contra h
  have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (2*r)
  have := h1.trans (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show Nat.clog 2 (2*r) ≤ 4 by omega))
  omega

theorem big_B : ∀ r, 16 ≤ r → 1000 * r ≤ 2^(r-2) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [show r + 1 - 2 = r - 2 + 1 by omega, pow_succ]
    omega

theorem big_sq : ∀ r, 16 ≤ r → 32 * r^2 ≤ 2^r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ 2 r]
    nlinarith

namespace Hyp

variable (H : Hyp r m n)
include H

theorem R16 : (16:ℝ) ≤ r := by exact_mod_cast H.hr

theorem B1000 : 1000 * (r:ℝ) ≤ 2^(r-2) := by exact_mod_cast big_B r H.hr

/-- `128 * r * L` in units of `m / (4 * r)`. -/
theorem room : (512 * r^2 * Nat.clog 2 (2*r) : ℝ) ≤ m := by exact_mod_cast H.hm

theorem L5 : (5:ℝ) ≤ Nat.clog 2 (2*r) := by exact_mod_cast five_le H.hr

theorem rm : 2560 * (r:ℝ)^2 ≤ m := by
  have := H.room
  have := H.L5
  have := H.R16
  nlinarith [sq_nonneg (r:ℝ)]

/-- `m / r` is large. -/
theorem slope : 2560 * (r:ℝ) ≤ m / r := by
  have := H.R16
  rw [le_div_iff₀ (by linarith)]
  linarith [H.rm]

theorem mpos : 0 < m := by
  have := H.rm
  have := H.R16
  have : (0:ℝ) < m := by nlinarith
  exact_mod_cast this

theorem npos : 0 < n := H.mpos.trans_le H.hmn

end Hyp

/-- The unit in which errors are measured. -/
def unit (r m : ℕ) : ℝ := Real.exp (-(m/r/16 : ℝ))

theorem two_pow_exp (e : ℕ) : (2:ℝ)^e ≤ Real.exp e := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc (2:ℝ)^e ≤ (Real.exp 1)^e := pow_le_pow_left₀ (by norm_num) h e
    _ = Real.exp e := by rw [← Real.exp_natCast_mul, mul_one]

theorem absorb (H : Hyp r m n) {e : ℕ} (he : (e:ℝ) ≤ 4 * r^2 * Nat.clog 2 (2*r)) :
    (2:ℝ)^e * Real.exp (-(m/25)) ≤ unit r m := by
  have r0 : (0:ℝ) < r := by linarith [H.R16]
  have h1 := H.room
  have hd : (m/r/16 : ℝ) ≤ m/256 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := H.R16
    have : (0:ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  refine (mul_le_mul_of_nonneg_right (two_pow_exp e) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : (0:ℝ) ≤ m := Nat.cast_nonneg _
  linarith

/-- The number of arrays divided by `2 ^ (m + n)`. -/
def cnt (X : Finset (Rows m n)) : ℝ := #X / 2^(m+n)

theorem cnt_mono {X Y : Finset (Rows m n)} (h : X ⊆ Y) : cnt X ≤ cnt Y :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

theorem cnt_tr (P : Rows n m → Prop) :
    cnt (univ.filter fun x : Rows m n => P (tr x)) = cnt (univ.filter P) := by
  unfold cnt
  rw [add_comm m n]
  congr 2
  refine card_equiv (Equiv.piComm fun _ _ => Bool) fun x => ?_
  simp only [mem_filter, mem_univ, true_and]
  rfl

theorem weight_le {a b X Y : ℕ} (hmn : m ≤ n) (h : a * b ≤ X) (h' : b ≤ Y) :
    a^m * b^n ≤ X^m * Y^(n-m) := by
  calc a^m * b^n = (a*b)^m * b^(n-m) := by
        rw [mul_pow, mul_assoc, ← pow_add]; congr 2; omega
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_left h' _)

theorem cnt_le {X : Finset (Rows m n)} {e K : ℕ} (h : #X ≤ 2^e * (2^(m+n) * K)) :
    cnt X ≤ 2^e * K := by
  unfold cnt
  rw [div_le_iff₀ (by positivity)]
  calc (#X : ℝ) ≤ ((2^e * (2^(m+n) * K) : ℕ) : ℝ) := by exact_mod_cast h
    _ = _ := by push_cast; ring

abbrev Wr' (r m n : ℕ) : ℝ := Wt r (2^(r-2)) m (n-m)

/-- Smaller ranks. -/
theorem err_low (H : Hyp r m n) :
    cnt (univ.filter fun x : Rows m n => (mat x).rank < r) ≤ unit r m * Wr' r m n := by
  have hr := H.hr
  have w := Wt_pos (m := m) (g := n-m) H.R16 H.B1000
  have c := class_sum (r := r) H.mpos H.npos (by omega) (((r-1)*2^(r-2))^m * (2^(r-2))^(n-m))
    (univ.filter fun x : Rows m n => (mat x).rank < r) (fun x hx => (mem_filter.1 hx).2.le)
    fun x hx => by
      obtain ⟨a, b, T, red, R, C⟩ := exists_complete x H.mpos H.npos
      have rk : (mat T).rank ≤ r - 1 := by rw [red.rank]; have := (mem_filter.1 hx).2; omega
      obtain ⟨f, g, -⟩ := red.built
      have a0 := (f ⟨0, H.mpos⟩).pos
      have b0 := (g ⟨0, H.npos⟩).pos
      refine ⟨a, b, T, red, R, C, weight_le H.hmn ?_ ?_⟩
      · have := FiniteMath.Verification.BinaryProducts.unconditional (mat T) (mat_signs T)
          (distinct' red.rows b0) (distinct' red.cols a0) (r-1) rk
        rw [Fintype.card_fin, Fintype.card_fin, show r - 1 = r - 2 + 1 by omega, pow_succ] at this
        rw [show r - 1 = r - 2 + 1 by omega]
        nlinarith
      · have := size_le red.cols a0
        rw [rank_tr] at this
        have := this.trans (Nat.pow_le_pow_right (show 0 < 2 by norm_num) rk)
        rw [show r - 1 = r - 2 + 1 by omega, pow_succ] at this
        omega
  refine (cnt_le c).trans ?_
  have b1 := H.B1000
  have r1 := H.R16
  have k : ((((r-1)*2^(r-2))^m * (2^(r-2))^(n-m) : ℕ) : ℝ) ≤ (1/2)^m * Wr' r m n := by
    push_cast [show 1 ≤ r by omega]
    exact to_W1 r1 b1 (mul_nonneg (by linarith) (by positivity)) (by positivity) (by norm_num)
      (by nlinarith) (by linarith)
  calc (2:ℝ)^(4 * r^2 * Nat.clog 2 (2*r)) * _
      ≤ (2:ℝ)^(4 * r^2 * Nat.clog 2 (2*r)) * (Real.exp (-(m/25)) * Wr' r m n) := by
        refine mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_right ?_ w.le)) (by positivity)
        refine (pow_exp (x := 1/25) (by norm_num) (by norm_num) m).trans (le_of_eq ?_)
        congr 1; ring
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (absorb H (by push_cast; exact le_rfl)) w.le

/-- Tables of small product. -/
theorem err_light (H : Hyp r m n) :
    cnt (univ.filter fun x : Rows m n => (mat x).rank = r ∧ Light r x) ≤ unit r m * Wr' r m n := by
  have hr := H.hr
  have w := Wt_pos (m := m) (g := n-m) H.R16 H.B1000
  have c := class_sum (r := r) H.mpos H.npos (by omega)
    ((3*(r+1)*2^(r-3))^m * (5*2^(r-4))^(n-m))
    (univ.filter fun x : Rows m n => (mat x).rank = r ∧ Light r x)
    (fun x hx => (mem_filter.1 hx).2.1.le) fun x hx => by
      obtain ⟨a, b, T, red, R, C, h1, -, h2⟩ := (mem_filter.1 hx).2.2
      refine ⟨a, b, T, red, R, C, weight_le H.hmn h1 ?_⟩
      have : 2^r = 16 * 2^(r-4) := by
        rw [show 16 = 2^4 by norm_num, ← pow_add]; congr 1; omega
      omega
  refine (cnt_le c).trans ?_
  have e3 : (2:ℝ)^(r-2) = 2 * 2^(r-3) := by rw [← pow_succ']; congr 1; omega
  have e4 : (2:ℝ)^(r-2) = 4 * 2^(r-4) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
  have k : (((3*(r+1)*2^(r-3))^m * (5*2^(r-4))^(n-m) : ℕ) : ℝ) ≤ Real.exp (-(m/25)) * Wr' r m n := by
    push_cast
    refine le_trans (le_of_eq ?_) (light H.R16 H.B1000)
    congr 2
    · rw [e3]; ring
    · rw [e4]; ring
  calc (2:ℝ)^(4 * r^2 * Nat.clog 2 (2*r)) * _
      ≤ (2:ℝ)^(4 * r^2 * Nat.clog 2 (2*r)) * (Real.exp (-(m/25)) * Wr' r m n) :=
        mul_le_mul_of_nonneg_left k (by positivity)
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (absorb H (by push_cast; exact le_rfl)) w.le

/-- The arrays without a row type for some slot. -/
theorem err_miss (H : Hyp r m n) :
    cnt (Miss (r-1) m n) ≤ unit r m * Wr' r m n ∧ cnt (Miss (r-1) n m) ≤ unit r m * Wr' r m n := by
  have hr := H.hr
  have r1 := H.R16
  have b1 := H.B1000
  have r0 : (0:ℝ) < r := by linarith
  have w := Wt_pos (m := m) (g := n-m) r1 b1
  have e2 : (2:ℝ)^(r-1) + 2 = 2 * (2^(r-2) + 1) := by
    rw [show r - 1 = r - 2 + 1 by omega, pow_succ]; ring
  have gen (x y : ℕ) : cnt (Miss (r-1) x y) ≤
      2 * (r-1) * ((2*(r-1) - 1)^x * (2^(r-2) + 1)^y) := by
    unfold cnt
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (Nat.cast_le.2 (Miss_card (h := r-1) (by omega))) (le_of_eq ?_)
    push_cast [show 1 ≤ 2*(r-1) by omega, show 1 ≤ r by omega]
    rw [e2, mul_pow, pow_add]; ring
  have small {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : X ≤ (2*(r-1) - 1) * (2^(r-2) + 1))
      (h' : Y ≤ 2^(r-2) + 1) : 2 * (r-1) * (X^m * Y^(n-m)) ≤ unit r m * Wr' r m n := by
    have i1 : 1/(2*(r:ℝ)) * (2*(r-1)) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
    have i2 : 1/(2*(r:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have t := to_W1 (m := m) (g := n-m) r1 b1 (X := X) (Y := Y) (ρ := 1 - 1/(2*(r:ℝ))) hX hY
      (by linarith) (h.trans (by
        calc (2*((r:ℝ)-1) - 1) * (2^(r-2) + 1) ≤ ((1 - 1/(2*(r:ℝ))) * (2*(r-1))) * (2^(r-2) + 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring)) h'
    calc 2 * ((r:ℝ)-1) * (X^m * Y^(n-m))
        ≤ Real.exp (2*r) * (Real.exp (-(1/(2*(r:ℝ))*m)) * Wr' r m n) := by
          refine mul_le_mul ?_ (t.trans (mul_le_mul_of_nonneg_right
            (pow_exp (by linarith) le_rfl m) w.le)) (by positivity) (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (2*(r:ℝ))]
      _ = Real.exp (2*r - m/r/2) * Wr' r m n := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) w.le
          have := H.slope
          linarith
  have q : (0:ℝ) ≤ 2*(r-1) - 1 := by linarith
  constructor
  · refine (gen m n).trans (le_trans (le_of_eq ?_) (small (X := (2*(r-1) - 1) * (2^(r-2) + 1))
      (Y := 2^(r-2) + 1) (mul_nonneg q (by positivity)) (by positivity) le_rfl le_rfl))
    rw [mul_pow, mul_assoc ((2*((r:ℝ)-1) - 1)^m), ← pow_add, Nat.add_sub_cancel' H.hmn]
  · refine (gen n m).trans (le_trans (le_of_eq ?_) (small (X := (2*(r-1) - 1) * (2^(r-2) + 1))
      (Y := 2*(r-1) - 1) (mul_nonneg q (by positivity)) q le_rfl (by linarith)))
    have e : (2*((r:ℝ)-1) - 1)^n = (2*(r-1) - 1)^m * (2*(r-1) - 1)^(n-m) := by
      rw [← pow_add, Nat.add_sub_cancel' H.hmn]
    rw [mul_pow, e]; ring

end CorankLow

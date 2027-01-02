module

public import Review.CorankLowProof.Errors

@[expose] public section

/-! # The numbers of arrays in the two families -/

noncomputable section
namespace CorankLow

open Finset
open scoped Classical

variable {r m n x y : ℕ}

def U (r : ℕ) : ℝ := 2 ^ (r - 1)

def F (r x y : ℕ) : ℝ := 1 / 2 ^ r * Nat.stirlingSecond x r * U r ^ y

def J (r x y : ℕ) : ℝ :=
  ((2 * (r - 1)).factorial * Nat.stirlingSecond x (2 * (r - 1)) : ℝ) / (2 ^ r * (r - 1).factorial) *
    ((U r / 2 + 1) ^ y - (U r / 2) ^ y)

def H (r x y : ℕ) : ℝ :=
  (8 * (r + 1).choose 4 * Nat.stirlingSecond x (r + 1) : ℝ) / 2 ^ (r + 1) * (3 * U r / 4) ^ y

theorem U_half (hr : 16 ≤ r) : U r / 2 = 2^(r-2) := by
  rw [U, show r - 1 = r - 2 + 1 by omega, pow_succ]; ring

theorem U_three (hr : 16 ≤ r) : 3 * U r / 4 = 3 * 2^(r-3) := by
  rw [U, show r - 1 = r - 3 + 2 by omega, pow_add]; ring

/-- The coefficient of the pairs. -/
def cJ (r x : ℕ) : ℝ :=
  ((2 * (r - 1)).factorial * Nat.stirlingSecond x (2 * (r - 1)) : ℝ) / (2 ^ r * (r - 1).factorial)

def cH (r x : ℕ) : ℝ := (8 * (r + 1).choose 4 * Nat.stirlingSecond x (r + 1) : ℝ) / 2 ^ (r + 1)

theorem cJ_nonneg : 0 ≤ cJ r x := by unfold cJ; positivity

theorem cH_nonneg : 0 ≤ cH r x := by unfold cH; positivity

theorem surj_le (x a : ℕ) : (a.factorial * Nat.stirlingSecond x a : ℝ) ≤ (a:ℝ)^x := by
  rw [← Nat.cast_mul, ← onto_eq]
  exact_mod_cast onto_le x a

theorem cJ_le : cJ r x ≤ (2 * (r - 1) : ℕ)^x := by
  unfold cJ
  refine (div_le_self (by positivity) ?_).trans (surj_le x _)
  have a : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have b : (1:ℝ) ≤ (r-1).factorial := by exact_mod_cast Nat.factorial_pos (r-1)
  nlinarith

theorem cH_le (hr : 16 ≤ r) : cH r x ≤ (r + 1 : ℕ)^x := by
  unfold cH
  refine le_trans ?_ (surj_le x _)
  rw [div_le_iff₀ (by positivity)]
  have a : ((r+1).choose 4 : ℝ) ≤ 2^(r+1) := by exact_mod_cast Nat.choose_le_two_pow (r+1) 4
  have b : (8:ℝ) ≤ (r+1).factorial := by
    have : Nat.factorial 4 ≤ (r+1).factorial := Nat.factorial_le (by omega)
    have : 8 ≤ (r+1).factorial := le_trans (by decide) this
    exact_mod_cast this
  have s : (0:ℝ) ≤ Nat.stirlingSecond x (r+1) := Nat.cast_nonneg _
  calc (8 * (r+1).choose 4 * Nat.stirlingSecond x (r+1) : ℝ)
      ≤ ((r+1).factorial * 2^(r+1)) * Nat.stirlingSecond x (r+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul b a (Nat.cast_nonneg _) (by positivity)) s
    _ = _ := by ring

theorem famJ_le (hr : 16 ≤ r) : cnt (famJ (r-1) x y) ≤ J r x y := by
  obtain ⟨h, rfl⟩ : ∃ h, r = h + 2 := ⟨r - 2, by omega⟩
  have a := Nat.cast_le (α := ℝ).2 (fam_upper (m := x) (closed_QJ (h := h+1) (n := y)))
  have b := Nat.cast_le (α := ℝ).2 (QJ_card (h := h+1) (n := y) (by omega))
  have le : (2^(h+1))^y ≤ (2^(h+1)+2)^y := Nat.pow_le_pow_left (by omega) y
  push_cast [le] at a b
  have e : ((2:ℝ)^(h+1)+2)^y - (2^(h+1))^y = 2^y * ((2^h+1)^y - (2^h)^y) := by
    rw [mul_sub, ← mul_pow, ← mul_pow, pow_succ]; congr 2 <;> ring
  rw [e] at b
  unfold J cnt
  rw [U_half hr]
  simp only [show h + 2 - 1 = h + 1 by omega, show h + 2 - 2 = h by omega]
  change (#(fam x (QJ (h+1) y)) : ℝ) / _ ≤ _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have p : (0:ℝ) < 2^(2*(h+1)) := by positivity
  refine le_of_mul_le_mul_right ?_ p
  have f0 : (0:ℝ) ≤ (h+1).factorial * 2^(h+1+1) := by positivity
  have s0 : (0:ℝ) ≤ Nat.stirlingSecond x (2*(h+1)) * 2^x := by positivity
  calc (#(fam x (QJ (h+1) y)) : ℝ) * (2^(h+2) * (h+1).factorial) * 2^(2*(h+1))
      = (#(fam x (QJ (h+1) y)) * 2^(2*(h+1))) * ((h+1).factorial * 2^(h+1+1)) := by ring
    _ ≤ (Nat.stirlingSecond x (2*(h+1)) * (2^x * #(QJ (h+1) y))) * ((h+1).factorial * 2^(h+1+1)) :=
        mul_le_mul_of_nonneg_right a f0
    _ = (Nat.stirlingSecond x (2*(h+1)) * 2^x) * ((h+1).factorial * 2^(h+1+1) * #(QJ (h+1) y)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b s0
    _ = _ := by rw [pow_add 2 x y]; ring

theorem goodJ_ge (hr : 16 ≤ r) (hy : 0 < y) (c : ℕ) :
    J r x y ≤ cnt (goodJ (r-1) x y c) + cJ r x * ((2^(r-1))^(r-2) * (2^(r-3) + 1)^y) +
      cJ r x * ((2^(r-1) + 2)^c * (c:ℝ)^y) := by
  obtain ⟨h, rfl⟩ : ∃ h, r = h + 3 := ⟨r - 3, by omega⟩
  have a := Nat.cast_le (α := ℝ).2 (fam_lower (m := x) (Q := QF (h+2) y c) hy fun V hV => by
    obtain ⟨τ, g⟩ := (mem_filter.1 hV).2
    exact full_distinct g)
  have b := Nat.cast_le (α := ℝ).2 (QF_card (h := h+2) (n := y) (by omega) c)
  push_cast at a b
  have e1 : ((2:ℝ)^(h+2)+2)^y = 2^y * (2^(h+1)+1)^y := by
    rw [← mul_pow, pow_succ]; congr 1; ring
  have e2 : ((2:ℝ)^(h+2))^y = 2^y * (2^(h+1))^y := by
    rw [← mul_pow, pow_succ 2 (h+1)]; congr 1; ring
  have e3 : ((2:ℝ)^(h+1)+2)^y = 2^y * (2^h+1)^y := by
    rw [← mul_pow, pow_succ]; congr 1; ring
  have e4 : (2*(c:ℝ))^y = 2^y * c^y := mul_pow _ _ _
  rw [e1, e2, e3, e4] at b
  unfold J cJ cnt
  rw [U_half hr]
  simp only [show h + 3 - 1 = h + 2 by omega, show h + 3 - 2 = h + 1 by omega,
    show h + 3 - 3 = h by omega] at *
  set f : ℝ := ((2*(h+2)).factorial : ℝ)
  set s : ℝ := (Nat.stirlingSecond x (2*(h+2)) : ℝ)
  set g : ℝ := ((h+2).factorial : ℝ)
  set N : ℝ := (#(goodJ (h+2) x y c) : ℝ) with hN
  change s * _ ≤ N * _ at a
  have g0 : 0 < g := by positivity
  have s0 : 0 ≤ s := by positivity
  have p : (0:ℝ) < 2^(2*(h+2)) := by positivity
  have py : (0:ℝ) < 2^y := by positivity
  have px : (0:ℝ) < 2^x := by positivity
  -- combine
  have key : f * s * ((2^(h+1)+1)^y - (2^(h+1))^y) ≤ N / 2^(x+y) * (2^(h+3) * g) +
      f * s * ((2^(h+2))^(h+1) * (2^h+1)^y + (2^(h+2)+2)^c * c^y) := by
    have t1 : f * (2^y * (2^(h+1)+1)^y) ≤ g * 2^(h+3) * (#(QF (h+2) y c) / 2^(2*(h+2))) +
        f * (2^y * (2^(h+1))^y + (2^(h+2))^(h+1) * (2^y * (2^h+1)^y) + (2^(h+2)+2)^c * (2^y * c^y)) := by
      refine le_of_mul_le_mul_right ?_ p
      refine le_trans (le_of_eq ?_) (b.trans (le_of_eq ?_))
      · ring
      · field_simp
    have t2 : s * (#(QF (h+2) y c) / 2^(2*(h+2))) ≤ N / 2^x := by
      rw [← mul_div_assoc, div_le_div_iff₀ p px]
      linarith
    have t3 := mul_le_mul_of_nonneg_left t1 s0
    have t4 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ g * 2^(h+3) by positivity)
    refine le_of_mul_le_mul_right ?_ py
    have e : N / 2^(x+y) * (2^(h+3) * g) * 2^y = g * 2^(h+3) * (N / 2^x) := by
      rw [pow_add]; field_simp
    rw [add_mul, e]
    nlinarith
  have q : (0:ℝ) < 2^(h+3) * g := by positivity
  rw [← mul_div_right_comm, div_le_iff₀ q]
  refine key.trans (le_of_eq ?_)
  field_simp
  ring

theorem famH_le (hr : 16 ≤ r) : cnt (famH (r+1) x y) ≤ H r x y := by
  have a := Nat.cast_le (α := ℝ).2 (fam_upper (m := x) (closed_QH (l := r+1) (n := y)))
  have b := Nat.cast_le (α := ℝ).2 (QH_card (l := r+1) (n := y))
  push_cast at a b
  have e : (6 * (2:ℝ)^(r-3))^y = 2^y * (3 * 2^(r-3))^y := by
    rw [← mul_pow]; congr 1; ring
  rw [e] at b
  unfold H cnt
  rw [U_three hr]
  change (#(fam x (QH (r+1) y)) : ℝ) / _ ≤ _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  refine a.trans ?_
  have s0 : (0:ℝ) ≤ Nat.stirlingSecond x (r+1) * 2^x := by positivity
  have := mul_le_mul_of_nonneg_left b s0
  rw [pow_add 2 x y]
  nlinarith

theorem goodH_ge (hr : 16 ≤ r) (hy : 0 < y) (c : ℕ) :
    H r x y ≤ cnt (goodH (r+1) x y c) + cH r x * ((3 * 2^(r-2))^(r-1) * (2^(r-2))^y) +
      cH r x * ((3 * 2^(r-2))^c * (c:ℝ)^y) := by
  have a := Nat.cast_le (α := ℝ).2 (fam_lower (m := x) (Q := QG (r+1) y c) hy fun V hV => by
    obtain ⟨τ, h, g⟩ := (mem_filter.1 hV).2
    exact good_distinct h g)
  have b := Nat.cast_le (α := ℝ).2 (QG_card (l := r+1) (n := y) (by omega) c)
  push_cast at a b
  have e : (6 * (2:ℝ)^(r-3))^y = 2^y * (3 * 2^(r-3))^y := by
    rw [← mul_pow]; congr 1; ring
  have e' : 6 * (2:ℝ)^(r-3) = 3 * 2^(r-2) := by
    rw [show r - 2 = r - 3 + 1 by omega, pow_succ]; ring
  have e3 : ((2:ℝ)^(r-1))^y = 2^y * (2^(r-2))^y := by
    rw [← mul_pow, show r - 1 = r - 2 + 1 by omega, pow_succ]; congr 1; ring
  have e4 : (2*(c:ℝ))^y = 2^y * c^y := mul_pow _ _ _
  rw [e, e', e3, e4] at b
  unfold H cH cnt
  rw [U_three hr]
  set s : ℝ := (Nat.stirlingSecond x (r+1) : ℝ)
  set C : ℝ := ((r+1).choose 4 : ℝ)
  set N : ℝ := (#(goodH (r+1) x y c) : ℝ) with hN
  change s * _ ≤ N * _ at a
  have s0 : 0 ≤ s := by positivity
  have p : (0:ℝ) < 2^(r+1) := by positivity
  have py : (0:ℝ) < 2^y := by positivity
  have px : (0:ℝ) < 2^x := by positivity
  have key : 8 * C * s * (3 * 2^(r-3))^y ≤ N / 2^(x+y) * 2^(r+1) +
      8 * C * s * ((3 * 2^(r-2))^(r-1) * (2^(r-2))^y + (3 * 2^(r-2))^c * c^y) := by
    have t2 : s * #(QG (r+1) y c) ≤ N / 2^x * 2^(r+1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ px]; linarith
    have t3 := mul_le_mul_of_nonneg_left b s0
    refine le_of_mul_le_mul_right ?_ py
    have e : N / 2^(x+y) * 2^(r+1) * 2^y = N / 2^x * 2^(r+1) := by
      rw [pow_add]; field_simp
    rw [add_mul, e]
    nlinarith
  rw [← mul_div_right_comm, div_le_iff₀ p]
  refine key.trans (le_of_eq ?_)
  field_simp
  ring

end CorankLow

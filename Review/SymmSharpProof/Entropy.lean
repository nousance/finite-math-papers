module

public import Review.SymmSharpProof.Dictionary
public import Review.SymmCountRecoveryProof.Cube

@[expose] public section

/-! # Size of the dictionary and of its sample catalogue -/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Module FiniteMath.SymmCount FiniteMath.SymmNaming
open scoped Classical Pointwise

variable {s A m : ℕ} {κ β α : ℝ}

def width (s m : ℕ) : ℕ := max m ⌈(s:ℝ)/scaleT s⌉₊

theorem width_le (hs : 2 ≤ s) (hm : m ≤ s) :
    width s m ≤ s ∧ (width s m:ℝ) ≤ m + 3*((s:ℝ)/scaleT s) := by
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have T0 : 0 < scaleT s := by linarith
  have s0 := Nat.cast_nonneg (α := ℝ) s
  have l : 1 ≤ 2*((s:ℝ)/scaleT s) := by
    rw [← mul_div_assoc, le_div_iff₀ T0, one_mul]; exact scaleT_le (by omega)
  unfold width
  constructor
  · exact max_le hm (Nat.ceil_le.mpr (div_le_self s0 T1))
  · rw [Nat.cast_max]
    have e := Nat.ceil_lt_add_one (show 0 ≤ (s:ℝ)/scaleT s by positivity)
    exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) m])

theorem dict_size (hs : 2 ≤ s) (a0 : 0 < α) (k : ℕ) :
    Real.logb 2 (shortWords s ⌈(s:ℝ)^α⌉₊ k).card ≤
      s + k * (2 + α * Real.logb 2 (s:ℝ)) := by
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have s0 : (0:ℝ) < s := by linarith
  let B := ⌈(s:ℝ)^α⌉₊
  have B1 : 1 ≤ B := Nat.ceil_pos.2 (by positivity)
  have bp : (0:ℝ) < B := by positivity
  have D0 : (0:ℝ) < (shortWords s B k).card := by exact_mod_cast (shortWords_ne B1).card_pos
  have D : ((shortWords s B k).card:ℝ) ≤ 2^s*(2*(B:ℝ))^k := by exact_mod_cast shortWords_card B1
  have up := Real.logb_le_logb_of_le one_lt_two D0 D
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_mul (by positivity) (by positivity), Real.logb_self_eq_one one_lt_two, mul_one] at up
  have b : (B:ℝ) ≤ 2*(s:ℝ)^α := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (s:ℝ)^α by positivity)
    change (B:ℝ) < _ at h
    linarith [Real.one_le_rpow s1 a0.le]
  have h := Real.logb_le_logb_of_le one_lt_two bp b
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_self_eq_one one_lt_two,
    Real.logb_rpow_eq_mul_logb_of_pos s0] at h
  refine up.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  linarith

def sampleCost (A : ℕ) (β κ : ℝ) := 2*(2+2*(A:ℝ))/β + 5 + κ

/-- The choice of α is made once for a fixed bit law and support
multiplier A. It is independent of the dimension bound m. -/
theorem sample_budget (A : ℕ) (a0 : 0 < α) (β0 : 0 < β) (κ0 : 0 < κ)
    (small : α*A ≤ β*κ/600) (hs : 2 ≤ s) (hm : m ≤ s) :
    ∃ n : ℕ,
      (Real.logb 2 (shortWords s ⌈(s:ℝ)^α⌉₊ (A*width s m)).card + 2) /
        (β * Real.logb 2 s) ≤ n ∧
      (s:ℝ)/scaleT s^6 ≤ n ∧
      ((n:ℝ)+1)*s ≤ κ*(m*s/600) + sampleCost A β κ*((s:ℝ)^2/scaleT s) := by
  set T := scaleT s
  have T1 : 1 ≤ T := one_le_scaleT (by positivity)
  have T0 : 0 < T := by linarith
  have s2 : (2:ℝ) ≤ s := by exact_mod_cast hs
  have s0 : (0:ℝ) < s := by positivity
  have q0 : 0 ≤ (s:ℝ)/T := by positivity
  have q1 : 1 ≤ 2*((s:ℝ)/T) := by
    rw [← mul_div_assoc, le_div_iff₀ T0, one_mul]; exact scaleT_le (by omega)
  have tl : T/2 ≤ Real.logb 2 (s:ℝ) := by
    have h := Real.logb_le_logb_of_le one_lt_two (by positivity) (by nlinarith : (s:ℝ)+2 ≤ (s:ℝ)^2)
    rw [Real.logb_pow] at h
    change T ≤ _ at h; push_cast at h; linarith
  have lp : 0 < Real.logb 2 (s:ℝ) := by linarith
  set w := width s m
  obtain ⟨ws,wm⟩ := width_le hs hm
  have ws' : (w:ℝ) ≤ s := by exact_mod_cast ws
  let N := 2*(2+2*(A:ℝ))/β * ((s:ℝ)/T) + κ*w/600 + s/T
  have n0 : 0 ≤ N := by unfold N; positivity
  have nc := Nat.le_ceil N
  refine ⟨⌈N⌉₊, le_trans ?_ nc, le_trans ?_ nc, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have card := dict_size hs a0 (A*w)
    rw [Nat.cast_mul] at card
    have a : (2+2*(A:ℝ))*s ≤ 2*(2+2*(A:ℝ))/β * ((s:ℝ)/T)*(β*Real.logb 2 s) := by
      have aux := mul_le_mul_of_nonneg_left tl (show 0 ≤ 2*(2+2*(A:ℝ))/β * ((s:ℝ)/T)*β by positivity)
      rw [show 2*(2+2*(A:ℝ))/β * ((s:ℝ)/T)*β*(T/2) = (2+2*(A:ℝ))*s by field_simp] at aux
      linarith
    have b := mul_le_mul_of_nonneg_right small (show 0 ≤ (w:ℝ)*Real.logb 2 s by positivity)
    unfold N
    linarith only [s2,card,a,b,mul_le_mul_of_nonneg_left ws' (Nat.cast_nonneg (α := ℝ) A),
      show 0 ≤ (s:ℝ)/T*(β*Real.logb 2 s) by positivity]
  · have le : T ≤ T^6 := by simpa using pow_le_pow_right₀ T1 (by decide : 1 ≤ 6)
    refine (div_le_div_of_nonneg_left s0.le T0 le).trans ?_
    exact le_add_of_nonneg_left (by positivity)
  · have c : (⌈N⌉₊:ℝ) < N+1 := Nat.ceil_lt_add_one n0
    have wm' : (w:ℝ) ≤ m + 3*((s:ℝ)/T) := wm
    have c' : (⌈N⌉₊:ℝ)+1 ≤ κ*m/600 + sampleCost A β κ*((s:ℝ)/T) := by
      unfold N at c
      unfold sampleCost
      linarith only [c, q1, mul_le_mul_of_nonneg_left wm' κ0.le, mul_nonneg κ0.le q0]
    refine (mul_le_mul_of_nonneg_right c' s0.le).trans (le_of_eq ?_)
    ring

end FiniteMath.SymmWeight.Sharp

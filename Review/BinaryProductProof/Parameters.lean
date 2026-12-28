module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scalar estimates for the hierarchy of products

Write r = s+k. Work with twice the size threshold, so there are
no fractions. All small cases in this file use kernel reduction.
-/

namespace SignProjection.Hierarchy

def H (s : ℕ) := 2^(s-1)
def threshold (s k : ℕ) := (s+1)*2^k
def target (s k : ℕ) := s*(H s+k)*2^k
def prior (s k : ℕ) := target (s+1) (k-1)
def half (s k : ℕ) := (s+1)*2^(k-1)
def stricter (s k : ℕ) := (s-1)*(H s+2*k)*2^k

variable {s k j w : ℕ}

theorem pow_growth (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem pow_step {k : ℕ} (hk : 1 ≤ k) : 2^k = 2^(k-1)*2 := by
  conv => lhs; rw [show k = k-1+1 by omega, pow_succ]

theorem half_eq (s : ℕ) (hk : 1 ≤ k) : threshold s k = 2*half s k := by
  unfold threshold half
  rw [pow_step hk]
  ring

theorem scale_eq (s k : ℕ) (hs : 1 ≤ s) : 2^(s+k) = 2*(H s * 2^k) := by
  unfold H
  rw [pow_add, pow_step hs]
  ring

theorem prior_eq (s k : ℕ) : prior s k = (s+1)*(2^s+(k-1))*2^(k-1) := by
  simp [prior,target,H]

theorem next_size (s : ℕ) (hk : 1 ≤ k) : threshold (s+1) (k-1) ≤ threshold s k := by
  rw [half_eq s hk]
  unfold threshold half
  nlinarith only [Nat.zero_le (s*2^(k-1))]

theorem next_product (s : ℕ) (hk : 1 ≤ k) :
    2 * target s (k-1) + s*2^k = target s k := by
  unfold target
  rw [pow_step hk]
  conv => rhs; arg 1; arg 2; arg 2; rw [show k = k-1+1 by omega]
  ring

theorem down_product (hs : 2 ≤ s) (k : ℕ) :
    2 * target (s-1) k = stricter s k := by
  unfold target stricter H
  rw [pow_step (show 1 ≤ s-1 by omega)]
  ring

theorem h_large (h : 9 ≤ s) : 4*(s-1)^2 ≤ H s := by
  induction s, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have eq : H (n+1) = H n*2 := by simp [H, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
    rw [eq, Nat.add_sub_cancel]
    have e : n = n-1+1 := by omega
    have g : 8 ≤ n-1 := by omega
    nlinarith only [ih,g,e,Nat.mul_le_mul_right (n-1) g,congrArg (· ^ 2) e]

structure Valid (s k : ℕ) : Prop where
  big : 3 ≤ s
  pos : 1 ≤ k
  small : k+2 ≤ s
  fits : (half s k+1)^2 ≤ prior s k

theorem valid_of_fit (hs : 1 ≤ s) (hk : 1 ≤ k) (fit : (half s k + 1)^2 ≤ prior s k) :
    Valid s k := by
  have cap : half s k < 2^s + (k-1) := by
    have f := fit
    rw [prior_eq, show (s+1)*(2^s+(k-1))*2^(k-1) =
      half s k * (2^s + (k-1)) by unfold half; ring] at f
    by_contra! e
    nlinarith only [f,Nat.mul_le_mul_left (half s k) e]
  have hpow := pow_growth (k-1)
  have sk : k ≤ s := by
    by_contra! no
    have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s ≤ k-1 by omega)
    unfold half at cap
    nlinarith only [Nat.mul_le_mul_right (2^(k-1)) hs,hpow,cap,h]
  by_cases large : 4 ≤ s
  · refine ⟨by omega,hk,?_,fit⟩
    by_contra! no
    have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s ≤ (k-1)+2 by omega)
    rw [pow_add] at h
    unfold half at cap
    nlinarith only [Nat.mul_le_mul_right (2^(k-1)) large,hpow,cap,h]
  · interval_cases s <;> interval_cases k <;> norm_num [prior,target,H,half] at fit
    exact ⟨by decide, by decide, by decide, by decide⟩

def tableSize (s k : ℕ) : ℕ :=
  if s = 4 then 13 else
  if s = 5 then if k = 2 then 19 else 28 else
  if s = 6 then if k = 3 then 42 else 61 else
  if k = 4 then 91 else 129

namespace Valid

variable (v : Valid s k)
include v

theorem first_end :
    18 * (H s * 2^k) ≤ 4*target s k + 12*s*2^k := by
  have hs := v.big
  have hk := v.pos
  unfold target
  have t : 18*H s ≤ 4*s*(H s + k) + 12*s := by
    by_cases h : 5 ≤ s
    · nlinarith only [Nat.mul_le_mul_right (H s) h, Nat.zero_le (s*k), Nat.zero_le s,
        Nat.zero_le (H s)]
    · interval_cases s <;> norm_num [H] <;> omega
  convert Nat.mul_le_mul_right (2^k) t using 1 <;> ring

theorem second_end :
    3*s*(s+1)*(H s*2^k) ≤ 4*(s-1)*target s k + 4*(s+1)*s*2^k := by
  have hs := v.big
  have hk := v.pos
  have t : 3*(s+1)*H s ≤ 4*(s-1)*(H s+k)+4*(s+1) := by
    by_cases h : 7 ≤ s
    · have le : 3*(s+1) ≤ 4*(s-1) := by omega
      nlinarith only [Nat.mul_le_mul_right (H s) le, Nat.zero_le ((s-1)*k), Nat.zero_le s]
    · interval_cases s <;> norm_num [H] <;> omega
  unfold target
  convert Nat.mul_le_mul_right (s*2^k) t using 1 <;> ring

/-- If both projected sides remain over threshold, the next lower
product bound leaves at least a quarter of a unit to spare. The
remaining seven pairs use the size bound instead. -/
theorem table :
    4 * stricter s k + 3*(H s * 2^k) ≤ 4 * target s k ∨
    prior s k < (tableSize s k+1)^2 ∧
    (s+1)*tableSize s k*prior s k ≤
      s*(s*2^k+2)*prior s k + (s+1)*tableSize s k*(s*2^k) := by
  have hs := v.big
  have hk := v.pos
  have hsk := v.small
  have fit := v.fits
  by_cases large : 9 ≤ s
  · left
    have prod : k*(s-2) ≤ (s-1)^2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h := h_large large
    have s₁ : s = (s-1)+1 := by omega
    have s₂ : s = (s-2)+2 := by omega
    have q : 4*((s-1)*(H s + 2*k)) + 3*H s ≤ 4*(s*(H s + k)) := by
      nlinarith only [h,prod,congrArg (· * H s) s₁,congrArg (· * k) s₁,congrArg (· * k) s₂]
    unfold stricter target
    convert Nat.mul_le_mul_right (2^k) q using 1 <;> ring
  · have kh : k ≤ 6 := by omega
    have ss : s ≤ 8 := by omega
    interval_cases s <;> interval_cases k <;>
      first | decide | norm_num [prior,target,H,half] at fit

/-- A single doubled column type cannot account for a violating product. -/
theorem one_pair :
    (half s k + 1) * stricter s k ≤ half s k * target s k := by
  have hs := v.big
  have hk := v.pos
  have hsk := v.small
  have fit := v.fits
  by_cases large : 9 ≤ s
  · have pow := h_large large
    have s₁ : s = (s-1)+1 := by omega
    have sk : (s-1)*k ≤ (s-1)^2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (by omega)
    have a : (s-1)*(H s+2*k) ≤ s*H s := by
      nlinarith only [pow,sk,congrArg (· * H s) s₁]
    have gap : 2*((s-1)*(H s+2*k)) + H s ≤ 2*(s*(H s+k)) := by
      nlinarith only [pow,sk,congrArg (· * H s) s₁,Nat.zero_le (s*k)]
    have le : (half s k + 1) * ((s-1)*(H s+2*k)) ≤ half s k * (s*(H s+k)) := by
      by_cases h : k = 1
      · subst k
        norm_num [half]
        nlinarith only [pow,large,congrArg (· * ((H s+2)*(s+2))) s₁,congrArg (· ^ 2) s₁,
          s₁, Nat.mul_le_mul_left s large]
      · have two : 2 ≤ 2^(k-1) :=
          Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ k-1 by omega)
        have hh : 2*s ≤ half s k := by
          unfold half
          nlinarith only [Nat.mul_le_mul_left (s+1) two]
        nlinarith only [Nat.mul_le_mul_right (H s) hh, Nat.mul_le_mul_left (half s k) gap,a]
    unfold stricter target
    convert Nat.mul_le_mul_right (2^k) le using 1 <;> ring
  · have kh : k ≤ 6 := by omega
    have ss : s ≤ 8 := by omega
    interval_cases s <;> interval_cases k <;>
      first | decide | norm_num [prior,target,H,half] at fit

end Valid
end SignProjection.Hierarchy

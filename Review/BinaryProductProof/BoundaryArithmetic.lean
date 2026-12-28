module

public import Review.BinaryProductProof.Interpolation

@[expose] public section

/-!
# The two sizes immediately below the next strict threshold

Write h = r−1. At b = 2h−1 or 2h, an agreement projection with
c > h implies the level-two estimate already. This file contains
the arithmetic of that assertion.
-/

namespace SignProjection.Boundary
open Hierarchy

variable {h b x : ℕ}

def first (h : ℕ) := (h-1)*(H h+2)
def second (h : ℕ) := 2*(h-1)*(H h+4)
def pair (h : ℕ) := (2*h-1)*(H h+2)

lemma growth (size : 5 ≤ h) : 4*h ≤ H h+4 := by
  induction h, size using Nat.le_induction with
  | base => decide
  | succ h hs ih =>
    have e : H (h+1) = H h*2 := by
      simp [H,← pow_succ,Nat.sub_add_cancel (show 1 ≤ h by omega)]
    rw [e]
    omega

lemma square (size : 5 ≤ h) : 2*h*(2*h) ≤ second h := by
  unfold second
  nlinarith only [Nat.mul_le_mul_left (h-1) (growth size),Nat.mul_le_mul_left h size,
    congrArg (· * h) (show h = h-1+1 by omega)]

lemma first_le (h : ℕ) : 2*first h ≤ second h := by
  unfold first second
  nlinarith only [Nat.zero_le (h-1)]

lemma pair_le (size : 5 ≤ h) : second h ≤ pair h := by
  unfold second pair
  nlinarith only [growth size,show h = h-1+1 by omega,
    congrArg (· * (H h+2)) (show 2*h-1 = 2*(h-1)+1 by omega)]

lemma last (size : 5 ≤ h) :
    2*h*(first h + 4*(h+1)) ≤ (h+1)*second h := by
  have bound : 2*h+6 ≤ H h := by have := growth size; omega
  unfold first second
  nlinarith only [Nat.mul_le_mul_left (h-1) bound,size,
    congrArg (· * (H h+2*h+4)) (show h = h-1+1 by omega),
    show h = h-1+1 by omega, congrArg (· * h) (show h = h-1+1 by omega)]

lemma quadratic (large : 10 ≤ h) (hb : b = 2*h-1 ∨ b = 2*h)
    (lo : 3 ≤ x) (hi : x+2 ≤ h) :
    b*((h-1)*x+(b-x)) ≤ (b-x)*x*(2*(h-1)) := by
  have bound : 2*(h-1)*x*x + 0*x + b*b ≤ b*h*x + 0 := by
    apply between lo (show x ≤ h-2 by omega) (by omega)
    all_goals
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le large
      rcases hb with rfl|rfl <;>
        simp only [show 2*(10+n)-1 = 19+2*n by omega,show 10+n-1 = 9+n by omega,
          show 10+n-2 = 8+n by omega] <;> ring_nf <;> omega
  have e : b = b-x+x := by omega
  have f : h = h-1+1 := by omega
  nlinarith only [bound,congrArg (b*·) e,congrArg (· * (2*(h-1)*x)) e,
    congrArg (· * (b*x)) f]

theorem interior (size : 5 ≤ h) (hb : b = 2*h-1 ∨ b = 2*h)
    (lo : 3 ≤ x) (hi : x+2 ≤ h) :
    b*(first h*x + (b-x)*H h) ≤ (b-x)*x*second h ∨
    b*(first h + (b-x)*2^(b-2*x)) ≤ (b-x)*second h := by
  by_cases large : 10 ≤ h
  · left
    have le := quadratic large hb lo hi
    unfold first second
    nlinarith only [Nat.mul_le_mul_right (H h+4) le,
      Nat.zero_le (b*(h-1)*x),Nat.zero_le (b*(b-x))]
  · have upper : x ≤ 7 := by omega
    rcases hb with rfl|rfl <;> interval_cases h <;> interval_cases x <;> first | decide | omega

end SignProjection.Boundary

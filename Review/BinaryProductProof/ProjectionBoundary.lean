module

public import Review.BinaryProductProof.GramBound
public import Review.BinaryProductProof.BoundaryArithmetic
public import Review.BinaryProductProof.Hierarchy

@[expose] public section

/-!
# Improving the bound on the threshold itself

A large product can persist at the two boundary sizes only if a
small set of rows carries a whole dimension. The conclusion uses
the support of the common difference for the closest pair.
-/

noncomputable section
namespace SignProjection.Boundary
open Hierarchy

variable {h l : ℕ} {D : Cut}

lemma lower_rank (size : 5 ≤ h) (base : D.S.rank ≤ h+1)
    (low : D.agree.rank < h) : D.S.a*D.S.b ≤ second h := by
  have small : 2*(D.a₀*D.c) ≤ (h-1)*H h := D.agree.zero_bound (by omega)
  have pairCap := D.paired_cap.trans (Nat.pow_le_pow_right (show 0 < 2 by decide) base)
  rw [pow_succ, pow_step (show 1 ≤ h by omega)] at pairCap
  change (2*D.a₁)*(2*D.x) ≤ H h * 2 * 2 at pairCap
  have le : D.S.a*D.S.b ≤ 2*(D.a₀*D.c)+2*D.x*D.a₁ := by
    rw [D.a_eq,D.b_eq,D.c_eq]
    nlinarith only [Nat.mul_le_mul_right D.y D.a_le]
  unfold second
  nlinarith only [le,small,pairCap,Nat.mul_le_mul_right (H h) (show h-1+2 ≤ 2*(h-1) by omega),
    Nat.zero_le (h-1)]

lemma many_pairs (F : D.Frame) (size : 5 ≤ h) (hb : D.S.b = 2*h-1 ∨ D.S.b = 2*h)
    (base : D.S.rank ≤ h+1) (cap : D.a₀*D.c ≤ first h)
    (lo : 3 ≤ D.x) (hi : D.x+2 ≤ h) : D.S.a*D.S.b ≤ second h := by
  have b := D.b_eq
  have c := D.c_eq
  have cp : 0 < D.c := D.agree.b_pos
  have cases := interior size hb lo hi
  rw [show D.S.b-D.x = D.c by omega, show D.S.b-2*D.x = D.y by omega] at cases
  rw [D.a_eq]
  rcases cases with a|a
  · have p := D.paired_cap.trans (Nat.pow_le_pow_right (show 0 < 2 by decide) base)
    rw [pow_succ,pow_step (show 1 ≤ h by omega)] at p
    change (2*D.a₁)*(2*D.x) ≤ H h*2*2 at p
    have le : D.a₁*D.x ≤ H h := by nlinarith only [p]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D.c*D.x by positivity)
    nlinarith only [a,Nat.mul_le_mul_left (D.S.b*D.x) cap,Nat.mul_le_mul_left (D.S.b*D.c) le]
  · apply Nat.le_of_mul_le_mul_left _ cp
    nlinarith only [a,Nat.mul_le_mul_left D.S.b cap,
      Nat.mul_le_mul_left (D.S.b*D.c) F.changed_bound]

theorem boundary (size : 5 ≤ h) (base : D.S.rank ≤ h+1)
    (sat : D.S.Saturated) (wide : Width (2*l) (space D.S.B))
    (hb : D.S.b = 2*h-1 ∨ D.S.b = 2*h) (limit : 2^(2*h-D.S.b) < l) :
    D.S.a*D.S.b ≤ second h := by
  have drop : D.agree.rank < D.S.rank := D.minimal.drop
  by_cases smaller : D.agree.rank < h
  · exact lower_rank size base smaller
  obtain ⟨F⟩ := D.frame_exists (by omega) sat
  have c : h < D.c := by
    by_contra! no
    have e : D.y ≤ 2*h-D.S.b := by have := D.b_eq; have := D.c_eq; omega
    exact (not_le.mpr limit) ((D.minimum_support wide).trans
      (F.changed_bound.trans (Nat.pow_le_pow_right (by decide) e)))
  by_cases small : D.a₀ ≤ h
  · have a : D.S.a ≤ 2*h := by have := D.a_eq; have := D.a_le; omega
    exact (Nat.mul_le_mul a (by omega : D.S.b ≤ 2*h)).trans (square size)
  have cap : D.a₀*D.c ≤ first h := by
    have e : threshold (h-1) 1 = 2*h := by
      unfold threshold
      rw [Nat.sub_add_cancel (by omega)]
      ring
    have b : D.a₀*D.c ≤ target (h-1) 1 :=
      all_levels (h-1) 1 (by omega) D.agree (by omega)
        (by change _ < 2*D.a₀; rw [e]; omega) (by change _ < 2*D.c; rw [e]; omega)
    have eq : H h = H (h-1)*2 := pow_step (by omega : 1 ≤ h-1)
    unfold first
    rw [eq]
    unfold target at b
    nlinarith only [b]
  have pos : 0 < D.x := D.pairs.a_pos
  have bc : D.S.b = D.c+D.x := by rw [D.b_eq,D.c_eq]; omega
  by_cases one : D.x = 1
  · have gram := D.gram (by omega)
    rw [show D.S.b-1 = D.c by omega] at gram
    nlinarith only [gram,cap,first_le h]
  by_cases two : D.x = 2
  · have a : 2*D.S.a ≤ 3*D.a₀ := by have := D.a_eq; have := F.ratio two.ge; omega
    have b : 3*D.S.b ≤ 4*D.c := by omega
    nlinarith only [Nat.mul_le_mul_right D.S.b a,Nat.mul_le_mul_left D.a₀ b,cap,first_le h]
  by_cases hi : D.x+2 ≤ h
  · exact many_pairs F size hb base cap (by omega) hi
  have cc : D.c = h+1 := by omega
  have bb : D.S.b = 2*h := by omega
  have y : D.y = 2 := by have := D.b_eq; omega
  have a₁ := F.changed_bound
  rw [y] at a₁
  rw [cc] at cap
  rw [D.a_eq,bb]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h+1 by omega)
  nlinarith only [last size,Nat.mul_le_mul_left (2*h) cap,
    Nat.mul_le_mul_left (2*h*(h+1)) a₁]

end SignProjection.Boundary
